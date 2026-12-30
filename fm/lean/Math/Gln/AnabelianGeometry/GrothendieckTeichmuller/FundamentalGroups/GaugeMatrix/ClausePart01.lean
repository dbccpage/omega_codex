import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Hypotheses
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Deck
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ι : Type} [Countable ι]

private lemma baire_exists_forall_det_sub_ne_zero_of_surjective (f : ι → E →L[ℝ] V) (hf : ∀ n, Function.Surjective (f n)) (a c : ι → V) (ha : ∀ n, a n ≠ 0) :
    ∃ C, ∀ n, a n 0 * (f n C 1 - c n 1) - a n 1 * (f n C 0 - c n 0) ≠ 0 := by
  let l : ι → V →L[ℝ] ℝ := fun n => a n 0 • ContinuousLinearMap.proj 1 - a n 1 • ContinuousLinearMap.proj 0
  have hl : ∀ n v, l n v = a n 0 * v 1 - a n 1 * v 0 := fun n v => by simp [l]
  have hs : ∀ n, Function.Surjective (l n) := by
    intro n y
    by_cases h0 : a n 0 = 0
    · have h1 : a n 1 ≠ 0 := fun h1 => ha n (by ext k; fin_cases k <;> simp [h0, h1])
      exact ⟨![-y / a n 1, 0], by rw [hl]; simp; field_simp⟩
    · exact ⟨![0, y / a n 0], by rw [hl]; simp; field_simp⟩
  have hd : Dense (⋂ n, ((l n).comp (f n)) ⁻¹' {l n (c n)}ᶜ) :=
    dense_iInter_of_isOpen (fun n => isOpen_compl_singleton.preimage (ContinuousLinearMap.continuous _))
      fun n => (dense_compl_singleton _).preimage
        (ContinuousLinearMap.isOpenMap _ ((hs n).comp (hf n)))
  obtain ⟨C, hC⟩ := hd.nonempty
  refine ⟨C, fun n h => Set.mem_iInter.1 hC n ?_⟩
  show l n (f n C) = l n (c n)
  rw [hl, hl]; linarith

private lemma isPathConnected_compl_affine_fibres (f : ι → E →L[ℝ] V) (hf : ∀ n, Function.Surjective (f n)) (c : ι → V) :
    IsPathConnected {A | ∀ n, f n A ≠ c n} := by
  have seg : ∀ A C, (∀ n, f n A ≠ c n) →
      (∀ n, (f n A - c n) 0 * (f n C 1 - c n 1) - (f n A - c n) 1 * (f n C 0 - c n 0) ≠ 0) →
      JoinedIn {A | ∀ n, f n A ≠ c n} A C := by
    intro A C hA hC
    refine JoinedIn.of_segment_subset ?_
    rintro _ ⟨s, t, -, -, hst, rfl⟩ n h
    obtain rfl : s = 1 - t := by linarith
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1
    have ht : t = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right (hC n)
      simp only [Pi.sub_apply]
      linear_combination (f n A 0 - c n 0) * h1 - (f n A 1 - c n 1) * h0
    subst ht
    exact hA n (by simpa using h)
  obtain ⟨A, hA⟩ := baire_exists_forall_det_sub_ne_zero_of_surjective f hf (fun _ => 1) c (fun _ => one_ne_zero)
  have hA' : ∀ n, f n A ≠ c n := fun n h => hA n (by simp [h])
  refine ⟨A, hA', fun B hB => ?_⟩
  obtain ⟨C, hC⟩ := baire_exists_forall_det_sub_ne_zero_of_surjective (ι := ι ⊕ ι) (Sum.elim f f) (by rintro (n | n) <;> exact hf n)
    (Sum.elim (fun n => f n A - c n) fun n => f n B - c n) (Sum.elim c c)
    (by rintro (n | n); exacts [sub_ne_zero.2 (hA' n), sub_ne_zero.2 (hB n)])
  exact (seg A C hA' fun n => hC (.inl n)).trans (seg B C hB fun n => hC (.inr n)).symm
end

private lemma not_lat_iff_forall_ne (n : ℤ) (v : V) : ¬ Lat n v ↔ ∀ m : Fin 2 → ℤ, v ≠ fun k => ((n * m k : ℤ) : ℝ) := by
  simp only [Lat, Classical.skolem, not_exists, ne_eq, funext_iff]

private lemma joinedIn_forall_ne_of_surjective_or_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ι : Type}
    [Countable ι] (f : ι → E →L[ℝ] V) (hf : ∀ n, Function.Surjective (f n) ∨ f n = 0) (c : ι → V)
    {A B : E} (hA : ∀ n, f n A ≠ c n) (hB : ∀ n, f n B ≠ c n) : JoinedIn {A | ∀ n, f n A ≠ c n} A B := by
  refine ((isPathConnected_compl_affine_fibres (ι := {n // Function.Surjective (f n)}) (fun n => f n.1) (fun n => n.2)
    (fun n => c n.1)).joinedIn A (fun n => hA n.1) B fun n => hB n.1).mono fun Z hZ n => ?_
  rcases hf n with h | h
  · exact hZ ⟨n, h⟩
  · have := hA n
    rw [h] at this ⊢
    exact this

private abbrev GeneralPositionIndex (K : Type) : Type :=
  (K ⊕ {p : K × K // p.1 ≠ p.2} ⊕ {p : K × K // p.1 ≠ p.2}) × (Fin 2 → ℤ)
private def cb {K H : Type} [AddGroup H] (a : K → H) (n : GeneralPositionIndex K) : H :=
  Sum.elim a (Sum.elim (fun p => a p.1.1 - a p.1.2) fun p => a p.1.1 + a p.1.2) n.1
private def cc {K : Type} (n : GeneralPositionIndex K) : V :=
  fun k => ((Sum.elim (fun _ => 1) (fun _ => 2) n.1 * n.2 k : ℤ) : ℝ)

private lemma admissible_iff_forall_ne {K : Type} (A : K → V) : IsAdmissibleTuple A ↔ ∀ n, cb A n ≠ cc n := by
  simp only [IsAdmissibleTuple, not_lat_iff_forall_ne]
  constructor
  · rintro ⟨h1, h2⟩ ⟨i | ⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩, m⟩
    exacts [h1 i m, (h2 i j h).1 m, (h2 i j h).2 m]
  · intro H
    exact ⟨fun i m => H (.inl i, m), fun i j h =>
      ⟨fun m => H (.inr (.inl ⟨(i, j), h⟩), m), fun m => H (.inr (.inr ⟨(i, j), h⟩), m)⟩⟩

theorem exists_path_in_subtuple_fibre {K K' : Type} [Finite K] (j : K' ↪ K) (x y : X K) (h : sx j x = sx j y) :
    ∃ p : Path x y, ∀ s, sx j (p s) = sx j y := by
  have := Fintype.ofFinite K
  have h1 : x.1.1 = y.1.1 := congrArg (fun z : X K' => z.1.1) h
  have h2 : ∀ i, x.1.2 (j i) = y.1.2 (j i) := fun i => congrArg (fun z : X K' => z.1.2 i) h
  let pr : K → (K → V) →L[ℝ] V := fun i => if i ∈ Set.range j then 0 else ContinuousLinearMap.proj i
  have p0 : ∀ i, i ∈ Set.range j → pr i = 0 := fun i h => if_pos h
  have p1 : ∀ i v, i ∉ Set.range j → pr i (Pi.single i v) = v := fun i v h => by
    simp only [pr, if_neg h]; simp
  have p2 : ∀ i k v, i ≠ k → pr i (Pi.single k v) = 0 := fun i k v h => by
    simp only [pr]; split_ifs <;> simp [h]
  have key : ∀ D, IsAdmissibleTuple (fun i => x.1.2 i + pr i D) ↔ ∀ n, cb pr n D ≠ cc n - cb x.1.2 n := by
    intro D
    rw [admissible_iff_forall_ne]
    refine forall_congr' fun n => not_congr ?_
    rw [eq_sub_iff_add_eq']
    refine Eq.congr_left ?_
    obtain ⟨i | p | p, m⟩ := n <;> simp [cb] <;> abel
  have e0 : (fun i => x.1.2 i + pr i 0) = x.1.2 := by simp
  have e1 : (fun i => x.1.2 i + pr i (y.1.2 - x.1.2)) = y.1.2 := by
    funext i
    by_cases hi : i ∈ Set.range j
    · rw [p0 i hi]; obtain ⟨k, rfl⟩ := hi; simp [h2]
    · simp only [pr, if_neg hi]; simp
  obtain ⟨q, hq⟩ := joinedIn_forall_ne_of_surjective_or_zero (cb pr) (by
      rintro ⟨i | ⟨⟨i, k⟩, h⟩ | ⟨⟨i, k⟩, h⟩, m⟩ <;> by_cases hi : i ∈ Set.range j
      · exact .inr (p0 i hi)
      · exact .inl fun v => ⟨_, p1 i v hi⟩
      · by_cases hk : k ∈ Set.range j
        · exact .inr (by simp [cb, p0 i hi, p0 k hk])
        · exact .inl fun v => ⟨Pi.single k (-v), by simp only [cb, Sum.elim_inr, Sum.elim_inl, ContinuousLinearMap.sub_apply, p1 k _ hk, p2 i k _ h]; simp⟩
      · exact .inl fun v => ⟨Pi.single i v, by simp [cb, p1 i _ hi, p2 k i _ (Ne.symm h)]⟩
      · by_cases hk : k ∈ Set.range j
        · exact .inr (by simp [cb, p0 i hi, p0 k hk])
        · exact .inl fun v => ⟨Pi.single k v, by simp [cb, p1 k _ hk, p2 i k _ h]⟩
      · exact .inl fun v => ⟨Pi.single i v, by simp [cb, p1 i _ hi, p2 k i _ (Ne.symm h)]⟩)
    (fun n => cc n - cb x.1.2 n) ((key 0).1 (e0.symm ▸ x.2)) ((key _).1 (e1.symm ▸ y.2))
  refine ⟨⟨⟨fun s => ⟨(x.1.1, fun i => x.1.2 i + pr i (q s)), (key _).2 (hq s)⟩, by fun_prop⟩, ?_, ?_⟩, fun s => ?_⟩
  · exact Subtype.ext (Prod.ext rfl (by simpa only [q.source] using e0))
  · exact Subtype.ext (Prod.ext h1 (by simpa only [q.target] using e1))
  · refine Subtype.ext (Prod.ext h1 (funext fun i => ?_))
    show x.1.2 (j i) + pr (j i) (q s) = y.1.2 (j i)
    rw [p0 _ ⟨i, rfl⟩, h2]; simp

private lemma um {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) {x y : A}
    (p : Path x y) : umap f (discretePathClass p) = discretePathClass (p.map f.continuous) := by
  rw [umap, PathGroupoidUniversalGroup.lift_apply_ucls]
private lemma uc {A : Type} [TopologicalSpace A] {x y x' y' : A} (p : Path x y) (q : Path x' y')
    (h : ∀ s, p s = q s) : discretePathClass p = discretePathClass q := by
  have hx : x = x' := by rw [← p.source, h, q.source]
  have hy : y = y' := by rw [← p.target, h, q.target]
  subst hx hy
  exact congrArg discretePathClass (Path.ext (funext h))
private lemma ur {A : Type} [TopologicalSpace A] (x : A) : discretePathClass (Path.refl x) = 1 := by
  have h := ucls_path_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact (mul_eq_left.1 h.symm)

theorem sx_of_covD_fgOn (hc : T.UniquePathLifting) (hf : T.FgOn) : DeckGroupFact2 := by
  rintro e K K' _ j x y _ ⟨r, rfl⟩
  have : Finite K' := Finite.of_injective j j.injective
  have c : ∀ x, fg (sb j) (e.Wm K x) = e.Wm K' (sx j x) := fun x => forget_valueMap_subtuple e j x (sx j x) ⟨rfl, rfl⟩
  have hr : umap (e.Wm K') (discretePathClass r) ∈ T.DiscretePathClasses (e.Wm K' (sx j x)) (e.Wm K' (sx j y)) := ⟨_, (um _ r).symm⟩
  obtain ⟨g, hg, eg⟩ := (hf _ _ (sb j)).2 (e.Wm K x) (e.Wm K y) (by rw [c, c]; exact hr)
  obtain ⟨⟨y1, _⟩, ⟨h1, hq, h2⟩, -⟩ := hc _ _ (e.Wm K) (e.cov.cov K).1 x _ g hg
  dsimp only at h1 h2 hq
  obtain ⟨q, rfl⟩ := hq
  have := (hc _ _ (e.Wm K') (e.cov.cov K').1 (sx j x) _ _ hr).unique
    (y₁ := (sx j y1, umap (sx j) (discretePathClass q))) (y₂ := (sx j y, discretePathClass r))
    ⟨by rw [← c, ← c, h1], ⟨_, (um _ q).symm⟩, by
      rw [← eg, ← h2]; simp only [um]; exact uc _ _ fun s => (c _).symm⟩ ⟨rfl, ⟨r, rfl⟩, rfl⟩
  obtain ⟨a, b⟩ := Prod.ext_iff.1 this
  obtain ⟨p, hp⟩ := exists_path_in_subtuple_fibre j y1 y a
  refine ⟨_, ⟨q.trans p, rfl⟩, ?_⟩
  rw [ucls_path_trans, map_mul, um _ p, uc _ (Path.refl _) hp, ur, one_mul]
  exact b

private def dv (K : Type) (L : ℕ) (h : (L : ℝ) ≠ 0) : C(X K, X K) :=
  ⟨fun x => ⟨(x.1.1, (L : ℝ)⁻¹ • x.1.2), Ok_of_natCast_smul L (by rw [smul_inv_smul₀ h]; exact x.2)⟩, by fun_prop⟩
private lemma eq_division_iff {K : Type} {L : ℕ} (h : (L : ℝ) ≠ 0) (x x' : X K) :
    (x.1.1 = x'.1.1 ∧ x.1.2 = (L : ℝ) • x'.1.2) ↔ x' = dv K L h x := by
  constructor
  · rintro ⟨a, b⟩
    refine Subtype.ext (Prod.ext a.symm ?_)
    show _ = (L : ℝ)⁻¹ • x.1.2
    rw [b, inv_smul_smul₀ h]
  · rintro rfl
    exact ⟨rfl, (smul_inv_smul₀ h _).symm⟩

theorem forget_image_divisionPairs (hy : Hy) (rk : ForgetTransportLiftCompatibility) (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K) (hL : Odd L)
    (hτ : x.1.1 = x'.1.1) (hx : x.1.2 = (L : ℝ) • x'.1.2) :
    ∀ (K' : Type) [Finite K'] (j : K' ↪ K) z z', Sub j x z → Sub j x' z' →
      Prod.map (profinitePathMap (fg (sb j))) (profinitePathMap (fg (sb j))) '' e.DivisionRelation L x x' = e.DivisionRelation L z z' := by
  intro K' _ j z z' hz hz'
  have h0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.pos.ne'
  obtain rfl : z = sx j x := Subtype.ext (Prod.ext hz.1 hz.2)
  obtain rfl : z' = sx j x' := Subtype.ext (Prod.ext hz'.1 hz'.2)
  obtain rfl := (eq_division_iff h0 x x').1 ⟨hτ, hx⟩
  have c : ∀ x, fg (sb j) (e.Wm K x) = e.Wm K' (sx j x) := fun x => forget_valueMap_subtuple e j x (sx j x) ⟨rfl, rfl⟩
  have cw : ∀ g, profinitePathMap (fg (sb j)) (e.w g) = e.w (profinitePathMap (sx j) g) := fun g => by
    rw [El.w, El.w, ← profinitePathMap_comp, ← profinitePathMap_comp]
    exact congrArg (fun f => profinitePathMap f g) (ContinuousMap.ext c)
  have hc : Continuous (Prod.map (profinitePathMap (fg (sb j))) (profinitePathMap (fg (sb j)))) :=
    (profinitePathMap _).continuous.prodMap (profinitePathMap _).continuous
  rw [El.DivisionRelation, El.DivisionRelation, ← hc.isClosedMap.closure_image_eq_of_continuous hc]
  congr 1
  ext q
  constructor
  · rintro ⟨_, ⟨y, y', p, p', h1, h2, rfl⟩, rfl⟩
    refine ⟨_, _, p.map (sx j).continuous, p'.map (sx j).continuous,
      fun s => ⟨(h1 s).1, funext fun i => congrFun (h1 s).2 (j i)⟩, by rw [← c, ← c, h2], ?_⟩
    rw [Prod.map_apply, cw, cw, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
  · rintro ⟨w, w', r, r', h1, h2, rfl⟩
    have hw := h1 1
    rw [r.target, r'.target] at hw
    obtain ⟨g, s, t, hg, hg1, hg2⟩ := (e.cov.fib K' _ _).1 h2.symm
    let s' : K → ℤˣ := Function.extend j s 1
    let t' : K → Fin 2 → ℤ := Function.extend j t 0
    obtain ⟨d, hd⟩ := exists_deckMap_of_gammaTwo K g s' (fun i => (L : ℤ) • t' i) hg
    obtain ⟨-, d1, d2⟩ := hd x
    have D : IsDeckRelated (dv K L h0 x) (dv K L h0 (d x)) g s' t' := by
      refine ⟨hg, d1, fun i => ?_⟩
      show (L : ℝ)⁻¹ • (d x).1.2 i = _ • rm ((L : ℝ)⁻¹ • x.1.2 i) g + _
      rw [d2]
      ext k
      simp [rm, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      field_simp
    have e1 : w'.1.1 = (d x).1.1 := MulAction.injective g (hg1.symm.trans d1)
    obtain rfl : w = sx j (d x) := by
      refine Subtype.ext (Prod.ext (hw.1.trans e1) (funext fun i => ?_))
      have := D.2.2 (j i)
      simp only [s', t', j.injective.extend_apply] at this
      have h3 : w'.1.2 i = (L : ℝ)⁻¹ • (d x).1.2 (j i) := (hg2 i).trans this.symm
      rw [hw.2, Pi.smul_apply, h3, smul_inv_smul₀ h0]; rfl
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := sx_of_covD_fgOn hy.ta.hCovD hy.tb.hFgOn e K K' j x (d x) ⟨r, rfl⟩
    have hp' : profinitePathMap (sx j) (cls p) = cls r := by
      rw [gmap_cls_eq_cls_map, cls, ← um, hp]; rfl
    refine ⟨_, ⟨d x, _, p, p.map (dv K L h0).continuous, fun s => (eq_division_iff h0 _ _).2 rfl,
      ((e.cov.fib K _ _).2 ⟨_, _, _, D⟩).symm, rfl⟩, ?_⟩
    rw [Prod.map_apply, cw, cw, hp', cls_congr r' (r.map (dv K' L h0).continuous)
      fun s => (eq_division_iff h0 _ _).1 (h1 s), ← gmap_cls_eq_cls_map (dv K' L h0) r, ← hp', gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map]
    rfl

end PadicSections.GrothendieckTeichmullerTheory.R
