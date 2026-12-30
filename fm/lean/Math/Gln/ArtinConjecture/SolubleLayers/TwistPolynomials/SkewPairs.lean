import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs.FormalCurves
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs.Spanning
namespace ArtinSoluble.G
open Matrix Charts
set_option linter.unusedSectionVars false
variable {σ σ' ι κ R R' R'' K K' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Field K] [Field K']
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {c : ι → ι} {r : ℕ}

theorem exists_wedges (h2 : (2 : K) ≠ 0) (hc : Function.Involutive c) {M : Matrix ι ι K} (h : IsSkew c M) :
    ∃ (n : ℕ) (x y : Fin n → ι → K), M.rank = 2 * n ∧ M = ∑ i, wedge c (x i) (y i) := by
  obtain ⟨n, hn⟩ := Sk.rank_even h2 hc h
  obtain ⟨x, y, e⟩ := Sk.wedges h2 n (Sk.alt_of_skew hc h) ((rank_submatrix_le _ _ _).trans (by omega))
  exact ⟨n, x, y, hn, by ext a b; simpa [Matrix.sum_apply, wedge, hc _] using congrFun₂ e a (c b)⟩
theorem alt_rank_le_iff {M : Matrix ι ι K} (h : IsSkew id M) : M.rank ≤ r ↔ ∀ J : Finset ι, r < J.card → pminor M J = 0 := by
  refine ⟨fun l J hJ => of_not_not fun n => ?_, fun H => not_lt.1 fun l => ?_⟩
  · have := (rank_of_det_ne_zero n).ge.trans (rank_submatrix_le _ _ _)
    simp at this; omega
  obtain ⟨a, b, n⟩ := (G.le_rank_iff M _).1 le_rfl
  obtain ⟨T, hT⟩ := Sk.skeleton (M := M) a b (by simp [rank_of_det_ne_zero n])
  have e : M.submatrix b b * T.submatrix id a = -(M.submatrix a b)ᵀ := Matrix.ext fun i j => (congrFun₂ hT (b i) (a j)).trans (h _ _)
  have n' : (M.submatrix b b).det ≠ 0 := left_ne_zero_of_mul (by rw [← det_mul, e, det_neg, det_transpose]; simpa)
  have inj : Function.Injective b := fun i j e => of_not_not fun ne => n' (det_zero_of_row_eq ne (by ext; simp [e]))
  refine n' ((det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) _).symm.trans ?_)
  exact (congrFun (part_pminor_eq_pminor_submatrix inj M) .univ).symm.trans (H _ (by simpa [Finset.card_image_of_injective _ inj]))
theorem exists_univ [Uncountable K] (h2 : (2 : K) ≠ 0) (hc : Function.Involutive c) (r : ℕ) : ∃ G : Pair ι K, IsUniv c r G := by
  obtain ⟨t, ht⟩ := exists_generic (σ' := Sk.Par ι (Fin (r / 2) ⊕ Fin (r / 2))) (0 : Empty → K)
  refine ⟨Sk.psiAt c t, Sk.psi_skewPair hc (by simp; omega) _ _ _, fun H hH => ?_⟩
  obtain ⟨A, P, B, -, rfl⟩ := Sk.exists_psi h2 hc (r / 2) (by omega) hH
  exact (Spec.of_hom (MvPolynomial.aeval (R := ℤ) t).toRingHom (MvPolynomial.aeval (Sk.par A P B)).toRingHom
    ((ht K 0 (Sk.par A P B) (.refl _)).comp .inr) (ents (Sk.psiAt c .X))).congr (Sk.aeval_psiAt t id) (Sk.aeval_psiAt (Sk.par A P B) id)
theorem IsUniv.submatrix {G : Pair ι K} (h : IsUniv c r G) (hc : Function.Involutive c) {f : κ → ι} (hf : Function.Injective f) {c' : κ → κ}
    (e : ∀ i, f (c' i) = c (f i)) : IsUniv c' r fun e => (G e).submatrix f f := by
  refine ⟨⟨fun t a b => by simp [e, h.skew t _ _], (rank_submatrix_le (diff G) f f).trans h.rank⟩, fun H hH => ?_⟩
  obtain ⟨N, hN, rfl⟩ := Sk.exists_extension hc hf e hH
  exact (h.spec N hN).comp fun k : Bool × κ × κ => (k.1, f k.2.1, f k.2.2)
theorem Full.part {a : Bool → Finset ι → K} (h : Full c r a.uncurry) (hc : Function.Involutive c) {f : κ → ι} (hf : Function.Injective f) {c' : κ → κ}
    (e : ∀ i, f (c' i) = c (f i)) : Full c' r (fun e => part f (a e)).uncurry := fun H hH => by
  obtain ⟨N, hN, rfl⟩ := Sk.exists_extension hc hf e hH
  exact ((h N hN).comp fun k : Bool × Finset κ => (k.1, k.2.image f)).congr (fun _ => rfl) fun k => congrFun (part_pminor_eq_pminor_submatrix hf (N k.1)) k.2
theorem IsUniv.spec_sk {G : Pair ι K} (h : IsUniv c r G) (hc : Function.Involutive c) (X : Matrix ι ι K) :
    Spec (ents G) (ents fun _ => Sk.sk c X) := h.spec _ ⟨fun _ => Sk.sk_skew hc X, by simp [diff]⟩
theorem IsUniv.ne_zero {G : Pair ι K} (h : IsUniv c r G) (hc : Function.Involutive c) (e) {a b} (n : b ≠ c a) : G e a b ≠ 0 := by
  simpa [ents, Sk.sk_apply, hc.eq_iff, n] using h.spec_sk hc (of fun x _ => if x = a then 1 else 0) (.X (e, a, b))
theorem IsUniv.minor_ne {G : Pair ι K} (h : IsUniv c r G) (hc : Function.Involutive c) (e) {a a' b b'} (n : a ≠ a') (n' : b ≠ b') :
    G e a b * G e a' b' ≠ G e a b' * G e a' b := fun z => by
  obtain ⟨x, h1, h3⟩ : ∃ x : ι → K, x a ≠ x a' ∧ x (c b) ≠ x (c b') := by
    by_contra! H
    obtain ⟨x, hx⟩ : ∃ x : ι → K, x a ≠ x a' := ⟨Pi.single a' 1, by simp [n]⟩
    obtain ⟨y, hy⟩ : ∃ x : ι → K, x (c b) ≠ x (c b') := ⟨Pi.single (c b') 1, by simp [hc.injective.ne n']⟩
    simpa [H x hx, of_not_not (mt (H y) hy), hx, hy] using H (x + y)
  have := h.spec_sk hc (of fun i _ => x i) (.X (e, a, b) * .X (e, a', b') - .X (e, a, b') * .X (e, a', b))
  simp [ents, z, Sk.sk_apply] at this
  exact mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h3) (by linear_combination this)
theorem IsUniv.cycle_ne {G : Pair ι K} (h : IsUniv c r G) (h2 : (2 : K) ≠ 0) (hc : Function.Involutive c) (e) {i j k}
    (n : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ c i ≠ j ∧ c i ≠ k ∧ c j ≠ k) : G e i j * G e j k * G e k i ≠ G e j i * G e k j * G e i k := fun z => by
  have := h.spec_sk hc (single i (c j) 1 + single j (c k) 1 + single k (c i) 1)
    (.X (e, i, j) * .X (e, j, k) * .X (e, k, i) - .X (e, j, i) * .X (e, k, j) * .X (e, i, k))
  have m : j ≠ i ∧ k ≠ i ∧ k ≠ j ∧ c j ≠ i ∧ c k ≠ i ∧ c k ≠ j := by have := hc j; have := hc k; grind
  have sw a b : a = c b ↔ c a = b := hc.eq_iff.symm
  simp [ents, z, Sk.sk_apply, single, sw, hc _, n, m] at this
  split_ifs at this <;> norm_num [h2] at this
theorem IsUniv.det_ne [Infinite K] {G : Pair ι K} (h : IsUniv c r G) (hc : Function.Involutive c) (hr : Even r) (hκ : Fintype.card κ = r) {a b : κ → ι}
    (ha : Function.Injective a) (hb : Function.Injective b) : ((diff G).submatrix a b).det ≠ 0 := fun z => by
  obtain ⟨M, hM, rk⟩ := Sk.exists_alt (ι := κ) K hr hκ.ge
  obtain ⟨L, hL⟩ := Sk.left_inv (hκ.le.trans rk.ge)
  have one {a : κ → ι} (ha : Function.Injective a) : ∃ P : Matrix ι κ K, (P.submatrix a id).det ≠ 0 :=
    ⟨(1 : Matrix ι ι K).submatrix id a, by simp [submatrix_one _ ha]⟩
  obtain ⟨P, h1, h3⟩ := Sk.exists_both ((mvPolynomialX ι κ K).submatrix a id).det ((mvPolynomialX ι κ K).submatrix (c ∘ b) id).det
    (by exact fun j _ => ⟨j.map_det _, j.map_det _⟩) (one ha) (one (hc.injective.comp hb))
  let H : Pair ι K := fun e => cond e 0 ((P * M * Pᵀ).submatrix id c)
  have d : diff H = (P * M * Pᵀ).submatrix id c := sub_zero _
  have ev (G : Pair ι K) : MvPolynomial.aeval (R := ℤ) (ents G) (of fun i j => .X (false, a i, b j) - .X (true, a i, b j)).det =
      ((diff G).submatrix a b).det := by rw [AlgHom.map_det]; congr 1; ext; simp [diff, ents]
  have := h.spec H ⟨Bool.forall_bool.2 ⟨fun x y => by simpa [H, hc _] using Sk.alt_iff.2 (Sk.gram_alt hM P) x (c y), fun _ _ => by simp [H]⟩,
    d ▸ (rank_submatrix_le _ _ _).trans ((Sk.rank_gram _ _).trans rk.le)⟩ _ ((ev G).trans z)
  rw [ev, d] at this
  change (P.submatrix a id * M * (P.submatrix (c ∘ b) id)ᵀ).det = 0 at this
  rw [det_mul, det_mul, det_transpose] at this
  exact mul_ne_zero (mul_ne_zero h1 (det_ne_zero_of_left_inverse hL)) h3 this
theorem IsUniv.general [IsAlgClosed K] [Uncountable K] {G : Pair ι K} (h : IsUniv c r G) (h2 : (2 : K) ≠ 0) (hc : Function.Involutive c) (hr : Even r)
    (hI : enough r ≤ Fintype.card {i // c i = i}) : General r G := by
  refine ⟨fun e => ⟨?_, ?_⟩, h.rank, K, ι, ‹_›, ‹_›, ‹_›, ‹_›, c, id, Finset.univ.filter fun i => c i = i, G, h2, hc, Function.surjective_id, by simp,
    by rwa [← Fintype.card_subtype], fun C hC => ?_, fun X _ hX => ?_⟩
  · have := hI.trans (Fintype.card_subtype_le _)
    rw [Nat.card_eq_fintype_card]; exact le_trans (by unfold enough; nlinarith) this
  · rintro X ⟨a, ha, a', ha', n⟩ ⟨b, hb, b', hb', n'⟩ t
    exact h.minor_ne hc e n n' (t a ha a' ha' b hb b' hb')
  · refine h.spec _ ⟨fun e a b => ?_, ?_⟩
    · exact (congrArg₂ (· + ·) (h.skew e a b) (hC a b)).trans (neg_add _ _).symm
    · rw [show (diff fun e => G e + C.submatrix id id) = diff G from add_sub_add_right_eq_sub _ _ _]; exact h.rank
  · have o := (X.equivFinOfCardEq hX).symm
    have inj := Subtype.val_injective.comp o.injective
    exact ⟨_, _, fun i => ⟨(o i).2, (o i).2⟩, h.det_ne hc hr (Fintype.card_fin r) inj inj⟩

theorem dominant [Infinite K] (h2 : (2 : K) ≠ 0) [Fintype σ] {Z : Type} [Fintype Z] [DecidableEq Z] {cZ : Z → Z} (hZ : Function.Involutive cZ)
    {W : σ → Type} [∀ s, Fintype (W s)] [∀ s, DecidableEq (W s)] {c : ∀ s, W s → W s} (hc : ∀ s, Function.Involutive (c s))
    {G : ∀ s, Pair (W s ⊕ Z) K} (hG : ∀ s, SkewPair (Sum.map (c s) cZ) r (G s)) (hr : ∀ s, r ≤ (diff (G s)).toBlocks₁₁.rank)
    (span : ∀ x y : ∀ s, Bool → W s → K, (∀ s, ∃ u v, x s false - x s true = (diff (G s)).toBlocks₁₁ *ᵥ u ∧ y s false - y s true = (diff (G s)).toBlocks₁₁ *ᵥ v) →
      ∃ t : Z → K, (∀ z, t (cZ z) = -t z) ∧ ∀ s e, (G s e).toBlocks₁₂ * diagonal t * (G s e).toBlocks₂₁ = wedge (c s) (x s e) (y s e))
    (f : MvPolynomial (Σ s, Bool × W s × W s) K)
    (hf : ∀ t : Z → K, (∀ z, t (cZ z) = -t z) → (∀ s e, ev (pminor (G s e)) (Sum.elim 0 t) ≠ 0) →
      f.eval (fun x => ents (fun e => (matrixResolventSlope (G x.1 e) (Sum.elim 0 t)).toBlocks₁₁) x.2) = 0)
    (H : ∀ s, Pair (W s) K) (hH : ∀ s, SkewPair (c s) r (H s)) : f.eval (fun x => ents (H x.1) x.2) = 0 := by
  classical
  have G1 s : SkewPair (c s) r fun e => (G s e).toBlocks₁₁ :=
    ⟨fun e a b => (hG s).skew e (.inl a) (.inl b), (rank_submatrix_le (diff (G s)) .inl .inl).trans (hG s).rank⟩
  have dd s : (diff fun e => (G s e).toBlocks₁₁) = (diff (G s)).toBlocks₁₁ := rfl
  simp only [← dd] at hr
  have ev (s : σ) : r = 2 * (r / 2) := by
    obtain ⟨n, hn⟩ := Sk.rank_even h2 (hc s) (Sk.skew_sub ((G1 s).skew false) ((G1 s).skew true))
    have := ((hr s).antisymm (G1 s).rank).trans hn
    omega
  generalize r / 2 = n at ev
  choose x₀ A Y lift using fun s => Sk.smooth h2 (hc s) (n := n) (G := fun e => (G s e).toBlocks₁₁) (by rw [← ev s]; exact G1 s) ((ev s).ge.trans (hr s))
  choose A' P' B' _ e using fun s => Sk.exists_psi h2 (hc s) n (by have := ev s; omega) (hH s)
  have key := Sk.eval_eq_zero_of_curves (K := K) (ι := Σ s, Sk.Par (W s) (Fin n ⊕ Fin n))
    (f.aeval fun k => ents (Sk.psiAt (c k.1) fun i => .X ⟨k.1, i⟩) k.2) fun k => x₀ k.1 k.2
  simp only [MvPolynomial.comp_aeval_apply, Sk.aeval_psiAt] at key
  simp only [← e]
  refine key (fun v => ?_) fun k => Sk.par (A' k.1) (P' k.1) (B' k.1) k.2
  have tan (A Y : ∀ s, Matrix (W s) (W s) K) : ∃ t : Z → K, (∀ z, t (cZ z) = -t z) ∧
      ∀ s e, -((G s e).toBlocks₁₂ * diagonal t * (G s e).toBlocks₂₁) = Sk.sk (c s) (A s + cond e 0 ((diff (G s)).toBlocks₁₁ * Y s)) := by
    let u (k : Σ s, W s) s (a : W s) : K := if k = ⟨s, a⟩ then 1 else 0
    have sum s (X Y : Matrix (W s) (W s) K) : ∑ k, wedge (c s) (X *ᵥ u k s) (u k s ᵥ* Y) = Sk.sk (c s) (X * Y) := by
      rw [Fintype.sum_sigma, Fintype.sum_eq_single s fun s' n => Finset.sum_eq_zero fun _ _ => by ext; simp [wedge, u, n, mulVec]]
      ext; simp [wedge, Matrix.sum_apply, Sk.sk_apply, u, mulVec, vecMul, dotProduct, mul_apply, mul_comm]
    choose t ht et using fun k => span (fun s _ => 1 *ᵥ u k s) (fun s _ => u k s ᵥ* -A s) fun s => ⟨0, 0, by simp⟩
    choose t' ht' et' using fun k => span (fun s e => cond e 0 (diff (G s)).toBlocks₁₁ *ᵥ u k s) (fun s _ => u k s ᵥ* -Y s) fun s => ⟨u k s, 0, by simp⟩
    refine ⟨∑ k, t k + ∑ k, t' k, by simp [ht, ht', add_comm], fun s e => ?_⟩
    rw [← diagonalAddMonoidHom_apply, map_add, map_sum, map_sum]
    simp only [diagonalAddMonoidHom_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, et, et', sum]
    cases e <;> simp [add_comm]
  obtain ⟨t, ht, et⟩ := tan (fun s => A s fun i => v ⟨s, i⟩) fun s => Y s fun i => v ⟨s, i⟩
  choose w hw using fun s => lift s (fun i => v ⟨s, i⟩) (fun e => (Sk.curve (G s e) (Sum.elim 0 t)).toBlocks₁₁) <| by
    convert (Sk.isCurve (c := Sum.map (c s) cZ) (n := n) (t := Sum.elim 0 t) h2 (by rintro (a | a) <;> simp [hc s _, hZ _]) (ev s ▸ hG s)
      (by rintro (a | a) <;> simp [ht])).block using 1
    exact funext fun e => (et s e).symm.trans (by ext; simp [toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, mul_apply, diagonal])
  refine ⟨fun k => w k.1 k.2, ?_⟩
  simp only [hw]
  refine Sk.aeval_curve (σ := σ × Bool) (fun s => G s.1 s.2) (fun _ => Sum.elim 0 t) (fun k : Σ s, Bool × W s × W s => (k.1, k.2.1))
    (fun k => .inl k.2.2.1) (fun k => .inl k.2.2.2) f fun x hx => ?_
  have sm s : x • Sum.elim (0 : W s → K) t = Sum.elim (0 : W s → K) (x • t) := by ext (_ | _) <;> simp
  simp only [sm] at hx ⊢
  exact hf (x • t) (by simp [ht]) fun s e => (ev_pminor _ _).trans_ne (hx (s, e))

theorem dominant_univ [Infinite K] [Infinite K'] (h2 : (2 : K') ≠ 0) (hc : Function.Involutive c) {cZ : κ → κ} (hZ : Function.Involutive cZ) (sp : ∀ z, cZ z ≠ z)
    (hr : Even r) (hι : r ≤ Fintype.card ι) (large : 8 * Fintype.card ι ^ 2 ≤ Fintype.card κ) {G : Pair (ι ⊕ κ) K} {U : Pair (ι ⊕ κ) K'}
    (hG : SkewPair (Sum.map c cZ) r G) (hU : IsUniv (Sum.map c cZ) r U) (h : Spec (ents G) (ents U)) :
    (∀ M : Matrix ι ι K, IsSkew c M → ∃ t : κ → K, (∀ z, t (cZ z) = -t z) ∧ ∀ e, (G e).toBlocks₁₂ * diagonal t * (G e).toBlocks₂₁ = M) ∧
    ∀ f : MvPolynomial (Bool × ι × ι) K, (∀ t : κ → K, (∀ z, t (cZ z) = -t z) → (∀ e, ev (pminor (G e)) (Sum.elim 0 t) ≠ 0) →
      f.eval (ents fun e => (matrixResolventSlope (G e) (Sum.elim 0 t)).toBlocks₁₁) = 0) → ∀ H : Pair ι K, SkewPair c r H → f.eval (ents H) = 0 := by
  obtain ⟨rk, span⟩ := Sk.span_of_spec h2 hc hZ sp hr hι large hG fun H hH => h.trans (hU.spec H hH)
  have k2 : (2 : K) ≠ 0 := by simpa [h2] using h 2
  refine ⟨fun M hM => ?_, fun f hf H hH => ?_⟩
  · obtain ⟨n, x, y, -, rfl⟩ := exists_wedges k2 hc hM
    choose t ht et using fun i => span (fun _ => x i) (fun _ => y i) ⟨0, 0, by simp⟩
    refine ⟨∑ i, t i, by simp [ht], fun e => ?_⟩
    rw [← diagonalAddMonoidHom_apply, map_sum]
    simp only [diagonalAddMonoidHom_apply, Matrix.mul_sum, Matrix.sum_mul, et]
  · have := dominant (σ := Unit) k2 hZ (fun _ => hc) (fun _ => hG) (fun _ => rk)
      (fun x y h => (span (x ()) (y ()) (h ())).imp fun _ h => ⟨h.1, fun _ => h.2⟩) (f.rename (Sigma.mk ()))
    simp only [MvPolynomial.eval_rename] at this
    exact this (fun t a b => hf t a (b ())) (fun _ => H) fun _ => hH

theorem exists_gram_rank [Infinite K] (h2 : (2 : K) ≠ 0) {M : Matrix (ι ⊕ κ) (ι ⊕ κ) K} (h : IsSkew id M) {n : ℕ} (hn : Even n)
    (h1 : n ≤ Fintype.card ι) (h3 : n ≤ M.rank) : ∃ U : Matrix ι κ K, n ≤ (fromCols (1 : Matrix ι ι K) U * M * (fromCols (1 : Matrix ι ι K) U)ᵀ).rank := by
  obtain ⟨N, hN, rk⟩ := Sk.exists_alt K hn h1
  obtain ⟨Q₀, rfl⟩ := Sk.represents h2 (Sk.alt_iff.1 h) hN (rk.le.trans h3)
  obtain ⟨a, b, ne⟩ := (G.le_rank_iff _ _).1 rk.ge
  let X := mvPolynomialX ι (ι ⊕ κ) K
  obtain ⟨Q, q1, q2⟩ := Sk.exists_both ((X * M.map (MvPolynomial.C (σ := ι × (ι ⊕ κ))) * Xᵀ).submatrix a b).det X.toCols₁.det
    (f := fun Q => ((Q * M * Qᵀ).submatrix a b).det) (g := fun Q => Q.toCols₁.det)
    (fun j hj => ⟨by rw [j.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_mul, Matrix.map_mul, map_map, hj]; rfl, j.map_det _⟩)
    ⟨Q₀, ne⟩ ⟨fromCols 1 0, by simp⟩
  obtain ⟨A, U, rfl⟩ : ∃ (A : Matrix ι ι K) (U : Matrix ι κ K), A * fromCols (1 : Matrix ι ι K) U = Q :=
    ⟨Q.toCols₁, Q.toCols₁⁻¹ * Q.toCols₂, by simp [q2]⟩
  refine ⟨U, ((G.le_rank_iff _ _).2 ⟨a, b, q1⟩).trans (le_trans ?_ (Sk.rank_gram _ A))⟩
  simp only [transpose_mul, Matrix.mul_assoc, le_rfl]
theorem exists_gram_eq (h2 : (2 : K) ≠ 0) {M : Matrix (ι ⊕ κ) (ι ⊕ κ) K} (h : IsSkew id M) (h1 : M.rank ≤ r) (h3 : r ≤ M.toBlocks₂₂.rank)
    {N : Matrix ι ι K} (hN : IsSkew id N) (h4 : N.rank ≤ r) : ∃ U : Matrix ι κ K, fromCols (1 : Matrix ι ι K) U * M * (fromCols (1 : Matrix ι ι K) U)ᵀ = N := by
  have s := Sk.alt_iff.1 h
  obtain ⟨Q, rfl⟩ := Sk.represents h2 s (Sk.alt_iff.1 hN) (h4.trans (h3.trans (rank_submatrix_le M .inr .inr)))
  obtain ⟨T, hT : M.toCols₂ * T = M⟩ := Sk.skeleton (M := M) .inr .inr (h1.trans h3)
  obtain ⟨U, e⟩ : ∃ U : Matrix ι κ K, M * (fromCols (1 : Matrix ι ι K) U)ᵀ = M * Qᵀ := ⟨(T * Qᵀ - T.toCols₁)ᵀ, by
    conv_lhs => rw [← fromCols_toCols M, transpose_fromCols, fromCols_mul_fromRows]
    simp [Matrix.mul_sub, ← Matrix.mul_assoc, hT, show M.toCols₂ * T.toCols₁ = M.toCols₁ from congrArg toCols₁ hT]⟩
  have e' : fromCols (1 : Matrix ι ι K) U * M = Q * M := by simpa [s] using congrArg transpose e
  exact ⟨U, by rw [e', Matrix.mul_assoc, e, Matrix.mul_assoc]⟩

end ArtinSoluble.G
