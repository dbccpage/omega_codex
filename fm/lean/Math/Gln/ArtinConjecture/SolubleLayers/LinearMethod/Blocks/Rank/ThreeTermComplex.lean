import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Rank
noncomputable section
namespace ArtinSoluble.L.Blk.BlockBundleRank
open Matrix Module Function TensorProduct
variable {R S k V W a b c ι : Type} [CommRing R] [CommRing S] [Field k] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Fintype a] [Fintype b] [Fintype c] [Fintype ι] [DecidableEq a] [DecidableEq b] [DecidableEq c] [DecidableEq ι]

theorem trace_idem [IsLocalRing R] {e : Matrix c c R} (h : e * e = e) : e.trace = e.rank := by
  have s : e.mulVecLin.rangeRestrict ∘ₗ (LinearMap.range e.mulVecLin).subtype = .id := LinearMap.ext (by rintro ⟨_, x, rfl⟩; ext1; simp [h])
  have := Projective.of_split _ _ s
  have : Free R (LinearMap.range e.mulVecLin) := free_of_flat_of_isLocalRing
  rw [Matrix.rank, ← LinearMap.trace_id, ← s, LinearMap.trace_comp_comm']
  exact (trace_toLin'_eq e).symm

theorem map_trace_idem [IsLocalRing S] (f : R →+* S) {e : Matrix c c R} (h : e * e = e) : f e.trace = (e.map f).rank :=
  (AddMonoidHom.map_trace f e).trans (trace_idem (by rw [← Matrix.map_mul, h]))

theorem trace_of_points {e : Matrix c c R} (h : e * e = e) {m n : ℕ}
    (pt : ∀ I : Ideal R, I ≠ ⊤ → ∃ (k : Type) (_ : Field k) (_ : CharZero k) (f : R →+* k), I ≤ RingHom.ker f ∧ (e.map f).rank + m = n) : e.trace + m = n := by
  refine sub_eq_zero.1 (eq_zero_of_localization _ fun I hI => ?_)
  obtain ⟨k, _, _, f, le, rfl⟩ := pt I hI.ne_top
  have t := map_trace_idem (algebraMap R (Localization.AtPrime I)) h
  have := congrArg (IsLocalization.lift (M := I.primeCompl) (g := f) fun y => Ne.isUnit fun z => y.2 ((hI.eq_of_le (RingHom.ker_ne_top f) le).ge z)) t
  rw [IsLocalization.lift_eq, map_natCast, map_trace_idem f h, Nat.cast_inj] at this
  simp [t, this]

theorem exists_cof (A : Matrix c b R) (i : c → b) : ∃ X : Matrix b c R, A * X = (A.submatrix id i).det • 1 :=
  ⟨(1 : Matrix b b R).submatrix id i * (A.submatrix id i).adjugate, by rw [← Matrix.mul_assoc, ← mul_adjugate]; congr 1; ext; simp [mul_apply, one_apply]⟩

theorem exists_minor (f : R →+* k) (A : Matrix c b R) (h : (A.map f).rank = Fintype.card c) : ∃ i, f (A.submatrix id i).det ≠ 0 := by
  obtain ⟨x, y, n⟩ := (Charts.le_rank_iff _ _).1 h.ge
  have o := Fintype.equivFin c
  refine ⟨y ∘ o, right_ne_zero_of_mul (a := ((1 : Matrix c c k).submatrix (x ∘ o) id).det) (ne_of_eq_of_ne ?_ n)⟩
  rw [← det_submatrix_equiv_self o, f.map_det, ← det_mul]; congr 1; ext; simp [mul_apply, one_apply]

theorem rank_of_surj {A : Matrix c b k} (h : Surjective A.mulVec) : A.rank = Fintype.card c := by rw [Matrix.rank, LinearMap.range_eq_top.2 h]; simp
theorem rank_eq_iff {A : Matrix c b k} : A.rank = Fintype.card b ↔ ∀ x, A *ᵥ x = 0 → x = 0 := by
  have := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← ker_mulVecLin_eq_bot_iff, ← Submodule.finrank_eq_zero, Matrix.rank]; rw [finrank_pi] at this; omega

theorem exists_top {B : Matrix c b R} {e : Matrix c c R} (ee : e * e = e) (eB : e * B = B) : ∃ g : (c → b ⊕ c) → R, (∀ i, ∃ X : Matrix b c R, B * X = g i • e) ∧
    ∀ (k : Type) [Field k] (f : R →+* k), (e.map f).rank ≤ (B.map f).rank → ∃ i, f (g i) ≠ 0 := by
  refine ⟨fun i => ((fromCols B (1 - e)).submatrix id i).det, fun i => ?_, fun k _ f h => exists_minor f _ (rank_of_surj fun v => ?_)⟩
  · obtain ⟨X, h⟩ := exists_cof (fromCols B (1 - e)) i
    rw [← fromRows_toRows X, fromCols_mul_fromRows] at h
    exact ⟨X.toRows₁, by simpa [mul_add, ← Matrix.mul_assoc, mul_sub, ee, eB] using congrArg (e * ·) h⟩
  · obtain ⟨x, hx : _ *ᵥ _ = _ *ᵥ _⟩ := (Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨x, rfl⟩; exact ⟨B.map f *ᵥ x, by simp [← Matrix.map_mul, eB]⟩) h).ge ⟨v, rfl⟩
    exact ⟨Sum.elim x v, by simp [fromCols_map, Matrix.map_sub, sub_mulVec, hx]⟩

theorem exists_of_span {B : Matrix c b R} {e : Matrix c a R} {g : ι → R} (h : ∀ i, ∃ X : Matrix b a R, B * X = g i • e) (f : R →+* S)
    (t : Ideal.span (Set.range (f ∘ g)) = ⊤) : ∃ X : Matrix b a S, B.map f * X = e.map f := by
  choose X h using h
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 t)
  refine ⟨∑ i, r i • (X i).map f, ?_⟩
  simp only [Matrix.mul_sum, Matrix.mul_smul, ← Matrix.map_mul, h, Function.comp] at hr ⊢
  ext; simp [Matrix.sum_apply, ← mul_assoc, ← Finset.sum_mul, hr]

structure PresentsHomology (A : Matrix b a R) (B : Matrix c b R) (κ : (b → R) → V) : Prop where
  dd : B * A = 0
  add : ∀ x y, B *ᵥ x = 0 → B *ᵥ y = 0 → κ (x + y) = κ x + κ y
  smul : ∀ (r : R) x, B *ᵥ x = 0 → κ (r • x) = r • κ x
  surj : ∀ v, ∃ x, B *ᵥ x = 0 ∧ κ x = v
  zero : ∀ x, B *ᵥ x = 0 → (κ x = 0 ↔ ∃ y, A *ᵥ y = x)

variable {A : Matrix b a R} {B : Matrix c b R} {κ : (b → R) → V} {g : R} {X : Matrix b c R}

theorem exists_presentsHomology (dd : B * A = 0) (l : LinearMap.ker B.mulVecLin →ₗ[R] V) (s : Surjective l) (z : ∀ x, l x = 0 ↔ ∃ y, A *ᵥ y = x.1) :
    ∃ κ, PresentsHomology A B κ ∧ ∀ x, l x = κ x.1 := by
  obtain ⟨κ, h⟩ : ∃ κ : _ → V, ∀ x, l x = κ x.1 := ⟨_, fun x => (Subtype.val_injective.extend_apply l 0 x).symm⟩
  exact ⟨κ, ⟨dd, fun x y a b => by simpa [h] using l.map_add ⟨x, a⟩ ⟨y, b⟩, fun r x a => by simpa [h] using l.map_smul r ⟨x, a⟩,
    s.forall.2 fun x => ⟨x, x.2, (h x).symm⟩, fun x a => by simpa [h] using z ⟨x, a⟩⟩, h⟩

namespace PresentsHomology
theorem mul (P : PresentsHomology A B κ) {π : Matrix b ι R} (h : B * π = 0) (x) : κ (π *ᵥ x) = ∑ i, x i • κ (π.col i) := by
  obtain ⟨l, e⟩ : ∃ l : (ι → R) →ₗ[R] V, ∀ x, κ (π *ᵥ x) = l x := ⟨⟨⟨fun x => κ (π *ᵥ x), fun x y => by rw [mulVec_add, P.add] <;> simp [h]⟩,
    fun r x => by dsimp; rw [mulVec_smul, P.smul]; simp [h]⟩, fun _ => rfl⟩
  simp only [← mulVec_single_one, e, ← l.map_smul, ← map_sum]; congr 1; ext; simp [Pi.single_apply]

theorem eq (P : PresentsHomology A B κ) {x y} (hx : B *ᵥ x = 0) (hy : B *ᵥ y = 0) (e : κ x = κ y) : ∃ z, A *ᵥ z + y = x := by
  have h : B *ᵥ (x - y) = 0 := by simp [mulVec_sub, hx, hy]
  exact ((P.zero _ h).1 (by simpa [e] using P.add _ _ h hy)).imp fun _ => add_eq_of_eq_sub

theorem desc [Module R W] (P : PresentsHomology A B κ) (l : (b → R) →ₗ[R] W) (h : ∀ y, l (A *ᵥ y) = 0) : ∃ d : V →ₗ[R] W, ∀ x, B *ᵥ x = 0 → d (κ x) = l x := by
  choose s s1 s2 using P.surj
  have e : ∀ x, B *ᵥ x = 0 → l (s (κ x)) = l x := fun x hx => (P.eq (s1 _) hx (s2 _)).elim fun z e => by simp [← e, h]
  exact ⟨⟨⟨fun v => l (s v), fun u v => by simpa [P.add _ _ (s1 u) (s1 v), s2] using e (s u + s v) (by simp [mulVec_add, s1])⟩,
    fun r v => by simpa [P.smul _ _ (s1 v), s2] using e (r • s v) (by simp [mulVec_smul, s1])⟩, e⟩
end PresentsHomology

def Proj (B : Matrix c b R) (g : R) (π : Matrix b b R) : Prop := B * π = 0 ∧ ∃ X : Matrix b c R, π + X * B = g • 1
variable {π : Matrix b b R}
theorem exists_proj {e : Matrix c c R} (eB : e * B = B) : (∃ X : Matrix b c R, B * X = g • e) → ∃ π, Proj B g π := fun ⟨X, h⟩ =>
  ⟨g • 1 - X * B, by simp [Matrix.mul_sub, ← Matrix.mul_assoc, h, eB], X, by simp⟩
theorem Proj.map (h : Proj B g π) (f : R →+* S) : Proj (B.map f) (f g) (π.map f) :=
  ⟨by rw [← Matrix.map_mul, h.1]; simp, h.2.elim fun X e => ⟨X.map f, by rw [← Matrix.map_mul, ← Matrix.map_add _ f.map_add, e]; simp [smul_one_eq_diagonal]⟩⟩
theorem Proj.fix (h : Proj B g π) {x} (hx : B *ᵥ x = 0) : π *ᵥ x = g • x :=
  h.2.elim fun X e => by simpa [add_mulVec, ← mulVec_mulVec, hx, smul_mulVec] using congrArg (· *ᵥ x) e
theorem PresentsHomology.sum (P : PresentsHomology A B κ) (h : Proj B g π) {x} (hx : B *ᵥ x = 0) : ∑ i, x i • κ (π.col i) = g • κ x := by rw [← P.mul h.1, h.fix hx, P.smul _ _ hx]

theorem PresentsHomology.baseChange [Algebra R S] [Module S W] {κ' : _ → W} (P : PresentsHomology A B κ) (Q : PresentsHomology (A.map (algebraMap R S)) (B.map (algebraMap R S)) κ')
    (m : V →ₛₗ[algebraMap R S] W) (hm : ∀ x, B *ᵥ x = 0 → B.map (algebraMap R S) *ᵥ (algebraMap R S ∘ x) = 0 → m (κ x) = κ' (algebraMap R S ∘ x))
    {g : ι → R} (h : ∀ i, ∃ π, Proj B (g i) π) (t : Ideal.span (Set.range (algebraMap R S ∘ g)) = ⊤) : ∃ e : S ⊗[R] V ≃ₗ[S] W, ∀ a x, e (a ⊗ₜ x) = a • m x := by
  obtain ⟨Φ, hΦ⟩ : ∃ e : S ⊗[R] V →ₗ[S] W, ∀ a x, e (a ⊗ₜ x) = a • m x := by
    let _ := Module.compHom W (algebraMap R S)
    have : IsScalarTower R S W := .of_algebraMap_smul fun _ _ => rfl
    exact ⟨LinearMap.liftBaseChange S (⟨m.toAddHom, m.map_smulₛₗ⟩ : V →ₗ[R] W), fun _ _ => rfl⟩
  have up : ∀ x, B *ᵥ x = 0 → B.map (algebraMap R S) *ᵥ (algebraMap R S ∘ x) = 0 := fun x h => by ext; simp [← RingHom.map_mulVec, h]
  have : ∀ i, ∃ d : W →ₗ[S] S ⊗[R] V, (∀ w, Φ (d w) = algebraMap R S (g i) • w) ∧ ∀ v, d (m v) = algebraMap R S (g i) • (1 : S) ⊗ₜ v := fun i => by
    obtain ⟨π, h⟩ := h i
    obtain ⟨l, hl⟩ : ∃ l : (b → S) →ₗ[S] S ⊗[R] V, ∀ x, l x = ∑ j, x j • (1 : S) ⊗ₜ κ (π.col j) := ⟨Fintype.linearCombination S _, fun _ => rfl⟩
    have e : ∀ x, B *ᵥ x = 0 → l (algebraMap R S ∘ x) = algebraMap R S (g i) • (1 : S) ⊗ₜ κ x := fun x hx => by
      simp only [hl, Function.comp, algebraMap_smul, ← tmul_smul, ← tmul_sum, P.sum h hx]
    obtain ⟨d, hd⟩ := Q.desc l (LinearMap.congr_fun (show l ∘ₗ (A.map (algebraMap R S)).mulVecLin = 0 from (Pi.basisFun S a).ext fun j => by
      have z : B *ᵥ A *ᵥ Pi.single j 1 = 0 := by rw [mulVec_mulVec, P.dd, zero_mulVec]
      have := e _ z
      rw [(P.zero _ z).2 ⟨_, rfl⟩] at this; simpa [col_map] using this))
    refine ⟨d, fun w => ?_, fun v => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Q.surj w
      have z : ∀ j, B *ᵥ π.col j = 0 := fun j => funext fun r => congrFun₂ h.1 r j
      simp only [hd x hx, hl, map_sum, Φ.map_smul, hΦ, one_smul, ← Q.sum (h.map _) hx, hm _ (z _) (up _ (z _))]; rfl
    · obtain ⟨x, hx, rfl⟩ := P.surj v
      rw [hm x hx (up x hx), hd _ (up x hx), e x hx]
  choose d d1 d2 using this
  obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 t)
  simp only [Function.comp] at hr
  refine ⟨.ofLinear Φ (∑ i, r i • d i) ?_ ?_, hΦ⟩ <;> ext <;> simp [-algebraMap_smul, hΦ, d1, d2, smul_smul, ← Finset.sum_smul, hr]

theorem PresentsHomology.frame [Module k W] {A : Matrix b a k} {B : Matrix c b k} {κ : _ → W} {g π} (P : PresentsHomology A B κ) (h : Proj B g π) (g0 : g ≠ 0) (hA : A.rank = Fintype.card a)
    (r : finrank k W = Fintype.card ι) : ∃ t : ι → b, (fromCols A (π.submatrix id t)).rank = Fintype.card (a ⊕ ι) ∧
      (fromCols (fromCols A (π.submatrix id t)) (g • 1 - π)).rank = Fintype.card b := by
  obtain ⟨t, β, e⟩ : ∃ (t : ι → b) (β : Basis ι k W), ∀ i, β i = κ (π.col (t i)) := by
    obtain ⟨n, t, inj, sp, li⟩ := exists_linearIndependent' k fun i => κ (π.col i)
    have := Fintype.ofInjective t inj
    let β := Basis.mk li fun v _ => sp.ge (by
      obtain ⟨x, hx, rfl⟩ := P.surj v
      exact (Submodule.smul_mem_iff _ g0).1 ((Submodule.mem_span_range_iff_exists_fun k).2 ⟨x, P.sum h hx⟩))
    have o := Fintype.equivOfCardEq (r.symm.trans (finrank_eq_card_basis β))
    exact ⟨t ∘ o, β.reindex o.symm, by simp [β]⟩
  refine ⟨t, ?_⟩
  have z : B * π.submatrix id t = 0 := congrArg (submatrix · id t) h.1
  have e : ∀ x, κ (π.submatrix id t *ᵥ x) = β.equivFun.symm x := fun x => by simp only [P.mul z, β.equivFun_symm_apply, e]; rfl
  generalize π.submatrix id t = Z at *
  refine ⟨rank_eq_iff.2 fun x hx => ?_, rank_of_surj fun v => ?_⟩
  · rw [fromCols_mulVec] at hx
    have := (P.zero (Z *ᵥ (x ∘ .inr)) (by simp [z])).2 ⟨-(x ∘ .inl), by rwa [mulVec_neg, neg_eq_iff_add_eq_zero]⟩
    rw [e, LinearEquiv.map_eq_zero_iff] at this
    rw [this, mulVec_zero, add_zero] at hx
    exact funext (Sum.forall.2 ⟨congrFun (rank_eq_iff.1 hA _ hx), congrFun this⟩)
  · obtain ⟨x, hx⟩ := β.equivFun.symm.surjective (κ (π *ᵥ g⁻¹ • v))
    obtain ⟨y, hy⟩ := P.eq (by simp [h.1]) (by simp [z]) ((e x).trans hx).symm
    exact ⟨Sum.elim (Sum.elim y x) (g⁻¹ • v), by simp [hy, sub_mulVec, smul_mulVec, g0]⟩

variable (ι) in
theorem PresentsHomology.charts (P : PresentsHomology A B κ) (h : Proj B g π) : ∃ G : (ι → b) × (a ⊕ ι → b) × (b → (a ⊕ ι) ⊕ b) → R,
    (∀ i, g ∣ G i ∧ ∃ (s : ι → V) (d : V →ₗ[R] ι → R), ∀ x, G i • x = ∑ σ, d x σ • s σ) ∧
    ∀ (k W : Type) [Field k] [AddCommGroup W] [Module k W] (f : R →+* k) (κ' : _ → W), PresentsHomology (A.map f) (B.map f) κ' → f g ≠ 0 → (A.map f).rank = Fintype.card a →
      finrank k W = Fintype.card ι → ∃ i, f (G i) ≠ 0 := by
  let Z := fun t : ι → b => fromCols A (π.submatrix id t)
  refine ⟨fun i => ((Z i.1)ᵀ.submatrix id i.2.1).det * (((fromCols (Z i.1) (g • 1 - π)).submatrix id i.2.2).det * g),
    fun ⟨t, i, j⟩ => ⟨(dvd_mul_left _ _).mul_left _, ?_⟩, fun k W _ _ _ f κ' Q g0 r1 r2 => ?_⟩
  · obtain ⟨Y, hY⟩ := exists_cof (Z t)ᵀ i
    obtain ⟨X, hX⟩ := exists_cof (fromCols (Z t) (g • 1 - π)) j
    dsimp only
    generalize ((Z t)ᵀ.submatrix id i).det = u, ((fromCols (Z t) (g • 1 - π)).submatrix id j).det = v at *
    have z : B * π.submatrix id t = 0 := congrArg (submatrix · id t) h.1
    simp only [Z] at hY hX
    generalize π.submatrix id t = T at z hY hX
    have e : ∀ y x, Yᵀ *ᵥ (A *ᵥ y + T *ᵥ x) = u • Sum.elim y x := fun y x => by
      rw [← fromCols_mulVec_sumElim, mulVec_transpose, ← vecMul_transpose, vecMul_vecMul, hY]; simp [vecMul_smul]
    obtain ⟨d, hd⟩ := P.desc (LinearMap.funLeft R R Sum.inr ∘ₗ Yᵀ.mulVecLin) fun y => funext fun σ =>
      show (Yᵀ *ᵥ A *ᵥ y) _ = _ by simpa using congrFun (e y 0) (.inr σ)
    refine ⟨fun σ => κ (T.col σ), (v * g) • d, fun x => ?_⟩
    obtain ⟨y, hy⟩ : ∃ y, (v * g) • x = κ (T *ᵥ y) := by
      obtain ⟨x, hx, rfl⟩ := P.surj x
      obtain ⟨p, q, r, e⟩ : ∃ p q r, A *ᵥ p + T *ᵥ q + (g • 1 - π) *ᵥ r = (v • 1 : Matrix b b R) *ᵥ x := by
        rw [← hX, ← mulVec_mulVec, fromCols_mulVec, fromCols_mulVec]; exact ⟨_, _, _, rfl⟩
      have e := congrArg (π *ᵥ ·) e
      simp only [mulVec_add, sub_mulVec, smul_mulVec, one_mulVec, mulVec_sub, mulVec_smul, h.fix hx, h.fix (x := π *ᵥ r) (by simp [h.1]),
        h.fix (x := A *ᵥ p) (by simp [P.dd]), h.fix (x := T *ᵥ q) (by simp [z]), sub_self, add_zero] at e
      refine ⟨g • q, ?_⟩
      rw [← P.smul _ _ hx, mul_smul, ← e, ← mulVec_smul, ← mulVec_smul, P.add _ _ (by simp [P.dd]) (by simp [z]), (P.zero (A *ᵥ g • p) (by simp [P.dd])).2 ⟨_, rfl⟩, zero_add]
    rw [mul_smul, LinearMap.smul_apply, ← d.map_smul, hy, hd _ (by simp [z]), P.mul z, Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [smul_smul]; congr 1; change _ = (Yᵀ *ᵥ T *ᵥ y) _; simpa using (congrFun (e 0 y) (.inr σ)).symm
  · obtain ⟨t, h1, h2⟩ := Q.frame (h.map f) g0 r1 r2
    obtain ⟨i, hi⟩ := exists_minor f (Z t)ᵀ (by rw [transpose_map, rank_transpose, fromCols_map]; exact h1)
    obtain ⟨j, hj⟩ := exists_minor f (fromCols (Z t) (g • 1 - π)) (by rw [← h2, fromCols_map, fromCols_map]; congr 2; simp [Matrix.map_sub, smul_one_eq_diagonal])
    exact ⟨(t, i, j), by simp only [map_mul]; exact mul_ne_zero hi (mul_ne_zero hj g0)⟩

theorem basis_of_points [Module.Finite R V] [Projective R V] (x : ι → V) (pt : ∀ I : Ideal R, I ≠ ⊤ →
    ∃ (k : Type) (_ : Field k) (_ : Algebra R k) (β : Basis ι k (k ⊗[R] V)), I ≤ RingHom.ker (algebraMap R k) ∧ ∀ i, β i = 1 ⊗ₜ x i) : ∃ β : Basis ι R V, ⇑β = x := by
  have sp : Submodule.span R (Set.range x) = ⊤ := (eq_top_or_exists_le_coatom _).resolve_right fun ⟨N, hN, le⟩ => by
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 hN)
    obtain ⟨k, _, _, β, h1, h2⟩ := pt I hI.ne_top
    have f := Ideal.Quotient.liftₐ I (Algebra.ofId R k) h1
    have z : (f.toLinearMap ∘ₗ e.toLinearMap ∘ₗ N.mkQ).liftBaseChange k = 0 := β.ext fun i => by
      simp [h2, (Submodule.Quotient.mk_eq_zero N).2 (le (Submodule.subset_span ⟨i, rfl⟩))]
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective N (e.symm 1)
    simpa [hv] using LinearMap.congr_fun z (1 ⊗ₜ v)
  obtain ⟨s, hs⟩ := (Fintype.linearCombination R x).exists_rightInverse_of_surjective (by simpa)
  have u : IsUnit (of fun i => s (x i)) := (isUnit_iff_isUnit_det _).2 (by_contra fun n => by
    obtain ⟨k, _, _, β, h1, h2⟩ := pt _ (Ideal.span_singleton_ne_top n)
    refine one_ne_zero (.trans ?_ (RingHom.mem_ker.1 (h1 (Ideal.mem_span_singleton_self _))))
    rw [RingHom.map_det, ← det_one (n := ι)]; congr 1
    refine funext fun i => β.equivFun.symm.injective ?_
    simpa [one_apply, h2, Fintype.linearCombination_apply, tmul_sum] using congrArg (fun l => (1 : k) ⊗ₜ[R] l (x i)) hs.symm)
  exact ⟨.mk (.of_comp s (linearIndependent_rows_of_isUnit u)) sp.ge, Basis.coe_mk _ _⟩

theorem PresentsHomology.projective (P : PresentsHomology A B κ) (h : Proj B 1 π) {Y : Matrix a b R} (hY : Y * A = 1) : Projective R V := by
  obtain ⟨d, hd⟩ := P.desc (.id + A.mulVecLin ∘ₗ (-Y.mulVecLin)) (by simp [mulVec_neg, hY])
  refine .of_split d (Fintype.linearCombination R fun i => κ (π.col i)) (LinearMap.ext fun v => ?_)
  obtain ⟨x, hx, rfl⟩ := P.surj v
  have z : B *ᵥ A *ᵥ -(Y *ᵥ x) = 0 := by simp [P.dd]
  rw [LinearMap.comp_apply, show d (κ x) = x + A *ᵥ -(Y *ᵥ x) from hd x hx, Fintype.linearCombination_apply, P.sum h (by rw [mulVec_add, hx, z, add_zero]),
    P.add _ _ hx z, (P.zero _ z).2 ⟨_, rfl⟩]
  simp

theorem finrank_fibre [Algebra R k] (I : Ideal R) [I.IsMaximal] (h : I ≤ RingHom.ker (algebraMap R k)) : finrank (R ⧸ I) ((R ⧸ I) ⊗[R] V) = finrank k (k ⊗[R] V) := by
  let _ := Ideal.Quotient.field I
  let _ := (Ideal.Quotient.liftₐ I (Algebra.ofId R k) h).toAlgebra
  rw [← (AlgebraTensorModule.cancelBaseChange R (R ⧸ I) k k V).finrank_eq, finrank_baseChange (S := R ⧸ I)]

end ArtinSoluble.L.Blk.BlockBundleRank
