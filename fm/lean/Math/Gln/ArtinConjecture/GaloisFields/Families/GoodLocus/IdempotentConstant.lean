import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.Chart
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f7_74
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H} {A : Type} [CommRing A]
  (πA : bT D c →+* A) (J : Ideal A)

variable (C) in
def Gd : Prop :=
  ∀ (L : Type) [Field L] (y : A →+* L), (∃ a ∈ J, y a ≠ 0) → CharZero L ∧ C.Simple D.β (y.comp πA)

theorem chart (h62 : SimplePointLifting) (hC : C.FamilyComplexHypotheses) (hJ : Gd C πA J) (P : Ideal A) [P.IsPrime]
    (hP : ∃ a ∈ J, algebraMap A P.ResidueField a ≠ 0) {h : H} {k : ℕ}
    (hh : ∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i)) :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* P.ResidueField)
      (E : A') (m : ℕ) (M : Matrix (Fin m) (Fin m) A'),
      ρ.comp (algebraMap A A') = algebraMap A P.ResidueField ∧ ρ E = 1 ∧
      ∀ (L : Type) [Field L] (yb : A' →+* L), (∃ a ∈ J, yb (algebraMap A A' a) ≠ 0) → yb E ≠ 0 →
        CharZero L ∧ (Pred C h D.β ((yb.comp (algebraMap A A')).comp πA) ↔ M.map yb ≠ 0) ∧
        M.map yb * M.map yb = (B.p : L) ^ k • M.map yb := by
  have hy : ((algebraMap A P.ResidueField).comp πA).comp (levelwiseAlgebraMap D c) =
      (algebraMap A P.ResidueField).comp (πA.comp (levelwiseAlgebraMap D c)) := rfl
  obtain ⟨A', _, _, hA', ρ, hρ, r, I, hI, θ, e, hr, -, hlift, hsum,
    ⟨rD, dD, f, g, -, hlow, -, hfd, hgd, -, hgf, hfg, hspan, hab⟩, -⟩ :=
    h62 B D c H C hC A (πA.comp (levelwiseAlgebraMap D c)) P _ hy (hJ _ _ hP).2
  have hact := fun t => (hab t).1
  have hb := (hab 0).2
  refine ⟨A', inferInstance, inferInstance, hA', ρ, (e.map fun p => p.2 * algebraMap A A' (πA p.1)).sum, rD D.β,
    HeckeMatrixOnMinimalTerm C ((algebraMap A A').comp (πA.comp (levelwiseAlgebraMap D c))) f g h D.β, hρ, ?_, ?_⟩
  · have := congrArg (Ideal.Quotient.lift I ρ fun _ ha => RingHom.mem_ker.mp (hI ha)) hsum
    rw [map_one, map_list_sum, List.map_map] at this
    rw [map_list_sum, List.map_map]
    refine Eq.trans (congrArg List.sum (List.map_congr_left fun p _ => ?_)) this
    simp only [Function.comp_apply, map_mul, Ideal.Quotient.lift_mk]
    congr 1
    exact (RingHom.congr_fun hρ _).trans (RingHom.congr_fun hlift p.1).symm
  · intro L _ yb hgood hE
    obtain ⟨hchar, hsimp⟩ := hJ L (yb.comp (algebraMap A A')) hgood
    let y : bT D c →+* L := (yb.comp (algebraMap A A')).comp πA
    have hσ : y.comp (levelwiseAlgebraMap D c) = yb.comp ((algebraMap A A').comp (πA.comp (levelwiseAlgebraMap D c))) := rfl
    obtain ⟨hiff, hfac⟩ := hb L y yb hσ (by
      intro h0
      apply hE
      rw [map_list_sum, List.map_map, ← h0]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      exact map_mul yb _ _)
    have hF : PointFactorsThroughQuotient θ y yb := hiff.1 hsimp.2.1
    obtain ⟨ψ, hψ, hψθ⟩ := id hF
    have hmap : ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin b) A'), X.map yb = (X.map (Ideal.Quotient.mk I)).map ψ := by
      intro a b X
      rw [Matrix.map_map, ← hψ]
      rfl
    have hd0 : (dD D.β).map yb = 0 := by
      rw [hmap]
      ext a b
      have : dD D.β a b ∈ I := hspan ▸ Ideal.subset_span ⟨a, b, rfl⟩
      simp [Ideal.Quotient.eq_zero_iff_mem.2 this]
    have hact' : ∀ t : bT D c, (g D.β * matrixFamilyInAlgebra ((algebraMap A A').comp (πA.comp (levelwiseAlgebraMap D c))) (r D.β) (r D.β)
        (fun n => C.opT n (t.at n) D.β) * f D.β).map yb = y t • (1 : Matrix (Fin (rD D.β)) (Fin (rD D.β)) L) := by
      intro t
      rw [hmap, hact t]
      ext a b
      simp [Matrix.one_apply, apply_ite ψ, ← RingHom.congr_fun hψθ t]
    exact ⟨hchar, chart_main C y _ yb dD f g e hσ (fun i => (rank_at C y _ yb r hσ hr i).1)
      (fun i => (rank_at C y _ yb r hσ hr i).2) hlow (hfd D.β) hgd hgf hfg hd0 hact' (hfac hF).2 hh⟩

theorem idem_const {R : Type} [CommRing R] [IsDomain R] [CharZero R] {L : Type} [Field L] [CharZero L] (ψ : R →+* L)
    {m q : ℕ} (hq : q ≠ 0) (M : Matrix (Fin m) (Fin m) R) (hM : M * M = (q : R) • M) :
    M.map ψ ≠ 0 ↔ M ≠ 0 := by
  refine ⟨fun h h0 => h (by rw [h0]; ext a b; simp), fun h h0 => ?_⟩
  let F := FractionRing R
  let N : Matrix (Fin m) (Fin m) F := M.map (algebraMap R F)
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  have hN : N * N = (q : F) • N := by
    rw [← Matrix.map_mul, hM]
    ext a b
    simp [N]
  have hqF : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hq
  let P : Module.End F (Fin m → F) := Matrix.toLin' ((q : F)⁻¹ • N)
  have hP : IsIdempotentElem P := by
    show P * P = P
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.smul_mul, Matrix.mul_smul, hN, smul_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ hqF, mul_one]
  have htr : LinearMap.trace F _ P = (Module.finrank F (LinearMap.range P) : F) :=
    (LinearMap.IsIdempotentElem.isProj_range P hP).trace
  rw [Matrix.trace_toLin'_eq, Matrix.trace_smul] at htr
  have key : algebraMap R F M.trace = algebraMap R F ((q * Module.finrank F (LinearMap.range P) : ℕ) : R) := by
    rw [map_natCast, Nat.cast_mul, ← htr, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hqF, one_mul]
    exact AddMonoidHom.map_trace (algebraMap R F).toAddMonoidHom M
  have h1 := congrArg ψ (hinj key)
  rw [map_natCast, show ψ M.trace = (M.map ψ).trace from AddMonoidHom.map_trace ψ.toAddMonoidHom M, h0,
    Matrix.trace_zero, eq_comm, Nat.cast_eq_zero, mul_eq_zero] at h1
  have hbot : P = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 (h1.resolve_left hq))
  have hN0 : N = 0 := by
    have := (map_eq_zero_iff _ (LinearEquiv.injective Matrix.toLin')).1 hbot
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero hqF)
  exact h (Matrix.map_injective hinj (by show N = _; rw [hN0]; ext a b; simp))

theorem pred_const [IsDomain A] (h62 : SimplePointLifting) (hC : C.FamilyComplexHypotheses) (hJ : Gd C πA J) {h : H} {k : ℕ}
    (hh : ∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i))
    {L : Type} [Field L] (y : A →+* L) (hy : ∃ a ∈ J, y a ≠ 0) :
    Pred C h D.β (y.comp πA) ↔ Pred C h D.β ((algebraMap A (⊥ : Ideal A).ResidueField).comp πA) := by
  obtain ⟨a, ha, hya⟩ := hy
  have ha0 : a ≠ 0 := fun h => hya (by rw [h, map_zero])
  have hgen : ∃ a ∈ J, algebraMap A (⊥ : Ideal A).ResidueField a ≠ 0 :=
    ⟨a, ha, fun h => ha0 (by simpa using h)⟩
  obtain ⟨A₀, _, _, _, ρ₀, E₀, m₀, M₀, hρ₀, hE₀, h₀⟩ := chart πA J h62 hC hJ ⊥ hgen hh
  have hρ₀a : ρ₀ (algebraMap A A₀ a) ≠ 0 := by
    rw [show ρ₀ (algebraMap A A₀ a) = _ from RingHom.congr_fun hρ₀ a]
    exact fun h => ha0 (by simpa using h)
  obtain ⟨-, hP0, -⟩ := h₀ _ ρ₀ ⟨a, ha, hρ₀a⟩ (by rw [hE₀]; exact one_ne_zero)
  rw [hρ₀] at hP0
  let P : Ideal A := RingHom.ker y
  haveI : P.IsPrime := RingHom.ker_isPrime y
  have hPa : algebraMap A P.ResidueField a ≠ 0 := fun h => hya (by simpa [P] using h)
  obtain ⟨A₁, _, _, _, ρ₁, E₁, m₁, M₁, hρ₁, hE₁, h₁⟩ := chart πA J h62 hC hJ P ⟨a, ha, hPa⟩ hh
  let ι : P.ResidueField →+* L := Ideal.ResidueField.lift P y le_rfl (fun x hx => isUnit_iff_ne_zero.2 fun h => hx h)
  have hι : ∀ x, ι (algebraMap A P.ResidueField x) = y x := fun x => Ideal.ResidueField.lift_algebraMap P y _ _ x
  obtain ⟨hcL, hPy, -⟩ := h₁ L (ι.comp ρ₁) ⟨a, ha, by
    show ι (ρ₁ (algebraMap A A₁ a)) ≠ 0
    rw [show ρ₁ (algebraMap A A₁ a) = _ from RingHom.congr_fun hρ₁ a, hι]
    exact hya⟩ (by show ι (ρ₁ E₁) ≠ 0; rw [hE₁, map_one]; exact one_ne_zero)
  rw [show (ι.comp ρ₁).comp (algebraMap A A₁) = y from by
    rw [RingHom.comp_assoc, hρ₁]; exact RingHom.ext hι] at hPy
  haveI : (RingHom.ker ρ₁).IsPrime := RingHom.ker_isPrime ρ₁
  haveI : (RingHom.ker ρ₁).LiesOver P := ⟨by
    show P = (RingHom.ker ρ₁).comap (algebraMap A A₁)
    rw [RingHom.comap_ker, hρ₁]
    exact (Ideal.ker_algebraMap_residueField P).symm⟩
  obtain ⟨Q, hQle, hQp, hQl⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal A)) (q := P) (RingHom.ker ρ₁) bot_le
  let K₁ := FractionRing (A₁ ⧸ Q)
  let yη : A₁ →+* K₁ := (algebraMap (A₁ ⧸ Q) K₁).comp (Ideal.Quotient.mk Q)
  have hker : ∀ x, yη x = 0 ↔ x ∈ Q := fun x => by
    show algebraMap (A₁ ⧸ Q) K₁ (Ideal.Quotient.mk Q x) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (A₁ ⧸ Q) K₁), Ideal.Quotient.eq_zero_iff_mem]
  have hinj : ∀ x : A, yη (algebraMap A A₁ x) = 0 → x = 0 := fun x hx => by
    have := (hker _).1 hx
    rw [← Ideal.mem_comap, ← Ideal.under_def, ← hQl.over] at this
    simpa using this
  obtain ⟨hcη, hPη, hidem⟩ := h₁ K₁ yη ⟨a, ha, fun h => ha0 (hinj a h)⟩ fun h => by
    have := hQle ((hker _).1 h)
    rw [RingHom.mem_ker, hE₁] at this
    exact one_ne_zero this
  let ι₀ : (⊥ : Ideal A).ResidueField →+* K₁ := Ideal.ResidueField.lift ⊥ (yη.comp (algebraMap A A₁)) bot_le
    (fun x hx => isUnit_iff_ne_zero.2 fun h => hx (by simpa using hinj x h))
  have hι₀ : ∀ x, ι₀ (algebraMap A (⊥ : Ideal A).ResidueField x) = yη (algebraMap A A₁ x) :=
    fun x => Ideal.ResidueField.lift_algebraMap ⊥ _ _ _ x
  obtain ⟨-, hP0η, -⟩ := h₀ K₁ (ι₀.comp ρ₀) ⟨a, ha, by
    show ι₀ (ρ₀ (algebraMap A A₀ a)) ≠ 0
    rw [show ρ₀ (algebraMap A A₀ a) = _ from RingHom.congr_fun hρ₀ a, hι₀]
    exact fun h => ha0 (hinj a h)⟩ (by show ι₀ (ρ₀ E₀) ≠ 0; rw [hE₀, map_one]; exact one_ne_zero)
  rw [show (ι₀.comp ρ₀).comp (algebraMap A A₀) = yη.comp (algebraMap A A₁) from by
    rw [RingHom.comp_assoc, hρ₀]; exact RingHom.ext hι₀] at hP0η
  have hz : ∀ {K K' : Type} [Field K] [Field K'] (u : K →+* K') {m : ℕ} (X : Matrix (Fin m) (Fin m) K),
      X.map u = 0 ↔ X = 0 := by
    intro K K' _ _ u m X
    refine ⟨fun h => Matrix.map_injective u.injective (h.trans ?_), fun h => ?_⟩
    · ext a b; simp
    · subst h; ext a b; simp
  rw [hP0, ne_eq, ← hz ι₀ (M₀.map ρ₀), Matrix.map_map, ← RingHom.coe_comp, ← ne_eq, ← hP0η, hPη, hPy]
  let ψ : A₁ ⧸ Q →+* P.ResidueField := Ideal.Quotient.lift Q ρ₁ fun x hx => RingHom.mem_ker.1 (hQle hx)
  haveI : CharZero (A₁ ⧸ Q) := ((algebraMap (A₁ ⧸ Q) K₁).charZero_iff (IsFractionRing.injective _ _)).2 hcη
  have hidemR : M₁.map (Ideal.Quotient.mk Q) * M₁.map (Ideal.Quotient.mk Q) =
      ((B.p ^ k : ℕ) : A₁ ⧸ Q) • M₁.map (Ideal.Quotient.mk Q) := by
    apply Matrix.map_injective (IsFractionRing.injective (A₁ ⧸ Q) K₁)
    show Matrix.map _ _ = Matrix.map _ _
    rw [Matrix.map_mul, Matrix.map_map]
    refine hidem.trans ?_
    ext u v
    simp [yη]
  have hpq : (B.p ^ k : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : B.p.Prime).ne_zero
  have e1 := idem_const (ι.comp ψ) hpq _ hidemR
  have e2 : M₁.map yη ≠ 0 ↔ M₁.map (Ideal.Quotient.mk Q) ≠ 0 := by
    rw [← (Matrix.map_injective (IsFractionRing.injective (A₁ ⧸ Q) K₁)).ne_iff, Matrix.map_map]
    constructor <;> intro h0 <;> convert h0 using 2 <;> first | rfl | (ext u v; simp) | skip
  rw [e2, ← e1, Matrix.map_map]
  rfl

end ArtinGaloisProofs.f7_74
end
