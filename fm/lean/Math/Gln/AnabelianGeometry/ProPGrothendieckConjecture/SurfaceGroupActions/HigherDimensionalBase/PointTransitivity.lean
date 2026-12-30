import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M

theorem isIntegral_of_forall_isIntegral_algebraMap {A B Ω : Type*} [CommRing A] [CommRing B] [CommRing Ω] [Algebra A Ω] [Algebra B Ω]
    (h : ∀ a, IsIntegral B (algebraMap A Ω a)) {z : Ω} (hz : IsIntegral A z) : IsIntegral B z :=
  isIntegral_trans (A := integralClosure B Ω) z
    (IsIntegral.map_of_comp_eq ((algebraMap A Ω).codRestrict (integralClosure B Ω) h) (RingHom.id Ω) rfl hz)

theorem isIntegral_adjoin_of_base_change {k₀ K k Ω : Type*} [Field k₀] [Field K] [Field k] [Field Ω] [Algebra k₀ K] [Algebra k₀ k]
    [Algebra K Ω] [Algebra k Ω] [Algebra.IsAlgebraic k₀ K]
    (h : ∀ c : k₀, algebraMap K Ω (algebraMap _ _ c) = algebraMap k Ω (algebraMap _ _ c)) (S : Set Ω) {z : Ω}
    (hz : IsIntegral (Algebra.adjoin K S) z) : IsIntegral (Algebra.adjoin k S) z := by
  refine isIntegral_of_forall_isIntegral_algebraMap (fun a => ?_) hz
  obtain ⟨a, ha⟩ := a
  change IsIntegral _ a
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact isIntegral_algebraMap (x := (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin k S))
  | algebraMap c =>
    exact IsIntegral.map_of_comp_eq ((algebraMap k (Algebra.adjoin k S)).comp (algebraMap k₀ k)) (algebraMap K Ω)
      (RingHom.ext fun c => (h c).symm) (Algebra.IsIntegral.isIntegral c)
  | add _ _ _ _ h1 h2 => exact h1.add h2
  | mul _ _ _ _ h1 h2 => exact h1.mul h2

theorem exists_algHom_ker_eq_of_isMaximal {k B C : Type*} [Field k] [IsAlgClosed k] [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    [Algebra B C] [IsScalarTower k B C] [Algebra.FiniteType k B] [Algebra.IsIntegral B C] (m : Ideal C) [m.IsMaximal] :
    ∃ x : C →ₐ[k] k, ∀ a, a ∈ m ↔ x a = 0 := by
  have := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := B) m
  have : Module.Finite k (B ⧸ m.comap (algebraMap B C)) := by
    let _ := Ideal.Quotient.field (m.comap (algebraMap B C))
    exact finite_of_finite_type_of_isJacobsonRing k (B ⧸ m.comap (algebraMap B C))
  have : Algebra.IsIntegral k (C ⧸ m) := ⟨fun z => isIntegral_of_forall_isIntegral_algebraMap (A := B) (fun b => by
    have := (Algebra.IsIntegral.isIntegral (R := k) (Ideal.Quotient.mk (m.comap (algebraMap B C)) b)).map
      (Ideal.quotientMapₐ (I := m.comap (algebraMap B C)) m (IsScalarTower.toAlgHom k B C) le_rfl)
    exact this) (Algebra.IsIntegral.isIntegral z)⟩
  let e := AlgEquiv.ofBijective (Algebra.ofId k (C ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), fun a => ?_⟩
  simp [Ideal.Quotient.eq_zero_iff_mem]

theorem exists_px_ker_eq_of_isMaximal {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] {d : ℕ} (t : Fin d → Ω)
    (m : Ideal (CoordinateIntegralClosure k t)) [hm : m.IsMaximal] : ∃ x : RationalPoints₂ k t, ∀ a, a ∈ m ↔ x a = 0 := by
  have : Algebra.FiniteType k (Algebra.adjoin k (Set.range t)) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range t, rfl⟩)
  have hle : Algebra.adjoin k (Set.range t) ≤ CoordinateIntegralClosure k t := fun a ha =>
    isIntegral_algebraMap (x := (⟨a, ha⟩ : Algebra.adjoin k (Set.range t)))
  let _ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k (Algebra.adjoin k (Set.range t)) (CoordinateIntegralClosure k t) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (Algebra.adjoin k (Set.range t)) (CoordinateIntegralClosure k t) Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (Algebra.adjoin k (Set.range t)) (CoordinateIntegralClosure k t) := ⟨fun a =>
    (CompatibilityTheory.isIntegral_algebraMap_iff (B := Ω) Subtype.val_injective).1 a.2⟩
  exact exists_algHom_ker_eq_of_isMaximal (k := k) (B := Algebra.adjoin k (Set.range t)) m

theorem isMaximal_iff_exists_algHom_point {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] [CommRing R] [Algebra R Ω] (S : Subalgebra k Ω) (T : Subalgebra R Ω)
    (h : ∀ z, z ∈ S ↔ z ∈ T) (H : ∀ m : Ideal S, m.IsMaximal → ∃ x : S →ₐ[k] k, ∀ a, a ∈ m ↔ x a = 0) (m : Ideal T) :
    m.IsMaximal ↔ ∃ x : S →ₐ[k] k, ∀ (y : T) (a : S), y.1 = a.1 → (y ∈ m ↔ x a = 0) := by
  let e : S ≃+* T := RingEquiv.subringCongr (s := S.toSubring) (t := T.toSubring) (Subring.ext h)
  constructor
  · intro hm
    obtain ⟨x, hx⟩ := H _ (Ideal.comap_isMaximal_of_surjective e e.surjective (K := m))
    refine ⟨x, fun y a hy => ?_⟩
    have : y = e a := Subtype.ext hy
    rw [this]; exact hx a
  · rintro ⟨x, hx⟩
    have : m = RingHom.ker (x.toRingHom.comp e.symm.toRingHom) := Ideal.ext fun y => hx y (e.symm y) rfl
    rw [this]
    exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨e (algebraMap k S c), x.commutes c⟩

theorem m_no : BaseNormalisation := by
  intro k₀ K k Ω _ _ _ _ _ _ _ _ _ _ _ A _ h
  have : Algebra.FiniteType K (Algebra.adjoin K (A : Set Ω)) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset A)
  obtain ⟨d, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg K (Algebra.adjoin K (A : Set Ω))
  let t : Fin d → Ω := fun i => (g (MvPolynomial.X i)).1
  have hG : (Algebra.adjoin K (A : Set Ω)).val.comp g = MvPolynomial.aeval t := by
    ext i; simp [t]
  have hG' : ∀ f, (g f).1 = MvPolynomial.aeval t f := fun f => DFunLike.congr_fun hG f
  have hK : AlgebraicIndependent K t := by
    rw [algebraicIndependent_iff_injective_aeval, ← hG]
    exact Subtype.val_injective.comp hg
  have hk : AlgebraicIndependent k t := by
    let _ : Algebra k₀ Ω := ((algebraMap K Ω).comp (algebraMap k₀ K)).toAlgebra
    have : IsScalarTower k₀ K Ω := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower k₀ k Ω := .of_algebraMap_eq h
    exact (hK.restrictScalars (algebraMap k₀ K).injective).extendScalars k
  have hle : Algebra.adjoin K (Set.range t) ≤ Algebra.adjoin K (A : Set Ω) :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (g _).2)
  have hA : ∀ z, z ∈ CoordinateIntegralClosure k t ↔ z ∈ integralClosure (Algebra.adjoin K (A : Set Ω)) Ω := by
    intro z
    constructor
    · intro hz
      refine isIntegral_of_forall_isIntegral_algebraMap (fun a => ?_) (isIntegral_adjoin_of_base_change (fun c => (h c).symm) _ hz)
      exact isIntegral_algebraMap (x := (⟨a.1, hle a.2⟩ : Algebra.adjoin K (A : Set Ω)))
    · intro hz
      refine isIntegral_adjoin_of_base_change h _ (isIntegral_of_forall_isIntegral_algebraMap (fun a => ?_) hz)
      let _ := g.toRingHom.toAlgebra
      have hm : ∀ f, MvPolynomial.aeval t f ∈ Algebra.adjoin K (Set.range t) := fun f => by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨f, rfl⟩
      exact IsIntegral.map_of_comp_eq (R := MvPolynomial (Fin d) K)
        ((MvPolynomial.aeval t).codRestrict _ hm).toRingHom _ (RingHom.ext fun f => (hG' f).symm) (hi a)
  refine ⟨d, t, fun i => (g _).2, hk.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun z => ?_⟩, hA, fun m => ?_⟩
  · obtain ⟨y, hy, hz⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (R := IntermediateField.adjoin K (A : Set Ω)) z)).exists_integral_multiple
    have h1 : IsIntegral (Algebra.adjoin k (Set.range t)) (y.1 * z) := (hA _).2 hz
    have h2 : IsIntegral (Algebra.adjoin k (Set.range t)) y.1 := (hA _).2 (isIntegral_algebraMap (x := y))
    exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero fun e => hy (Subtype.ext e)) h2.isAlgebraic h1.isAlgebraic
  · exact isMaximal_iff_exists_algHom_point _ _ hA (fun m _ => exists_px_ker_eq_of_isMaximal t m) m

end ProPGrothendieck.SurfaceActionLimitTower.M
