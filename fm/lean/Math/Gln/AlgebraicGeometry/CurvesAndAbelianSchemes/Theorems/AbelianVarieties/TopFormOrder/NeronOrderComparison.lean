import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.TopFormOrder
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronBasisTopFormGenerates
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronIntegralTopForms
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TopFormOrder.NeronAdditiveOrder
section
namespace FermatProofs.NeronTopFormMapDeterminant

set_option autoImplicit false

universe u

open NeronModelInfra.TopFormOrder

namespace TopExteriorPowerBasis

open Set Set.powersetCard

@[reducible] noncomputable def uniquePowersetCardFin (n : ℕ) : Unique (Set.powersetCard (Fin n) n) where
  default := Set.powersetCard.ofCard (n := n) (s := (Finset.univ : Finset (Fin n))) (by simp)
  uniq s := Subtype.ext (Finset.eq_univ_of_card _ (by
    rw [Fintype.card_fin]; exact Set.powersetCard.card_eq s))

variable {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ}

lemma exists_basis_exteriorPower_top (b : Module.Basis (Fin n) A M) :
    ∃ B : Module.Basis (Set.powersetCard (Fin n) n) A (⋀[A]^n M), ∀ s, B s = exteriorPower.ιMulti A n b := by
  letI := uniquePowersetCardFin n
  let φ : Fin n ↪o Fin n := ofFinEmbEquiv.symm (default : Set.powersetCard (Fin n) n)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 φ.injective)
  refine ⟨(b.reindex σ).exteriorPower n, fun s => ?_⟩
  rw [Subsingleton.elim s default, exteriorPower.basis_apply]
  change exteriorPower.ιMulti A n ((b.reindex σ) ∘ σ) = _
  congr 1
  funext i
  simp

lemma exists_eq_smul_ιMulti (b : Module.Basis (Fin n) A M) (x : ⋀[A]^n M) :
    ∃ r : A, x = r • exteriorPower.ιMulti A n b := by
  letI := uniquePowersetCardFin n
  obtain ⟨B, hB⟩ := exists_basis_exteriorPower_top b
  refine ⟨B.repr x default, ?_⟩
  conv_lhs => rw [← B.sum_repr x]
  rw [Fintype.sum_unique, hB]

end TopExteriorPowerBasis

open scoped TensorProduct

namespace TopFormDeterminant

lemma ιMulti_eq_det_smul {A : Type*} [CommRing A] {M : Type*} [AddCommGroup M] [Module A M] {n : ℕ}
    (b : Module.Basis (Fin n) A M) (w : Fin n → M) :
    exteriorPower.ιMulti A n w = b.det w • exteriorPower.ιMulti A n b := by
  classical
  obtain ⟨r, hr⟩ := TopExteriorPowerBasis.exists_eq_smul_ιMulti b (exteriorPower.ιMulti A n w)
  have h := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hr
  rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_self, smul_eq_mul, mul_one] at h
  rw [hr, h]

lemma map_map (R' K' O' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O'] [Algebra R' O'] [CommRing O] [Algebra R' O] [Algebra O' O] [IsScalarTower R' O' O]
    [CommRing F] [Algebra O F] [Algebra O' F] [IsScalarTower O' O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R' K' F]
    (x : Ω[O'⁄R']) :
    KaehlerDifferential.map R' K' O F (KaehlerDifferential.map R' R' O' O x) =
      KaehlerDifferential.map R' K' O' F x := by
  have key : ∀ x ∈ Submodule.span O' (Set.range (KaehlerDifferential.D R' O')),
      KaehlerDifferential.map R' K' O F (KaehlerDifferential.map R' R' O' O x) =
        KaehlerDifferential.map R' K' O' F x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
        ← IsScalarTower.algebraMap_apply]
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
    | smul s y _ hy =>
      rw [(KaehlerDifferential.map R' R' O' O).map_smul s y, (KaehlerDifferential.map R' K' O' F).map_smul s y,
        ← hy, ← IsScalarTower.algebraMap_smul O s ((KaehlerDifferential.map R' R' O' O) y),
        (KaehlerDifferential.map R' K' O F).map_smul,
        ← IsScalarTower.algebraMap_smul F (algebraMap O' O s), ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_smul]
  exact key x (by rw [KaehlerDifferential.span_range_derivation]; trivial)

end TopFormDeterminant

set_option maxHeartbeats 6400000 in
theorem solution
    (R' K' O' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O'] [Algebra R' O'] [CommRing O] [Algebra R' O] [Algebra O' O] [IsScalarTower R' O' O]
    [CommRing F] [Algebra O F] [Algebra O' F] [IsScalarTower O' O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R' K' F]
    (d : ℕ) (b' : Module.Basis (Fin d) O' (Ω[O'⁄R'])) (b : Module.Basis (Fin d) O (Ω[O⁄R'])) :
    ∃ h : O,
      (letI := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
       letI := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
       topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b') =
         algebraMap O F h • topFormMap R' K' O F d (exteriorPower.ιMulti O d b)) ∧
      (IsUnit h ↔ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O)) := by
  classical

  let φ : Ω[O'⁄R'] →ₗ[O'] Ω[O⁄R'] := KaehlerDifferential.map R' R' O' O
  let w : Fin d → Ω[O⁄R'] := fun j => φ (b' j)
  refine ⟨b.det w, ?_, ?_⟩
  · letI instO' := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
    letI instO := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))

    have h1 : topFormMap R' K' O F d (exteriorPower.ιMulti O d w) =
        b.det w • topFormMap R' K' O F d (exteriorPower.ιMulti O d b) := by
      rw [TopFormDeterminant.ιMulti_eq_det_smul b w, map_smul]

    have h2 : topFormMap R' K' O F d (exteriorPower.ιMulti O d w) =
        topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b') := by
      show exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R' K' O F d) (exteriorPower.ιMulti O d w) =
        exteriorPower.alternatingMapLinearEquiv (ιMultiAlong R' K' O' F d) (exteriorPower.ιMulti O' d b')
      rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      show exteriorPower.ιMulti F d (fun i => KaehlerDifferential.map R' K' O F (w i)) =
        exteriorPower.ιMulti F d (fun i => KaehlerDifferential.map R' K' O' F (b' i))
      congr 1
      funext i
      exact TopFormDeterminant.map_map R' K' O' O F (b' i)
    rw [← h2, h1]
    rfl
  ·
    let Φ := KaehlerDifferential.mapBaseChange R' O' O
    let bO := Algebra.TensorProduct.basis O b'
    have hmat : b.toMatrix w = LinearMap.toMatrix bO b Φ := by
      ext i j
      rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
      congr 2
      show φ (b' j) = KaehlerDifferential.mapBaseChange R' O' O (Algebra.TensorProduct.basis O b' j)
      rw [Algebra.TensorProduct.basis_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul]
    rw [Module.Basis.det_apply, hmat]
    constructor
    · intro hu
      have hcoe : ((LinearEquiv.ofIsUnitDet (f := Φ) (v := bO) (v' := b) hu : O ⊗[O'] Ω[O'⁄R'] ≃ₗ[O] Ω[O⁄R']) :
          O ⊗[O'] Ω[O'⁄R'] →ₗ[O] Ω[O⁄R']) = Φ := LinearEquiv.coe_ofIsUnitDet hu
      have : Function.Bijective (LinearEquiv.ofIsUnitDet (f := Φ) (v := bO) (v' := b) hu) :=
        (LinearEquiv.ofIsUnitDet (f := Φ) (v := bO) (v' := b) hu).bijective
      rwa [← LinearEquiv.coe_coe, hcoe] at this
    · intro hb
      have := LinearEquiv.isUnit_det (LinearEquiv.ofBijective Φ hb) bO b
      exact this
end NeronTopFormMapDeterminant
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct NeronModelInfra.TopFormOrder

theorem NeronModelInfra.TopFormOrder.exists_det_topFormMap_eq_smul_and_isUnit_iff_bijective_mapBaseChange
    (R' K' O' O F : Type u) [CommRing R'] [CommRing K'] [Algebra R' K']
    [CommRing O'] [Algebra R' O'] [CommRing O] [Algebra R' O] [Algebra O' O] [IsScalarTower R' O' O]
    [CommRing F] [Algebra O F] [Algebra O' F] [IsScalarTower O' O F] [Algebra K' F] [Algebra R' F]
    [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R' K' F]
    (d : ℕ) (b' : Module.Basis (Fin d) O' (Ω[O'⁄R'])) (b : Module.Basis (Fin d) O (Ω[O⁄R'])) :
    ∃ h : O,
      (letI := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
       letI := moduleAlong O F (⋀[F]^d (Ω[F⁄K']))
       topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b') =
         algebraMap O F h • topFormMap R' K' O F d (exteriorPower.ιMulti O d b)) ∧
      (IsUnit h ↔ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O)) := by p2m_exact_reverting @_root_.FermatProofs.NeronTopFormMapDeterminant.solution
end
section
namespace FermatProofs.NeronTopFormOrderComparison

set_option autoImplicit false

universe u

open NeronModelInfra.TopFormOrder

namespace OrderComparison

theorem addOrd_zpow (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (L : Type u) [Field L] [Algebra O L] [IsFractionRing O L]
    (hmul : ∀ a b : L, a ≠ 0 → b ≠ 0 → addOrd O L (a * b) = addOrd O L a + addOrd O L b)
    (x : L) (hx : x ≠ 0) (m : ℤ) : addOrd O L (x ^ m) = m * addOrd O L x := by
  have h1 : addOrd O L 1 = 0 := by
    have := hmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    omega
  have hnat : ∀ n : ℕ, addOrd O L (x ^ n) = n * addOrd O L x := by
    intro n
    induction n with
    | zero => rw [pow_zero, h1]; simp
    | succ n ih =>
      rw [pow_succ, hmul _ _ (pow_ne_zero n hx) hx, ih]
      push_cast; ring
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, hnat]
  · have hinv : addOrd O L (x ^ (-(n : ℤ))) + addOrd O L (x ^ (n : ℤ)) = 0 := by
      rw [← hmul _ _ (zpow_ne_zero _ hx) (zpow_ne_zero _ hx), ← zpow_add₀ hx, neg_add_cancel, zpow_zero, h1]
    rw [zpow_natCast, hnat] at hinv
    linarith

theorem main
    (R' K' O' O F : Type u)
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    (ϖ : R') (hϖ : IsLocalRing.maximalIdeal R' = Ideal.span {ϖ})
    [CommRing O'] [IsDomain O'] [Algebra R' O']
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R' O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Algebra O' O] [IsScalarTower R' O' O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra O' F] [IsScalarTower O' O F] [IsFractionRing O' F]
    [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R' K' F]
    (d : ℕ) (b' : Module.Basis (Fin d) O' (Ω[O'⁄R'])) (b : Module.Basis (Fin d) O (Ω[O⁄R']))
    (m : ℤ) (u : O'ˣ) (σ : ⋀[F]^d (Ω[F⁄K']))
    (hσ : letI := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
      σ = (algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ) ^ m) •
        topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b')) :
    m ≤ ord R' K' O d F σ ∧
    (ord R' K' O d F σ = m ↔ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O)) := by

  obtain ⟨h, hρ', hunit⟩ :=
    NeronModelInfra.TopFormOrder.exists_det_topFormMap_eq_smul_and_isUnit_iff_bijective_mapBaseChange
      R' K' O' O F d b' b
  obtain ⟨hρne, -⟩ :=
    NeronModelInfra.TopFormOrder.topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R' K' O F d b
  obtain ⟨hρ'ne, -⟩ :=
    NeronModelInfra.TopFormOrder.topFormMap_iotaMulti_ne_zero_and_forall_exists_smul_eq R' K' O' F d b'
  obtain ⟨-, hordsmul⟩ :=
    NeronModelInfra.TopFormOrder.integralTopForms_eq_span_and_ord_smul_of_basis R' K' O F d b
  obtain ⟨hmul, hnonneg, hzero, hunif⟩ :=
    NeronModelInfra.TopFormOrder.addOrd_mul_and_nonneg_and_eq_zero_iff_and_uniformizer O F
  have hϖ1 : addOrd O F (algebraMap O F (algebraMap R' O ϖ)) = 1 := hunif R' hO ϖ hϖ

  set ρ := (letI := moduleAlong O F (⋀[F]^d (Ω[F⁄K'])); topFormMap R' K' O F d (exteriorPower.ιMulti O d b)) with hρdef
  set ρ' := (letI := moduleAlong O' F (⋀[F]^d (Ω[F⁄K'])); topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b')) with hρ'def

  have hh0 : h ≠ 0 := by
    intro h0
    apply hρ'ne
    have : ρ' = algebraMap O F h • ρ := hρ'
    rw [this, h0, map_zero, zero_smul]
  have hhF : algebraMap O F h ≠ 0 := fun e => hh0 ((IsFractionRing.injective O F) (by rw [e, map_zero]))

  have hϖF : algebraMap O' F (algebraMap R' O' ϖ) = algebraMap O F (algebraMap R' O ϖ) := by
    rw [← IsScalarTower.algebraMap_apply R' O' F, ← IsScalarTower.algebraMap_apply R' O F]
  have hϖne : algebraMap O F (algebraMap R' O ϖ) ≠ 0 := by
    intro e
    have : addOrd O F (algebraMap O F (algebraMap R' O ϖ)) = 0 := by
      rw [e]; unfold addOrd; rw [dif_pos rfl]
    rw [hϖ1] at this
    exact one_ne_zero this

  have huF : algebraMap O' F (u : O') = algebraMap O F (algebraMap O' O (u : O')) :=
    IsScalarTower.algebraMap_apply O' O F _
  have huO : IsUnit (algebraMap O' O (u : O')) := (Units.isUnit u).map _
  have huO0 : algebraMap O' O (u : O') ≠ 0 := huO.ne_zero
  have huFne : algebraMap O F (algebraMap O' O (u : O')) ≠ 0 :=
    fun e => huO0 ((IsFractionRing.injective O F) (by rw [e, map_zero]))
  have hu0 : addOrd O F (algebraMap O F (algebraMap O' O (u : O'))) = 0 := (hzero _ huO0).mpr huO

  set a : F := algebraMap O F (algebraMap O' O (u : O')) * algebraMap O F (algebraMap R' O ϖ) ^ m * algebraMap O F h
    with ha
  have hσa : σ = a • ρ := by
    have e1 : σ = (algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ) ^ m) • ρ' := hσ
    have e2 : ρ' = algebraMap O F h • ρ := hρ'
    rw [e1, e2, smul_smul, huF, hϖF]
  have hane : a ≠ 0 := mul_ne_zero (mul_ne_zero huFne (zpow_ne_zero _ hϖne)) hhF

  have hord : ord R' K' O d F σ = m + addOrd O F (algebraMap O F h) := by
    rw [hσa]
    have := hordsmul a hane hρne
    change ord R' K' O d F (a • ρ) = addOrd O F a at this
    rw [this, ha, hmul _ _ (mul_ne_zero huFne (zpow_ne_zero _ hϖne)) hhF,
      hmul _ _ huFne (zpow_ne_zero _ hϖne), hu0, addOrd_zpow O F hmul _ hϖne, hϖ1]
    ring
  refine ⟨?_, ?_⟩
  · rw [hord]; have := hnonneg h; omega
  · rw [hord, ← hunit, ← hzero h hh0]
    constructor
    · intro e; omega
    · intro e; omega

end OrderComparison

theorem solution
    (R' K' O' O F : Type u)
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    (ϖ : R') (hϖ : IsLocalRing.maximalIdeal R' = Ideal.span {ϖ})
    [CommRing O'] [IsDomain O'] [Algebra R' O']
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R' O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Algebra O' O] [IsScalarTower R' O' O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra O' F] [IsScalarTower O' O F] [IsFractionRing O' F]
    [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R' K' F]
    (d : ℕ) (b' : Module.Basis (Fin d) O' (Ω[O'⁄R'])) (b : Module.Basis (Fin d) O (Ω[O⁄R']))
    (m : ℤ) (u : O'ˣ) (σ : ⋀[F]^d (Ω[F⁄K']))
    (hσ : letI := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
      σ = (algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ) ^ m) •
        topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b')) :
    m ≤ ord R' K' O d F σ ∧
    (ord R' K' O d F σ = m ↔ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O)) :=
  OrderComparison.main R' K' O' O F ϖ hϖ hO d b' b m u σ hσ
end NeronTopFormOrderComparison
end FermatProofs
end
section

set_option autoImplicit false

universe u

open NeronModelInfra.TopFormOrder

theorem NeronModelInfra.TopFormOrder.le_ord_and_ord_eq_iff_bijective_mapBaseChange_of_eq_unit_mul_zpow_smul
    (R' K' O' O F : Type u)
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    (ϖ : R') (hϖ : IsLocalRing.maximalIdeal R' = Ideal.span {ϖ})
    [CommRing O'] [IsDomain O'] [Algebra R' O']
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra R' O] [IsLocalHom (algebraMap R' O)]
    (hO : Ideal.map (algebraMap R' O) (IsLocalRing.maximalIdeal R') = IsLocalRing.maximalIdeal O)
    [Algebra O' O] [IsScalarTower R' O' O]
    [Field F] [Algebra O F] [IsFractionRing O F] [Algebra O' F] [IsScalarTower O' O F] [IsFractionRing O' F]
    [Algebra K' F] [Algebra R' F] [IsScalarTower R' O F] [IsScalarTower R' O' F] [IsScalarTower R' K' F]
    (d : ℕ) (b' : Module.Basis (Fin d) O' (Ω[O'⁄R'])) (b : Module.Basis (Fin d) O (Ω[O⁄R']))
    (m : ℤ) (u : O'ˣ) (σ : ⋀[F]^d (Ω[F⁄K']))
    (hσ : letI := moduleAlong O' F (⋀[F]^d (Ω[F⁄K']))
      σ = (algebraMap O' F (u : O') * algebraMap O' F (algebraMap R' O' ϖ) ^ m) •
        topFormMap R' K' O' F d (exteriorPower.ιMulti O' d b')) :
    m ≤ ord R' K' O d F σ ∧
    (ord R' K' O d F σ = m ↔ Function.Bijective (KaehlerDifferential.mapBaseChange R' O' O)) := by p2m_exact_reverting @_root_.FermatProofs.NeronTopFormOrderComparison.solution
end
