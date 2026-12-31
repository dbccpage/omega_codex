import Mathlib

noncomputable section

namespace PadicSections
namespace G

open IsDedekindDomain IntermediateField

theorem isSeparable_normalClosure (K L Ω : Type) [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
    [Algebra.IsSeparable K L] : Algebra.IsSeparable K (normalClosure K L Ω) := by
  have : ∀ f : L →ₐ[K] Ω, Algebra.IsSeparable K f.fieldRange := fun f =>
    AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField f)
  show Algebra.IsSeparable K ↥(⨆ f : L →ₐ[K] Ω, f.fieldRange)
  exact IntermediateField.isSeparable_iSup K Ω

section

variable (R S : Type) [CommRing R] [IsDedekindDomain R] [CommRing S]
  [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

local instance fractionRingAlgebraOfDedekind : Algebra (FractionRing R) (FractionRing S) :=
  FractionRing.liftAlgebra _ _

local notation3 "K" => FractionRing R
local notation3 "L" => FractionRing S
local notation3 "E" => IntermediateField.normalClosure (FractionRing R) (FractionRing S)
    (AlgebraicClosure (FractionRing S))
local notation3 "T" => Ring.NormalClosure R S

local instance algebra_ring_normalClosure : Algebra S E := ((algebraMap L E).comp (algebraMap S L)).toAlgebra

local instance isScalarTower_ring_field_normalClosure : IsScalarTower S L E := IsScalarTower.of_algebraMap_eq' rfl

local instance algebra_integralClosure_normalClosure : Algebra T E := inferInstanceAs (Algebra (integralClosure S E) E)

local instance isScalarTower_ring_integralClosure_normalClosure : IsScalarTower S T E :=
  inferInstanceAs (IsScalarTower S (integralClosure S E) E)

local instance isScalarTower_base_field_normalClosure : IsScalarTower R L E := IsScalarTower.to₁₃₄ R K L E

local instance isScalarTower_base_ring_normalClosure : IsScalarTower R S E := IsScalarTower.to₁₂₄ R S L E

local instance isScalarTower_base_integralClosure_normalClosure : IsScalarTower R T E := IsScalarTower.to₁₃₄ R S T E

local instance isIntegralClosure_normalClosure : IsIntegralClosure T S E := integralClosure.isIntegralClosure S E

local instance finiteDimensional_normalClosure_top : FiniteDimensional L E := Module.Finite.right K L E

local instance isFractionRing_integralClosure_top : IsFractionRing T E :=
  integralClosure.isFractionRing_of_finite_extension L E

variable [Algebra.IsSeparable (FractionRing R) (FractionRing S)]

local instance isSeparable_normalClosure_fractionField : Algebra.IsSeparable K E := isSeparable_normalClosure K L _

local instance isSeparable_normalClosure_top : Algebra.IsSeparable L E :=
  Algebra.isSeparable_tower_top_of_isSeparable K L E

theorem isGalois_normalClosure_fractionField : IsGalois K E := ⟨⟩

local instance finite_ring_integralClosure : Module.Finite S T := IsIntegralClosure.finite S L E T

local instance finite_base_integralClosure : Module.Finite R T := Module.Finite.trans S T

local instance isDedekindDomain_integralClosure_normalClosure : IsDedekindDomain T := integralClosure.isDedekindDomain S L E

local instance algebra_fractionRing_integralClosure : Algebra K (FractionRing T) := FractionRing.liftAlgebra _ _

local instance algebraFractionRingClosure : Algebra L (FractionRing T) := FractionRing.liftAlgebra _ _

theorem isGalois_fractionRing_integralClosure : IsGalois K (FractionRing T) := by
  have := isGalois_normalClosure_fractionField R S
  refine IsGalois.of_equiv_equiv (F := K) («E» := E)
    (f := (FractionRing.algEquiv R K).symm.toRingEquiv)
    (g := (FractionRing.algEquiv T E).symm.toRingEquiv) ?_
  ext
  simpa using! IsFractionRing.algEquiv_commutes (FractionRing.algEquiv R K).symm
    (FractionRing.algEquiv T E).symm _

theorem isGalois_fractionRing : IsGalois L (FractionRing T) := by
  have := isGalois_fractionRing_integralClosure R S
  exact IsGalois.tower_top_of_isGalois K L (FractionRing T)

open Ideal in
theorem relNorm_eq_pow_inertiaDeg (P : Ideal S) (p : Ideal R) [P.LiesOver p] [P.IsMaximal] [p.IsMaximal] :
    relNorm R P = p ^ P.inertiaDeg R := by
  have := isGalois_fractionRing_integralClosure R S
  have := isGalois_fractionRing R S
  obtain ⟨Q, hQ₁, hQ₂⟩ : ∃ Q : Ideal T, Q.IsMaximal ∧ Q.LiesOver P :=
    exists_maximal_ideal_liesOver_of_isIntegral P
  have : Q.LiesOver p := LiesOver.trans Q P p
  have h := relNorm_eq_pow_of_isPrime_isGalois Q p
  rwa [← relNorm_relNorm R S, relNorm_eq_pow_of_isPrime_isGalois Q P, map_pow,
    inertiaDeg_tower (R := R) P Q, pow_mul, pow_left_inj (inertiaDeg_pos Q S).ne'] at h

end

end G
end PadicSections
