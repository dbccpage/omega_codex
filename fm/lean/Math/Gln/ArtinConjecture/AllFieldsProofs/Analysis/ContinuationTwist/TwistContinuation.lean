import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ContinuationTwist.TwistExtensionData
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ContinuationTwist.TwistReferenceFunction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.ScalarsOfSum
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ReferenceFunction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.AbstractAxis
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Runge.Coordinates
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ContinuationTwist.TwistHolomorphy
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.ReferenceFunction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ContinuationTwist.RulesTwistCont
open _root_.ArtinAllFields _root_.ArtinAllFields.EF _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa
open ArtinSoluble.L.Loc (Curve Model Z2)
open scoped MC
open MC (𝕆)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] {R : Type}
  [CommRing R] [IsCNL R] [PComplete p R] [Algebra (Z2 p) R] {𝒯 : Torus K}

theorem unitsMap_comp_eq_algebraMap_cycPow {η : 𝒯.G →* Rˣ} {k : ℤ} (hk : ∀ z : Kˣ, ‖(z : K)‖ = 1 → (η (𝒯.S.π z) : R) = algebraMap _ R (cycPow k (z : K))) (z : Kˣ)
    (hz : ‖(z : K)‖ = 1) : (((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η) (𝒯.S.π z) : 𝕆 R) = algebraMap _ (𝕆 R) (cycPow k (z : K)) := by
  simp only [MonoidHom.comp_apply, Units.coe_map, hk z hz]; rfl

section
variable {N : ℕ} [NeZero N] {𝔈 : Curve p} {F : Model 𝔈 K} {s : Bool}

theorem v_eq {w : Fin N → ℤ} {k : ℤ} (anti : StrictAnti w) (anti' : StrictAnti (w · + k)) {η : 𝒯.G →* Rˣ}
    (sm : ∀ g, (η g).1 - 1 ∈ maximalIdeal R) {v : 𝒯.E.𝔸 R} {v₁ : 𝒯.E.𝔸 (𝕆 R)}
    (hv : ∀ α, 𝒯.E.twist η sm (EF.Op.mu F s 𝒯.S R (algebraMap R _ ∘ ref R w) α) = v * EF.Op.mu F s 𝒯.S R (algebraMap R _ ∘ ref R (w · + k)) α)
    (hv₁ : ∀ α, 𝒯.E.twist ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp η) (RulesTwistTwo.small' sm)
        (EF.Op.mu F s 𝒯.S (𝕆 R) (algebraMap (𝕆 R) _ ∘ ref (𝕆 R) w) α) =
        v₁ * EF.Op.mu F s 𝒯.S (𝕆 R) (algebraMap (𝕆 R) _ ∘ ref (𝕆 R) (w · + k)) α)
    {α'} (ua' : IsUnit (EF.Op.mu F s 𝒯.S R (algebraMap R _ ∘ ref R (w · + k)) α')) : v₁ = 𝒯.E.spec (algebraMap R (𝕆 R)) v := by
  have sv := ContinuationRules.spec_vec (𝒯 := 𝒯) (F := F) (s := s) (ContinuationRules.cen_ref_of_strictAnti R F anti).cont
  have sv' := ContinuationRules.spec_vec (𝒯 := 𝒯) (F := F) (s := s) (ContinuationRules.cen_ref_of_strictAnti R F anti').cont
  have mr : (algebraMap R (𝕆 R)) ∘ ref R w = ref (𝕆 R) w := ContinuationRules.comp_reference (K := K) (fun z => ContinuationRules.z2_𝕆 (p := p) (R := R) z)
  have mr' : (algebraMap R (𝕆 R)) ∘ ref R (w · + k) = ref (𝕆 R) (w · + k) := ContinuationRules.comp_reference (K := K) (fun z => ContinuationRules.z2_𝕆 (p := p) (R := R) z)
  have st := ArtinSoluble.L.Fam.Tr.spec_twist (E := 𝒯.E) (j := algebraMap R (𝕆 R)) sm (RulesTwistTwo.small' sm) (fun g => rfl)
  have h := congrArg (𝒯.E.spec (algebraMap R (𝕆 R))) (hv α')
  rw [← RingHom.comp_apply, st, RingHom.comp_apply, sv, map_mul, sv', mr, mr', hv₁] at h
  have u : IsUnit (EF.Op.mu F s 𝒯.S (𝕆 R) (algebraMap (𝕆 R) _ ∘ ref (𝕆 R) (w · + k)) α') := by
    rw [← mr', ← sv']; exact ua'.map _
  exact u.mul_left_injective h
end

section
variable {G C A Λ : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [NormedCommRing A] [NormedAlgebra C A] [Nontrivial A]
  [CommRing Λ] [IsLocalRing Λ]

theorem exists_norm_character_sub_one_le {ι : Λ →+* A} (hι : IsPoint ι) {η : G →* Λˣ} (sm : ∀ g, (η g).1 - 1 ∈ maximalIdeal Λ) {χ₀ : Chars G C}
    (e : ∀ g, ι (η g) = algebraMap C A (χ₀ g)) : ∃ r₀ < 1, ∀ g, ‖(χ₀ g : C) - 1‖ ≤ r₀ := by
  obtain ⟨M, ρ, h0, h1, hM⟩ := hι
  refine ⟨ρ, h1, fun g => ?_⟩
  have c0 : 0 < ‖(1 : A)‖ := norm_pos_iff.2 one_ne_zero
  have key (j : ℕ) : ‖(χ₀ g : C) - 1‖ ^ j * ‖(1 : A)‖ ≤ M * ρ ^ j := by
    have := hM j (((η g).1 - 1) ^ j) (Ideal.pow_mem_pow (sm g) j)
    rwa [map_pow, map_sub, map_one, e, ← map_one (algebraMap C A), ← map_sub, ← map_pow, norm_algebraMap, norm_pow] at this
  by_contra hlt
  rw [not_le] at hlt
  rcases eq_or_lt_of_le h0 with hρ | hρ
  · have := key 1
    rw [← hρ, pow_one, pow_one, mul_zero] at this
    have : 0 < ‖(χ₀ g : C) - 1‖ * ‖(1 : A)‖ := mul_pos (hρ ▸ hlt) c0
    linarith
  · have q : 1 < ‖(χ₀ g : C) - 1‖ / ρ := (one_lt_div hρ).2 hlt
    obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt q).eventually_gt_atTop (M / ‖(1 : A)‖)).exists
    rw [div_pow, div_lt_div_iff₀ c0 (pow_pos hρ j)] at hj
    linarith [key j]
end

section
variable {C A : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [Nontrivial A]

theorem character_apply_unit_eq_algHom {ι : R →+* A} (hz2 : ∀ z : Z2 p, ι (algebraMap _ R z) = algebraMap ℂ_[p] A (z : PadicAlgCl p)) {η : 𝒯.G →* Rˣ} {k : ℤ}
    (hk : ∀ z : Kˣ, ‖(z : K)‖ = 1 → (η (𝒯.S.π z) : R) = algebraMap _ R (cycPow k (z : K))) {χ₀ : Chars 𝒯.G C}
    (e : ∀ g, ι (η g) = algebraMap C A (χ₀ g)) (u : Kˣ) (hu : ‖(u : K)‖ = 1) :
    (χ₀ (𝒯.S.π u) : C) = algebraMap ℂ_[p] C (Loc.algHom (fun _ => k) u : ℂ_[p]) := by
  apply (algebraMap C A).injective
  rw [← e, hk u hu, hz2, IsScalarTower.algebraMap_apply ℂ_[p] C A, ClassicalWeights.algHom_const_eq_norm_zpow, ← ClassicalWeights.inc_cycPow hu]
  rfl
end

section
variable {C A : Type} [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C]
  [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [Nontrivial A]

theorem character_mem_weightHyperplane {ι : R →+* A} (hz2 : ∀ z : Z2 p, ι (algebraMap _ R z) = algebraMap ℂ_[p] A (z : PadicAlgCl p)) {η : 𝒯.G →* Rˣ} {k : ℤ}
    (hk : ∀ z : Kˣ, ‖(z : K)‖ = 1 → (η (𝒯.S.π z) : R) = algebraMap _ R (cycPow k (z : K))) {χ₀ : Chars 𝒯.G C}
    (e : ∀ g, ι (η g) = algebraMap C A (χ₀ g)) (T : Finset (Emb p K)) : χ₀ ∈ hyp C 𝒯.S.π T (fun _ => k) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  intro σ _
  have w1 : wt ⇑(Loc.algHom (K := K) (fun _ => k)) σ = (k : ℂ_[p]) := by
    rw [(Loc.isAlg_algHom (K := K) _).1 σ, (Loc.isAlg_algHom (K := K) _).2]
  let δ : Kˣ → Cˣ := fun u => Units.map (algebraMap ℂ_[p] C).toMonoidHom (Loc.algHom (K := K) (fun _ => k) u)
  have H := (hasWeights_wt p (Loc.algHom (K := K) (fun _ => k))).map (algebraMap ℂ_[p] C) (algebraMap_isometry ℂ_[p] C).continuous 1
    (fun a => by simp [IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C]) (η := δ) (fun u => rfl)
  have c : wt ⇑(χ₀.comp 𝒯.S.π) σ = wt δ σ :=
    wt_congr ((LocalCharacterWeights.eventually_norm p K).mono fun u hu => Units.ext (character_apply_unit_eq_algHom hz2 hk e u hu)) σ
  rw [c, H.wt_eq]
  have s1 : ((↑(AlgEquiv.symm (1 : Gal(PadicAlgCl p/ℚ_[p]))) : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp σ) = σ := by ext x; rfl
  simp only [s1, w1, map_intCast]
end

end ArtinAllFieldsProofs.ContinuationTwist.RulesTwistCont
