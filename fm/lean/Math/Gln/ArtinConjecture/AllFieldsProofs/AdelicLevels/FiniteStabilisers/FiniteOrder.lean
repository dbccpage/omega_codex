import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.Discreteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RationalStabiliserFinite
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

theorem congruenceSubgroup_le_integralGL₂ {E : Type} [Field E] [NumberField E] (w : Pl E) (N m : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N) :=
  (Subgroup.closure_le _).2 fun _ hg => hg.1

section gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅]

theorem mem_K (Z : Fr E n 𝔅) (w : Pl E) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) (h₀ : prW w g.1 ∈ Z.K w)
    (h₁ : ∀ u, u ≠ w → u ≠ cP w → prW u g.1 = 1) : ∀ u, prW u g.1 ∈ Z.K u := by
  intro u
  by_cases hu : u = w
  · subst hu; exact h₀
  by_cases hc : u = cP w
  · subst hc
    have hs : star g.1 * g.1 = 1 := g.2
    have e : star g.1 = g.1⁻¹ := eq_inv_of_mul_eq_one_left hs
    have := Z.K_star w g.1 h₀
    rw [e, map_inv] at this
    exact (Subgroup.inv_mem_iff _).1 this
  · rw [h₁ u hu hc]; exact (Z.K u).one_mem

theorem fin_order [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
    (hfin : ∀ Q : Set (FiniteAdelicUnits₃ E 𝔅), IsCompact Q → {γ : UnitarySubgroupOfUnits 𝔅 | (rationalUnitaryInclusion (E := E) γ).1 ∈ Q}.Finite)
    (x kk : FiniteAdelicUnitaryGroup₃ E 𝔅) (hK : ∀ w, prW w kk.1 ∈ Z.K w) (γ : UnitarySubgroupOfUnits 𝔅) (e : x⁻¹ * rationalUnitaryInclusion γ * x = kk) :
    IsOfFinOrder kk := by
  let C : Set (FiniteAdelicUnits₃ E 𝔅) := {y | ∀ w, prW w y ∈ Z.K w}
  have hCc : IsCompact C :=
    (Z.lev (fun w => Z.K w) (fun w => ⟨Z.K_open w, le_rfl⟩) (Filter.Eventually.of_forall fun _ => rfl)).2
  let Q : Set (FiniteAdelicUnits₃ E 𝔅) := (fun y => x.1 * y * x.1⁻¹) '' C
  have hQ : IsCompact Q := hCc.image ((continuous_const.mul continuous_id).mul continuous_const)
  have hk : ∀ m : ℕ, kk ^ m = x⁻¹ * rationalUnitaryInclusion (γ ^ m) * x := fun m => by
    rw [← e, map_pow, show x⁻¹ * rationalUnitaryInclusion γ * x = x⁻¹ * rationalUnitaryInclusion γ * x⁻¹⁻¹ by rw [inv_inv], conj_pow, inv_inv]
  have hpow : ∀ m : ℕ, γ ^ m ∈ {γ : UnitarySubgroupOfUnits 𝔅 | (rationalUnitaryInclusion (E := E) γ).1 ∈ Q} := by
    intro m
    have e' : rationalUnitaryInclusion (γ ^ m) = x * kk ^ m * x⁻¹ := by rw [hk m]; group
    refine ⟨(kk ^ m).1, fun w => ?_, ?_⟩
    · rw [Subgroup.coe_pow, map_pow]
      exact (Z.K w).pow_mem (hK w) m
    · rw [e']; rfl
  obtain ⟨a, b, hab, hEq⟩ := (hfin Q hQ).exists_lt_map_eq_of_forall_mem hpow
  have hkab : kk ^ a = kk ^ b := by rw [hk a, hk b, hEq]
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨b - a, by omega, ?_⟩
  rw [← Nat.sub_add_cancel hab.le, pow_add] at hkab
  exact mul_eq_right.1 hkab.symm
end gen

theorem fin_rat (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) {Q : Set (FiniteAdelicUnits₃ E (MatrixAlgebraWithInvolution₂ n E))}
    (hQ : IsCompact Q) : {γ : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n E) | (rationalUnitaryInclusion (E := E) γ).1 ∈ Q}.Finite := by
  have h := Sf.fin_disc (E := E) (N := 2 * n + 1) (by omega) (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum E n) (Units.val '' Q) 1
    (hQ.image Units.continuous_val)
  refine Set.Finite.of_finite_image (f := fun γ : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n E) => γ.1.val) (h.subset ?_) ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨⟨_, hγ, rfl⟩, fun i a a' => ?_⟩
    have hu : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum E n).ψ i γ.1.val ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ :=
      Matrix.mem_unitaryGroup_iff'.2 (by
        have hs : star γ.1.val * γ.1.val = 1 := congrArg Units.val γ.2
        have ps : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum E n).ψ i (star γ.1.val) = ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum E n).ψ i γ.1.val)ᴴ := by
          have d : Matrix.diagonal (fun a => (((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum E n).sg i a : ℤ) : ℂ)) = 1 := by
            simp [UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum]
          rw [(UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum E n).adj, d, one_mul, mul_one]
        rw [Matrix.star_eq_conjTranspose, ← ps, ← map_mul, hs, map_one])
    exact entry_norm_bound_of_unitary hu a a'
  · exact fun a _ b _ e => Subtype.ext (Units.ext e)

end ArtinAllFieldsProofs.RationalStabiliserFinite
