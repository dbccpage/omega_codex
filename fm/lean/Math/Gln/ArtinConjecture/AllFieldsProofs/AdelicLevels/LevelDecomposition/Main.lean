import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.RightEquivariance
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LevelElementDecomposition
open NumberField
open scoped Classical
open UnitaryBaseChange
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆)
open ArtinGalois.UnitaryFormCount ArtinGalois.DC

section
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅]
  [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]

theorem lev_open (Z : Fr E n 𝔅) {w₁ : AdelicSymplecticBasics.Pl E} (h₁ : w₁ ∉ Z.SB) (m' : ℕ) :
    ∃ U : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅), IsOpen (U : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) ∧
      ∀ u ∈ U, (∀ w, prW w u.1 ∈ Z.K w) ∧ Z.gl h₁ (prW w₁ u.1) ∈ PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m' := by
  let Kall : Subgroup (FiniteAdelicUnits₃ E 𝔅) := ⨅ w, (Z.K w).comap (prW w)
  let L : Subgroup (FiniteAdelicUnits₃ E 𝔅) := (PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m').comap ((Z.gl h₁).comp (prW w₁))
  refine ⟨(Kall ⊓ L).comap (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅)).subtype, ?_, fun u hu => ?_⟩
  · have e : ((Kall ⊓ L).comap (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅)).subtype : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) =
        Subtype.val ⁻¹' ({x | ∀ w, prW w x ∈ Z.K w} ∩ (fun x => Z.gl h₁ (prW w₁ x)) ⁻¹' (PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m' : Set _)) := by
      ext g
      change g.1 ∈ Kall ⊓ L ↔ (∀ w, prW w g.1 ∈ Z.K w) ∧ Z.gl h₁ (prW w₁ g.1) ∈ PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m'
      simp only [Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap, Kall, L, MonoidHom.comp_apply]
    rw [e]
    refine IsOpen.preimage continuous_subtype_val (IsOpen.inter ?_ ?_)
    · exact (Z.lev Z.K (fun w => ⟨Z.K_open w, le_rfl⟩) (Filter.Eventually.of_forall fun _ => rfl)).1
    · exact (ArtinGaloisProofs.UnitaryCountDimensionReduction.isOpen_congruenceSubgroup₇ w₁ (2 * n + 1) m').preimage ((RegularElementLinearAlgebra.gl_cont Z h₁).comp (Z.cont w₁))
  · have hu' : u.1 ∈ Kall ⊓ L := hu
    obtain ⟨hK, hL⟩ := hu'
    exact ⟨fun w => (Subgroup.mem_iInf.1 hK) w, hL⟩

omit [FiniteDimensional E 𝔅] in
theorem dec_lev (Z : Fr E n 𝔅) {w₁ : AdelicSymplecticBasics.Pl E} (h₁ : w₁ ∉ Z.SB)
    (j : AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁ →* FiniteAdelicUnitaryGroup₃ E 𝔅) (pr : FiniteAdelicUnitaryGroup₃ E 𝔅 →* AutomorphicComparison.GLv (Fin (2 * n + 1)) w₁)
    (T U' : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅))
    (hpr : ∀ g, pr g = Z.gl h₁ (prW w₁ g.1))
    (hT : ∀ g, g ∈ T ↔ prW w₁ g.1 = 1 ∧ prW (UnitaryLift.cP w₁) g.1 = 1)
    (hU' : ∀ g, g ∈ U' ↔ g ∈ T ∧ ∀ w, prW w g.1 ∈ Z.K w)
    (hj1 : ∀ x w, w ≠ w₁ → w ≠ UnitaryLift.cP w₁ → prW w (j x).1 = 1)
    (D : ArtinGaloisProofs.UnitaryCountDimensionReduction.IsProductDecomposition₃ j pr T) (u : FiniteAdelicUnitaryGroup₃ E 𝔅)
    (hu : ∀ w, w ≠ w₁ → w ≠ UnitaryLift.cP w₁ → prW w u.1 ∈ Z.K w) :
    ∃ h ∈ U', u = j (Z.gl h₁ (prW w₁ u.1)) * h := by
  obtain ⟨h, hhT, e⟩ := D.dec u
  rw [hpr] at e
  refine ⟨h, (hU' h).2 ⟨hhT, fun w => ?_⟩, e⟩
  obtain ⟨h1, h2⟩ := (hT h).1 hhT
  by_cases a : w = w₁
  · subst a; rw [h1]; exact Subgroup.one_mem _
  by_cases b : w = UnitaryLift.cP w₁
  · subst b; rw [h2]; exact Subgroup.one_mem _
  have e' := congrArg (fun g : FiniteAdelicUnitaryGroup₃ E 𝔅 => prW w g.1) e
  simp only [Subgroup.coe_mul, map_mul] at e'
  rw [hj1 _ w a b, one_mul] at e'
  rw [← e']
  exact hu w a b

end
end ArtinAllFieldsProofs.LevelElementDecomposition
