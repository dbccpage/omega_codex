import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InductionStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnitaryTwists
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HeckeCharacterFamily
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.LocalFactorPoleOrder
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem fin_ord {x : Pt} {χ : Chr x} (c : Continuous χ) (h1 : χ (SymplecticTransfer.unif x.v) = 1) : IsOfFinOrder χ := by
  let O := WeilDeligneTheory.F.CompletionUnits x.v
  have cO : CompactSpace O := isCompact_iff_compactSpace.1 (WeilDeligneTheory.F.isCompact_completionUnits x.v)
  let H : Subgroup O := (MonoidHom.ker χ).subgroupOf O
  have hop : IsOpen (H : Set O) := by
    have := (ClassFieldsTheory.D.open_ker c).preimage (continuous_subtype_val (p := fun a => a ∈ O))
    convert this using 1
    ext a
    simp [H, Subgroup.mem_subgroupOf]
  have fin := Subgroup.quotient_finite_of_isOpen H hop
  have fi : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨H.index, Nat.pos_of_ne_zero fi.index_ne_zero, MonoidHom.ext fun b => ?_⟩
  set n := E.F.od b
  have hu : b * SymplecticTransfer.unif x.v ^ (-n) ∈ O := WeilDeligneTheory.F.split (LocalCoefficients.Loc.od_uniformizer x) b
  have e : b = (b * SymplecticTransfer.unif x.v ^ (-n)) * SymplecticTransfer.unif x.v ^ n := by rw [mul_assoc, ← zpow_add]; simp
  have m := Subgroup.pow_index_mem H (⟨_, hu⟩ : O)
  have m' : χ (b * SymplecticTransfer.unif x.v ^ (-n)) ^ H.index = 1 := by
    have : ((⟨_, hu⟩ : O) ^ H.index : O) ∈ H := m
    have := Subgroup.mem_subgroupOf.1 this
    simpa [MonoidHom.mem_ker] using this
  rw [MonoidHom.pow_apply, MonoidHom.one_apply, e, map_mul, map_zpow, h1, one_zpow, mul_one]
  exact m'
theorem unramifiedChar_apply_of_norm_eq_one {k : Fld} [NumberField k] {v : AutomorphicTensorProduct.Pl k} (z : ℂ) (u : (ptV k v).Kˣ) (h : ‖(u : (ptV k v).K)‖ = 1) : nu (ptV k v) z u = 1 := by
  have a1 : ¬ Valued.v (u : (ptV k v).K) < 1 := fun e => by
    have := (norm_lt_one_iff' (v := v) (u : (ptV k v).K)).2 e; exact absurd h this.ne
  have a2 : ¬ Valued.v ((u⁻¹ : (ptV k v).Kˣ) : (ptV k v).K) < 1 := fun e => by
    have : ‖((u⁻¹ : (ptV k v).Kˣ) : (ptV k v).K)‖ < 1 := (norm_lt_one_iff' (v := v) _).2 e
    rw [Units.val_inv_eq_inv_val, norm_inv, h] at this
    simp at this
  have m : u ∈ WeilDeligneTheory.F.CompletionUnits (ptV k v).v := by
    refine WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 ?_
    rw [not_lt] at a1 a2
    rw [Units.val_inv_eq_inv_val, map_inv₀] at a2
    have n0 : Valued.v (u : (ptV k v).K) ≠ 0 := (Valuation.ne_zero_iff _).2 u.ne_zero
    exact le_antisymm ((one_le_inv₀ (zero_lt_iff.2 n0)).1 a2) a1
  exact BaseChangeAndInduction.QuadraticCharacterInduction.nu_unit z m
theorem exNu (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) {L : Fld} [NumberField L] (S : Finset (AutomorphicTensorProduct.Pl L)) (ξ : ∀ w : AutomorphicTensorProduct.Pl L, (Fv L w)ˣ →* ℂˣ)
    (hξ : ∀ w ∈ S, Ram (ξ w)) (a : CP L → ℤ) : ∃ (ν : Hecke L) (t : CP L → ℝ), UH ν ∧ Opp S ξ ν.χ ∧
      ∀ w (y : ℂˣ), (ν.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y := by
  obtain ⟨μ, t, hU, hμ⟩ := UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter.exists_unitary_heckeCharacter_even_weight hd a
  have key : ∀ w, ∃ ρ : Chr (ptV L w), w ∈ S → Continuous ρ ∧ IsOfFinOrder ρ ∧
      ∀ u : (Fv L w)ˣ, ‖u.val‖ = 1 → μ.χ (localIdeleEmbedding₂ w u) * ξ w u * ρ u = 1 := fun w => by
    by_cases hw : w ∈ S
    · let ξ' : Chr (ptV L w) := ξ w
      let ρ₀ : Chr (ptV L w) := (lch μ w * ξ')⁻¹
      obtain ⟨z, hz⟩ := BaseChangeAndInduction.QuadraticCharacterInduction.exists_q (ptV L w) (((ρ₀ (SymplecticTransfer.unif w))⁻¹ : ℂˣ).ne_zero)
      have c0 : Continuous ρ₀ := ((continuous_heckeChar_localChar μ w).mul (hξ w hw).1).inv
      have cρ : Continuous (ρ₀ * nu (ptV L w) z) := c0.mul (nu_cont z)
      refine ⟨ρ₀ * nu _ z, fun _ => ⟨cρ, fin_ord cρ (Units.ext ?_), fun u hu => ?_⟩⟩
      · rw [MonoidHom.mul_apply, Units.val_mul, BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif, hz]
        simp only [Units.val_one, Units.val_inv_eq_inv_val]
        exact mul_inv_cancel₀ (ρ₀ (SymplecticTransfer.unif w)).ne_zero
      · have e1 : (ρ₀ * nu (ptV L w) z) u = ρ₀ u := (congrArg (ρ₀ u * ·) (unramifiedChar_apply_of_norm_eq_one z u hu)).trans (mul_one _)
        rw [e1]
        have e2 : ρ₀ u = (μ.χ (localIdeleEmbedding₂ w u) * ξ w u)⁻¹ := by
          exact congrArg (fun y => (y * ξ' u)⁻¹) (localCharacter_apply μ w u)
        rw [e2, mul_inv_cancel]
    · exact ⟨1, fun h => absurd h hw⟩
  choose ρ hρ using key
  obtain ⟨η, f, u, e⟩ := SolubleTowers.xH L S ρ fun w hw => ⟨(hρ w hw).1, (hρ w hw).2.1⟩
  refine ⟨μ.mul η, t, LocalLanglandsCorrespondence.gg.unitaryHecke_mul hU u, fun w hw x hx => ?_, fun w y => ?_⟩
  · have h := (hρ w hw).2.2 x hx
    have h' : ρ w x = η.χ (localIdeleEmbedding₂ w x) := by rw [← e w hw]; exact localCharacter_apply η w x
    rw [h'] at h
    show (μ.χ (localIdeleEmbedding₂ w x) * η.χ (localIdeleEmbedding₂ w x)) * ξ w x = 1
    rw [← h]; exact mul_right_comm _ _ _
  · have h1 : η.co w y = 1 := f.2 _
    show ((μ.co w y * η.co w y : ℂˣ) : ℂ) = _
    rw [h1, mul_one]; exact hμ w y
end CyclicBaseChange.E.LocalFactorPoleOrder
