import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
open B1 in
theorem stB1 : StSoft → FixedPointsReduceToOrdinary := by
  intro hS k E₀ _ _ B _ _ _ _ _ N _ C S I T K w ψ M v hH hsm hsp hg
  obtain ⟨htg, -, hinc, hcz, -⟩ := hS k E₀ B N C S hH
  haveI := htg
  have hq : (qw w : ℚ) ≠ 0 := by
    intro h
    have h1 := SymplecticTransfer.one_lt_residueCard₇ w
    rw [SymplecticTransfer.residueCard_eq_card_quotient₂] at h1
    have h2 : qw w = 0 := by exact_mod_cast h
    unfold qw at h2
    rw [h2] at h1
    norm_num at h1
  have hcz' : ∀ a : ℕ, ∃ c : UnitarySimilitudeGroupType B C, IsOppositeCentral E₀ w (((qw w : ℚ) ^ a)⁻¹) c ∧ c ∈ Subgroup.center (UnitarySimilitudeGroupType B C) ∧
      ∀ c', IsOppositeCentral E₀ w (((qw w : ℚ) ^ a)⁻¹) c' → c' = c :=
    fun a => (hcz w _ hsp (inv_ne_zero (pow_ne_zero _ hq))).2
  choose c hc hcc hcu using hcz'
  have hw := (hcz w 1 hsp one_ne_zero).1
  obtain ⟨ι, hι, -, hcont, hcomm⟩ := hinc w ψ hw
  let J : Inc (C := C) ψ := ⟨ι, hι, hcomm, hw⟩
  have hoc := T.small_isOpen_isCompact K hsm
  have descentField1 : ∀ {r : ℕ} {u : MM (C := C) ψ} {c' : UnitarySimilitudeGroupType B C}, IsUOperatorElement ψ E₀ r u c' →
      c' ∈ Subgroup.center (UnitarySimilitudeGroupType B C) := fun {r u c'} h => by
    rw [hcu r c' h.1]; exact hcc r
  refine ⟨fun D hD => ⟨J.heckeFunction_globalHeckeLift hg hD, fun hk => kills_globalHeckeLift J hg M v hsm c hc hD hk⟩,
    fun φ φ' h h' => ⟨heckeFunction_convolution K h h', fun hk => kills_conv M v hsm h h' hk⟩,
    fun r => ?_, fun φ hφ => ⟨fun hk r u c' hu => fixedPoints_ordinaryFixedPointCount J hg M v hsm hsp hφ hk hu (descentField1 hu), ?_⟩⟩
  · obtain ⟨u, hu⟩ := J.exists_leviElement_of_isOppositeCentral r (hc r)
    exact ⟨u, c r, hu⟩
  · obtain ⟨R, hR⟩ := slope_bound J hg hφ
    filter_upwards [eventually_ge_atTop R] with r hr u c' hu
    exact ext_exists J hg hcont hoc.1 hoc.2 (heckeFunction_constantTerm₂ J hg hφ hu (descentField1 hu)) (hR r hr u c' hu (descentField1 hu))
end UnitarySimilitudeShimura
