import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.JacquetModuleFunctional
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IwahoriHeckeMultiplicative
open UnitaryLift.UnitaryCasselmanShalika₂ UnitaryLift.UnitaryCasselmanShalika₂.Fr
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
open UnitaryLift (mat OddFormMatrix unitaryUnipotentRadical GG OddUnitaryIndex)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {μ ν : Fin n → ℤ}
def IwahoriHeckeInjective : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (OddUnitaryAtPlace n v) V) (hs : Smooth π),
  (∃ b : Fv F v, ‖b‖ ≤ 1 ∧ ‖star b - b‖ = 1) →
  ∀ (μ : Fin n → ℤ), ∀ y ∈ fx π (UnitaryIwahori n v), ej hs I_cpt (π (tU μ) y) = 0 → y = 0
theorem conj_I (hν : D ν) {w : OddUnitaryAtPlace n v} (hI : w ∈ UnitaryIwahori n v) (hr : w ∈ unitaryUnipotentRadical (OddFormMatrix n (Fv F v)) (fun i => -pp i)) :
    (tU ν)⁻¹ * w * tU ν ∈ UnitaryIwahori n v := by
  have R := mem_unipotentRadicalGL.1 (Subgroup.mem_subgroupOf.1 hr)
  have hw := mem_I.1 hI
  have c := residueCard_pos₃ v
  have key : ∀ i j, pp i < pp j → ‖mat ((tU ν)⁻¹ * w * tU ν) i j‖ ≤ ‖mat w i j‖ := fun i j l => by
    rw [conj_val, norm_mul, norm_mul, norm_e, norm_e, W_neg, neg_neg]
    calc qv v ^ W ν i * ‖mat w i j‖ * qv v ^ (-W ν j) = qv v ^ (W ν i - W ν j) * ‖mat w i j‖ := by
          rw [mul_comm (qv v ^ W ν i), mul_assoc, ← zpow_add₀ (residueCard_ne_zero₄ v), sub_eq_add_neg, add_comm, mul_comm]
      _ ≤ 1 * ‖mat w i j‖ := by
          gcongr
          exact zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (by have := hν i j l; omega)
      _ = _ := one_mul _
  have zero : ∀ i j, pp j < pp i → mat ((tU ν)⁻¹ * w * tU ν) i j = 0 := fun i j l => by
    rw [conj_val, show mat w i j = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) i j from R i j (by simp; omega),
      one_apply_ne (eq_iff_position_eq.not.2 (ne_of_gt l)), mul_zero, zero_mul]
  have diag : ∀ i, mat ((tU ν)⁻¹ * w * tU ν) i i = 1 := fun i => by
    rw [conj_val, show mat w i i = (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v)) i i from R i i le_rfl, one_apply_eq, mul_one,
      Fr.e_mul]
  refine mem_I.2 ⟨fun i j => ?_, fun i j l => (key i j l).trans (hw.2 i j l)⟩
  rcases lt_trichotomy (pp i) (pp j) with l | l | l
  · exact (key i j l).trans (hw.1 i j)
  · obtain rfl := eq_iff_position_eq.2 l; rw [diag, norm_one]
  · rw [zero i j l, norm_zero]; exact zero_le_one
section rep
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V} (hs : Smooth π)
theorem diag_I {z : OddUnitaryAtPlace n v} (zK : z ∈ OddUnitaryIntegralSubgroup n v) (zd : (mat z).IsDiag) : z ∈ UnitaryIwahori n v :=
  mem_I.2 ⟨mem_oddUnitaryIntegralSubgroup_iff.1 zK, fun i j h => by
    rw [zd (fun e => by subst e; exact lt_irrefl _ h), norm_zero]; exact inv_nonneg.2 (residueCard_pos₃ v).le⟩
theorem mult (hμ : D μ) (hν : D ν) {y : V} (hy : y ∈ fx π (UnitaryIwahori n v)) :
    ej hs I_cpt (π (tU μ) (ej hs I_cpt (π (tU ν) y))) = ej hs I_cpt (π (tU (μ + ν)) y) := by
  rw [unitaryTorus_add, pi_mul]
  refine LocalHarmonicAnalysis.CasselmanShalikaSymplectic.master hs I_cpt (ej hs I_cpt ∘ₗ π (tU μ)) _ fun j hj => ?_
  obtain ⟨u, u1, u2, l, l1, l2, rfl⟩ := fact j hj
  rw [pi_mul, kn hs hμ u1 u2]
  obtain ⟨z, zK, zd, zr⟩ := low l l1 l2
  have c := conj_I hν (mul_mem (inv_mem (diag_I zK zd)) l1) zr
  have h3 : π (z⁻¹ * l) (π (tU ν) y) = π (tU ν) y := by
    rw [← pi_mul, show z⁻¹ * l * tU ν = tU ν * ((tU ν)⁻¹ * (z⁻¹ * l) * tU ν) by group, pi_mul, hy _ c]
  rw [show l = z * (z⁻¹ * l) by group, pi_mul, h3]
  exact average_unitaryTorus_apply_eq_of_bound hs (diag_bd zK zd _) _
end rep
end UnitaryBaseChange.IwahoriHeckeMultiplicative
