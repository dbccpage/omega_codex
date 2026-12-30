import Gln.AnabelianGeometry.PadicSection.IntermediateStatements
import Gln.AnabelianGeometry.PadicSection.Index.HilbertTame
import Gln.AnabelianGeometry.PadicSection.Index.HilbertWild
import Gln.AnabelianGeometry.PadicSection.Index.Isotropy
import Gln.AnabelianGeometry.PadicSection.Index.Mattuck
import Gln.AnabelianGeometry.PadicSection.Index.Model
import Gln.AnabelianGeometry.PadicSection.Index.PeriodIndex
import Gln.AnabelianGeometry.PadicSection.Index.PowerClasses
import Gln.AnabelianGeometry.PadicSection.Index.Roquette
import Gln.AnabelianGeometry.PadicSection.Index.Section
import Gln.AnabelianGeometry.PadicSection.Index.Sylow
import Gln.AnabelianGeometry.PadicSection.Index.TateBound

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection
open Index AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (deg)

theorem Index.GaloisModel.exists_rationalDivisor {p : ℕ} [Fact p.Prime] {Y : Cv (PadicAlgCl p)}
    (M : GaloisModel Y) {n : ℕ} (hn : n.Prime) (h2 : n ≠ 2)
    (h : ∀ H hle hH r, (M.restrict H hle hH).IsUnobstructedMod (n ^ r)) :
    ∃ D ∈ M.rationalDivisors, ¬ (n : ℤ) ∣ deg D := by
  have hilbert : HilbertSymbolBound p n := by
    obtain rfl | hp := eq_or_ne n p
    · exact hilbertSymbolBound_self h2 powerClassBound
    · exact hilbertSymbolBound_of_ne hn hp
  obtain ⟨V⟩ := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.exists_place (k := PadicAlgCl p) (F := Y.F)
  obtain ⟨r, d, hd, hV⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Set.ncard_ne_zero_of_mem
    (Set.mem_range_self 1) (M.isLocallyConstant_actPlace V).range_finite) n hn.ne_one
  obtain ⟨H, hle, hH, hindex, hu⟩ := M.exists_isUnipotent hn r
  obtain ⟨e, he⟩ := exists_isWeilPairing Y
  let M' := M.restrict H hle hH
  obtain ⟨E, hdeg, hE⟩ := M'.exists_rationalClass hn he (M'.tateBound hn hilbert) M'.kummerIsotropic
    (M'.mattuckBound hn) hu (h H hle hH r) (D := M.closedPoint V)
    (fun γ => M.closedPoint_mem V (Subgroup.inclusion hle γ)) (d := d)
    (by rw [M.deg_closedPoint, hV, Nat.cast_mul])
  obtain ⟨D', hD', hnD'⟩ := M'.exists_rationalDivisor_of_class hn h2 hE
    (by rwa [hdeg, Int.natCast_dvd_natCast])
  obtain ⟨D, hD, hnorm⟩ := M.exists_norm hD'
  exact ⟨D, hD, hnorm ▸ (Nat.prime_iff_prime_int.1 hn).not_dvd_mul (mod_cast hindex) hnD'⟩

theorem lichtenbaumStep : RoquetteLichtenbaumConsequence := by
  intro p hp X S h2 hS hc
  obtain ⟨Y, M, j, hM⟩ := exists_isModelOf X
  obtain ⟨D, hD, hdeg⟩ := M.exists_rationalDivisor hp.out h2 fun H hle hH r => by
    obtain ⟨K, hK⟩ := hM.restrict H hle hH
    exact GaloisModel.isUnobstructedMod_of_saturated _ hp.out r fun _ =>
      hK.isUnobstructed_of_nsmul hS hc
  exact hM.indexPrimeTo hD hdeg

theorem stixStep : StixIndexTheorem := by
  intro p _ X l S hl h2 hp hS
  obtain ⟨Y, M, j, hM⟩ := exists_isModelOf X
  obtain ⟨D, hD, hdeg⟩ := M.exists_rationalDivisor hl h2 fun H hle hH r => by
    obtain ⟨K, hK⟩ := hM.restrict H hle hH
    exact GaloisModel.isUnobstructedMod_of_torsion _ hl hp r fun _ =>
      hK.isUnobstructed_of_isOfFinAddOrder hS
  exact hM.indexPrimeTo hD hdeg

end MainClauses.AnabelianReciprocity.PadicSection
