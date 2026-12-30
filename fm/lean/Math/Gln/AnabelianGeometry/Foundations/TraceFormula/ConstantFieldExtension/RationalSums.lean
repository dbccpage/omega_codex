import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part02
import Gln.AnabelianGeometry.Foundations.Assembly.BaseChange.Closure
import Gln.AnabelianGeometry.Foundations.TraceFormula.ConstantFieldExtension.FiniteFieldCriterion
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.SumClosureProperties
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Trace
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem rp_mul_geometric {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} (ok : IsAdmissibleCurveCoordinates C ka S) {s h} (H : IsFiniteSumOfTermsOnPoints C S 1 s h) {a g : HR.Qb} (ha : Cyc a) (hg : g ≠ 0) :
    IsFiniteSumOfTermsOnPoints C S 1 s fun n x => a * g ^ n * h n x := by
  simpa using (((rationalPointSumClosure_of_premise (finiteFieldCriterion_of_premises character_sum_closure_holds) ka K C S S 1 ok le_rfl ok.2.2.2.2.1 le_rfl).1 s h h).2.2 H).2 a (Units.mk0 g hg) ha

theorem rationalPointSum_finset_sum {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K} (ok : IsAdmissibleCurveCoordinates C ka S) {s} {h : ℕ → ℕ → (Fin s → ClosureCoordinateTuple C) → HR.Qb} (H : ∀ d, IsFiniteSumOfTermsOnPoints C S 1 s (h d)) (b : ℕ) :
    IsFiniteSumOfTermsOnPoints C S 1 s (∑ d ∈ Finset.range b, h d) := by
  have R := (rationalPointSumClosure_of_premise (finiteFieldCriterion_of_premises character_sum_closure_holds) ka K C S S 1 ok le_rfl ok.2.2.2.2.1 le_rfl).1 s
  induction b with
  | zero => exact (R 0 0).1
  | succ b ih => rw [Finset.sum_range_succ]; exact ((R _ _).2.2 ih).1 (H b)

theorem constantExtensionRationalSums_of_premises : E0 → PointsAreDegreeOnePlaces → C1 → C2 → BaseChangeSecondAuxiliaryStatement := by
  intro h0 pt c1 c2 ka K _ _ _ C _ S T ok hT k D r d s up dn hk hD hDT hl
  subst hDT
  obtain ⟨b, c, H1⟩ := c1 ka K HR.Qb k D r d (up ++ dn).length hD hk
  obtain ⟨h, rp, H2⟩ := c2 ka K C S D.T ok hT k D r s c up dn hD rfl hl
  have := ok.2.2.1
  have q : (Nat.card ka : HR.Qb) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨_, rp_mul_geometric ok rp (one_mem (Subring.closure _)) (inv_ne_zero (pow_ne_zero b q)), fun X ι N' Φ z V hX hP hz ⟨W', hW, tn⟩ ir => ?_⟩
  have p := fun i x => (((pt ka K C S D.T ok hT).2.2 X ι hX).2 _ (hz i).1).2 (V i) x (hz i).2
  have d1 : ∀ i, (V i).deg = 1 := fun i => by
    obtain ⟨x, hx, -⟩ := ((h0 ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 (V i)).1
    exact (p i x hx).1
  have lg : IsLegListOffPlaces X D r (lgs (up.map V) (dn.map V)) := ⟨by simp [dl, lgs, Function.comp_def, d1, ← hl, sub_eq_add_neg], fun a ha => by
    simp only [lgs, List.mem_append, List.mem_map] at ha
    rcases ha with ⟨_, ⟨i, -, rfl⟩, rfl⟩ | ⟨_, ⟨i, -, rfl⟩, rfl⟩ <;> exact ⟨by simp, fun x hx e => (p i x e).2.1 hx⟩⟩
  have e := H1 X N' _ _ Φ W' hX hP lg (fun W hW => by
    rw [← List.map_append] at hW
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hW
    exact d1 i) (by simp) hW tn ir
  beta_reduce
  rw [H2 X ι W' z V hX hz hW, ← e, card_constants_eq_card_pow hX, Nat.cast_pow, one_mul, inv_pow, pow_right_comm, inv_mul_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ q))]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
