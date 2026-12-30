import Gln.Functoriality.Statements.Statements.LanglandsQuotients.InfinitePlaces
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.InducedExponents
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
open Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule
namespace StripReordering
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open LocalHarmonicAnalysis.Lr (IsQuasiCharacter₂ pr)

def ends (a : SymmetricPowerDeduction.RI × ℝ) : Multiset ℂ := match a.1 with
  | .inl c => {(a.2 : ℂ) + c.2 * Complex.I}
  | .inr c => {(a.2 : ℂ) + c.2 * Complex.I + ((c.1 : ℕ) : ℂ) / 2, (a.2 : ℂ) + c.2 * Complex.I - ((c.1 : ℕ) : ℂ) / 2}

theorem infinitesimalCharacter_eq_bind_ends (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : pz (restrictRealParameterToComplex φ) = φ.bind ends := by
  unfold pz restrictRealParameterToComplex
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨c | c, x⟩
  · simp [ends]
  · simp [ends, Multiset.insert_eq_cons, sub_eq_add_neg, neg_div]

theorem ends_re (b : SymmetricPowerDeduction.RI × ℝ) : ((ends b).map Complex.re).sum = (b.1.dim : ℝ) * b.2 := by
  rcases b with ⟨c | c, x⟩
  · simp [ends, SymmetricPowerDeduction.RI.dim]
  · simp [ends, SymmetricPowerDeduction.RI.dim, Multiset.insert_eq_cons]; ring

theorem bind_re (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : ((φ.bind ends).map Complex.re).sum =
    (φ.map fun b => (b.1.dim : ℝ) * b.2).sum := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp only [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ih, ends_re, Multiset.map_cons, Multiset.sum_cons]

theorem sum_blk {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (h : Card β a) :
    ∑ x, (a (β.blk x)).2 = ((pz (restrictRealParameterToComplex (Finset.univ.val.map a))).map Complex.re).sum := by
  rw [infinitesimalCharacter_eq_bind_ends, bind_re, Multiset.map_map, ← Fintype.sum_fiberwise β.blk]
  show _ = ∑ i, _
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ x : β.B i, (a (β.blk x.1)).2 = (a i).2 := fun x => by rw [x.2]
  simp only [Function.comp, Finset.sum_congr rfl fun x _ => e x, Finset.sum_const, Finset.card_univ, h i, nsmul_eq_mul]

end StripReordering
end InducedModule
