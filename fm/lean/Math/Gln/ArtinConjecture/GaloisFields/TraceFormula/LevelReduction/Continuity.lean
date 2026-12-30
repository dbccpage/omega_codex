import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.ChangeOfVariables
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} {Q : QS G}

section Cont
variable {n r j : ℕ} (H : IsLevelReductionRange n r j) {α : Type} [TopologicalSpace α]

@[fun_prop] theorem continuous_rowBlockProduct {f : α → Fin r → Q.x.K} {g : α → Fin r × Fin (n - (j - 1) - 1) → Q.x.K}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => sV H (f a) (g a)) :=
  continuous_pi fun c => by unfold sV; exact continuous_finsetSum _ fun i _ => by fun_prop

@[fun_prop] theorem continuous_deltaCoordShear {f : α → Fin (n - j) → Q.x.K} {g : α → QL.TYd n r (j - 1) → Q.x.K}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => shY H (f a) (g a)) := by
  refine continuous_pi fun p => ?_
  unfold shY
  by_cases h : j - r ≤ p.1.2.val
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; fun_prop

@[fun_prop] theorem continuous_baseCoordMatrix {f : α → QL.TYk n r j → Q.x.K} (hf : Continuous f) :
    Continuous (fun a => YkM H (f a)) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  unfold YkM
  by_cases h : a.val < b.val
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; fun_prop

theorem oneAddBaseCoordUnit_val (yk : QL.TYk n r j → Q.x.K) : (uniM H yk).val = 1 + YkM H yk := rfl

@[fun_prop] theorem continuous_oneAddBaseCoordUnit_val {f : α → QL.TYk n r j → Q.x.K} (hf : Continuous f) :
    Continuous (fun a => (uniM H (f a)).val) := by
  simp only [oneAddBaseCoordUnit_val]; fun_prop

@[fun_prop] theorem continuous_secondRowVector {f g : α → Fin r → Q.x.K} {h : α → Fin (n - j) → Q.x.K} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous (fun a => y2F (Q := Q) (f a) (g a) (h a)) := by
  refine continuous_pi fun c => ?_
  unfold y2F
  by_cases h' : j + r - n ≤ c.val
  · simp only [h', dite_true]; fun_prop
  · simp only [h', dite_false]; fun_prop

@[fun_prop] theorem continuous_columnAbovePredRow {f : α → QL.TYd n r (j - 1) → Q.x.K} (hf : Continuous f) (i : Fin (j - 1 - r)) :
    Continuous (fun a => colY H (f a) i) := by unfold colY; fun_prop

theorem cont_f2 : Continuous (fun p : RowVectorPair Q n r j × (FixedSectionParams Q n r j × UpperBlockParams Q n r j) => f2 Q H p.1 p.2.1 p.2.2) := by
  unfold f2; fun_prop

theorem cont_f1 (g₂ : Q.x.G r) :
    Continuous (fun p : RowVectorPair Q n r j × ((UpperBlockParams Q n r j × FixedSectionParams Q n r j) × LowerBlockParams Q r j) => f1 Q H g₂ p.1 p.2.1 p.2.2) := by
  unfold f1; fun_prop

theorem continuous_blockSectionChange (g₂ : Q.x.G r) :
    Continuous (fun p : RowVectorPair Q n r j × BlockSectionParams Q n r j => core1 Q H g₂ p.1 p.2) := by
  unfold core1 f1 f2; fun_prop

theorem cont_f3 (a₁ g₂ : Q.x.G r) :
    Continuous (fun p : BlockSectionParams Q n r j × RowVectorPair Q n r j => f3 Q H a₁ g₂ p.1 p.2) := by
  unfold f3; fun_prop

end Cont
end ArtinGaloisProofs.StepLeftSideReduction
