import Gln.Functoriality.SmallRank.Statements.FontaineMazur.ParallelEvenWeight
open scoped NumberField Matrix
open NumberField DworkFamily.St AutomorphyLifting.LiftingStatements
noncomputable section
namespace TotallyRealModularity.G.FontaineMazurStatements
def ImageContainsSL2 {p : ℕ} [Fact p.Prime] (F : Fld) (rb : AbsGaloisRat → GL (Fin 2) (ladicResidueField p)) : Prop := ∃ Y : GL (Fin 2) (ladicResidueField p),
  ∀ s : GL (Fin 2) (ladicResidueField p), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (ladicResidueField p))) → ∃ g ∈ Gal F, Y⁻¹ * rb g * Y = s
def FontaineMazurAnyResidueField : Prop := ∀ (p u : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] [IsTotallyReal F] (ι : Ql p ≃+* ℂ)
  (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), 24 < p → Odd u → ¬ p ∣ u → IsGeometricParallelWeight u F r → ImageContainsSL2 F (red r) → Modular u F ι (gen r)
end TotallyRealModularity.G.FontaineMazurStatements
