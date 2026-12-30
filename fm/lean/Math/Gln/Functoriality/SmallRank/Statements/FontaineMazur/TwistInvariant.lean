import Gln.Functoriality.SmallRank.Statements.FontaineMazur.RegularHodgeTateWeights
open scoped NumberField Polynomial Matrix
open Polynomial NumberField IsDedekindDomain DworkFamily.St AutomorphyLifting.LiftingStatements
noncomputable section
namespace TotallyRealModularity.G.FontaineMazurStatements
variable {p : ℕ} [Fact p.Prime]
def Large (F : Fld) (rb : AbsGaloisRat → GL (Fin 2) (ladicResidueField p)) : Prop := ∃ Y : GL (Fin 2) (ladicResidueField p),
  ∀ s : GL (Fin 2) (ladicResidueField p), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (ladicResidueField p))) → ∃ g ∈ Gal F, Y⁻¹ * rb g * Y = s
def FontaineMazurGL2FiniteInertia : Prop := ∀ (p : ℕ) [Fact p.Prime] (w : ℤ) (μ : (Qb →+* Ql p) → Multiset ℤ) (F : Fld) [NumberField F]
  [IsTotallyReal F] (ι : Ql p ≃+* ℂ) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), 24 < p → IsGeometricOfWeights w μ F r → Large F (red r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) → IsModularOfWeight w μ F ι (gen r)
def FontaineMazurGL2AnyRamification : Prop := ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (w : ℤ) (μ : (Qb →+* Ql p) → Multiset ℤ) (F : Fld) [NumberField F]
  [IsTotallyReal F] (ι : Ql p ≃+* ℂ) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), C < p → IsGeometricOfWeights w μ F r → Large F (red r) →
  (∃ e : ℤ, Odd e ∧ ∃ g ∈ Gal F, ‖eps p g ^ e * (gen r g).val.det - 1‖ < 1 ∧
    ∀ m : ℕ, 0 < m → m ≤ 4 → ¬ ‖eps p g ^ m - 1‖ < 1) → IsModularOfWeight w μ F ι (gen r)
end TotallyRealModularity.G.FontaineMazurStatements
