import Gln.Functoriality.Statements.PadicGroups.Segments.CompactCentralElement
import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.InvariantInnerProduct
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.JacquetModuleCentralElement
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL.Red
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
theorem glNil {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)}
    (g : ∀ i, (π i).Good) {κ : Fin n → ℤ} {t : GLv (Fin n) v} {z : ℂ} (gL : ∀ l, t ∈ weightLeviGL v l) (gK : t ∈ IntegralGLSubgroup v _)
    (gc : ∀ l ∈ weightLeviGL v κ, t * l = l * t)
    (H : ∀ (s : Equiv.Perm (Fin n)) m, (∀ a b, (β.levi m).val (s a) (s b) = t.val a b) → ∀ y, nT π m y = z • y) :
    ∃ N : ℕ, ∀ f, ((leviInducedRepresentation β.levi ((glD v _).U (mu β)) (nT π) t - z • 1) ^ N) f ∈
      cv (leviInducedRepresentation β.levi ((glD v _).U (mu β)) (nT π)) ((glD v _).U κ) := by
  have sm := smooth_nS (DM := BlockJacquetDatum v β) (ν := 0) (μ := mu β) (smooth_ten g)
  refine geoNil (lv β) sm (κ := κ) (g := t) (z := z) gL gK gc fun s m hs hm => H s m fun a b => ?_
  rw [hm]
  exact (lv (v := v) β).gt.w_conj' hs t a b
end AdmissibleField.JacquetModuleCentralElement
