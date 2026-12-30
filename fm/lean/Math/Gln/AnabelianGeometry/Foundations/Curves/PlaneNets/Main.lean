import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.BihomogeneousPrimeSlice
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.LinesInfinite
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.VanishingOnLines
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.LinearForm
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.Diagonal
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.Slices
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.Part01
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.PointTimesLine
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.SwapVariables

namespace PadicSections

theorem G.bihomogFormFactsDual_holds (k : Type) [Field k] [IsAlgClosed k] : G.BihomogFormFactsDual k where
  diag := G.bihomogDiagonalZerosInfinite_holds k
  sliceDualForm := G.sliceAssociatedDualForm_holds k
  sliceDualFormSwap := G.sliceAssociatedDualFormSwap_holds k
  line := G.primeFormLineFinite_holds k
  lineInf := G.linePointsInfinite_holds k
  lineAll := G.vanishOnPointProdLine_holds k
  lineAll' := G.vanishOnLineProdPoint_holds k
  caseA := G.componentOnLineProdLine_holds k
  caseB := G.componentOnLineProdPlane_holds k
  caseB' := G.componentOnPlaneProdLine_of_lineProdPlane k (G.componentOnLineProdPlane_holds k)

theorem lemmaN {k : Type} [Field k] [IsAlgClosed k] (N : VectorNetData k)
    (Si : (Fin 3 → k) → (Fin 3 → k) → Prop) (hdiag : ∀ s, s ≠ 0 → ¬ Si s s)
    (ha : ∀ x, G.IsBihomogClosedIn (fun s s' => N.RedX x s ∧ N.RedX x s') Si)
    (hb : ∀ x, G.IsBihomogClosedIn (fun s s' => N.RedX x s ∧ N.Red s') Si)
    (hb' : ∀ x, G.IsBihomogClosedIn (fun s s' => N.Red s ∧ N.RedX x s') Si)
    (H : MvPolynomial (Fin 3 ⊕ Fin 3) k) (hH : G.IsBihomogeneousForm H) (hirr : Irreducible H)
    (hnd : ¬ H ∣ MvPolynomial.rename Sum.inl N.De * MvPolynomial.rename Sum.inr N.De) :
    ¬ ∀ s s', N.Red s → N.Red s' → MvPolynomial.eval (Sum.elim s s') H = 0 → Si s s' :=
  no_prime_bihomog_on_reduced_pairs_dual (G.bihomogFormFactsDual_holds k) (G.homogeneousEvalSmul_holds k) N Si hdiag ha hb hb' H hH hirr hnd

end PadicSections
