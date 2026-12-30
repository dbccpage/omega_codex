import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.LinearIndependence
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.LatticeCocyclePullback
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LatticeCocycles.SurjectivityStatement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums GeometricLiftSelection LatticeFormBounds LatticeCocycleTransfer

namespace LatticeFormLinearCombination

theorem bar_of_sigma {K : Type} [Field K] {p l : ℕ} [Fact l.Prime] {X : Cv K} {L : Type} [Field L]
    [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)] {S : Set (HPlace (kF (K := K) p) L)}
    {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)} (hC : GeometricFunctionFieldClauses p l X L S rs) {g : X.G}
    {σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S} (hσ : ∀ t, rs g t = σ t) : g.1 ∈ HE.barPart (K := K) p X.G := by
  obtain ⟨_, hF, _, _, _, _, hco, _⟩ := hC
  refine ⟨g.2, fun x hx => ?_⟩
  have hm : x ∈ (algebraMap L (HE.Cl K)).fieldRange := by
    rw [hF]; exact Subfield.subset_closure (Or.inr hx)
  obtain ⟨y, rfl⟩ := hm
  have h1 := hco g (algebraMap L (twT (kF (K := K) p) L (HE.Cl K) l S) y)
  rw [hσ, σ.commutes] at h1
  exact h1.symm

theorem sum_latticeFormVector {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] (j : O →+* EllAdicAlgClosure l) {m : Type} [Fintype m]
    [DecidableEq m] (P : Matrix.GeneralLinearGroup m (EllAdicAlgClosure l)) {ι : Type} [Fintype ι] (c : ι → EllAdicAlgClosure l)
    (f : ι → Module.Dual O (m → O)) :
    ∑ i, c i • LatticeFormVector j P (f i) = P.val.mulVec (fun r => ∑ i, c i * j (f i (Pi.single r 1))) := by
  funext k
  simp only [LatticeFormVector, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end LatticeFormLinearCombination

end AffineCurveCorrespondences
end G
end PadicSections
