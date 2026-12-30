import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ResidueIndependence

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem grdDataExGlueC_count (hF : GaussFundamentalInequality) {k₁ L : Type} [Field k₁] [Field L]
    [Algebra k₁ L] {p : ℕ} {O : ValuationSubring k₁} {z : L} (hS : GrdSet (k₁ := k₁) p z)
    {ι : Type} [Fintype ι] (Wv : ι → ValuationSubring L) (hinj : Function.Injective Wv)
    (hG : ∀ i, GrdGauss O z (Wv i)) (Fb : ι → Type) [∀ i, Field (Fb i)]
    [∀ i, Algebra (IsLocalRing.ResidueField O) (Fb i)] (res : ∀ i, Wv i →+* Fb i)
    (hsurj : ∀ i, Function.Surjective (res i))
    (hker : ∀ i a, res i a = 0 ↔ (Wv i).valuation (a : L) < 1)
    (hc : ∀ i (c : k₁) (hc : c ∈ O) (h' : algebraMap k₁ L c ∈ Wv i),
      res i ⟨_, h'⟩ = algebraMap _ (Fb i) (IsLocalRing.residue O ⟨c, hc⟩))
    (hz : ∀ i, z ∈ Wv i) (m : ι → ℕ) (y : ∀ i, Fin (m i) → Fb i)
    (hy : ∀ i, LinearIndependent (IntermediateField.adjoin (IsLocalRing.ResidueField O)
      {res i ⟨z, hz i⟩}) (y i)) :
    ∑ i, m i ≤ Module.finrank (IntermediateField.adjoin k₁ {z}) L := by
  choose xW hxW using fun i j => hsurj i (y i j)
  exact hF k₁ L p O z hS ι Wv hinj hG m (fun i j => (xW i j : L)) (fun i j => (xW i j).2)
    (fun i P hPO hlt => grdDataExGlueB_ind (hG i) (hz i) (hc i) (hker i) (y i) (hy i) (xW i)
      (hxW i) P hPO hlt)

end G
end PadicSections
