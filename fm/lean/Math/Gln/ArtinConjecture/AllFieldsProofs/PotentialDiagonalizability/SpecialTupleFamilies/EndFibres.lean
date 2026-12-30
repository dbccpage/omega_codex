import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Functoriality
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.PointData.DatumOfFamily
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RationalDatumEndFibres
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem fib (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) {lam : Sg E → Fin n → ℕ}
    {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : PadicHodge.Dom E A) (𝒜 : Matrix (Fin n) (Fin n) (Polynomial (IntegersTensorAinf E)))
    (δ : Dat lam S.o) (H : Subgroup (Γ p)) (hR : Rational B.𝒦 B.M ϖ δ H)
    (hd : IsDatOf (𝒜.map (PadicHodge.Mv.evX S.o S.s)) δ) (x : S.X) (c : ℕ) (hx : S.pt x S.s = c) :
    ∃ δ' : Dat lam (inc (S.le x)), Over (S.pt x) δ δ' ∧
      IsDatOf ((𝒜.map (Polynomial.evalRingHom (c : IntegersTensorAinf E))).map (toR (inc (S.le x)))) δ' ∧
      Rational B.𝒦 B.M ϖ δ' H := by
  have cx : Coef p (OE (S.fld x)) := (PadicHodge.nat.fin _ (S.fin x)).1
  obtain ⟨δ', o1, -⟩ := (PadicHodge.l5 PadicHodge.coord PadicHodge.max PadicHodge.drs PadicHodge.fs PadicHodge.nat PadicHodge.deRham_component_decomposition A E n lam S.o δ S.coef).map _ (S.pt x) _ cx (S.pt_o x)
  refine ⟨δ', o1, ?_, ((ratMap B ϖ δ).2.2 (S.pt x) δ' (S.pt_o x) o1).1 H hR⟩
  convert PadicHodge.Mv.datOf_map PadicHodge.ai PadicHodge.nat S.coef cx (S.pt x) (S.pt_o x) hd o1 using 1
  ext i j
  have := PadicHodge.Mv.coeffMap_evalAtCoeff S.o S.s (S.pt x) (c : IntegersTensorAinf E) (by rw [S.pt_o, hx]; simp) (𝒜 i j)
  rw [S.pt_o] at this
  exact this.symm

end ArtinAllFieldsProofs.RationalDatumEndFibres
