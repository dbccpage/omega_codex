import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.AdjoiningFrobeniusRoot.AdjoinRoot
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.AdjoiningFrobeniusRoot.RootIndependence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem l7_root : ST.frobeniusRootAlgebra (p := p) := by
  intro C 𝒦 _ w₁ E X ρX hX hva P k hP hco h5
  have hd : 0 < P.natDegree := by rw [hP.2.1]; exact Nat.succ_pos _
  obtain ⟨Z, ι, θ, q, inj, fin⟩ :=
    ArtinAllFieldsProofs.IrreducibleScalarExtension.exists_quot X P hP.1 hd (h5 E le_rfl X ρX P k hX hva hP)
  have prod (x : X.Pt) (β : Fin C.N → PadicAlgCl p) (hβ : Roots 𝒦 (pt ρX x) β) :
      P.map x.f = ∏ i, (Polynomial.X - Polynomial.C ((p : PadicAlgCl p) ^ k * β i)) := by
    obtain ⟨α, hα, e⟩ := hP.2.2 x
    exact e.trans (ArtinAllFieldsProofs.IrreducibleScalarExtension.roots_unique 𝒦 hα hβ _)
  refine ⟨Z, ι, θ, q.map, inj, fin, q.root, ?_, prod, fun x β hβ i => q.pts x _ ?_⟩
  · exact q.geo hP.1 hX.geo fun E' X' j hj hN =>
      h5 E' hj.le X' _ (P.map j) k (hj.comp hX) (hj.va hN hva) (hj.frob hP)
  · rw [← Polynomial.eval_map, prod x β hβ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end ArtinAllFieldsProofs.CrystallinePath
