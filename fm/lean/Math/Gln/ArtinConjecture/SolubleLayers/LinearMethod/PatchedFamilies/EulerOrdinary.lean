import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.EulerPolynomialDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.ScalarOperators
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinarySummand
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.OrdinaryEigenvalue
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.HeckePolynomials
import Gln.ArtinConjecture.GaloisFields.Families.BlockPolynomials.Main
namespace ArtinSoluble.L.PatchedFamilies
open Filter Topology Polynomial Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {v : QPlace}

set_option synthInstance.maxHeartbeats 200000
namespace OrdinaryEulerFactors

theorem coeff_inv {a : Multiset ℂ} (h : 0 ∉ a) {i} (le : i ≤ a.card) :
    (Z.ofRoots (a.map (·⁻¹))).coeff i = (Z.ofRoots a).coeff (a.card - i) / (Z.ofRoots a).coeff a.card := by
  classical
  have e (f : ℂ → ℂ) : ∏ x : a, (1 - C (f x) * X) = Z.ofRoots (a.map f) := by
    rw [Z.ofRoots, Multiset.map_map, ← Multiset.map_univ a]; rfl
  have k := ArtinGaloisProofs.F8_blocks.coeff_prod_inv_mul_coeff_card (fun x : a => (x : ℂ)) .univ fun x _ z => h (z ▸ Multiset.coe_mem)
  rw [e (·⁻¹), e (·), Multiset.map_id', Finset.card_univ, Multiset.card_coe] at k
  refine eq_div_of_mul_eq (right_ne_zero_of_mul ((k a.card).trans_ne ?_)) ((k i).trans (if_pos le))
  simp [Fam.Tr.coeff_roots, Multiset.esymm]

theorem exists_scalars (hF : Main.FamilyTheorems) : ∃ θ : ℤ_[J.p] →+* G.fam.TT, Function.Injective θ ∧ ∀ χ x π, HasAppr G χ x π → ∀ a, x (θ a) = algebraMap ℚ_[J.p] _ a := by
  let o : ℤ_[J.p] →+* c.O := ((algebraMap ℚ_[J.p] (PadicAlgCl J.p)).comp PadicInt.Coe.ringHom).codRestrict _ fun a =>
    ⟨c.Ep.algebraMap_mem _, (norm_algebraMap' (PadicAlgCl J.p) a.1).trans_le a.2⟩
  have ev {χ x} (h : G.fam.Cl χ x) (a) : x (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) _ (algebraMap c.O _ (o a))) = algebraMap ℚ_[J.p] _ a := h.2.2.1 _
  obtain ⟨_, -, -, -, -, de⟩ := hF.f8_0 _ _ _ _ _ G.fam
  obtain ⟨_, ⟨χ, x, h, -⟩, -⟩ := not_forall₂.1 (mt (de 1) one_ne_zero)
  exact ⟨(algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) _).comp ((algebraMap c.O _).comp o),
    fun a b e => Subtype.ext (RingHom.injective _ ((ev h a).symm.trans ((congrArg x e).trans (ev h b)))), fun _ _ _ ⟨_, h, _⟩ => ev h.1⟩

end OrdinaryEulerFactors

end ArtinSoluble.L.PatchedFamilies
