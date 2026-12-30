import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedZpCharacter
open CharactersWithLocalConditions WeilDeligneTheory

set_option linter.unusedSectionVars false
variable {k : Fld} [NumberField k] {A : Type} [CommGroup A] [TopologicalSpace A] [T2Space A]
  [IsTopologicalGroup A]

def nu (F : Ab (Gal k) →* A) : IdeleGroup₄ k →* A := F.comp (globalArtinMap₂ k)

lemma nu_cont {F : Ab (Gal k) →* A} (hF : Continuous F) : Continuous (nu F) := by
  rw [nu, MonoidHom.coe_comp]; exact hF.comp (WeilDeligneTheory.F.globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).1

lemma mul_inv_mem_inertia_of_isFrob {P : Ideal Zb} {g1 g2 : G} (h1 : IsFrob k P g1) (h2 : IsFrob k P g2) :
    g1 * g2⁻¹ ∈ Ine P := by
  show ∀ x, _ ∈ P
  intro x
  have a := h1.2 (g2⁻¹ • x)
  have b := h2.2 (g2⁻¹ • x)
  rw [smul_inv_smul] at b
  have c := P.sub_mem a b
  rw [mul_smul]
  convert c using 1; ring

lemma nu_unit (F : Ab (Gal k) →* A)
    (hF : ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal k, (g : G) ∈ Ine P → F (toAb g) = 1)
    (v : HeightOneSpectrum (𝓞 k)) (b : (v.adicCompletion k)ˣ) (hb : Valued.v (b : v.adicCompletion k) = 1) :
    nu F (WeilDeligneTheory.F.atI v b) = 1 := by
  obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k v
  have hL := WeilDeligneTheory.F.phi_spec ClassFieldsTheory.classFieldTheory_of_reciprocity.lr ⟨k, inferInstance, v, P, hP, ho⟩
  obtain ⟨π, hπ⟩ := WeilDeligneTheory.F.ex_pi v
  have hb0 : WeilDeligneTheory.F.od b = 0 := WeilDeligneTheory.F.completion_ord_eq_iff.2 (by rw [neg_zero, WithZero.exp_zero]; exact hb)
  have hu1 : Valued.v ((π * b : (v.adicCompletion k)ˣ) : v.adicCompletion k) = WithZero.exp (-1) :=
    WeilDeligneTheory.F.completion_ord_eq_iff.1 (by rw [WeilDeligneTheory.F.completion_ord_mul, hπ, hb0, add_zero])
  have hu2 : Valued.v ((π : (v.adicCompletion k)ˣ) : v.adicCompletion k) = WithZero.exp (-1) :=
    WeilDeligneTheory.F.completion_ord_eq_iff.1 hπ
  obtain ⟨g1, e1⟩ := WeilDeligneTheory.F.toAb_surj (localArtinMap₂ ⟨k, inferInstance, v, P, hP, ho⟩ (π * b))
  obtain ⟨g2, e2⟩ := WeilDeligneTheory.F.toAb_surj (localArtinMap₂ ⟨k, inferInstance, v, P, hP, ho⟩ π)
  have f1 := hL.1 _ g1 hu1 e1
  have f2 := hL.1 _ g2 hu2 e2
  have e : localArtinMap₂ ⟨k, inferInstance, v, P, hP, ho⟩ b = toAb (g1 * g2⁻¹) := by
    have : b = (π * b) * π⁻¹ := by rw [mul_comm π b, mul_inv_cancel_right]
    rw [this, map_mul, map_inv, e1, e2]; rfl
  have key := (WeilDeligneTheory.F.globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1 v P hP ho b (WeilDeligneTheory.F.atI v b) (g1 * g2⁻¹)
    (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v b) e
  show F (globalArtinMap₂ k (WeilDeligneTheory.F.atI v b)) = 1
  rw [key]
  exact hF P hP _ (by simpa using mul_inv_mem_inertia_of_isFrob f1 f2)

end ArtinGaloisProofs.UnramifiedZpCharacter
