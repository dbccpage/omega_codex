import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.PadicAvatarQuotient
open ArtinSoluble ArtinSoluble.Z
open AutomorphicRepresentationsGL (Hecke)

theorem alg_div {K : IntermediateField ℚ Qb} [NumberField K] {η η' : Hecke K} {k k' : (K →+* ℂ) → ℤ}
    (h : LocalCoefficients.Alg η (-k)) (h' : LocalCoefficients.Alg η' (-k')) : LocalCoefficients.Alg (η.mul (η'.pow (-1))) (-(k - k')) := fun y r q => by
  show η.χ y * η'.χ y ^ (-1 : ℤ) = _
  rw [h y r q, h' y r q]
  simp [zpow_neg, zpow_sub, Finset.prod_inv_distrib, Finset.prod_mul_distrib]

theorem form_div {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {K L : IntermediateField ℚ Qb} [NumberField K] [NumberField L]
    (e : K = L) {η : Hecke K} {η' : Hecke L} {k : (K →+* ℂ) → ℤ} {k' : (L →+* ℂ) → ℤ} {χ ψ : GQ → ℂ_[p]}
    (h : LocalCoefficients.Alg η (-k)) (h' : LocalCoefficients.Alg η' (-k')) (a : IsPadicAvatar₂ ι η χ) (b : IsPadicAvatar₂ ι η' ψ) :
    ∃ γ : Form, γ.G = K.fixingSubgroup ∧ γ.IsPadicAvatar ι (χ / ψ) := by
  subst e
  refine ⟨Form.ofHecke (alg_div h h'), rfl, (Form.isHecke_ofHecke (alg_div h h')).isPadicAvatar_iff.2 ?_⟩
  have eq : χ / ψ = χ * ψ ^ (-1 : ℤ) := by rw [zpow_neg_one, div_eq_mul_inv]
  rw [eq]
  exact a.mul (b.zpow (-1))

end ArtinAllFieldsLemmas.PadicAvatarQuotient

theorem ArtinAllFieldsProofs.C.KatzMeasureRankOne.padicAvatarDiv_holds : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv
  intro _ p _ ι α β χ ψ e hα hβ
  obtain ⟨η, k, h, a⟩ := ArtinSoluble.Z.Form.IsPadicAvatar.exists_hecke hα
  obtain ⟨η', k', h', b⟩ := ArtinSoluble.Z.Form.IsPadicAvatar.exists_hecke hβ
  have eK : α.K = β.K := (InfiniteGalois.fixedField_fixingSubgroup α.K).symm.trans
    ((congrArg IntermediateField.fixedField e).trans (InfiniteGalois.fixedField_fixingSubgroup β.K))
  exact ArtinAllFieldsLemmas.PadicAvatarQuotient.form_div eK h.alg h'.alg a b
