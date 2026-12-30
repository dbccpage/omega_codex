import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LimitForms.FamilyToLimitForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LimitForms.LevelsHeckePolynomials
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TwistedEulerPolynomial
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.BaseChange
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace ArtinSoluble.L.Fix.LimitFormRealisation
open Filter Main.LayerFamilies Topology
open DworkFamily.St (Gal)
variable {J : ArtinGalois.Fam.Base} {B : Base J.p} {K K' : LimitField J.p} {D D' : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {𝔊' : ArtinGalois.Fam.Loci D' c}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ} {𝓕' : ArtinGalois.Fam.FamilyThroughAnchor 𝔊' φ'}

theorem descend {k : Subgroup GQ} (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois J.p g ∈ k) {U : Type} [Group U] (f : K.toSubgroup →* U) (h : ∀ g : K.toSubgroup, toAbsoluteGalois J.p g = 1 → f g = 1) :
    ∃ η : k →* U, (∀ (g : K.toSubgroup) m, η ⟨toAbsoluteGalois J.p g, m⟩ = f g) ∧ ∀ x, ∃ g : K.toSubgroup, η x = f g ∧ toAbsoluteGalois J.p g = x :=
  let i : k →* K.toSubgroup := .mk' (fun x => ⟨ofAbsGaloisRat J.p x, (hK _).2 (by simp)⟩) fun a b => Subtype.ext (map_mul (ofAbsGaloisRat J.p) a.1 b.1)
  ⟨f.comp i, fun g m => div_eq_one.1 ((map_div f _ _).symm.trans (h _ (by simp [i]))), fun x => ⟨i x, rfl, toAbsGaloisRat_ofAbsGaloisRat _⟩⟩

variable {X : Z.Family B.toZ K 𝓕.HeckeRingScalarExtension} {X' : Z.Family B.toZ K' 𝓕'.HeckeRingScalarExtension} (hX : X.IsClassicalPointFamily 𝓕)
include hX

variable {S : R.Setting J.p} {κ : ArtinGalois.ReciprocityTheoremAssembly.PadicCoefficientRing₂ J.p} {m : ℕ} {s : ArtinGalois.ReciprocityTheoremAssembly.WeightAlgebra κ m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c} {Y : ArtinGalois.ReciprocityTheoremAssembly.Fam S κ m} (l : ArtinGalois.ReciprocityTheoremAssembly.IsFam 𝓕 s Y)

theorem const_eq {b} (hs : ArtinGalois.ReciprocityTheoremAssembly.IsCoord c κ b s) (e : κ.O = ArtinGalois.Fam.Oof J c.Ep) {y} (hy : y ∈ X.pts) (o) :
    y.comp l.eW.toRingHom (algebraMap _ _ (Y.coefficientToHeckeAlgebra o)) = algebraMap ℂ_[J.p] _ (algebraMap _ ℂ_[J.p] o.1) := by
  obtain ⟨χ, x, _, ext, ap, -⟩ := hX.forms y hy
  exact ((congrArg y (l.algW _)).trans (ext.1 _)).trans (congrArg (ArtinGalois.Fam.cstQ J.p)
    ((congrArg x ((l.alg _).trans (congrArg _ (hs.1 o ⟨o, e ▸ o.2⟩ rfl)))).trans (ap.1.2.2.1 _)))

end ArtinSoluble.L.Fix.LimitFormRealisation
