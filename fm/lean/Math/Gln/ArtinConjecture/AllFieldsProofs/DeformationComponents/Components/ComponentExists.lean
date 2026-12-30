import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Comparison
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Crystalline
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Ring
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.ArtinianLift
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.FormallySmooth
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Geometric
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Domain
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Conjugation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem comp_exists : ST.comp_exists (p := p) := by
  intro C w 𝒦 _ V hV hL
  obtain ⟨k, P, j, hb⟩ := componentExistence_comparison 𝒦 inferInstance
  obtain ⟨h, hh⟩ := componentExistence_crystalline C w 𝒦 k P j inferInstance hb
  obtain ⟨E₀, hE₀, hR⟩ := componentExistence_ring C w 𝒦 k P j h inferInstance hb hh V hV hL
  obtain ⟨E₀', hE₀', hA⟩ := kisinRingArtinianLifting C w 𝒦 k P j h inferInstance hb hh
  have := hE₀
  have := hE₀'
  have hR' : ∀ E ≥ E₀ ⊔ E₀', FiniteDimensional ℚ_[p] E → Nonempty (KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E) :=
    fun E hE hfd => hR E (le_sup_left.trans hE) hfd
  have hS : ∀ E ≥ E₀ ⊔ E₀', FiniteDimensional ℚ_[p] E → ∀ kr : KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E, KSmooth kr :=
    fun E hE hfd kr => smoothAtPointsOfFormallySmooth hfd kr (hA E (le_sup_right.trans hE) hfd kr)
  obtain ⟨E₁, hE₁, hle, hgeo⟩ := componentExistence_geometric C w 𝒦 (E₀ ⊔ E₀') inferInstance hR' hS V hV hL
  refine ⟨E₁, hE₁, fun E hE hfd => ?_⟩
  obtain ⟨kr⟩ := hR' E (hle.trans hE) hfd
  obtain ⟨f, hf⟩ := kr.ofRep V hV hL
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime (f : kr.R →+* PadicAlgCl p)
  obtain ⟨𝔮, h𝔮, h𝔮f⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal kr.R)) (J := RingHom.ker f) bot_le
  obtain ⟨X, ρ, hX, hpts⟩ :=
    componentExistence_domain C w 𝒦 E hfd kr (hS E (hle.trans hE) hfd kr) 𝔮 h𝔮 (hgeo E hE hfd kr f hf 𝔮 h𝔮 h𝔮f)
  refine ⟨X, ρ, hX, fun W hW hc => ?_⟩
  obtain ⟨x, hx⟩ := hpts f h𝔮f
  exact componentExistence_conjugation C w 𝒦 hfd kr X ρ hX (fun s => (V s.1).val) W hW hL hc ⟨x, hx.trans (funext hf)⟩

end ArtinAllFieldsProofs.CrystallinePath
