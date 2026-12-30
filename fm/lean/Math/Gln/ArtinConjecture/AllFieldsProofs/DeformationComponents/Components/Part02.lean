import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Comparison
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Crystalline
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Ring
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.ArtinianLift
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.FormallySmooth
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Tower
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.PointExists
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Roots
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Smoothness
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.Algebraicity
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.TamePoints.Stability
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.TamePoints.Oddness
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.TamePoints.PointLift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem lemma5a : ST.lemma5a (p := p) := by
  intro C w 𝒦 _ h𝒦
  obtain ⟨k, P, j, hb⟩ := componentExistence_comparison 𝒦 inferInstance
  obtain ⟨h, hh⟩ := componentExistence_crystalline C w 𝒦 k P j inferInstance hb
  obtain ⟨E₀', hE₀', hA⟩ := kisinRingArtinianLifting C w 𝒦 k P j h inferInstance hb hh
  have := hE₀'
  by_cases hex : ∃ (E₂ : PField p) (X₂ : Dom E₂) (ρ₂ : 𝒦.fixingSubgroup → Mat (2 * C.b) X₂),
      IsComp 𝒦 (hodge C w) X₂ ρ₂ ∧ Nonempty X₂.Pt
  swap
  · refine ⟨E₀', inferInstance, fun E hE X ρ Q n hX hVa hQ => ?_⟩
    have hfdE : FiniteDimensional ℚ_[p] E := X.fd
    obtain ⟨π, hπ0, hπ, i, hi, hcj⟩ := l5a_tower C E inferInstance
    obtain ⟨hfd', hK0, hres, a, ha, haN, hai, β, hβ, hinj, hconj⟩ :=
      l5a_point C w 𝒦 h𝒦 E π i inferInstance hπ0 hπ hi hcj
    have := hfd'
    obtain ⟨x, -, -⟩ := hVa (RamifiedTowerField C π i) a hfd' hK0 hres ha haN hai β hβ
    exact (hex ⟨E, X, ρ, hX, ⟨x⟩⟩).elim
  obtain ⟨E₂, X₂, ρ₂, hX₂, ⟨x₂⟩⟩ := hex
  obtain ⟨E₀, hE₀, hR⟩ := componentExistence_ring C w 𝒦 k P j h inferInstance hb hh (toL (pt ρ₂ x₂)) (hX₂.crys x₂)
    (pt_liftQ 𝒦 ρ₂ hX₂.lift x₂)
  have := hE₀
  refine ⟨E₀ ⊔ E₀', inferInstance, fun E hE X ρ Q n hX hVa hQ => ?_⟩
  have hfdE : FiniteDimensional ℚ_[p] E := X.fd
  obtain ⟨kr⟩ := hR E (le_sup_left.trans hE) inferInstance
  have hS := smoothAtPointsOfFormallySmooth inferInstance kr (hA E (le_sup_right.trans hE) inferInstance kr)
  obtain ⟨π, hπ0, hπ, i, hi, hcj⟩ := l5a_tower C E inferInstance
  obtain ⟨hfd', hK0, hres, a, ha, haN, hai, β, hβ, hinj, hconj⟩ :=
    l5a_point C w 𝒦 h𝒦 E π i inferInstance hπ0 hπ hi hcj
  have := hfd'
  obtain ⟨x, ⟨L, hL, hxL⟩, hRx⟩ := hVa (RamifiedTowerField C π i) a hfd' hK0 hres ha haN hai β hβ
  have := hL.2.1
  have hstab := l5a_stab C w (E ⊔ RamifiedTowerField C π i) a (fun l => (le_sup_right : RamifiedTowerField C π i ≤ E ⊔ RamifiedTowerField C π i) (ha l).1) β hβ
    (resDeg 𝒦 / 2)
  have hconjL := l5a_odd (E ⊔ RamifiedTowerField C π i) L hL C.N ⟨C.b, rfl⟩ (fun l => β l ^ (resDeg 𝒦 / 2)) hinj hconj hstab
  obtain ⟨α, hα, hQα⟩ := hQ.2.2 x
  obtain ⟨σ, hσ⟩ := l5_roots 𝒦 (pt ρ x) α _ hα hRx
  have hσ' : ∀ l, β l ^ (resDeg 𝒦 / 2) = α (σ l) := hσ
  obtain ⟨d, ψ, hψ, hψc⟩ := l5_smooth C w 𝒦 kr hS X ρ hX x L inferInstance hxL
  refine l5a_alg X Q L x d (2 * C.b) ψ (fun l => (p : PadicAlgCl p) ^ n * β l ^ (resDeg 𝒦 / 2))
    hQ.1 hxL hψ hψc ?_ ?_ ?_
  · rw [hQα]
    simp only [hσ']
    exact (Equiv.prod_comp σ fun l => Polynomial.X - Polynomial.C ((p : PadicAlgCl p) ^ n * α l)).symm
  · intro l l' e
    exact hinj (mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) e)
  · intro l l'
    obtain ⟨τ, hτ, e⟩ := hconjL l l'
    exact ⟨τ, hτ, by simp only [map_mul, map_pow, map_natCast, e]⟩

end ArtinAllFieldsProofs.CrystallinePath
