import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.TrivialCoefficients
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Dimensions
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.AuxiliaryPrimes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicStepsUnramified
open ArtinSoluble ArtinAllFields ArtinAllFields.Gal DiscreteCohomology
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem corner {S : F.Lev} (hF : F.F1) (hS : S.L1) {ψ c : F.G → ZMod p} (hψ : ψ ∈ S.homs (ZMod p)) (hc : c ∈ S.homs (ZMod p))
    (h : ∀ w ∈ S, (∀ g : F.G, ↑g ∈ w.D → c g = 0) ∨ ∀ g : F.G, ↑g ∈ w.I → ψ g = 0 ∧ c g = 0) :
    ∃ l : F.G → ZMod p, Continuous l ∧ (∀ g ∈ inertiaOff F.G S.set, l g = 0) ∧
      ∀ g h : F.G, l (g * h) = l g + l h + ψ g * c h := by
  obtain ⟨⟨⟨U, sψ⟩, aψ⟩, iψ⟩ := mem_homs_iff_mem_Z1S.1 hψ
  obtain ⟨⟨⟨V, sc⟩, ac⟩, ic⟩ := mem_homs_iff_mem_Z1S.1 hc
  have aψ' : ∀ a b : F.G, ψ (a * b) = ψ a + ψ b := fun a b => by simpa using aψ a b trivial trivial
  have ac' : ∀ a b : F.G, c (a * b) = c a + c b := fun a b => by simpa using ac a b trivial trivial
  let C : F.K.toSubgroup → F.K.toSubgroup → ZMod p := fun a b => -(ψ a * c b)
  have hC : C ∈ Z2 (trivialModPRep F) ⊤ := by
    refine ⟨⟨U ⊓ V, fun a b u v _ _ _ _ hu hv => ?_⟩, fun a b d _ _ _ => ?_⟩
    · simp only [C, sψ a u trivial trivial hu.1, sc b v trivial trivial hv.2]
    · simp only [C, aψ', ac', Representation.trivial_apply]; ring
  have un : ∀ {H : Subgroup (𝔾 p)} {w : Place p}, (∀ g : F.G, ↑g ∈ w.I → ψ g = 0 ∧ c g = 0) → ArtinSoluble.Dual.Unram2 H w C :=
    fun hi a b j _ _ hj => ⟨by simp only [C, aψ', (hi j hj).1, add_zero], by simp only [C, ac', (hi j hj).2, add_zero]⟩
  have h1 : ∀ h' ∈ ArtinSoluble.Dual.Z1S (trivialModPRep F) S.set, (∀ w ∈ S.set, h' ∈ B1 (trivialModPRep F) w.D) → h' ∈ B1 (trivialModPRep F) ⊤ := fun h' hh hz => by
    obtain ⟨a, rfl⟩ := hS h' (mem_homs_iff_mem_Z1S.2 hh) fun w hw _ => b1_iff.1 (hz w hw)
    obtain ⟨w, hw⟩ := ArtinSoluble.Selmer.pPlaces_nonempty (p := p)
    obtain ⟨g, hg, hσ⟩ := hF w hw
    obtain rfl : a = 0 := (mul_eq_zero.1 (b1_iff.1 (hz w (S.isLevel.pPlaces_subset hw)) g hg)).resolve_right hσ
    exact b1_iff.2 fun g _ => by simp
  obtain ⟨u, su, hu, e⟩ := ArtinSoluble.Dual.hasse_level (E.complex.mono F.le) S.isLevel isDual_trivialModPRep (fun _ _ _ _ _ => rfl) h1 hC
    (fun w hw => un fun g hg => ⟨iψ w hw g hg, ic w hw g hg⟩) fun w hw => by
      rcases h w hw with h0 | h0
      · refine ⟨0, .const _ 0, fun a b _ hb => ?_⟩
        simp [C, h0 b hb]
      · exact ArtinSoluble.Dual.mem_B2_of_unram (isFin1 (F := F)).2 (isFin1 (F := F)).3 (fun _ _ _ => rfl) (Z2_anti le_top hC) (un h0)
  have e' : ∀ a b : F.G, u (a * b) = u a + u b + ψ a * c b := fun a b => by
    have := e a b
    simp only [C, Representation.trivial_apply] at this
    linear_combination this
  have u1 : u 1 = 0 := by
    have := e' 1 1
    have h0 : ψ 1 = 0 := by simpa using aψ' 1 1
    simpa [h0] using this
  refine ⟨u, (ArtinSoluble.Aux.AuxiliaryPrimeExistence₃.locConst su).continuous, fun g ⟨w, hw, hg⟩ => ?_, e'⟩
  have := hu w hw 1 g hg
  rwa [one_mul, u1] at this

end ArtinAllFieldsProofs.CyclicStepsUnramified
