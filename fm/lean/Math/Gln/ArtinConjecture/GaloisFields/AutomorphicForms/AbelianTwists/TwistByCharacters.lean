import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.AbelianCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.AbelianTwists.CharacterMultiplicities
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.AbelianParameterMultiplicities
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.FunctionalFamilySums (IsSumUpToMonodromy isSumUpToMonodromy_self exists_isSumUpToMonodromy_of_ofSum dc_tensor_of_dc functional_equation_of_dc sph exists_tensor_family₂ family_tensor_comm poly_tensor_family poly_form poly_sum fun_sum fun_ind isSum_single)
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]

theorem abel_of_one {x : LocalCorrespondence.LF} {n : ℕ} (h : n = 1) (V : WD x n) : Abel V := by
  subst h
  exact abel_one V

theorem ind_of_fIso {c c' : Fam K} {θ : Fam F} (h : IsLocallyIsomorphicFamily c c') (hi : Ind c θ) : Ind c' θ := by
  obtain ⟨⟨hre, hco⟩, hn, hiso⟩ := h
  obtain ⟨m, fin, re, co, dR, dC, unr⟩ := c
  obtain ⟨m', fin', re', co', dR', dC', unr'⟩ := c'
  dsimp only at hn hre hco hiso
  subst hn hre hco
  obtain ⟨h1, h2, h3⟩ := hi
  exact ⟨fun v ι _ w e he => ind_congr (fun i => hiso _) (h1 v ι w e he), h2, h3⟩

theorem fIso_of_ofForm₂ (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (ho : Ops) {f : RamanujanSelberg.Form F} {φ ψ : Fam F}
    (h : OfForm r f φ) (h' : OfForm r f ψ) : IsLocallyIsomorphicFamily φ ψ :=
  ((hM.comp a ε r hL F (single f) fun _ => sph h).2 φ (((ho.1 a ε r hL F F).2.2.2.2.2 f φ).2 h)).2.2.2 ψ
    (((ho.1 a ε r hL F F).2.2.2.2.2 f ψ).2 h')

theorem fun_twist (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (hT : ArtinGalois.InducedDatumApproximation.Tw) (ho : Ops) {σ : RamanujanSelberg.Form K} {φ : Fam K} {φ₀ θ η : Fam F}
    (hσ : OfForm r σ φ) (hi : Ind φ φ₀) {T : RamanujanSelberg.RealIsobaricSum F} (hT' : IsSum T) (hone : ∀ i, (T.f i).n = 1) (hθ : OfSum r T θ)
    (hη : IsTensorFamily₃ φ₀ θ η) : Functional ε r η := by
  have hs := ((ho.1 a ε r hL K K).2.2.2.2.2 σ φ).2 hσ
  have hφ : Poly φ := poly_form hL hM ho hσ
  have hf₀ : Functional ε r φ₀ := fun_ind hL hM ho (fun_sum hL hM ho (isSum_single (sph hσ)) hs) hφ hi
  have hp₀ : Poly φ₀ := ((ho.2.1 a ε r hL F K).1 φ φ₀ hi).2.2.1 hφ
  rintro ζ ⟨χ, c, hn, hc, ht⟩
  obtain ⟨ψ, hψ, hd⟩ := exists_isSumUpToMonodromy_of_ofSum hT' hθ
  obtain ⟨θc, hθc⟩ := exists_tensor_family₂ hL ho θ c
  have hassoc : IsTensorFamily₃ φ₀ θc ζ := (ho.2.2.1 F F).2.2.1 φ₀ θ c η θc ζ hη hθc ht
  choose κ hκ using fun p : Fin T.r × Unit => exists_tensor_family₂ hL ho (ψ p.1) c
  have hd' := dc_tensor_of_dc hθc hd (isSumUpToMonodromy_self c) hκ
  have hg : ∀ p, ∃ g : RamanujanSelberg.Form F, g.n = 1 ∧ OfForm r g (κ p) := fun p => by
    obtain ⟨g, hg, hgn, hae⟩ := (hT F).1 (T.f p.1) χ (hT'.2 _) (sph hc) hn
    exact ⟨g, hgn.trans (hone p.1), (hM.compTw a ε r hL F (T.f p.1) g (ψ p.1) (κ p) (hψ _) hg).2 χ c hn hc (hκ p) hae⟩
  choose g hgn hg using hg
  choose μ hμ using fun p : Unit × (Fin T.r × Unit) => exists_tensor_family₂ hL ho φ₀ (κ p.2)
  refine functional_equation_of_dc hL ho (poly_tensor_family hL ho hassoc hp₀ ?_) (dc_tensor_of_dc hassoc (isSumUpToMonodromy_self φ₀) hd' hμ) fun p =>
    ⟨poly_tensor_family hL ho (hμ p) hp₀ (poly_form hL hM ho (hg _)), hf₀ _ ⟨g p.2, κ p.2, hgn _, hg _, hμ p⟩⟩
  exact poly_tensor_family hL ho hθc (poly_sum hL hM ho hT' hθ) (poly_form hL hM ho hc)

end ArtinGaloisProofs.AbelianParameterMultiplicities
