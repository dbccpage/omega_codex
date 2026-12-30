import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.RepresentationOfForm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaSpectralDecomposition.Statement
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open NumberField DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW

section sp
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

theorem gen_mem {f ψ : RamanujanSelberg.G F N → ℂ} (hf : ArtinGalois.Aut.Sph f) (hψ : RamanujanSelberg.IsCuspForm ψ)
    (h : ∀ᶠ u : RamanujanSelberg.Pl F in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u f a → RamanujanSelberg.Sat u ψ a) : ψ ∈ ArtinGalois.Aut.SatakeSpan f :=
  Submodule.subset_span ⟨hf, hψ, h⟩

theorem rightTranslate_mem_formSpace (hT : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate) {f : RamanujanSelberg.G F N → ℂ} (hf : ArtinGalois.Aut.Sph f) {ψ : RamanujanSelberg.G F N → ℂ}
    (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan f) (h : RamanujanSelberg.G F N) : (fun x => ψ (x * h)) ∈ ArtinGalois.Aut.SatakeSpan f := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨-, hxc, hxs⟩ := hx
    have hsx : ArtinGalois.Aut.Sph x := by
      filter_upwards [hf, hxs] with u hu hu'
      obtain ⟨a, ha⟩ := hu
      exact ⟨a, hu' a ha⟩
    have h1 := hT F N x h hsx hxc
    refine Submodule.span_mono ?_ h1
    rintro ρ ⟨-, hρc, hρs⟩
    refine ⟨hf, hρc, ?_⟩
    filter_upwards [hxs, hρs] with u h1 h2
    exact fun a ha => h2 a (h1 a ha)
  | zero => exact (ArtinGalois.Aut.SatakeSpan f).zero_mem
  | add x y _ _ hx hy => exact (ArtinGalois.Aut.SatakeSpan f).add_mem hx hy
  | smul c x _ hx => exact (ArtinGalois.Aut.SatakeSpan f).smul_mem c hx
end sp

section mem
variable {k : Fld} [NumberField k] [IsCMField k]

theorem mem_form {Tw : Tower2 k} {n : ℕ} (hN : Tw.N = 2 * n + 1) {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) :
    ∃ f : RamanujanSelberg.G k (2 * n + 1) → ℂ, ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces.IsFormOfMember τ f ∧ f ≠ 0 ∧ ArtinGalois.Aut.Sph f ∧
      ∀ w (hw : w ∉ Tw.S), RamanujanSelberg.Sat w f (τ.1 ⟨w, hw⟩) := by
  have ht : τ.1 ∈ Tw.Floor i.1 := ArtinGaloisProofs.ThetaSpectralExpansion.floor_of Tw i τ
  obtain ⟨⟨n', pos, φ, cusp⟩, hm⟩ := ht
  have e : n' = 2 * n + 1 := hm.1.1.trans hN
  subst e
  exact ⟨φ, ⟨cusp, hm⟩, cusp.ne, hm.1.2.2.1, fun w hw => hm.2.2.1 ⟨w, hw⟩⟩

theorem mem_formSpace_of_member_satake {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) {f φ : RamanujanSelberg.G k (2 * n + 1) → ℂ}
    (hf0 : f ≠ 0) (hfs : ArtinGalois.Aut.Sph f) (hfsat : ∀ w (hw : w ∉ Tw.S), RamanujanSelberg.Sat w f (τ.1 ⟨w, hw⟩))
    (hc : RamanujanSelberg.IsCuspForm φ) (hsat : ∀ w (hw : w ∉ Tw.S), RamanujanSelberg.Sat w φ (τ.1 ⟨w, hw⟩)) : φ ∈ ArtinGalois.Aut.SatakeSpan f := by
  refine gen_mem hfs hc ?_
  have hcof : ∀ᶠ u : RamanujanSelberg.Pl k in Filter.cofinite, u ∉ Tw.S :=
    (Tw.S.finite_toSet).compl_mem_cofinite
  filter_upwards [hcof] with u hu
  intro a ha
  rw [ArtinGaloisProofs.FormLocalComponentsFinite.sat_unique hf0 ha (hfsat u hu)]
  exact hsat u hu
end mem

end ArtinGaloisProofs.HeckeSpectralProjection
