import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MonomialFamilies.InductionAdditivity
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MonomialFamilies.MackeyDecomposition
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialTensorDual₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld)

section res
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem res_left {φ c : Fam F} {θ : Fam K} (h : Res φ θ) (hi : IsLocallyIsomorphicFamily φ c) : Res c θ := by
  obtain ⟨n, fin, re, co, d1, d2, hu⟩ := φ
  obtain ⟨n', fin', re', co', d1', d2', hu'⟩ := θ
  obtain ⟨m, g, gre, gco, e1, e2, gu⟩ := c
  obtain ⟨⟨hre, hco⟩, h₁, hiso⟩ := hi
  obtain ⟨h₀, hr1, hr2, hr3, hr4⟩ := h
  dsimp only at h₀ h₁ hre hco hiso hr1 hr2 hr3 hr4
  subst h₁
  subst h₀
  subst hre
  subst hco
  refine ⟨rfl, fun w e he => ?_, hr2, hr3, hr4⟩
  obtain ⟨X, hX1, hX2⟩ := hr1 w e he
  obtain ⟨Y, hY1, hY2⟩ := hiso (w.under (𝓞 F))
  have cj : ∀ G M : Matrix (Fin n) (Fin n) ℂ, G * Y.val = Y.val * M → (Y⁻¹).val * G = M * (Y⁻¹).val := fun G M h => by
    calc (Y⁻¹).val * G = (Y⁻¹).val * (G * Y.val) * (Y⁻¹).val := by simp [mul_assoc]
      _ = M * (Y⁻¹).val := by rw [h]; simp [← mul_assoc]
  refine ⟨X * Y⁻¹, ?_, fun w' u hu => ?_⟩
  · rw [Units.val_mul, ← mul_assoc, hX1, mul_assoc, ← cj _ _ hY1, mul_assoc]
  · rw [Units.val_mul, ← mul_assoc, hX2 w' u hu, mul_assoc, ← cj _ _ (hY2 u), mul_assoc]

end res

def MonomialValueSubmonoid (r : LocalCorrespondence.Rec) (F : Fld) [NumberField F] : AddSubmonoid (Val F) :=
  AddSubmonoid.closure {x | ∃ θ : Fam F, Monomial r θ ∧ val θ = x}

section form
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : Main) (hB : Base) (hO : Ops)
include hL hM hB hO

theorem res_form {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {χ : RamanujanSelberg.Form F} {c : Fam F} {ρ : Fam K} (hn : χ.n = 1) (hc : OfForm r χ c) (hr : Res c ρ) :
    ∃ g : RamanujanSelberg.Form K, g.n = 1 ∧ OfForm r g ρ := by
  obtain ⟨E1, -, E3, -, E5, E6⟩ := hO.1 a ε r hL F K
  obtain ⟨-, -, K3, -, -, K6⟩ := hO.1 a ε r hL K K
  have hs : Sph χ.φ := by
    obtain ⟨-, π, ψ, ⟨-, -, hp⟩, -⟩ := hc
    exact hp.mono fun v ⟨s, hs, _⟩ => ⟨s, hs⟩
  obtain ⟨g, hg⟩ := hM.norm F K χ hn hs
  obtain ⟨φ, θ, hφ, hθ, hgθ⟩ := hg.2 a ε r hL
  have hiso : IsLocallyIsomorphicFamily φ c :=
    (((hM.comp a ε r hL F (single χ) (fun _ => hs)).2 φ ((E6 χ φ).2 hφ)).2.2.2 c ((E6 χ c).2 hc))
  have hρ : IsLocallyIsomorphicFamily θ ρ := (E5 c θ ρ (res_left hθ hiso)).1 hr
  have hgρ : OfForm r g ρ := (K6 g ρ).1 (((K3 θ ρ θ θ).2.2 hρ).2.2.2 _ hgθ)
  refine ⟨g, ?_, hgρ⟩
  obtain ⟨h1, -⟩ := hgρ
  obtain ⟨h2, -⟩ := hc
  obtain ⟨h3, -⟩ := hr
  omega

theorem exists_rank_one_form_of_tensor {K : Type} [Field K] [NumberField K] {χ χ' : RamanujanSelberg.Form K} {c c' η : Fam K} (hn : χ.n = 1)
    (hn' : χ'.n = 1) (hc : OfForm r χ c) (hc' : OfForm r χ' c') (h : IsTensorFamily₃ c c' η) :
    ∃ g : RamanujanSelberg.Form K, g.n = 1 ∧ OfForm r g η := by
  have sph : ∀ {f : RamanujanSelberg.Form K} {φ : Fam K}, OfForm r f φ → Sph f.φ := fun h => by
    obtain ⟨-, π, ψ, ⟨-, -, hp⟩, -⟩ := h
    exact hp.mono fun v ⟨s, hs, _⟩ => ⟨s, hs⟩
  obtain ⟨g, hg, hgn, hga⟩ := (hB.tw K).1 χ χ' (sph hc) (sph hc') hn'
  exact ⟨g, hgn.trans hn, (hM.compTw a ε r hL K χ g c η hc hg).2 χ' c' hn' hc' h hga⟩

variable {F : Fld} [NumberField F]

theorem monomial_dual {θ η : Fam F} (hθ : Monomial r θ) (h : Dual θ η) : Monomial r η := by
  obtain ⟨E, hE, h₀, χ, c, hn, hc, hi⟩ := hθ
  letI := ArtinGalois.Top.alg h₀
  obtain ⟨-, π, ψ, ⟨-, -, hp⟩, -⟩ := id hc
  obtain ⟨g, hg, hgn, hga⟩ := (hB.tw E).2.1 χ (hp.mono fun v ⟨s, hs, _⟩ => ⟨s, hs⟩)
  obtain ⟨c', hc'⟩ := ((hO.1 a ε r hL E E).1 c c).2.1
  exact ⟨E, hE, h₀, g, c', hgn.trans hn, (hM.compTw a ε r hL E χ g c c' hc hg).1 hc' hga,
    ((hO.2.2.2.2 a ε r hL F E).2.2.1 θ η c c' h hc').1 hi⟩

theorem val_mem_MP_of_monomial_tensor (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hA : ArtinGalois.EL.WDa) (hC : ArtinGalois.EL.WDc) (hMF : MackeyF) {θ Θ η : Fam F}
    (hθ : Monomial r θ) (hΘ : Monomial r Θ) (h : IsTensorFamily₃ θ Θ η) : val η ∈ MonomialValueSubmonoid r F := by
  obtain ⟨E, hE, h₀, χ, c, hn, hc, hi⟩ := hθ
  obtain ⟨E', hE', h₀', χ', c', hn', hc', hi'⟩ := hΘ
  letI := ArtinGalois.Top.alg h₀
  letI := ArtinGalois.Top.alg h₀'
  obtain ⟨d, hd⟩ := dec_embed h₀' h₀
  obtain ⟨E1, E2, E3, E4, -, -⟩ := hO.1 a ε r hL F E
  obtain ⟨ψ, hψ⟩ := (E1 Θ Θ).2.2.2.2
  have mk : ∀ i, letI := d.nf i; ∃ (hi : E ≤ d.M i), letI := ArtinGalois.Top.alg hi; letI := d.a₁ i
      ∃ (ρ : Fam (d.M i)) (θi : Fam E) (σ : Fam (d.M i)) (ξ : Fam (d.M i)) (ζ : Fam E) (ω : Fam F),
        Res c' ρ ∧ Ind ρ θi ∧ Res c σ ∧ IsTensorFamily₃ σ ρ ξ ∧ IsTensorFamily₃ c θi ζ ∧ Ind ξ ζ ∧ Ind ζ ω ∧ Monomial r ω := by
    intro i
    letI := d.nf i
    obtain ⟨hi', ha⟩ := hd i
    letI := d.a₁ i
    obtain ⟨ρ, hρ⟩ := ((hO.1 a ε r hL E' (d.M i)).1 c' c').2.2.2.2
    letI := ArtinGalois.Top.alg hi'
    letI := ArtinGalois.Top.alg (h₀.trans hi')
    haveI : IsScalarTower F E (d.M i) := IsScalarTower.of_algebraMap_eq fun x => rfl
    obtain ⟨O1, O2, -⟩ := hO.1 a ε r hL E (d.M i)
    obtain ⟨θi, hθi⟩ := O2 ρ
    obtain ⟨σ, hσ⟩ := (O1 c c).2.2.2.2
    obtain ⟨ξ, hξ⟩ := ((hO.1 a ε r hL (d.M i) (d.M i)).1 σ ρ).1
    obtain ⟨ζ, hζ⟩ := (O1 c θi).1
    have hξζ : Ind ξ ζ := (hO.2.2.1 E (d.M i)).1 _ _ _ _ _ _ hσ hξ hθi hζ
    obtain ⟨ω, hω⟩ := E2 ζ
    have hξω : Ind ξ ω := ((hO.2.2.1 F E).2.2.2.2 (d.M i) ω ζ ξ).2 hξζ hω
    obtain ⟨g, hgn, hg⟩ := res_form hL hM hB hO hn hc hσ
    obtain ⟨g', hgn', hg'⟩ := res_form hL hM hB hO hn' hc' hρ
    obtain ⟨g'', hn'', hg''⟩ := exists_rank_one_form_of_tensor hL hM hB hO hgn hgn' hg hg' hξ
    exact ⟨hi', ρ, θi, σ, ξ, ζ, ω, hρ, hθi, hσ, hξ, hζ, hξζ, hω, d.M i, d.nf i, h₀.trans hi', g'', ξ, hn'', hg'', hξω⟩
  choose hM' ρ θi σ ξ ζ ω hρ hθi hσ hξ hζ hξζ hω hmono using mk
  have hsum : SumEq (fun _ : Unit => ψ) θi := by
    refine hMF F E' E d c' Θ ψ θi hi' hψ fun i => ?_
    obtain ⟨hi'', ha⟩ := hd i
    rw [ha]
    exact ⟨ρ i, hρ i, hθi i⟩
  obtain ⟨ξ', hξ'⟩ := ((hO.1 a ε r hL E E).1 ψ c).1
  have hcom : ∀ {φ ψ η : Fam F}, IsTensorFamily₃ φ ψ η → IsTensorFamily₃ ψ φ η := fun {φ ψ η} t => ((E3 φ ψ η η).1 t).2
  have hind : Ind ξ' η := (hO.2.2.1 F E).1 _ _ _ _ _ _ hψ hξ' hi (hcom h)
  have hξc : IsTensorFamily₃ c ψ ξ' := (((hO.1 a ε r hL E E).2.2.1 ψ c ξ' ξ').1 hξ').2
  have hs : SumEq (fun _ : Fin 1 => ξ') ζ := by
    rw [sumEq_iff] at hsum ⊢
    simp only [Finset.univ_unique, Finset.sum_singleton] at hsum ⊢
    rw [val_tensor_eq_valueMul hR hξc, hsum, valueMul_sum]
    exact Finset.sum_congr rfl fun i _ => (val_tensor_eq_valueMul hR (hζ i)).symm
  have hfin := ind_sumEq hA hC hM.llc.2.1 (fun φ => (E1 φ φ).2.2.2.2) (fun _ : Fin 1 => ξ') ζ (fun _ => η) ω
    (fun _ => hind) hω hs
  rw [sumEq_iff, Fin.sum_univ_one] at hfin
  rw [hfin]
  exact sum_mem fun i _ => AddSubmonoid.subset_closure ⟨ω i, hmono i, rfl⟩

end form
end ArtinGaloisProofs.MonomialTensorDual₂
