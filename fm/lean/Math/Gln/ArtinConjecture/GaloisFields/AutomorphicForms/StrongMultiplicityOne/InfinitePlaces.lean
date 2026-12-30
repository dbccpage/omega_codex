import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.MultiplicityOneWeights
set_option autoImplicit false
open Filter

namespace ArtinGaloisProofs.MultiplicityOneWeightsEq

theorem weights_eq_of_multiset_eq {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} (φ φ' : RamanujanSelberg.G K n → ℂ) (hpos : 0 < n)
    (hc : RamanujanSelberg.IsCuspForm φ) (hsph : ArtinGalois.Aut.Sph φ)
    (hS : ∀ᶠ w in Filter.cofinite, ∀ a, RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' a)
    (k k' : (K →+* ℂ) → Finset ℤ) (x x' : ℝ) (hx : x = 0) (hx' : x' = 0)
    (inf : ∀ σ, ∃ ψ : RamanujanSelberg.G K n → ℂ, RamanujanSelberg.IsCuspForm ψ ∧ (∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v ψ a) ∧
      RamanujanSelberg.HasInfinitesimalCharacter σ ψ ((k σ).val.map fun m : ℤ => (m : ℂ) - x))
    (inf' : ∀ σ, ∃ ψ : RamanujanSelberg.G K n → ℂ, RamanujanSelberg.IsCuspForm ψ ∧ (∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ' a → RamanujanSelberg.Sat v ψ a) ∧
      RamanujanSelberg.HasInfinitesimalCharacter σ ψ ((k' σ).val.map fun m : ℤ => (m : ℂ) - x'))
    (σ : K →+* ℂ) : k σ = k' σ := by
  subst hx hx'
  obtain ⟨ψ, hψ, hn, hI⟩ := inf σ
  obtain ⟨ψ', hψ', hn', hI'⟩ := inf' σ
  let f : RamanujanSelberg.Form K := ⟨n, hpos, φ, hc⟩
  let g : RamanujanSelberg.Form K := ⟨n, hpos, ψ, hψ⟩
  let g' : RamanujanSelberg.Form K := ⟨n, hpos, ψ', hψ'⟩
  have h1 : CuspFormTheorems.Same f g := by
    filter_upwards [hsph, hn] with v ⟨a, ha⟩ h
    exact ⟨a, ha, h a ha⟩
  have h2 : CuspFormTheorems.Same f g' := by
    filter_upwards [hsph, hn', hS] with v ⟨a, ha⟩ h h'
    exact ⟨a, ha, h a (h' a ha)⟩
  have e := CyclicBaseChange.inf_same (f := f) (g := g) (f' := g') h1 hI h2 hI'
  have inj : Function.Injective fun m : ℤ => (m : ℂ) - ((0 : ℝ) : ℂ) := by
    intro a b hab
    simpa using hab
  exact Finset.val_inj.1 (Multiset.map_injective inj e)

end ArtinGaloisProofs.MultiplicityOneWeightsEq

theorem ArtinGalois.StrongMultiplicityOneWeights.strongMultiplicityOne_weights_holds : ArtinGalois.StrongMultiplicityOneWeights.SMOInf := by
  unfold ArtinGalois.StrongMultiplicityOneWeights.SMOInf
  intro K _ n φ φ' hc _ hsph _ hS π π' hπ hπ' g
  obtain ⟨pos, cusp, odd, sph, k, inf, rfl⟩ := hπ
  obtain ⟨pos', cusp', odd', sph', k', inf', rfl⟩ := hπ'
  exact ArtinGaloisProofs.MultiplicityOneWeightsEq.weights_eq_of_multiset_eq φ φ' pos hc hsph hS k k' 0 0 rfl rfl inf inf' _
