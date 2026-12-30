import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.PrimeDegreeTower
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.CyclicTowerPrimeRefinement
open DworkFamily.St (Fld Qb)
open ArtinGalois.Fam (L3a TorAll IsToralAt mkF)

inductive WChain (n : ℕ) (hn : 0 < n) (K : Fld) [NumberField K] (φ : RamanujanSelberg.G K n → ℂ) :
    ∀ (K' : Fld) [NumberField K'], (RamanujanSelberg.G K' n → ℂ) → Prop
  | refl : WChain n hn K φ K φ
  | tail {K1 K2 : Fld} [NumberField K1] [NumberField K2] {φ1 : RamanujanSelberg.G K1 n → ℂ} {φ2 : RamanujanSelberg.G K2 n → ℂ}
      (h : K1 ≤ K2) (h1 : RamanujanSelberg.IsCuspForm φ1) (h2 : RamanujanSelberg.IsCuspForm φ2)
      (hd : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
        FiniteDimensional K1 K2 ∧ IsGalois K1 K2 ∧ (Module.finrank K1 K2).Prime)
      (hbc : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
        ArtinGalois.Aut.WeakBC (mkF hn φ1 h1) ⟨1, fun _ => mkF hn φ2 h2, fun _ => 0⟩) :
      WChain n hn K φ K1 φ1 → WChain n hn K φ K2 φ2

theorem torAll_step (hL : L3a) (hS : LocalCorrespondence.LocalDataNonempty) {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h : K1 ≤ K2)
    {n : ℕ} (hn : 0 < n) {φ1 : RamanujanSelberg.G K1 n → ℂ} {φ2 : RamanujanSelberg.G K2 n → ℂ}
    (h1 : RamanujanSelberg.IsCuspForm φ1) (h2 : RamanujanSelberg.IsCuspForm φ2)
    (hd : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      FiniteDimensional K1 K2 ∧ IsGalois K1 K2 ∧ (Module.finrank K1 K2).Prime)
    (hbc : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      ArtinGalois.Aut.WeakBC (mkF hn φ1 h1) ⟨1, fun _ => mkF hn φ2 h2, fun _ => 0⟩)
    (ht : TorAll φ1) : TorAll φ2 := by
  let _ : Algebra K1 K2 := (IntermediateField.inclusion h).toRingHom.toAlgebra
  intro w
  obtain ⟨e, he⟩ := hS.2.2 K1 K2 w
  exact ((hL K1 K2 h n hn φ1 φ2 h1 h2 hd.1 hd.2.1 hd.2.2 hbc w e he).1.1 (ht _)).1

theorem torAll_chain (hL : L3a) (hS : LocalCorrespondence.LocalDataNonempty) {n : ℕ} {hn : 0 < n} {K K' : Fld} [NumberField K] [NumberField K']
    {φ : RamanujanSelberg.G K n → ℂ} {φ' : RamanujanSelberg.G K' n → ℂ} (hc : WChain n hn K φ K' φ') (ht : TorAll φ) : TorAll φ' := by
  induction hc with
  | refl => exact ht
  | tail h h1 h2 hd hbc _ ih => exact torAll_step hL hS h hn h1 h2 hd hbc ih

end ArtinGaloisProofs.CyclicTowerPrimeRefinement
