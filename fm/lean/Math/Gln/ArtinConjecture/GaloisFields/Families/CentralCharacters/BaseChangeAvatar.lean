import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacters.RankOne
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterAvatar
open ArtinGalois.Fam
open DworkFamily.St (Fld Rep)

theorem prod_pow (a : Multiset ℂ) (f : ℕ) : (a.map (· ^ f)).prod = a.prod ^ f := by
  induction a using Multiset.induction with
  | empty => simp
  | cons x s ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih, mul_pow]

theorem exists_centralCharacterAvatar_baseChange (hI : AutomorphicInputs) (B : Base) {K K' : Fld} [NumberField K] [NumberField K'] [IsTotallyComplex K] (hle : K ≤ K')
    {N : ℕ} (hN : 0 < N) {φ : RamanujanSelberg.G K N → ℂ} {φ' : RamanujanSelberg.G K' N → ℂ} (hbc : IsCuspidalBaseChange₃ φ φ')
    (hz : ∀ χ : RamanujanSelberg.G K 1 → ℂ, IsAlmostSphericalCuspForm χ → (∀ e P, HasEmbeddingParameter e φ P → HasEmbeddingParameter e χ {P.sum}) → ∀ e, HasEmbeddingParameter e χ {((0 : ℤ), (0 : ℂ))}) :
    ∃ ρ, IsCentralCharacterAvatar B φ' ρ := by
  obtain ⟨-, h2, h3, h4⟩ := hI.hecke
  obtain ⟨hc, hc', hs, hs', hsat⟩ := hbc
  obtain ⟨χ1, hχ1, -, hpE, hsa, -⟩ := h4 K N φ hN ⟨hc, hs⟩
  have hz1 := hz χ1 hχ1 hpE
  obtain ⟨χ2, hbc2, hpE2, -⟩ := h2 K K' hle χ1 hχ1
  have hχ2 : IsAlmostSphericalCuspForm χ2 := ⟨hbc2.2.1, hbc2.2.2.2.1⟩
  have : IsTotallyComplex K' := ArtinGaloisProofs.l1c.isTotallyComplex_of_le₁₀ hle
  obtain ⟨χ3, hχ3, hd3, -, hsa3, -⟩ := h4 K' N φ' hN ⟨hc', hs'⟩
  have hK : ∀ᶠ w' in cofinite, (∃ a, RamanujanSelberg.Sat (AutomorphicTensorProduct.und hle w') φ a) ∧
      ∀ a, SatAt (AutomorphicTensorProduct.und hle w') χ1 a → RamanujanSelberg.Sat (AutomorphicTensorProduct.und hle w') χ1 a :=
    pull (AutomorphicTensorProduct.und hle) (ArtinGaloisProofs.F8E_pol.fibre_fin hle) (hs.and (sat_of hI.smo one_pos hχ1))
  have key : ∀ᶠ w' in cofinite, ∀ a, RamanujanSelberg.Sat w' χ3 a ↔ RamanujanSelberg.Sat w' χ2 a := by
    filter_upwards [hK, hsat, hbc2.2.2.2.2, sat_of hI.smo one_pos hχ3] with w' ⟨⟨a, ha⟩, h1⟩ hw1 hw2 hw3
    obtain ⟨f, hf⟩ := ArtinGaloisProofs.F8T_form.exists_liesOverWithResidueDegree_below hle w'
    have e1 : RamanujanSelberg.Sat w' χ3 {(a.map (· ^ f)).prod} :=
      hw3 _ (hsa3 w' _ (satAt_of ⟨hc', hs'⟩ (hw1 _ f a hf ha)))
    have e2 := hw2 _ f _ hf (h1 _ (hsa _ a (satAt_of ⟨hc, hs⟩ ha)))
    rw [Multiset.map_singleton, ← prod_pow] at e2
    intro b
    constructor
    · intro hb
      rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hχ3.1.ne hb e1]
      exact e2
    · intro hb
      rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hχ2.1.ne hb e2]
      exact e1
  have hsp := sp_eq hχ3 hχ2 key
  have hz3 : ∀ e, HasEmbeddingParameter e χ3 {((0 : ℤ), (0 : ℂ))} := fun e => embeddingParameter_of_space_eq hsp.symm (hpE2 e _ (hz1 _))
  obtain ⟨ρ, -, hB⟩ := (h3 B K').2 χ3 hχ3.1 hχ3.2 hz3
  exact ⟨ρ, χ3, hχ3.1, hd3, hB⟩

end ArtinGaloisProofs.CentralCharacterAvatar
