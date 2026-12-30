import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Coefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.FiniteExtensionAutomorphisms

noncomputable section

namespace AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
theorem cyclotomicLayerDegree_holds : cyclotomicLayerDegree p := fun _ hm _ hζ => deg_lvl hm hζ

theorem exists_isPrimitiveRoot_prime_pow₃ (m : ℕ) : ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ (p ^ m) := by
  obtain ⟨a, ha⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ m)
  exact ⟨_, ha.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective⟩

theorem isCyclotomicExtension_cyclotomicLayer {m : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    IsCyclotomicExtension {p ^ m} (completedMaxUnramified p) (cyclotomicLayer p ζ) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  change IsCyclotomicExtension {p ^ m} (completedMaxUnramified p)
    (IntermediateField.adjoin (completedMaxUnramified p) {ζ}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (isIntegral_completedMaxUnramified_of_pow_eq_one (pow_pos hp.out.pos m) hζ.pow_eq_one).isAlgebraic]
  exact hζ.adjoin_isCyclotomicExtension (completedMaxUnramified p)

variable (p) in
theorem cyclotomicCharacterSurjectiveMod_of_galoisAut (galK : AbsoluteGrothendieck.PadicGaloisTowers.Gal.galoisAutInducedByInertia p) : cyclotomicCharacterSurjectiveMod p := by
  intro m u
  have hNZ : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, ZMod.val_injective _ ?_⟩
    have h1 := ZMod.val_lt (PadicInt.toZModPow 0 (inertiaCyclotomicChar p 1 : ℤ_[p]))
    have h2 := ZMod.val_lt (PadicInt.toZModPow 0 (u : ℤ_[p]))
    have h0 : p ^ 0 = 1 := pow_zero p
    omega
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_prime_pow₃ (p := p) m
  obtain ⟨hfd, hdeg⟩ := deg_lvl hm hζ
  have hcyc := isCyclotomicExtension_cyclotomicLayer hζ
  have hgal : IsGalois (completedMaxUnramified p) (cyclotomicLayer p ζ) := IsCyclotomicExtension.isGalois {p ^ m} _ _
  set ζL : cyclotomicLayer p ζ := ⟨ζ, IntermediateField.mem_adjoin_simple_self _ _⟩ with hζLdef
  have hζL : IsPrimitiveRoot ζL (p ^ m) := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  have hinj := hζL.autToPow_injective (completedMaxUnramified p)
  have hbij : Function.Bijective (hζL.autToPow (completedMaxUnramified p)) := by
    refine hinj.bijective_of_nat_card_le ?_
    rw [IsGalois.card_aut_eq_finrank, hdeg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  let v : (ZMod (p ^ m))ˣ := Units.map (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m)).toMonoidHom u
  obtain ⟨e, he⟩ := hbij.2 v
  obtain ⟨σ, hσ⟩ := galK (cyclotomicLayer p ζ) hfd hgal e
  refine ⟨σ, ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)⟩
  have hspec := hζL.autToPow_spec (completedMaxUnramified p) e
  rw [he] at hspec
  have h1 := hσ ζL
  rw [← hspec] at h1
  rw [← inertiaCyclotomicChar_cyc m ζ hζ.pow_eq_one σ]
  rw [h1]
  rfl

end AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂
