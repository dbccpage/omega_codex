import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.SUnitPowers
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.HomToZMod
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.GrunwaldWang.PowerIndex
set_option autoImplicit false
noncomputable section
open scoped NumberField Topology Classical

namespace ArtinGaloisProofs.GrunwaldWangCharacter
open IsDedekindDomain WeilDeligneTheory ArtinGaloisProofs.GrunwaldWangClassField

section Local
variable {k : Type} [Field k] [NumberField k]

theorem exists_unit_not_pow {p : ℕ} (hp : p.Prime) (u : HeightOneSpectrum (𝓞 k))
    {ζ : u.adicCompletion k} (hζ : IsPrimitiveRoot ζ p) (hmv : Valued.v ((p : ℕ) : u.adicCompletion k) = 1) :
    ∃ t : (u.adicCompletion k)ˣ, Valued.v (t : u.adicCompletion k) = 1 ∧ t ∉ CompletionPowers u p := by
  by_contra hcon
  push Not at hcon
  have hidx := index_completionPowers u hp.pos hζ hmv
  obtain ⟨π, hπ⟩ := F.ex_pi u
  let f : Fin p → (u.adicCompletion k)ˣ ⧸ CompletionPowers u p := fun j => ((π ^ (j : ℕ) : (u.adicCompletion k)ˣ) : _ ⧸ _)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    set r := F.od a with hr
    have hs0 : 0 ≤ r % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
    have hs1 : r % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp.pos)
    refine ⟨⟨(r % (p : ℤ)).toNat, by omega⟩, ?_⟩
    show (QuotientGroup.mk (π ^ (r % (p : ℤ)).toNat) : (u.adicCompletion k)ˣ ⧸ CompletionPowers u p) = QuotientGroup.mk a
    rw [QuotientGroup.eq]
    have hunit : a * π ^ (-r) ∈ F.CompletionUnits u := F.split hπ a
    have hP : a * π ^ (-r) ∈ CompletionPowers u p := hcon _ (F.mem_completionUnits_iff_valued.1 hunit)
    have hq : π ^ (p * (r / (p : ℤ))) ∈ CompletionPowers u p := by
      refine ⟨π ^ (r / (p : ℤ)), ?_⟩
      show (π ^ (r / (p : ℤ))) ^ p = π ^ ((p : ℤ) * (r / (p : ℤ)))
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    have e : (π ^ (r % (p : ℤ)).toNat)⁻¹ * a = (a * π ^ (-r)) * π ^ ((p : ℤ) * (r / (p : ℤ))) := by
      have e1 : ((π ^ (r % (p : ℤ)).toNat : (u.adicCompletion k)ˣ)) = π ^ (r % (p : ℤ)) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hs0]
      rw [e1, ← zpow_neg, mul_comm, mul_assoc, ← zpow_add]
      congr 2
      have := Int.emod_add_mul_ediv r (p : ℤ)
      linarith
    rw [e]; exact mul_mem hP hq
  have hle : (CompletionPowers u p).index ≤ p := by
    have : Finite ((u.adicCompletion k)ˣ ⧸ CompletionPowers u p) := Finite.of_surjective f hf
    rw [Subgroup.index]
    have := Nat.card_le_card_of_surjective f hf
    simpa using this
  rw [hidx] at hle
  have := hp.two_le
  nlinarith

end Local
end ArtinGaloisProofs.GrunwaldWangCharacter
