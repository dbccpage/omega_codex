import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.TraceTheorem.Statements
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.RootOfOperator
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.CharacteristicClass.Main
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.IndexCongruence.Main
namespace ArtinAllFields.Tr
open CategoryTheory ComplexKTheory

variable {p : ℕ} [hp : Fact p.Prime] {κ : Type} [Field κ] [CharP κ p] [PerfectRing κ p]

theorem TraceOperator.congruence (H : TraceOperator p κ) (h2 : p ≠ 2) : TraceCongruence p κ := by
  intro n X hX hf g t hg ht
  obtain ⟨Y, Γ, _, ρ, F, L, hY, hYf, hF, h₀, h₁⟩ := exists_root hX hf g t hg ht
  obtain ⟨h, hh⟩ := exists_charClass p
  refine dvd_of_forall_functional _ fun ℓ => ?_
  let L' : Lifts p n (Γ × Cyc p n) :=
    { τ := (L.τ, 1), s i := (L.s i).prod (.id _)
      gen i := Prod.ext (L.gen i) (by simp)
      comm x := Commute.prod (L.comm x) (Commute.all _ _) }
  obtain ⟨Ξ, hΞ⟩ := H h ℓ Y hY hYf (Γ × Cyc p n) (ρ.comp (.fst _ _)) F fun γ => hF _
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ p := ⟨_, Complex.isPrimitiveRoot_exp p hp.out.ne_zero⟩
  have hm : ζ ^ p ^ (n + 1) = 1 := by rw [pow_succ', pow_mul, hζ.pow_eq_one, one_pow]
  let χ : Cyc p n →* ℂ := (AddChar.zmodChar _ hm).toMonoidHom
  obtain ⟨Θ, hΘ⟩ := hh _ Ξ (χ.comp (.snd _ _)) fun γ => by
    show (ζ ^ (_ : ℕ)) ^ p = 1
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have hχ : χ (.ofAdd 1) = ζ := by simpa [χ] using AddChar.zmodChar_apply' hm 1
  rw [← h₀, ← h₁, map_sub]
  exact index_congr h2 L' Θ χ (hχ ▸ hζ) (fun i => ℓ (lefschetzOnFixed (teich p κ) (ρ (L.s i (.ofAdd 1))) F))
    fun i => hΘ n (L'.s i) _ (hΞ n (L'.s i))

end ArtinAllFields.Tr
