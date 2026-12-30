import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.KummerGenerator

noncomputable section
namespace PadicSections
namespace G
open Polynomial IntermediateField

theorem exists_eq_pow_mul_of_kummer_generators {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] {l : ℕ} (hl : l.Prime) (hd : Module.finrank K L = l) {ζ : K}
    (hζ : IsPrimitiveRoot ζ l) {α : L} {g : K} (hα : α ^ l = algebraMap K L g)
    (hgen : K⟮α⟯ = ⊤) {β : L} {h : K} (hβ : β ^ l = algebraMap K L h) :
    ∃ j : ℕ, ∃ c : K, β = α ^ j * algebraMap K L c := by
  have : NeZero l := ⟨hl.ne_zero⟩
  by_cases hβ0 : β = 0
  · exact ⟨0, 0, by rw [hβ0, map_zero, mul_zero]⟩
  have hnp := not_pow_of_kummer_generator hl hd hζ hα hgen
  have hg0 : g ≠ 0 := fun h0 => hnp 0 (by rw [h0, zero_pow hl.ne_zero])
  have hα0 : α ≠ 0 := by
    intro h0; apply hg0; apply (algebraMap K L).injective
    rw [← hα, h0, zero_pow hl.ne_zero, map_zero]
  have hαbot : α ∉ (⊥ : IntermediateField K L) := by
    intro hb
    obtain ⟨d, hd'⟩ := IntermediateField.mem_bot.1 hb
    exact hnp d (by apply (algebraMap K L).injective; rw [map_pow, hd', hα])
  rw [IsGalois.mem_bot_iff_fixed] at hαbot
  push Not at hαbot
  obtain ⟨ρ, hρ⟩ := hαbot
  set ω := ρ α / α with hωdef
  have hfix : ∀ x : K, ρ (algebraMap K L x) = algebraMap K L x := fun x => ρ.commutes x
  have hω1 : ω ^ l = 1 := by
    rw [hωdef, div_pow, ← map_pow, hα, hfix, div_self ((_root_.map_ne_zero _).2 hg0)]
  have hζL := hζ.map_of_injective (algebraMap K L).injective
  obtain ⟨i, hil, hi⟩ := hζL.eq_pow_of_pow_eq_one hω1
  have hi0 : i ≠ 0 := by
    rintro rfl
    apply hρ
    rw [pow_zero] at hi
    have : ρ α = ω * α := by rw [hωdef, div_mul_cancel₀ _ hα0]
    rw [this, ← hi, one_mul]
  have hωp : IsPrimitiveRoot ω l := by
    rw [← hi]
    refine hζL.pow_of_coprime i ?_
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hl]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hi0) hil
  have hh0 : h ≠ 0 := by
    intro h0; apply hβ0
    have : β ^ l = 0 := by rw [hβ, h0, map_zero]
    exact pow_eq_zero_iff hl.ne_zero |>.1 this
  set η := ρ β / β with hηdef
  have hη1 : η ^ l = 1 := by
    rw [hηdef, div_pow, ← map_pow, hβ, hfix, div_self ((_root_.map_ne_zero _).2 hh0)]
  obtain ⟨j, -, hj⟩ := hωp.eq_pow_of_pow_eq_one hη1
  set γ := β / α ^ j with hγdef
  have hργ : ρ γ = γ := by
    have e1 : ρ α = ω * α := by rw [hωdef, div_mul_cancel₀ _ hα0]
    have e2 : ρ β = η * β := by rw [hηdef, div_mul_cancel₀ _ hβ0]
    rw [hγdef, map_div₀, map_pow, e1, e2, ← hj, mul_pow]
    have hω0 : ω ^ j ≠ 0 := pow_ne_zero _ (hωp.ne_zero hl.ne_zero)
    field_simp
  have hcard : Nat.card Gal(L/K) = l := by rw [IsGalois.card_aut_eq_finrank, hd]
  have hρ1 : ρ ≠ 1 := by
    rintro rfl; exact hρ rfl
  have : Fact l.Prime := ⟨hl⟩
  have htop := zpowers_eq_top_of_prime_card hcard hρ1
  have hall : ∀ σ : Gal(L/K), σ γ = γ := by
    intro σ
    have hσ : σ ∈ Subgroup.zpowers ρ := htop ▸ Subgroup.mem_top σ
    have hle : Subgroup.zpowers ρ ≤ MulAction.stabilizer Gal(L/K) γ :=
      (Subgroup.zpowers_le).2 hργ
    exact hle hσ
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed γ).2 hall)
  refine ⟨j, c, ?_⟩
  rw [hc, hγdef, mul_div_cancel₀ _ (pow_ne_zero _ hα0)]

end G
end PadicSections
