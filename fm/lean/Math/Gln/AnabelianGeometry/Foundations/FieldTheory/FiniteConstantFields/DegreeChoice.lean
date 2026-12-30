import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstantFields.Basic
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstantFields.CommonGenerator
import Gln.AnabelianGeometry.Foundations.Valuations.RationalFunctionFieldPlaces.LiftingTheExponent

noncomputable section

namespace PadicSections
namespace G
namespace FiniteFieldChoiceCore

open Polynomial HE LineArithmeticStep ConstantResidueUnique

variable (p : ℕ) [Fact p.Prime]

theorem pow_pred {x : RatFuncZModClosure p} {n : ℕ} (hn : 1 ≤ n) (h0 : x ≠ 0) (h : x ^ n = x) :
    x ^ (n - 1) = 1 := by
  have h2 : x ^ (n - 1) * x = 1 * x := by
    rw [← pow_succ, Nat.sub_add_cancel hn, one_mul, h]
  exact mul_right_cancel₀ h0 h2

theorem core (l : ℕ) (hl : l.Prime) (k' : Subfield (RatFuncZModClosure p)) (hk : (k' : Set (RatFuncZModClosure p)) ⊆ kA p)
    (hmu : ∀ a : ℕ, ∃ z ∈ k', IsPrimitiveRoot z (l ^ a)) (S : Finset (RatFuncZModClosure p))
    (hS : ∀ x ∈ S, x ∈ k') (E A₀ : ℕ) :
    ∃ f, 1 ≤ f ∧ (∀ x : RatFuncZModClosure p, x ^ (p ^ f) = x → x ∈ k') ∧ (∀ x ∈ S, x ^ (p ^ f) = x) ∧
      l ^ A₀ ∣ p ^ f - 1 ∧ l ^ E ∣ f := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  have hp1 := (Fact.out : p.Prime).one_lt
  have hl1 := hl.one_lt
  obtain ⟨ξ, hξk, hξ⟩ := hmu 2
  obtain ⟨f₀, hf₀⟩ := FiniteFieldFrobeniusOrbit.orb_exists p (hk hξk)
  have hf₀1 : 1 ≤ f₀ := hf₀.1
  have hq₀ : 1 < p ^ f₀ := Nat.one_lt_pow (by omega) hp1
  have hξ0 : ξ ≠ 0 := hξ.ne_zero (pow_ne_zero _ (by omega))
  have hl2 : l ^ 2 ∣ p ^ f₀ - 1 :=
    hξ.dvd_of_pow_eq_one _ (pow_pred p (by omega) hξ0 hf₀.2.1)
  set c := padicValNat l (p ^ f₀ - 1)
  obtain ⟨ζ, hζk, hζ⟩ := hmu (A₀ + c + E)
  obtain ⟨z, hzk, hzS⟩ := FiniteFieldChoiceGenerator.gen p k' hk (insert ζ (insert ξ S)) (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hζk
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hξk
    exact hS x hx)
  obtain ⟨f, hf⟩ := FiniteFieldFrobeniusOrbit.orb_exists p (hk hzk)
  have hf1 : 1 ≤ f := hf.1
  have hz := hf.2.1
  have hζf : ζ ^ (p ^ f) = ζ := hzS ζ (by simp) f hz
  have hξf : ξ ^ (p ^ f) = ξ := hzS ξ (by simp) f hz
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ (by omega))
  have hA : l ^ (A₀ + c + E) ∣ p ^ f - 1 :=
    hζ.dvd_of_pow_eq_one _ (pow_pred p (Nat.one_le_pow _ _ (by omega)) hζ0 hζf)
  obtain ⟨d, rfl⟩ := FrobeniusCommonPeriod.per_dvd p hf₀ hξf
  have hd : d ≠ 0 := by rintro rfl; simp at hf1
  have hlq : l ∣ p ^ f₀ - 1 := (dvd_pow_self l (by omega)).trans hl2
  have h4 : l = 2 → 4 ∣ p ^ f₀ - 1 := fun h => by subst h; simpa using hl2
  have e := LiftingExponentPowSubOne.val_pow_sub_one hl hq₀ hlq h4 hd
  rw [← pow_mul] at e
  have hne : p ^ (f₀ * d) - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) hp1)
  have hv := (padicValNat_dvd_iff_le hne).mp hA
  refine ⟨f₀ * d, hf1, fun x hx => FrobeniusCommonPeriod.mem_subfield_of_pow_eq_self_of_orbit p k' hf hzk x hx,
    fun x hx => hzS x (by simp [hx]) _ hz, (pow_dvd_pow l (by omega)).trans hA, ?_⟩
  have hE : l ^ E ∣ d := (padicValNat_dvd_iff_le hd).mpr (by omega)
  exact hE.trans (dvd_mul_left d f₀)

end FiniteFieldChoiceCore
end G
end PadicSections
