import Mathlib
import Gln.AnabelianGeometry.Foundations.Parts.Part06
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.PowerSumInjectivity

noncomputable section

open scoped Classical
open Filter Topology

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem conductor_inv₂ {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommMonoid R]
    (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) : HeckeConductorPlaces M ch⁻¹ = HeckeConductorPlaces M ch := by
  unfold HeckeConductorPlaces
  refine Finset.filter_congr fun v _ => ?_
  simp [MonoidHom.inv_apply]

theorem inverseCharacterReciprocalRoots_of_traceApproximation (hFin : FunctionFieldDivisorFiniteness) (hArt : ArtinInducedLFunctionRoots) (hLim : TraceClassFunctionApproximation) (hPw : UnitHasPowerNearOne) : InverseCharacterReciprocalRoots := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hE E _ _ _ _ _ j W s hC M x0 ch hx0 hdeg hH hT
    A A' hA hA'
  have hFP := hFin ka K hE.1
  have hNC : HeckeConductorPlaces M ch⁻¹ = HeckeConductorPlaces M ch := conductor_inv₂ M ch
  have key : ∀ m : ℕ, 1 ≤ m →
      ps A' m = ps (A.map fun a => (Nat.card ka : PadicAlgCl l) / a) m := by
    intro m hm
    have h1 := hA'.2.2.1 m hm
    rw [hNC] at h1
    have h2 : tS pi (HeckeConductorPlaces M ch) (y0 j W s) ch⁻¹ m =
        -ps (A.map fun a => (Nat.card ka : PadicAlgCl l) / a) m := by
      have hk := fun k => key_hecke_character_trivial_at_degree_one hArt hLim hPw l p hp hlp ka K hFP g K0 om ψ pi hE E j W s hC
        M x0 ch hx0 hdeg hH hT A hA.1 hA.2.2.1 m hm k
      rw [← sub_eq_zero, ← norm_eq_zero]
      exact le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l)) hk) (norm_nonneg _)
    rw [h1] at h2
    exact neg_inj.mp h2
  have hq : (Nat.card ka : PadicAlgCl l) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hnz : ∀ a : PadicAlgCl l, ‖a‖ = 1 → a ≠ 0 := fun a ha h0 => by
    rw [h0, norm_zero] at ha; exact zero_ne_one ha
  refine multiset_eq_of_forall_powerSum_eq A' _ (fun a ha => hnz a (hA'.1 a ha)) ?_ key
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
  exact div_ne_zero hq (hnz a (hA.1 a ha))

end FunctionFieldLFunctionRoots
end G
end PadicSections
