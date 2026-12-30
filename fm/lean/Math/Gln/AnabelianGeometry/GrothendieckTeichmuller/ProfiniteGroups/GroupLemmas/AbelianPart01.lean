import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.AbelianPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.AbelianPart03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part13

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem WindingAbelianization.key (H : PureBraidPremises) (n : ℕ) : ∀ (I : Type) [Finite I], Nat.card I = n →
    ∀ (a : M I), ∀ p ∈ ProfiniteFundamentalGroup a,
    (∀ i j k l w, i ≠ j → k ≠ l → IsRatioWinding i j k l w → w p = 1) → p ∈ dr (ProfiniteFundamentalGroup a) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I _ hn a p hp h
  by_cases h2 : Nat.card I ≤ 2
  · rw [(H.on I a a).1 h2, Subgroup.mem_bot] at hp
    rw [hp]
    exact one_mem _
  obtain ⟨u⟩ : Nonempty I := (Nat.card_pos_iff.1 (by omega)).1
  have hlt : Nat.card {i // i ≠ u} < n := hn ▸ Finite.card_subtype_lt (x := u) (by simp)
  let j : {i // i ≠ u} ↪ I := Function.Embedding.subtype (· ≠ u)
  have h1 : profinitePathMap (fg j) p ∈ dr (ProfiniteFundamentalGroup (fg j a)) :=
    ih _ hlt {i // i ≠ u} rfl (fg j a) _ (mem_Pi.2 (P.map _ (mem_Pi.1 hp)))
      fun i i' k l w hi hk hw =>
        h _ _ _ _ _ (j.injective.ne hi) (j.injective.ne hk) (RatioWindingPullback.pull j hw)
  have hm : (ProfiniteFundamentalGroup a).map (profinitePathMap (fg j)).toMonoidHom = ProfiniteFundamentalGroup (fg j a) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_Pi.2 (P.map _ (mem_Pi.1 hx))
    · intro hy
      obtain ⟨x, hx, e⟩ := ((H.on I a a).2 _ j).1 (mem_Pi.1 hy)
      exact ⟨x, mem_Pi.2 hx, e⟩
  have hcl : IsClosed ((ProfiniteFundamentalGroup a : Subgroup (G (M I))) : Set (G (M I))) :=
    Subgroup.isClosed_topologicalClosure _
  have hd := (H.h1.cl _ _).2.1 (profinitePathMap (fg j)) (ProfiniteFundamentalGroup a) hcl
  rw [hm] at hd
  obtain ⟨q, hq, e⟩ : profinitePathMap (fg j) p ∈ profinitePathMap (fg j) '' (dr (ProfiniteFundamentalGroup a) : Set (G (M I))) := by
    rw [hd]; exact h1
  have hle : dr (ProfiniteFundamentalGroup a) ≤ ProfiniteFundamentalGroup a := by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 ?_) hcl
    intro x hx y hy
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  have h3 : q⁻¹ * p ∈ dr (ProfiniteFundamentalGroup a) := by
    refine AbelianizationFibre.fib H a u (by omega) _ ⟨(ProfiniteFundamentalGroup a).mul_mem ((ProfiniteFundamentalGroup a).inv_mem (hle hq)) hp, ?_⟩ ?_
    · show profinitePathMap (fg j) (q⁻¹ * p) = 1
      rw [map_mul, map_inv, e, inv_mul_cancel]
    · intro i i' k l w hi hk hw
      rw [map_mul, map_inv, AbelianizationVanishing.kill H _ w q hq, h _ _ _ _ _ hi hk hw, inv_one, mul_one]
  have h4 : q * (q⁻¹ * p) ∈ dr (ProfiniteFundamentalGroup a) := mul_mem hq h3
  rwa [mul_inv_cancel_left] at h4

theorem WindingAbelianization.ab (H : PureBraidPremises) : MultiTwistAuxStatement := by
  intro I _ a p hp
  exact ⟨fun h _ _ _ _ w _ _ _ => AbelianizationVanishing.kill H _ w p h, WindingAbelianization.key H _ I rfl a p hp⟩

end PadicSections.GrothendieckTeichmullerTheory
end
