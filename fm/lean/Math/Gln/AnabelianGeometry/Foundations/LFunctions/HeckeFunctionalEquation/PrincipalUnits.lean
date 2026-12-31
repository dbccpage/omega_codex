import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.AdditiveCharacterSums

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def hkLoc (w : B.HPlace ka K) (u : Kˣ) : Ide ka K :=
  ⟨Function.update 1 w u, (Set.finite_singleton w).subset fun v hv => by
    by_contra h
    simp only [Set.mem_singleton_iff] at h
    exact hv (by simp [Function.update_of_ne h])⟩

theorem hkLoc_apply (w v : B.HPlace ka K) (u : Kˣ) :
    ((hkLoc w u : Ide ka K) : B.HPlace ka K → Kˣ) v = if v = w then u else 1 := by
  unfold hkLoc
  by_cases h : v = w
  · subst h; simp
  · simp [h]

theorem hecke_eq_one_of_principalUnit_off {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (s : Finset (B.HPlace ka K))
    (hs : ∀ w ∈ s, w ∈ M ∧ w ∉ HeckeConductorPlaces M ch) :
    ∀ x : Ide ka K, (∀ v : B.HPlace ka K, v.1.valuation ((x : B.HPlace ka K → Kˣ) v : K) = 1) →
      (∀ v ∈ M, v ∉ s → v.1.valuation (((x : B.HPlace ka K → Kˣ) v : K) - 1) < 1) → ch x = 1 := by
  induction s using Finset.induction_on with
  | empty => intro x hx hM; exact hch.2.2 x hx fun v hv => hM v hv (Finset.notMem_empty v)
  | insert w s hws ih =>
    intro x hx hM
    have hw := hs w (Finset.mem_insert_self w s)
    set u : Kˣ := (x : B.HPlace ka K → Kˣ) w
    have hy : ch (hkLoc w u) = 1 := by
      have h2 := hw.2
      simp only [HeckeConductorPlaces, Finset.mem_filter, not_and, not_exists] at h2
      by_contra hne
      refine h2 hw.1 (hkLoc w u) ⟨fun v hv => ?_, ?_⟩ hne
      · rw [hkLoc_apply, if_neg hv]
      · rw [hkLoc_apply, if_pos rfl]; exact hx w
    have hx' : ch (x * (hkLoc w u)⁻¹) = 1 := by
      refine ih (fun v hv => hs v (Finset.mem_insert_of_mem hv)) _ (fun v => ?_) (fun v hv hvs => ?_)
      · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply,
          hkLoc_apply]
        split_ifs with h
        · subst h; simp [u]
        · simpa using hx v
      · simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply,
          hkLoc_apply]
        split_ifs with h
        · subst h; simp [u]
        · simpa using hM v hv (by simp [h, hvs])
    have : x = (x * (hkLoc w u)⁻¹) * hkLoc w u := by group
    rw [this, map_mul, hx', hy, one_mul]

theorem hecke_eq_one_of_principalUnit_on_conductor {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (x : Ide ka K)
    (hx : ∀ v : B.HPlace ka K, v.1.valuation ((x : B.HPlace ka K → Kˣ) v : K) = 1)
    (hf : ∀ v ∈ HeckeConductorPlaces M ch, v.1.valuation (((x : B.HPlace ka K → Kˣ) v : K) - 1) < 1) :
    ch x = 1 := by
  refine hecke_eq_one_of_principalUnit_off hch (M.filter fun v => v ∉ HeckeConductorPlaces M ch) (fun w hw => ?_) x hx
    (fun v hv hvs => ?_)
  · exact ⟨(Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2⟩
  · refine hf v ?_
    by_contra h
    exact hvs (Finset.mem_filter.2 ⟨hv, h⟩)

end FunctionFieldLFunctionRoots
end G
end PadicSections
