import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteExponent.DegreeGenerator

namespace PadicSections
namespace G

theorem degreeScaledSectionOfHom_holds : DegreeScaledSectionOfHom := by
  intro G' G _ _ _ _ D h01 th hc h7
  obtain ⟨htg', hcs', -⟩ := h01.prof'
  obtain ⟨htg, hcs, -⟩ := h01.isProfinite₂
  have hbe : IsProfiniteDegree (fun g => D.deg (th g)) := freeT8_comp_deg h01.deg_deg th hc
  have hrel : ∀ g (i : ProfiniteInteger) (x : G), IsProfinitePow (th g) i x → (g, x) ∈ D.CC →
      ∀ n, (D.deg' g).1 n = i.1 n * (D.deg (th g)).1 n := by
    intro g i x hx hcc n
    rw [← h01.deg_eq g x hcc]; exact freeT8_deg_epow h01.deg_deg hx n
  obtain ⟨g1, hg1⟩ := freeT8_gen hbe
  obtain ⟨a, x1, hx1, hcc1⟩ := h7 g1
  have hdeg : ∀ g, ∀ n, (D.deg' g).1 n = a.1 n * (D.deg (th g)).1 n := by
    intro g n
    obtain ⟨c, hcg⟩ := hg1 n g
    obtain ⟨ih, xh, hxh, hcch⟩ := h7 (g * (g1 ^ c.val)⁻¹)
    have hbh : (D.deg (th (g * (g1 ^ c.val)⁻¹))).1 n = 0 := by
      simp only [map_mul, map_inv, map_pow]
      rw [(h01.deg_deg n).1, freeT8_deg_inv h01.deg_deg, freeT8_deg_pow h01.deg_deg, hcg,
        ZMod.natCast_zmod_val]
      ring
    have hdh := hrel _ ih xh hxh hcch n
    rw [hbh, mul_zero] at hdh
    have e1 : (D.deg' g).1 n = (D.deg' (g * (g1 ^ c.val)⁻¹)).1 n + (D.deg' (g1 ^ c.val)).1 n := by
      rw [← (h01.deg'_deg n).1, inv_mul_cancel_right]
    rw [e1, hdh, freeT8_deg_pow h01.deg'_deg, hrel g1 a x1 hx1 hcc1 n, hcg, ZMod.natCast_zmod_val]
    ring
  have hnz : ∀ g, ∀ m : ℕ, 0 < m → D.deg' g = ProfiniteInteger.ofNat m →
      ∃ x, IsProfinitePow (th g) a x ∧ (g, x) ∈ D.CC := by
    intro g m hm he
    obtain ⟨i, x, hx, hcc⟩ := h7 g
    refine ⟨x, ?_, hcc⟩
    have hia : i = a := freeT8_cancel (u := a) (v := D.deg (th g)) hm
      (fun n => by rw [← hdeg g n, he]; rfl)
      (fun n => by rw [← hrel g i x hx hcc n, ← hdeg g n])
    rwa [hia] at hx
  let R : Set (G' × G) := D.CC ∩ ((fun p : G' × G => (th p.1, p.2)) ⁻¹' {q | IsProfinitePow q.1 a q.2})
  have hR : IsClosed R := h01.closed.inter
    ((freeT8_epow_closed a).preimage ((hc.comp continuous_fst).prodMk continuous_snd))
  have hP : IsClosed (Prod.fst '' R) := isClosedMap_fst_of_compactSpace R hR
  have hsub : {g : G' | ∃ m : ℕ, 0 < m ∧ D.deg' g = ProfiniteInteger.ofNat m} ⊆ Prod.fst '' R := by
    rintro g ⟨m, hm, he⟩
    obtain ⟨x, hx, hcc⟩ := hnz g m hm he
    exact ⟨(g, x), ⟨hcc, hx⟩, rfl⟩
  have hall : ∀ g, g ∈ Prod.fst '' R := by
    intro g
    have h2 := closure_minimal hsub hP
    rw [h01.deg'_dense.closure_eq] at h2
    exact h2 (Set.mem_univ g)
  obtain ⟨d0, hd0, ⟨g0, hg0⟩, -, -⟩ := h01.deg'_d0
  refine ⟨a, fun g => ?_, fun g => Subtype.ext (funext fun n => hdeg g n), fun g => ?_⟩
  · obtain ⟨⟨g', x⟩, ⟨hcc, hx⟩, rfl⟩ := hall g
    exact ⟨x, hx, hcc⟩
  · constructor
    · intro he
      refine freeT8_cancel (u := D.deg (th g0)) (v := a) hd0 (fun n => ?_) (fun n => ?_)
      · rw [mul_comm, ← hdeg g0 n, hg0]; rfl
      · rw [mul_comm, ← hdeg g n, he]
        show ((0 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) * a.1 n
        rw [Nat.cast_zero, zero_mul]
    · intro he
      refine Subtype.ext (funext fun n => ?_)
      rw [hdeg g n, he]
      show a.1 n * ((0 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n)
      rw [Nat.cast_zero, mul_zero]

end G
end PadicSections
