import Mathlib

namespace PadicSections
namespace G
namespace SublatticeSaturation

theorem exists_exponent_smul_mem_of_saturation {ι : Type} [Finite ι] (L : AddSubgroup (ι → ℤ)) :
    ∃ h : ℕ, 1 ≤ h ∧ ∀ (N : ℕ) (x : ι → ℤ), 1 ≤ N → N • x ∈ L → h • x ∈ L := by
  classical
  let L' : Submodule ℤ (ι → ℤ) :=
    { carrier := {x | ∃ N : ℕ, 1 ≤ N ∧ N • x ∈ L}
      zero_mem' := ⟨1, le_rfl, by simp⟩
      add_mem' := by
        rintro x y ⟨N, hN, hx⟩ ⟨M, hM, hy⟩
        refine ⟨N * M, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
        rw [smul_add]
        refine L.add_mem ?_ ?_
        · rw [mul_comm, mul_smul]; exact L.nsmul_mem hx M
        · rw [mul_smul]; exact L.nsmul_mem hy N
      smul_mem' := by
        rintro c x ⟨N, hN, hx⟩
        refine ⟨N, hN, ?_⟩
        rw [smul_comm]
        exact L.zsmul_mem hx c }
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian L' : L'.FG)
  have hmem : ∀ g ∈ s, ∃ N : ℕ, 1 ≤ N ∧ N • g ∈ L := fun g hg => by
    have : g ∈ L' := hs ▸ Submodule.subset_span hg
    exact this
  choose Nf hNf using hmem
  refine ⟨∏ g ∈ s.attach, Nf g.1 g.2, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun g _ => by
      have := (hNf g.1 g.2).1; omega)
  intro N x hN hx
  have hxL' : x ∈ L' := ⟨N, hN, hx⟩
  rw [← hs] at hxL'
  clear hx
  induction hxL' using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun g : s => Nf g.1 g.2) (Finset.mem_attach _ ⟨g, hg⟩)
    rw [hc, mul_comm, mul_smul]
    exact L.nsmul_mem (hNf g hg).2 c
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact L.add_mem ha hb
  | smul c a _ ha => rw [smul_comm]; exact L.zsmul_mem ha c

end SublatticeSaturation
end G
end PadicSections
