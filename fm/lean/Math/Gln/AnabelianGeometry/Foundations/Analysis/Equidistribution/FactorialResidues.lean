import Gln.AnabelianGeometry.Foundations.Analysis.Equidistribution.IndexedStatement

namespace PadicSections
namespace G
namespace FrequentlyConstant

theorem const_of_frequent (la : (n : ℕ) → ZMod n)
    (hc : ∀ m n (h : m ∣ n), 1 ≤ m → 1 ≤ n → ZMod.castHom h (ZMod m) (la n) = la m)
    (c : ℤ) (hf : ∀ i0 : ℕ, ∃ i, i0 ≤ i ∧ la i.factorial = (c : ZMod i.factorial)) :
    ∀ n, 1 ≤ n → la n = (c : ZMod n) := by
  intro n hn
  obtain ⟨i, hi, hli⟩ := hf n
  have hd : n ∣ i.factorial := Nat.dvd_factorial hn hi
  have := hc n i.factorial hd hn (Nat.factorial_pos i)
  rw [← this, hli, map_intCast]

theorem eventually_ne (la : (n : ℕ) → ZMod n)
    (hc : ∀ m n (h : m ∣ n), 1 ≤ m → 1 ≤ n → ZMod.castHom h (ZMod m) (la n) = la m)
    (hnot : ∀ c : ℤ, ∃ n, 1 ≤ n ∧ la n ≠ (c : ZMod n)) (c : ℤ) :
    ∃ i0 : ℕ, ∀ i, i0 ≤ i → la i.factorial ≠ (c : ZMod i.factorial) := by
  by_contra h
  push Not at h
  obtain ⟨n, hn, hne⟩ := hnot c
  exact hne (const_of_frequent la hc c h n hn)

end FrequentlyConstant

namespace TorusEquidistribution

theorem d5p_holds : PadicSections.G.RankAndEquidistribution.D5p := by
  intro la hc hnot B
  classical
  let f : ℤ → ℕ := fun c => Classical.choose (FrequentlyConstant.eventually_ne la hc hnot c)
  refine ⟨(Finset.Icc (-(B : ℤ)) B).sup f, ?_⟩
  intro i hi c hcB
  have hmem : c ∈ Finset.Icc (-(B : ℤ)) B := by
    rw [Finset.mem_Icc]; exact abs_le.mp hcB
  have hle : f c ≤ i := le_trans (Finset.le_sup hmem) hi
  exact Classical.choose_spec (FrequentlyConstant.eventually_ne la hc hnot c) i hle

end TorusEquidistribution
end G
end PadicSections
