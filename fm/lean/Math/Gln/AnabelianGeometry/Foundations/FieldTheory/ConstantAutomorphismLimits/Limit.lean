import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.UltrafilterLimit

noncomputable section

namespace PadicSections
namespace G

theorem constant_automorphism_compactness : ConstantAutomorphismCompactness := by
  intro p l _ hl hpl K _ _ si0 S hS C hinv hnest hne
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  choose s s' hAs hts hCs using hne
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  have hT : ∀ n, ∀ N, ∀ x ∈ FrobeniusFactorialFixedSet p K N, s n x ∈ FrobeniusFactorialFixedSet p K N :=
    fun n N x hx => maps_T (hAs n) hx
  have hT' : ∀ n, ∀ N, ∀ x ∈ FrobeniusFactorialFixedSet p K N, s' n x ∈ FrobeniusFactorialFixedSet p K N :=
    fun n N x hx => autK_inv_mem_frobeniusFactorialFixedSet (hAs n) hx
  set si := UltrafilterLimitMap U s si0 with hsi
  set si' := UltrafilterLimitMap U s' si0 with hsi'
  have Ev : ∀ x ∈ HE.kSet (K := K) p, ∀ᶠ n in (U : Filter ℕ), s n x = si x :=
    fun x hx => ultrafilterLimitMap_spec U s si0 (ultrafilterLimit_lim U s hT hx)
  have Ev' : ∀ x ∈ HE.kSet (K := K) p, ∀ᶠ n in (U : Filter ℕ), s' n x = si' x :=
    fun x hx => ultrafilterLimitMap_spec U s' si0 (ultrafilterLimit_lim U s' hT' hx)
  have mk : ∀ x ∈ HE.kSet (K := K) p, si x ∈ HE.kSet (K := K) p := by
    intro x hx
    obtain ⟨n, hn⟩ := (Ev x hx).exists
    rw [← hn]; exact (hAs n).1 hx
  have mk' : ∀ x ∈ HE.kSet (K := K) p, si' x ∈ HE.kSet (K := K) p := by
    intro x hx
    obtain ⟨n, hn⟩ := (Ev' x hx).exists
    rw [← hn]; exact (hAs n).2.1 hx
  have h1k : (1 : HE.Cl K) ∈ HE.kSet (K := K) p := ⟨1, le_rfl, by simp⟩
  have hA : HE.IsInverseConstantAutPair (K := K) p si si' := by
    refine ⟨mk, mk', fun x hx => ⟨?_, ?_⟩, ?_, fun x hx y hy => ⟨?_, ?_⟩⟩
    · obtain ⟨n, h1, h2⟩ := ((Ev' x hx).and (Ev (si' x) (mk' x hx))).exists
      rw [← h2, ← h1]; exact ((hAs n).2.2.1 x hx).1
    · obtain ⟨n, h1, h2⟩ := ((Ev x hx).and (Ev' (si x) (mk x hx))).exists
      rw [← h2, ← h1]; exact ((hAs n).2.2.1 x hx).2
    · obtain ⟨n, h1⟩ := (Ev 1 h1k).exists
      rw [← h1]; exact (hAs n).2.2.2.1
    · have hxy := (add_mem_kSet hx hy).1
      obtain ⟨n, h1, h2, h3⟩ := ((Ev x hx).and ((Ev y hy).and (Ev _ hxy))).exists
      rw [← h1, ← h2, ← h3]; exact ((hAs n).2.2.2.2 x hx y hy).1
    · have hxy := (add_mem_kSet hx hy).2
      obtain ⟨n, h1, h2, h3⟩ := ((Ev x hx).and ((Ev y hy).and (Ev _ hxy))).exists
      rw [← h1, ← h2, ← h3]; exact ((hAs n).2.2.2.2 x hx y hy).2
  have hyp496 : AgreeOnPrimePowerRootsOfUnity l si si0 := by
    intro z c hz
    obtain ⟨n, h1⟩ := (Ev z (mem_kSet_of_pow_prime_pow_eq_one₂ hl hpl hz)).exists
    rw [← h1]; exact hts n z c hz
  refine ⟨si, si', hA, hyp496, fun N => ?_⟩
  have hag : ∀ᶠ n in (U : Filter ℕ), ∀ x ∈ S N, s n x = si x ∧ s' n x = si' x :=
    (Filter.eventually_all_finite (hS N).1).mpr
      (fun x hx => (Ev x ((hS N).2 hx)).and (Ev' x ((hS N).2 hx)))
  have hge : ∀ᶠ n in (U : Filter ℕ), N ≤ n :=
    Filter.hyperfilter_le_cofinite (Filter.eventually_cofinite.mpr (by
      simpa [not_le] using Set.finite_lt_nat N))
  obtain ⟨n, hn1, hn2⟩ := (hag.and hge).exists
  have down : ∀ k, C (N + k) (s n) (s' n) → C N (s n) (s' n) := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (hnest (N + k) (s n) (s' n) (hAs n) (hts n) h)
  have hCN : C N (s n) (s' n) := down (n - N) (by
    rw [show N + (n - N) = n by omega]; exact hCs n)
  exact hinv N (s n) (s' n) si si' (hAs n) hA (hts n) hyp496 hn1 hCN

end G
end PadicSections
