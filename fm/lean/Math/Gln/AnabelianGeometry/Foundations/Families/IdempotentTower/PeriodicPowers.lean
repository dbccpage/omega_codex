import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.FiniteMonoidFamilies

namespace PadicSections
namespace G
namespace FinitePowFactorialPeriod

open IdempotentCornerMaps Filter Topology

theorem pow_add_period {M : Type} [Monoid M] (g : M) {a p : ℕ} (h : g ^ a = g ^ (a + p)) :
    ∀ m, a ≤ m → ∀ k, g ^ (m + k * p) = g ^ m := by
  intro m hm k
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : m + (k + 1) * p = (m - a) + (a + p) + k * p := by
      rw [Nat.succ_mul]; omega
    have e2 : m + k * p = (m - a) + a + k * p := by omega
    rw [e1, pow_add, pow_add, ← h, ← pow_add, ← pow_add, ← e2, ih]

theorem fin_pow_fact {M : Type} [Monoid M] [Finite M] (g : M) :
    ∃ N₀ : ℕ, g ^ (Nat.factorial N₀) * g ^ (Nat.factorial N₀) = g ^ (Nat.factorial N₀) ∧
      ∀ N, N₀ ≤ N → g ^ (Nat.factorial N) = g ^ (Nat.factorial N₀) := by
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g ^ n)
  wlog hlt : a < b generalizing a b
  · exact this b a (Ne.symm hab) he.symm (by omega)
  set p := b - a
  have hp : 0 < p := by omega
  have hper : g ^ a = g ^ (a + p) := by simp only [p]; rw [Nat.add_sub_cancel' hlt.le]; exact he
  set c := max a p
  have hfa : a ≤ Nat.factorial c := le_trans (le_max_left a p) (Nat.self_le_factorial c)
  have hdvd : ∀ N, c ≤ N → p ∣ Nat.factorial N := fun N hN =>
    Nat.dvd_factorial hp (le_trans (le_max_right a p) hN)
  refine ⟨c, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hdvd c le_rfl
    rw [← pow_add]
    have : Nat.factorial c + Nat.factorial c = Nat.factorial c + q * p := by rw [hq]; ring
    rw [this, pow_add_period g hper _ hfa]
  · intro N hN
    obtain ⟨q, hq⟩ := hdvd N hN
    obtain ⟨q', hq'⟩ := hdvd c le_rfl
    have hle : Nat.factorial c ≤ Nat.factorial N := Nat.factorial_le hN
    have : Nat.factorial N = Nat.factorial c + (q - q') * p := by
      rw [Nat.sub_mul, mul_comm q p, mul_comm q' p, ← hq, ← hq']; omega
    rw [this, pow_add_period g hper _ hfa]

section
variable {Sg : Type} {M : ℕ → Type} [∀ κ, Monoid (M κ)] (ph : ∀ κ, List Sg → M κ) (Sl : Set Sg)

theorem FFa_of_word (u : List Sg) (hu : u ≠ []) (hS : ∀ d ∈ u, d ∈ Sl) :
    FFa ph Sl (fun κ => ph κ u) := fun _ => ⟨u, hu, hS, fun _ _ => rfl⟩

theorem FFa_mul_of_FFa (hph : ∀ κ u v, ph κ (u ++ v) = ph κ v * ph κ u) (g g' : ∀ κ, M κ)
    (hg : FFa ph Sl g) (hg' : FFa ph Sl g') : FFa ph Sl (fun κ => g κ * g' κ) := by
  intro κ₀
  obtain ⟨u, hu, hS, hE⟩ := hg κ₀
  obtain ⟨u', hu', hS', hE'⟩ := hg' κ₀
  refine ⟨u' ++ u, by simp [hu], ?_, fun κ hκ => ?_⟩
  · intro d hd
    rcases List.mem_append.1 hd with h | h
    · exact hS' d h
    · exact hS d h
  · show g κ * g' κ = ph κ (u' ++ u)
    rw [hph, ← hE κ hκ, ← hE' κ hκ]

theorem FFa_pow_succ (hph : ∀ κ u v, ph κ (u ++ v) = ph κ v * ph κ u) (g : ∀ κ, M κ)
    (hg : FFa ph Sl g) : ∀ k : ℕ, FFa ph Sl (fun κ => g κ ^ (k + 1)) := by
  intro k
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have := FFa_mul_of_FFa ph Sl hph _ _ ih hg
    simpa [pow_succ] using this

end

theorem idempotent_periodic_powers : PadicSections.G.IdempotentCornerMaps.FiniteMonoidFamilyStatement := by
  intro Sg M _ _ ph hph Sl
  refine ⟨fun u hu hS => FFa_of_word ph Sl u hu hS, fun g g' hg hg' => FFa_mul_of_FFa ph Sl hph g g' hg hg',
    ?_, ?_⟩
  · intro s hs
    let _ : ∀ κ, TopologicalSpace (M κ) := fun _ => ⊥
    have : ∀ κ, DiscreteTopology (M κ) := fun _ => ⟨rfl⟩
    obtain ⟨a, φ, hφ, ht⟩ := SeqCompactSpace.tendsto_subseq s
    have hev : ∀ κ, ∀ᶠ n in atTop, s (φ n) κ = a κ := by
      intro κ
      have h1 := ((continuous_apply κ).tendsto a).comp ht
      rw [nhds_discrete, tendsto_pure] at h1
      exact h1
    refine ⟨φ, hφ, a, ?_, hev⟩
    intro κ₀
    have hall : ∀ᶠ n in atTop, ∀ κ ∈ Finset.range (κ₀ + 1), s (φ n) κ = a κ :=
      (Filter.eventually_all_finset (Finset.range (κ₀ + 1))).2 (fun κ _ => hev κ)
    obtain ⟨n, hn⟩ := hall.exists
    obtain ⟨u, hu, hS, hE⟩ := hs (φ n) κ₀
    refine ⟨u, hu, hS, fun κ hκ => ?_⟩
    rw [← hn κ (Finset.mem_range.2 (by omega))]
    exact hE κ hκ
  · intro g hg
    choose N₀ hN using fun κ => fin_pow_fact (g κ)
    refine ⟨fun κ => g κ ^ Nat.factorial (N₀ κ), ?_, fun κ => (hN κ).1,
      fun κ => ⟨N₀ κ, fun N hNN => ((hN κ).2 N hNN).symm⟩⟩
    intro κ₀
    set B := (Finset.range (κ₀ + 1)).sup N₀
    obtain ⟨u, hu, hS, hE⟩ := FFa_pow_succ ph Sl hph g hg (Nat.factorial B - 1) κ₀
    refine ⟨u, hu, hS, fun κ hκ => ?_⟩
    have hle : N₀ κ ≤ B := Finset.le_sup (f := N₀) (Finset.mem_range.2 (by omega))
    have h2 : g κ ^ (Nat.factorial B - 1 + 1) = ph κ u := hE κ hκ
    show g κ ^ Nat.factorial (N₀ κ) = ph κ u
    rw [← h2, Nat.sub_add_cancel (Nat.factorial_pos B), (hN κ).2 B hle]

end FinitePowFactorialPeriod
end G
end PadicSections
