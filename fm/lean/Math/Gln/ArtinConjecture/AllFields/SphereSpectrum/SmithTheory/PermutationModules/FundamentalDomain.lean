import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.BrauerQuotients
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.PermutationModules
open Finset Function Topology
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] (R : Type) [CommRing R]

section
variable {Z : Type} {τ : Z → Z} (hτ : ∀ z, IsPeriodicPt τ p z)
include hτ

theorem iterate_ne {z} (h : τ z ≠ z) {k} (hk : k ∈ Ioo 0 p) : τ^[k] z ≠ z :=
  not_isPeriodicPt_of_pos_of_lt_minimalPeriod (mem_Ioo.1 hk).1.ne' (by rw [minimalPeriod_eq_prime (hτ z) h]; exact (mem_Ioo.1 hk).2)

theorem iterate_moved {z} (h : τ z ≠ z) (k) : τ (τ^[k] z) ≠ τ^[k] z := fun e =>
  h (Injective.iterate (fun x y => (hτ x).eq_of_apply_eq_same (hτ y) hp.out.pos) k (((Commute.iterate_self τ k) z).trans e))

theorem sum_min {ι : Type*} [LinearOrder ι] (ν : Z → ι) (sep : ∀ z, τ z ≠ z → ∀ k ∈ Ioo 0 p, ν (τ^[k] z) ≠ ν z) (z) (h : τ z ≠ z) :
    ∑ k ∈ range p, {z | ∀ l ∈ range p, ν z ≤ ν (τ^[l] z)}.indicator 1 (τ^[k] z) = (1 : R) := by
  have ne (a b) (ab : a < b) (hb : b < p) : ν (τ^[b] z) ≠ ν (τ^[a] z) := by
    have := sep _ (iterate_moved hτ h a) (b - a) (by simp; omega)
    rwa [← iterate_add_apply, Nat.sub_add_cancel ab.le] at this
  have md (l) : l % p ∈ range p := mem_range.2 (Nat.mod_lt _ hp.out.pos)
  obtain ⟨k, hk, m⟩ := exists_min_image (range p) (fun k => ν (τ^[k] z)) ⟨_, md 0⟩
  rw [sum_eq_single_of_mem k hk]
  · refine Set.indicator_of_mem (fun l _ => ?_) _
    rw [← iterate_add_apply, ← (hτ z).iterate_mod_apply (l + k)]; exact m _ (md _)
  · refine fun l hl lk => Set.indicator_of_notMem (fun e => ?_) _
    have e := e _ (md (k + p - l))
    have := mem_range.1 hl
    rw [(hτ _).iterate_mod_apply, ← iterate_add_apply, Nat.sub_add_cancel (by omega), iterate_add_apply, (hτ z).eq] at e
    obtain lk | lk := lk.lt_or_gt
    exacts [ne _ _ lk (mem_range.1 hk) ((m l hl).antisymm e), ne _ _ lk this (e.antisymm (m l hl))]

theorem exists_domain : ∃ φ : Z → R, ∀ z, τ z ≠ z → ∑ k ∈ range p, φ (τ^[p - k] z) = 1 := by
  obtain ⟨φ, h⟩ : ∃ φ : Z → R, ∀ z, τ z ≠ z → ∑ k ∈ range p, φ (τ^[k] z) = 1 :=
    ⟨_, sum_min R hτ embeddingToCardinal fun z h k hk => embeddingToCardinal.injective.ne (iterate_ne hτ h hk)⟩
  refine ⟨φ, fun z hz => ?_⟩
  rw [← h (τ z) (iterate_moved hτ hz 1), ← sum_range_reflect]
  exact sum_congr rfl fun k hk => by rw [show p - (p - 1 - k) = k + 1 by have := mem_range.1 hk; omega]; rfl

theorem exists_open_domain [TopologicalSpace Z] [TotallySeparatedSpace Z] [SecondCountableTopology Z] (c : Continuous τ) :
    ∃ φ : Z → R, ∀ z, τ z ≠ z → ∑ k ∈ range p, φ (τ^[k] z) = 1 ∧ ∀ᶠ y in 𝓝 z, φ y = φ z := by
  let ι := {V : Set Z // IsClopen V ∧ ∀ z ∈ V, ∀ k ∈ Ioo 0 p, τ^[k] z ∉ V}
  have : Nonempty ι := ⟨∅, isClopen_empty, by simp⟩
  obtain ⟨V, hV⟩ := (HereditarilyLindelofSpace.isLindelof {z | τ z ≠ z}).indexed_countable_subcover (fun V : ι => V.1) (·.2.1.2) fun z hz => by
    choose W hW a b using fun k : Ioo 0 p => exists_isClopen_of_totally_separated (iterate_ne hτ hz k.2).symm
    exact Set.mem_iUnion.2 ⟨⟨⋂ k, W k \ τ^[k] ⁻¹' W k, isClopen_iInter_of_finite fun k => (hW k).diff ((hW k).preimage (c.iterate k)),
      fun y hy k hk h => (Set.mem_iInter.1 hy ⟨k, hk⟩).2 (Set.mem_iInter.1 h ⟨k, hk⟩).1⟩, Set.mem_iInter.2 fun k => ⟨a k, b k⟩⟩
  let ν (z) := sInf {n | z ∈ (V n).1}
  have mem {z} (h : τ z ≠ z) : z ∈ (V (ν z)).1 := Nat.sInf_mem (s := {n | z ∈ (V n).1}) (Set.mem_iUnion.1 (hV h))
  have lc {z} (h : τ z ≠ z) : ∀ᶠ y in 𝓝 z, ν y = ν z := by
    filter_upwards [(V _).2.1.2.mem_nhds (mem h), (range (ν z)).eventually_all.2 fun n hn =>
      (V n).2.1.compl.2.eventually_mem (x := z) (Nat.notMem_of_lt_sInf (mem_range.1 hn) :)] with y a b
    exact IsLeast.csInf_eq ⟨a, fun n hn => not_lt.1 fun l => b n (mem_range.2 l) hn⟩
  refine ⟨_, fun z hz => ⟨sum_min R hτ ν (fun z h k hk e => (V _).2.2 z (mem h) k hk (e ▸ mem (iterate_moved hτ h k))) z hz, ?_⟩⟩
  filter_upwards [lc hz, (range p).eventually_all.2 fun k _ => ((c.iterate k).tendsto z).eventually (lc (iterate_moved hτ hz k))] with y a b
  exact Set.indicator_eq_indicator (forall₂_congr fun l hl => by rw [a, b l hl]) rfl

end

omit hp in
theorem isSplit_of {R M M₀ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M₀] [Module R M₀] [Module.Projective R M₀]
    {σ : Module.End R M} {r : M →ₗ[R] M₀} (char : (p : R) = 0) (pow : σ ^ p = 1) (inv : ∀ x, r (σ x) = r x) (surj : Surjective r)
    (v : r.ker →ₗ[R] M) (hv : ∀ x, r (v x) = 0)
    (tr : ∀ x (y : ℕ → r.ker), r x = 0 → (∀ k, y k = (σ ^ k) x) → ∑ k ∈ range p, (σ ^ k) (v (y (p - k))) = x) : IsSplit p σ r := by
  obtain ⟨j, hj⟩ := Module.projective_lifting_property r .id surj
  have hj (y) : r (j y) = y := LinearMap.congr_fun hj y
  have rk (k : ℕ) (x) : r ((σ ^ k) x) = r x := by simpa using Calc.pow_eqv (σ' := 1) inv k x
  let π : M →ₗ[R] r.ker := (1 - j ∘ₗ r).codRestrict _ fun x => by simp [hj]
  let u : Module.End R M := v ∘ₗ π
  let t := ∑ k ∈ range p, σ ^ k * u * σ ^ (p - k)
  have ht (x y) (h : r x = r y) : x - t x = y - t y := by
    rw [sub_eq_sub_iff_sub_eq_sub, ← map_sub, eq_comm, LinearMap.sum_apply]
    exact tr (x - y) (fun k => π ((σ ^ k) (x - y))) (by simp [h]) (by simp [π, rk, h])
  have c : σ * t = t * σ := by
    have := sum_range_sub (fun k => σ ^ k * u * σ ^ (p - k) * σ) p
    simp only [pow, Nat.sub_self, Nat.sub_zero, pow_zero, sub_self, sum_sub_distrib, sub_eq_zero] at this
    rw [mul_sum, sum_mul, ← this]
    refine sum_congr rfl fun k hk => ?_
    rw [pow_succ', show p - k = p - (k + 1) + 1 by have := mem_range.1 hk; omega, pow_succ]; rfl
  refine ⟨char, pow, LinearMap.ext inv, (1 - t) ∘ₗ j, u, LinearMap.ext fun y => ?_, LinearMap.ext fun y => by simp [t, u, hj, rk, hv],
    LinearMap.ext fun x => eq_sub_iff_add_eq.1 (ht _ x (hj _))⟩
  exact (map_sub σ _ _).trans ((congrArg (σ (j y) - ·) (LinearMap.congr_fun c (j y))).trans (ht _ _ (inv _)))

end ArtinAllFields.SphereSpectrum.SmithTheory.PermutationModules
