import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.Defs
import Gln.GaussianModel.AllRanks.TestFunctions.Cutoff

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand FormsAsCovers.Tests Set Filter Topology TopologicalSpace
universe u
variable {n : ℕ} {P : Type} {Y : Space P} {D D' : P → ℝ}

theorem exists_parts {ι : Type} (b : ι → Test (Fin n) ℝ) (mem : ∀ i x, b i x ∈ Icc 0 1) (s : Finset ι) {g : Test (Fin n) ℝ} (pos : ∀ x, 0 ≤ g x)
    (cover : ∀ x, g x ≠ 0 → ∃ i ∈ s, b i x = 1) : ∃ ψ : ι → Test (Fin n) ℝ, (∀ i x, ψ i x ∈ Icc 0 (b i x * g x)) ∧ ∑ i ∈ s, ψ i = g := by
  classical
  induction s using Finset.induction generalizing g with
  | empty => exact ⟨0, fun i x => ⟨le_rfl, mul_nonneg (mem i x).1 (pos x)⟩, by ext x; simpa [eq_comm] using cover x⟩
  | insert j s m ih => ?_
  obtain ⟨ψ, le, sum⟩ := ih (g := g - Test.mul (b j) g) (fun x => by simp; nlinarith [(mem j x).2, pos x]) fun x ne => by
    have := cover x
    simp at ne
    grind
  refine ⟨Function.update ψ j (Test.mul (b j) g), fun i x => ?_, by simp [m, Finset.sum_update_of_notMem, sum]⟩
  have := mul_nonneg (mem j x).1 (pos x)
  obtain rfl | ne := eq_or_ne i j
  · simpa
  rw [Function.update_of_ne ne]
  exact ⟨(le i x).1, (le i x).2.trans (mul_le_mul_of_nonneg_left (by simpa) (mem i x).1)⟩

variable (n) in
theorem exists_countable_bumps : ∃ (ι : Type) (_ : Countable ι) (b : ι → Test (Fin n) ℝ), (∀ i x, b i x ∈ Icc 0 1) ∧
    ∀ x, ∀ O ∈ 𝓝 x, ∃ i, (∀ᶠ y in 𝓝 x, b i y = 1) ∧ Function.support (b i) ⊆ O := by
  have basis := isBasis_countableBasis (Fin n → 𝔸)
  refine ⟨{O : countableBasis (Fin n → 𝔸) × countableBasis (Fin n → 𝔸) //
    ∃ b : Test (Fin n) ℝ, (∀ x, b x ∈ Icc 0 1) ∧ (∀ x ∈ O.1.1, b x = 1) ∧ Function.support b ⊆ O.2}, inferInstance,
    (·.2.choose), (·.2.choose_spec.1), fun x O m => ?_⟩
  obtain ⟨V, hV, m, sub⟩ := basis.mem_nhds_iff.1 m
  obtain ⟨K, near, inside, compact⟩ := local_compact_nhds (basis.mem_nhds hV m)
  obtain ⟨W, hW, m, le⟩ := basis.mem_nhds_iff.1 near
  obtain ⟨b, one, mem, -, supp⟩ := Test.exists_plateau compact (basis.isOpen hV) inside
  have h : ∃ b : Test (Fin n) ℝ, (∀ x, b x ∈ Icc 0 1) ∧ (∀ x ∈ W, b x = 1) ∧ Function.support b ⊆ V :=
    ⟨b, mem, fun x m => one x (le m), (subset_tsupport _).trans supp⟩
  exact ⟨⟨(⟨W, hW⟩, ⟨V, hV⟩), h⟩, mem_of_superset (basis.mem_nhds hW m) h.choose_spec.2.1, h.choose_spec.2.2.trans sub⟩

theorem eventually_null_add (d : D ∈ Y.Div) (d' : D' ∈ Y.Div) (p : 0 ≤ D) (p' : 0 ≤ D') :
    ∀ᶠ T in Y.rich, ∀ {F : Type u} [AddCommGroup F] [Module ℝ F] (ν : Norms P F) C t, ν.Cuts T C → ν.Null D t → ν.Null D' t → ν.Null (D + D') t := by
  filter_upwards [eventually_all.2 fun s : Finset (Fin 2) => Y.eventually_div (Y.Div.sum_mem (t := s) (f := ![D, D']) fun i _ => by fin_cases i <;> assumption)]
    with T div F _ _ ν C t cut a b ε hε
  obtain ⟨R, one, dom⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun s => T.eventually_dom (div s))).exists
  have pos : 0 < ε / (2 * R) ^ C := by positivity
  exact ν.mono (cut one pos.le (Fin.forall_fin_two.2 ⟨p, p'⟩) dom (Fin.forall_fin_two.2 ⟨a _ pos, b _ pos⟩)) (by simp) (mul_div_cancel₀ _ (by positivity)).le

def Norms.SmallOnCell {F : Type u} [AddCommGroup F] [Module ℝ F] (ν : Norms P F) (a : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ) (t : F) (x : Fin n → 𝔸) : Prop :=
  ∀ ε > 0, ∀ k ≥ (0 : ℝ), ∃ O ∈ 𝓝 x, ∀ φ : Test (Fin n) ℝ, Function.support φ ⊆ O → (∀ y, φ y ∈ Icc 0 1) → ν.le (k • a φ) t ε

theorem eventually_null {a : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {K : Set (Fin n → 𝔸)} {H} {g : Test (Fin n) ℝ} {m : ℝ}
    (pos : ∀ φ : Test (Fin n) ℝ, (∀ x, 0 ≤ φ x) → φ 0 = 0 → 0 ≤ a φ) (compact : IsCompact K) (out : 0 ∉ K) (ne : K.Nonempty)
    (dom : ∀ φ : Test (Fin n) ℝ, (∀ x, φ x ∈ Icc 0 1) → Function.support φ ⊆ K → Y.Dominates H (a φ))
    (mem : ∀ x, g x ∈ Icc 0 1) (supp : Function.support g ⊆ K) (hm : 0 ≤ m) :
    ∀ᶠ T in Y.rich, ∀ {F : Type u} [AddCommGroup F] [Module ℝ F] (ν : Norms P F) C t, ν.Cuts T C → (∀ x ∈ K, ν.SmallOnCell a t x) → ν.Null (m • a g) t := by
  classical
  obtain ⟨ι, _, b, unit, near⟩ := exists_countable_bumps n
  choose ψ le sum using fun s : {s : Finset ι // ∀ x ∈ K, ∃ i ∈ s, b i x = 1} => exists_parts b unit s (mem · |>.1) fun x ne => s.2 x (supp ne)
  have zero {x} (m : x ∉ K) : g x = 0 := Function.notMem_support.1 (mt (supp ·) m)
  have parts (s) (r : Finset s.1) : Y.Dominates H (a (∑ i ∈ r, ψ s i)) := by
    have (x : Fin n → 𝔸) : (∑ i ∈ r, ψ s i) x ∈ Icc 0 (g x) := by
      rw [← sum s, ← s.1.sum_coe_sort, Test.sum_apply, Test.sum_apply]
      exact ⟨Finset.sum_nonneg fun _ _ => (le ..).1, Finset.sum_le_univ_sum_of_nonneg fun _ => (le ..).1⟩
    exact dom _ (fun x => ⟨(this x).1, (this x).2.trans (mem x).2⟩) (Function.support_subset_iff'.2 fun x m => by simpa [zero m] using this x)
  filter_upwards [eventually_countable_forall.2 fun s => eventually_all.2 fun r => (parts s r).eventually, Y.eventually_div (Y.mem_div (dom g mem supp).convex)]
    with T parts div F _ _ ν C t cut fades ε hε
  obtain ⟨R, one, -, R_nef⟩ := T.exists_dom div
  have small : 0 < ε / (2 * ((m + 1) * R)) ^ C := by positivity
  have (x : K) : ∃ i, (∀ᶠ y in 𝓝 x.1, b i y = 1) ∧ ∀ s, ν.le (m • a (ψ s i)) t (ε / (2 * ((m + 1) * R)) ^ C) := by
    obtain ⟨O, o, fades⟩ := fades x x.2 _ small m hm
    obtain ⟨i, one, sub⟩ := near x O o
    have l (s y) : ψ s i y ≤ b i y := (le s i y).2.trans (mul_le_of_le_one_right (unit i y).1 (mem y).2)
    exact ⟨i, one, fun s => fades _ (fun y e => sub (((le s i y).1.lt_of_ne' e).trans_le (l s y)).ne') fun y => ⟨(le ..).1, (l s y).trans (unit ..).2⟩⟩
  choose i one' fades using this
  obtain ⟨r, cover⟩ := compact.elim_nhds_subcover' (fun x m => {y | b (i ⟨x, m⟩) y = 1}) fun x m => one' ⟨x, m⟩
  have cover (x) (m : x ∈ K) : ∃ j ∈ r.image i, b j x = 1 :=
    have ⟨y, m, e⟩ := mem_iUnion₂.1 (cover m)
    ⟨_, Finset.mem_image_of_mem _ m, e⟩
  have : Nonempty (r.image i) := have ⟨j, m, _⟩ := cover _ ne.choose_spec; ⟨j, m⟩
  refine ν.mono (cut (D := fun j : r.image i => m • a (ψ ⟨_, cover⟩ j)) (R := (m + 1) * R) (by nlinarith) small.le
    (fun j => smul_nonneg hm (pos _ (fun _ => (le ..).1) (by simpa [zero out] using le ⟨_, cover⟩ j 0))) (fun s => ?_) fun j => ?_) ?_
    (mul_div_cancel₀ _ (by positivity)).le
  · simpa only [map_sum, Finset.smul_sum] using (parts ⟨_, cover⟩ s R R_nef).smul (c := m) (a := m + 1) (by simp [abs_of_nonneg hm])
  · obtain ⟨x, -, e⟩ := Finset.mem_image.1 j.2
    exact e ▸ fades x _
  · rw [← Finset.smul_sum, ← map_sum, Finset.sum_coe_sort _ (ψ ⟨_, cover⟩), sum ⟨_, cover⟩]

end FormsAsCovers.Boundary.Good
