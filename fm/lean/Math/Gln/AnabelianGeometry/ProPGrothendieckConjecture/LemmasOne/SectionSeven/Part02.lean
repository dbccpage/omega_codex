import Mathlib

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Matrix
section
variable {G : Type} [AddCommGroup G] (C : AddSubgroup G) (B : G → G →+ ℚ)
def SkT {m : ℕ} (v : Fin m → G) : Prop := (∀ s, v s ∉ C) ∧ ∀ s t, t < s → B (v t) (v s) = 0
def skA {m : ℕ} (v : Fin m → G) : Matrix (Fin m) (Fin m) ℚ := .of fun s t => B (v t) (v s)
variable {C B}
theorem sk_det (bp : ∀ x ∉ C, B x x ≠ 0) {m : ℕ} {v : Fin m → G} (h : SkT C B v) : (skA B v).det ≠ 0 := by
  rw [det_of_isUpperTriangular (show (skA B v).IsUpperTriangular from fun s t l => h.2 s t l)]
  exact Finset.prod_ne_zero_iff.2 fun s _ => bp _ (h.1 s)
theorem sk_row {m : ℕ} (v : Fin m → G) (n : Fin m → ℤ) (t : Fin m) : ((fun s => (n s : ℚ)) ᵥ* skA B v) t = B (v t) (∑ s, n s • v s) := by
  simp [vecMul, dotProduct, skA, map_sum, map_zsmul]
theorem sk_ind (bc : ∀ c ∈ C, ∀ y ∉ C, B y c = 0) (bp : ∀ x ∉ C, B x x ≠ 0) {m : ℕ} {v : Fin m → G} (h : SkT C B v) {n : Fin m → ℤ}
    (hn : ∑ s, n s • v s ∈ C) : n = 0 := by
  have := eq_zero_of_vecMul_eq_zero (sk_det bp h) (v := fun s => (n s : ℚ)) (funext fun t => by rw [sk_row]; exact bc _ hn _ (h.1 t))
  exact funext fun s => by simpa using congrFun this s
theorem zsmul_notMem_of_anisotropic (bc : ∀ c ∈ C, ∀ y ∉ C, B y c = 0) (bp : ∀ x ∉ C, B x x ≠ 0) {x : G} (hx : x ∉ C) {N : ℤ} (hN : N ≠ 0) : N • x ∉ C := fun k => bp x hx (by
  have := bc _ k x hx
  rw [map_zsmul, smul_eq_zero] at this
  exact this.resolve_left hN)
theorem sk_step (Good : G → Prop) (bc : ∀ c ∈ C, ∀ y ∉ C, B y c = 0) (bp : ∀ x ∉ C, B x x ≠ 0) (fin : ∀ w, ∃ N : ℤ, N ≠ 0 ∧ ∃ c ∈ C, Good (N • w + c))
    {m : ℕ} {v : Fin m → G} (h : SkT C B v) (hg : ∀ s, Good (v s)) :
    (∀ u, ∃ N : ℤ, N ≠ 0 ∧ ∃ n : Fin m → ℤ, ∑ s, n s • v s - N • u ∈ C) ∨ ∃ v' : Fin (m + 1) → G, SkT C B v' ∧ ∀ s, Good (v' s) := by
  refine or_iff_not_imp_left.2 fun hc => ?_
  obtain ⟨u, hu⟩ := not_forall.1 hc
  have hu' : ∀ N : ℤ, N ≠ 0 → ∀ n : Fin m → ℤ, ∑ s, n s • v s - N • u ∉ C := fun N hN n k => hu ⟨N, hN, n, k⟩
  have hx : ((fun t => B (v t) u) ᵥ* (skA B v)⁻¹) ᵥ* skA B v = fun t => B (v t) u := by
    rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (sk_det bp h)), vecMul_one]
  obtain ⟨⟨N, hN⟩, hi⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) ((fun t => B (v t) u) ᵥ* (skA B v)⁻¹)
  choose n hn using hi
  have N0 : N ≠ 0 := nonZeroDivisors.ne_zero hN
  have hw : ∀ t, B (v t) (N • u - ∑ s, n s • v s) = 0 := fun t => by
    rw [map_sub, ← sk_row, show (fun s => (n s : ℚ)) = N • ((fun t => B (v t) u) ᵥ* (skA B v)⁻¹) from funext fun s => hn s, smul_vecMul, hx, map_zsmul]
    simp
  obtain ⟨N', hN', c, hc', hG⟩ := fin (N • u - ∑ s, n s • v s)
  have zC : N' • (N • u - ∑ s, n s • v s) + c ∉ C := fun k => hu' (N' * N) (mul_ne_zero hN' N0) (fun s => N' * n s) (by
    have e : ∑ s, (N' * n s) • v s - (N' * N) • u = c - (N' • (N • u - ∑ s, n s • v s) + c) := by
      simp only [mul_smul, smul_sub, Finset.smul_sum]; abel
    rw [e]; exact C.sub_mem hc' k)
  have e1 : ∀ (s : Fin (m + 1)) (k : s.1 < m), (if k : s.1 < m then v ⟨s.1, k⟩ else N' • (N • u - ∑ s, n s • v s) + c) = v ⟨s.1, k⟩ := fun s k => dif_pos k
  have e2 : ∀ s : Fin (m + 1), ¬ s.1 < m → (if k : s.1 < m then v ⟨s.1, k⟩ else N' • (N • u - ∑ s, n s • v s) + c) = N' • (N • u - ∑ s, n s • v s) + c := fun s k => dif_neg k
  refine ⟨fun s => if k : s.1 < m then v ⟨s.1, k⟩ else N' • (N • u - ∑ s, n s • v s) + c, ⟨fun s => ?_, fun s t l => ?_⟩, fun s => ?_⟩
  · beta_reduce
    by_cases k : s.1 < m
    · rw [e1 s k]; exact h.1 _
    · rw [e2 s k]; exact zC
  · beta_reduce
    by_cases k : s.1 < m
    · rw [e1 s k, e1 t (lt_trans l k)]; exact h.2 _ _ l
    · have kt : t.1 < m := by have := s.2; have : t.1 < s.1 := l; omega
      rw [e2 s k, e1 t kt, map_add, map_zsmul, hw, bc c hc' _ (h.1 _)]; simp
  · beta_reduce
    by_cases k : s.1 < m
    · rw [e1 s k]; exact hg _
    · rw [e2 s k]; exact hG
theorem sk_greedy (Good : G → Prop) (d : ℕ) (bc : ∀ c ∈ C, ∀ y ∉ C, B y c = 0) (bp : ∀ x ∉ C, B x x ≠ 0)
    (rk : ∀ v : Fin (d + 1) → G, ∃ n : Fin (d + 1) → ℤ, n ≠ 0 ∧ ∑ s, n s • v s ∈ C) (fin : ∀ w, ∃ N : ℤ, N ≠ 0 ∧ ∃ c ∈ C, Good (N • w + c)) :
    ∃ (m : ℕ) (v : Fin m → G), SkT C B v ∧ (∀ s, Good (v s)) ∧ ∀ u, ∃ N : ℤ, N ≠ 0 ∧ ∃ n : Fin m → ℤ, ∑ s, n s • v s - N • u ∈ C := by
  have key : ∀ (k m : ℕ) (v : Fin m → G), m + k = d + 1 → SkT C B v → (∀ s, Good (v s)) →
      ∃ (m : ℕ) (v : Fin m → G), SkT C B v ∧ (∀ s, Good (v s)) ∧ ∀ u, ∃ N : ℤ, N ≠ 0 ∧ ∃ n : Fin m → ℤ, ∑ s, n s • v s - N • u ∈ C := by
    intro k
    induction k with
    | zero =>
      intro m v e h _
      obtain rfl : m = d + 1 := by omega
      obtain ⟨n, n0, hn⟩ := rk v
      exact (n0 (sk_ind bc bp h hn)).elim
    | succ k ih =>
      intro m v e h hg
      rcases sk_step Good bc bp fin h hg with a | ⟨v', h', hg'⟩
      · exact ⟨m, v, h, hg, a⟩
      · exact ih (m + 1) v' (by omega) h' hg'
  exact key (d + 1) 0 Fin.elim0 (by omega) ⟨fun s => s.elim0, fun s => s.elim0⟩ fun s => s.elim0
end
section
variable {H : Type} [AddCommGroup H]
theorem exists_addMonoidHom_rat_apply_eq_one (e : H) (he : ∀ N : ℤ, N ≠ 0 → N • e ≠ 0) : ∃ f : H →+ ℚ, f e = 1 := by
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom ((smulAddHom ℤ H).flip e) (fun a b k => by
    by_contra n
    exact he (a - b) (sub_ne_zero.2 n) (by rw [sub_smul]; exact sub_eq_zero.2 k)) (Int.castAddHom ℚ)
  exact ⟨h, by simpa using DFunLike.congr_fun hh 1⟩
theorem sk_rank {Q : Type} [Fintype Q] (e : Q → H) (x : Fin (Fintype.card Q + 1) → H) (hx : ∀ j, ∃ N : ℤ, N ≠ 0 ∧ N • x j ∈ Submodule.span ℤ (Set.range e)) :
    ∃ g : Fin (Fintype.card Q + 1) → ℤ, g ≠ 0 ∧ ∑ j, g j • x j = 0 := by
  classical
  choose N hN hm using hx
  have : ¬ LinearIndependent ℤ fun j => N j • x j := fun i => by
    have := linearIndependent_le_span' _ i (Set.range e) (by rintro _ ⟨j, rfl⟩; exact hm j)
    rw [Cardinal.mk_fin, Nat.cast_le] at this
    have c := Fintype.card_range_le e
    omega
  obtain ⟨g, h1, j, h2⟩ := Fintype.not_linearIndependent_iff.1 this
  exact ⟨fun j => g j * N j, fun k => mul_ne_zero h2 (hN j) (congrFun k j), by simpa only [mul_smul] using h1⟩
theorem sk_pi {n : ℕ} {Q : Type} (E : Q → H) (x : Fin n → H) (hx : ∀ i, ∃ N : ℤ, N ≠ 0 ∧ N • x i ∈ Submodule.span ℤ (Set.range E)) :
    ∃ N : ℤ, N ≠ 0 ∧ N • x ∈ Submodule.span ℤ (Set.range fun z : Fin n × Q => (Pi.single z.1 (E z.2) : Fin n → H)) := by
  classical
  choose N hN hm using hx
  refine ⟨∏ i, N i, Finset.prod_ne_zero_iff.2 fun i _ => hN i, ?_⟩
  rw [← Finset.univ_sum_single ((∏ i, N i) • x)]
  refine Submodule.sum_mem _ fun i _ => ?_
  have l : Submodule.span ℤ (Set.range E) ≤ (Submodule.span ℤ (Set.range fun z : Fin n × Q => (Pi.single z.1 (E z.2) : Fin n → H))).comap
      (LinearMap.single ℤ (fun _ => H) i) := Submodule.span_le.2 (by rintro _ ⟨q, rfl⟩; exact Submodule.subset_span ⟨(i, q), rfl⟩)
  refine l ?_
  rw [Pi.smul_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
  exact Submodule.smul_mem _ _ (hm i)
end
end ProPGrothendieck.ProPGrothendieckLemmas
