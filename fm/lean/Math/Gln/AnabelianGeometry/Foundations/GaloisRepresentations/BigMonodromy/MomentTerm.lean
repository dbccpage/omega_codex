import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.BigMonodromy.Density
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.MonodromyMomentTerm
open BaseChangeForAll
variable (hM : CompactMatrixGroups.TestFunctionMomentBound) {I : Type} [Fintype I] {X V : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Fintype (V n)] [∀ n, AddCommGroup (V n)] {p K : ℕ} (hp : 2 ≤ p)
  (e : ∀ n, X n → AddChar (V n) ℂ) (f : ∀ n, I → X n → ℂ) {B : ℝ} (hB : ∀ n i x, ‖f n i x‖ ≤ B) (Q : ℕ → ℝ) (hQ : Tendsto Q atTop atTop)
  (hX : Tendsto (fun n => (Fintype.card (X n) : ℝ) / Q n) atTop (𝓝 1))
  (hf : ∀ n (c : X n →₀ ℤ), c.support.card ≤ K → ((c.prod fun x m => e n x ^ m) = 1 ↔ ∀ x, (p : ℤ) ∣ c x))
  (h1 : ∀ i j, Tendsto (fun n => (∑ x, f n i x * star (f n j x)) / Q n) atTop (𝓝 (if i = j then 1 else 0)))
  (h2 : p = 2 → ∀ i j, Tendsto (fun n => (∑ x, f n i x * f n j x) / Q n) atTop (𝓝 0))
def Y {k : ℕ} (w w' : Fin k → I) (n : ℕ) (g : V n) : ℂ := ∏ s, ((∑ x, f n (w s) x * e n x g) * star (∑ x, f n (w' s) x * e n x g) / Q n)
include hM hp hB hQ hX hf h1 h2
theorem all {k : ℕ} (hk : 2 * k ≤ K) (w w' : Fin k → I) :
    Tendsto (fun n => (∑ g, Y e f Q w w' n g) / Fintype.card (V n)) atTop (𝓝 (Nat.card {s : Equiv.Perm (Fin k) // w ∘ s = w'})) := by
  have hXc : Tendsto (fun n => (Fintype.card (X n) : ℂ) / Q n) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hX
  have hc : Tendsto (fun n => (Fintype.card (X n) : ℝ)) atTop atTop := by
    refine (hX.pos_mul_atTop one_pos hQ).congr' ?_
    filter_upwards [hQ.eventually_gt_atTop 0] with n hn using div_mul_cancel₀ _ hn.ne'
  have cv : ∀ (u : ℕ → ℂ) L, Tendsto (fun n => u n / Q n) atTop (𝓝 L) → ∀ δ, 0 < δ → ∀ᶠ n in atTop, ‖u n / Fintype.card (X n) - L‖ ≤ δ := by
    intro u L hu δ hδ
    have := hu.div hXc one_ne_zero
    rw [div_one] at this
    filter_upwards [Metric.tendsto_nhds.1 this δ hδ, hQ.eventually_gt_atTop 0] with n hn hq
    rw [dist_eq_norm, Pi.div_apply, div_div_div_cancel_right₀ (by exact_mod_cast hq.ne')] at hn
    exact hn.le
  let q := (Fintype.equivFin I).symm
  obtain ⟨w, rfl⟩ := q.surjective.comp_left w
  obtain ⟨w', rfl⟩ := q.surjective.comp_left w'
  have main : Tendsto (fun n => (∑ g, ∏ s, ((∑ x, f n (q (w s)) x * e n x g) * star (∑ x, f n (q (w' s)) x * e n x g) / Fintype.card (X n))) / Fintype.card (V n)) atTop
      (𝓝 (Nat.card {s : Equiv.Perm (Fin k) // w ∘ s = w'})) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, H⟩ := hM (Fintype.card I) k B (ε / 2) (half_pos hε)
    have h3 : ∀ᶠ n in atTop, p = 2 → ∀ i j, ‖(∑ x, f n i x * f n j x) / Fintype.card (X n) - 0‖ ≤ δ :=
      eventually_imp_distrib_left.2 fun h => eventually_all.2 fun i => eventually_all.2 fun j => cv _ _ (h2 h i j) δ hδ
    filter_upwards [(hc.const_mul_atTop hδ).eventually_ge_atTop 1, eventually_all.2 fun i => eventually_all.2 fun j => cv _ _ (h1 i j) δ hδ, h3] with n a1 a2 a3
    rw [dist_eq_norm]
    exact (H (X n) (V n) p (e n) (fun i => f n (q i)) w w' hp a1 (fun i => hB n _) (fun c hc => hf n c (hc.trans hk))
      fun i j => ⟨by simpa using a2 (q i) (q j), fun h => by simpa using a3 h (q i) (q j)⟩).trans_lt (half_lt_self hε)
  have := main.mul (hXc.pow k)
  rw [one_pow, mul_one, ← Nat.card_congr (Equiv.subtypeEquivRight fun σ : Equiv.Perm (Fin k) => q.injective.comp_left.eq_iff (a := w ∘ σ) (b := w'))] at this
  refine this.congr' ?_
  filter_upwards [hc.eventually_gt_atTop 0] with n hn
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => div_mul_div_cancel₀ (by exact_mod_cast hn.ne')

theorem good (Bd : ∀ n, Finset (V n)) (hBd : Tendsto (fun n => ((Bd n).card : ℝ) / Fintype.card (V n)) atTop (𝓝 0)) {k : ℕ} (hk : 4 * k ≤ K) (w w' : Fin k → I) :
    Tendsto (fun n => (∑ g ∈ (Bd n)ᶜ, Y e f Q w w' n g) / Fintype.card (V n)) atTop (𝓝 (Nat.card {s : Equiv.Perm (Fin k) // w ∘ s = w'})) := by
  have a1 := all hM hp e f hB Q hQ hX hf h1 h2 (by omega) w w'
  have a2 := (all hM hp e f hB Q hQ hX hf h1 h2 (by omega) (Fin.append w w') (Fin.append w' w)).norm
  have e1 : ∀ n g, Y e f Q (Fin.append w w') (Fin.append w' w) n g = (‖Y e f Q w w' n g‖ ^ 2 : ℝ) := fun n g => by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Y, Fin.prod_univ_add, Y, map_prod]
    simp only [Fin.append_left, Fin.append_right, map_div₀, map_mul, Complex.conj_ofReal, Complex.star_def, Complex.conj_conj, mul_comm]
  have a3 : Tendsto (fun n => (∑ g ∈ Bd n, Y e f Q w w' n g) / Fintype.card (V n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa only [zero_mul, Real.sqrt_zero] using (hBd.mul a2).sqrt)
    refine Real.le_sqrt_of_sq_le ?_
    simp only [e1, ← Complex.ofReal_sum, norm_div, Complex.norm_real, Complex.norm_natCast, div_pow]
    rw [div_mul_div_comm, ← pow_two, Real.norm_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_right (((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity) (by positivity)
  have := a1.sub a3
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  rw [← sub_div, ← Finset.sum_add_sum_compl (Bd n), add_sub_cancel_left]
end PadicSections.G.FunctionFieldLanglands.MonodromyMomentTerm
namespace PadicSections.G.FunctionFieldLanglands.MonodromyMomentTerm
open BaseChangeForAll
theorem word {n k : ℕ} {c : Fin n → ℕ} {V : ℕ → Type} (s : ∀ m, Finset (V m)) (a : ∀ m, (o : Fin n) × Fin (c o) → V m → ℂ) (Q L : ℕ → ℂ) (ω : Fin k → Fin n)
    (h : ∀ w w' : Fin k → (o : Fin n) × Fin (c o), Tendsto (fun m => (∑ g ∈ s m, ∏ t, (a m (w t) g * star (a m (w' t) g) / Q m)) / L m) atTop (𝓝 (Nat.card {s : Equiv.Perm (Fin k) // w ∘ s = w'}))) :
    Tendsto (fun m => (∑ g ∈ s m, ∏ t, ((∑ b, a m ⟨ω t, b⟩ g) * star (∑ b, a m ⟨ω t, b⟩ g) / Q m)) / L m) atTop (𝓝 (cnt c ω)) := by
  rw [cnt, Nat.cast_sum]
  refine (tendsto_finsetSum _ fun x _ => h _ _).congr fun m => ?_
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [star_sum, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul_sum, ← Finset.sum_div, Fintype.sum_prod_type]
theorem cnt_one (c : ℕ) : cnt (fun _ : Fin 1 => c) (fun _ : Fin 1 => 0) = c := by
  have : ∀ x : (Fin 1 → Fin c) × (Fin 1 → Fin c), Nat.card {σ : Equiv.Perm (Fin 1) // (fun s => (⟨0, x.1 s⟩ : (_ : Fin 1) × Fin c)) ∘ σ = fun s => ⟨0, x.2 s⟩} = if x.1 = x.2 then 1 else 0 := by
    intro x
    have : ∀ σ : Equiv.Perm (Fin 1), ((fun s => (⟨0, x.1 s⟩ : (_ : Fin 1) × Fin c)) ∘ σ = fun s => ⟨0, x.2 s⟩) ↔ x.1 = x.2 := fun σ => by
      simp [Subsingleton.elim σ 1, funext_iff]
    simp only [this]
    split_ifs with h <;> simp [h]
  rw [cnt, Finset.sum_congr rfl fun x _ => this x, Fintype.sum_prod_type]; simp
end PadicSections.G.FunctionFieldLanglands.MonodromyMomentTerm
