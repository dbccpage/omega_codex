import Mathlib
noncomputable section
namespace ArtinSoluble.C.Zeta.Cones
open Function Matrix
variable {n : ℕ} {h : Fin (n + 1) → ℝ} {X : Set (Fin (n + 1) → ℝ)} {v : Fin (n + 1) → Fin (n + 1) → ℝ}

variable (h v) in
def Cone : Prop := ∃ t : Fin (n + 1) → ℝ, (∀ i, 0 < t i) ∧ ∑ i, t i • v i = h

open Classical in
variable (h v) in
def ind : ℤ := if Cone h v then SignType.sign (Matrix.of v).det else 0

variable (h X) in
def Gen : Prop := ∀ (v : Fin (n + 1) → _) (t : _ → ℝ), (∀ i, v i ∈ X) → ∑ i, t i • v i = h → ∀ i, t i ≠ 0

theorem ae_gen (c : X.Countable) : ∀ᵐ h, Gen h X := by
  have := c.to_subtype
  have (v : Fin n → X) : ∀ᵐ h, h ∉ Submodule.span ℝ (.range fun i => (v i).1) :=
    MeasureTheory.measure_eq_zero_iff_ae_notMem.1 (MeasureTheory.Measure.addHaar_submodule _ _ fun e => by
      simpa using finrank_le_of_span_eq_top e)
  filter_upwards [MeasureTheory.ae_all_iff.2 this] with h k v t hv e i z
  rw [Fin.sum_univ_succAbove _ i, z, zero_smul, zero_add] at e
  exact k (fun j => ⟨_, hv (i.succAbove j)⟩) ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, e⟩)

theorem sign_units (s : ℤˣ) (x : ℝ) : (SignType.sign ((s : ℤ) * x) : ℤ) = s * SignType.sign x := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Left.sign_neg]

theorem ind_perm (π : Equiv.Perm (Fin (n + 1))) : ind h (v ∘ π) = π.sign * ind h v := by
  have k (v) (π : Equiv.Perm (Fin (n + 1))) : Cone h v → Cone h (v ∘ π) := fun ⟨t, a, b⟩ =>
    ⟨t ∘ π, fun _ => a _, (Equiv.sum_comp π fun i => t i • v i).trans b⟩
  by_cases c : Cone h v
  · rw [ind, ind, if_pos c, if_pos (k v π c), ← sign_units, ← det_permute]; rfl
  · rw [ind, ind, if_neg c, if_neg fun e => c (by simpa [comp_def] using k _ π⁻¹ e), mul_zero]

theorem ends {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] (L : (ι → ℝ) →ₗ[ℝ] V) (h : V) {d : ι → ℝ} (hd : L d = 0)
    (ker : ∀ k e, d k ≠ 0 → L e = 0 → e k = 0 → e = 0) (pos : ∀ e, 0 ≤ e → L e = 0 → e = 0)
    (gen : ∀ t k k', L t = h → t k = 0 → t k' = 0 → k' = k) (P : ι → Prop) [DecidablePred P]
    (hP : ∀ k, P k ↔ ∃ t : ι → ℝ, (∀ i, 0 ≤ t i) ∧ L t = h ∧ t k = 0) : ∑ k, (if P k then SignType.sign (d k) else 0 : ℤ) = 0 := by
  by_cases d0 : d = 0
  · simp [d0]
  by_cases! ex : ∀ k, ¬ P k
  · simp [ex]
  obtain ⟨t, t0, ht, -⟩ := (hP _).1 ex.choose_spec
  have key (d : ι → ℝ) (d0 : d ≠ 0) (hd : L d = 0) (ker : ∀ k e, d k ≠ 0 → L e = 0 → e k = 0 → e = 0) : ∃! k, 0 < d k ∧ P k := by
    have ne : ∃ k, 0 < d k := by
      by_contra! c; exact d0 (neg_eq_zero.1 (pos _ (fun k => neg_nonneg.2 (c k)) (by rw [map_neg, hd, neg_zero])))
    obtain ⟨k, hk : 0 < d k, m⟩ := Set.exists_min_image {k | 0 < d k} (fun k => t k / d k) (Set.toFinite _) ne
    refine existsUnique_of_exists_of_unique ⟨k, hk, (hP k).2 ⟨t - (t k / d k) • d, fun i => sub_nonneg.2 ?_, by simp [ht, hd], by simp [hk.ne']⟩⟩ ?_
    · rcases lt_or_ge 0 (d i) with c | c
      exacts [(le_div_iff₀ c).1 (m i c), (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (t0 k) hk.le) c).trans (t0 i)]
    simp only [hP]
    rintro i j ⟨di, a, a0, a1, a2⟩ ⟨dj, b, b0, b1, b2⟩
    have : b j - a j - b i / d i * d j = 0 := congrFun (ker i (b - a - (b i / d i) • d) di.ne' (by simp [a1, b1, hd]) (by simp [a2, di.ne'])) j
    exact gen a j i a1 (by linarith [a0 j, mul_nonneg (div_nonneg (b0 i) di.le) dj.le]) a2
  obtain ⟨i, hi, ui⟩ := key d d0 hd ker
  obtain ⟨j, hj, uj⟩ := key (-d) (by simpa) (by simpa) (by simpa)
  simp only [Pi.neg_apply, neg_pos] at hj uj
  rw [Fintype.sum_eq_add i j (fun e => hj.1.not_gt (e ▸ hi.1)) fun k hk => ite_eq_right_iff.2 fun p => ?_]
  · simp [hi, hj]
  · rcases lt_trichotomy (d k) 0 with c | c | c
    exacts [(hk.2 (uj k ⟨c, p⟩)).elim, by simp [c], (hk.1 (ui k ⟨c, p⟩)).elim]

theorem indicator_stellar_subdivision (g : Gen h X) (pos : ∀ x ∈ X, 0 < ∑ σ, x σ) (hv : ∀ i, v i ∈ X) {b} (hb : b ∈ X) :
    ind h v = ∑ j, ind h (update v j b) := by
  classical
  let w (k : Option (Fin (n + 1))) := k.elim b v
  have hw (k) : w k ∈ X := k.casesOn hb hv
  let e (k : Option (Fin (n + 1))) (j) := Equiv.swap none k (some j)
  have e0 : w ∘ e none = v := by ext1; simp [e, w]
  have e1 (j) : w ∘ e (some j) = update v j b := by ext1 i; by_cases c : i = j <;> simp [e, w, c, Equiv.swap_apply_def]
  have all (k) {P : _ → Prop} (a : P k) (b : ∀ j, P (e k j)) : ∀ i, P i :=
    (Equiv.swap none k).surjective.forall.2 fun i => i.casesOn (by simpa) b
  let L := Fintype.linearCombination ℝ w
  have hL {t : _ → ℝ} {k} (z : t k = 0) : ∑ j, t (e k j) • w (e k j) = L t := by
    rw [Fintype.linearCombination_apply, ← Equiv.sum_comp (Equiv.swap none k)]; simp [z, e]
  have ne {t : _ → ℝ} {k} (a : L t = h) (z : t k = 0) := g _ _ (fun _ => hw _) ((hL z).trans a)
  have := ends L h (d := fun k => k.elim (-1) 1 * (Matrix.of (w ∘ e k)).det) ?_ (fun k t d a z => ?_) (fun t t0 a => ?_)
    (fun t k k' a z => all k (P := fun k' => t k' = 0 → k' = k) (fun _ => rfl) (fun j c => (ne a z j c).elim) k')
    (fun k => Cone h (w ∘ e k)) fun k => ⟨fun ⟨t, t0, a⟩ => ?_, fun ⟨t, t0, a, z⟩ => ⟨_, fun j => (t0 _).lt_of_ne' (ne a z j), (hL z).trans a⟩⟩
  · rw [← neg_add_eq_zero, ← this]
    simp [e0, e1, ind, Left.sign_neg, neg_ite]
  · have := mulVec_cramer (Matrix.of v)ᵀ b
    simp only [mulVec_transpose, vecMul_eq_sum, cramer_transpose_apply, det_transpose] at this
    simp only [L, Fintype.linearCombination_apply, Fintype.sum_option, e0, e1, Option.elim, Pi.one_apply, one_mul, neg_mul, neg_smul]
    exact neg_add_eq_zero.2 this.symm
  · exact funext (all k z (congrFun (eq_zero_of_vecMul_eq_zero (v := t ∘ e k) (right_ne_zero_of_mul d) ((vecMul_eq_sum _ _).trans ((hL z).trans a)))))
  · have : ∑ k, t k * ∑ σ, w k σ = 0 := by
      simp only [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun σ _ => (Finset.sum_apply σ _ fun k => t k • w k).symm.trans (congrFun a σ)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (t0 k) (pos _ (hw k)).le] at this
    exact funext fun k => (mul_eq_zero_iff_right (pos _ (hw k)).ne').1 (this k (Finset.mem_univ _))
  · refine ⟨fun i => (Equiv.swap none k i).elim 0 t, all k (by simp) (by simp [e, (t0 _).le]), ?_, by simp⟩
    rw [← hL (k := k) (by simp), ← a]; simp [e]

theorem not_cone (h0 : ∀ σ, 0 < h σ) {σ τ} (k : ∀ i, v i σ / h σ < v i τ / h τ) : ¬ Cone h v := fun ⟨t, t0, e⟩ => by
  have one (σ) : ∑ i, t i * (v i σ / h σ) = 1 := by
    simp only [← mul_div_assoc, ← Finset.sum_div, div_eq_one_iff_eq (h0 σ).ne']; simp [← e]
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => mul_lt_mul_of_pos_left (k i) (t0 i)).ne ((one σ).trans (one τ).symm)

end ArtinSoluble.C.Zeta.Cones
