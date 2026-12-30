import Gln.GaussianModel.Arakelov.HermitianLineBundles.KoszulExactness

namespace Arakelov.Locus
open MvPolynomial hiding funext
open Filter Finset Real Analysis
variable {σ ι A : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℂ A] (Y : Locus σ ι A) {τ : Maass.Scale} {r : ℕ}

theorem exists_axes (dvd : ∀ n > 0, ∀ᶠ i in τ.𝒰, n ∣ τ.N i) (l : Fintype.card σ ≤ r) : ∃ x : Fin (r + 1) → τ → A, Y.IsAxes x := by
  have (n : ℕ) : ∃ m > 0, ∃ t : Fin (r + 1) → A, Y.IsBase (m • .unit) ((m : ℕ) * (1 / (n + 1))) t := by
    obtain _ | _ := isEmpty_or_nonempty ι
    · exact ⟨1, one_pos, 1, fun _ => Sec.one.mono (by simp) (Subsingleton.elim ..), fun _ => ⟨0, by simp; positivity⟩⟩
    · exact Positive.unit.exists_fin one_ne_zero (l.trans r.le_succ) (by positivity)
  choose m pos s base using this
  obtain ⟨T, sub, count, dense⟩ := exists_dense (Y := Y) {D | Y.Positive (D - .unit)} fun D h => by simpa using h.continuous
  obtain ⟨E, rfl⟩ := count.exists_eq_range ((dense .unit (Positive.const 0).cast 1 one_pos).imp fun _ => And.left)
  obtain ⟨n, top, h⟩ := τ.exists_slow fun n => (dvd _ (pos n)).and <| (eventually_all_finset (range n)).2 fun j _ =>
    (base n).exact dvd (pos n) (by positivity) .unit (by simp) (sub ⟨j, rfl⟩)
  refine ⟨fun j i => s (n i) j ^ (τ.N i / m (n i)), fun j => .of_sec (h.mono fun i h => ?_), fun {D} k ε p => ?_⟩
  · exact (((base _).sec j).pow _).cast (by rw [smul_smul, Nat.div_mul_cancel h.1])
  obtain ⟨_, ⟨j, rfl⟩, e, near⟩ := dense D k (ε / 4) (by positivity)
  filter_upwards [h, top.eventually_gt_atTop j, top.eventually ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Fintype.card (Fin (r + 1)) + 2 : ℝ)).eventually_le_const
    (u := ε / 2) (by simpa))] with i h l small using ((h.2 j (mem_range.2 l)).near e near).mono (by linarith)

theorem exists_lift : ∃ B : ℝ, ∀ (a : ι → ℕ) e f, Y.Sec ((a ·), fun _ => e) f →
    ∃ p ∈ Y.forms (a ·), Y.reduce p = f ∧ ∀ m, ‖p.coeff m‖ ≤ Real.exp (e + B * (∑ i, a i + 1)) := by
  have sum (a : ι → ℕ) : ∑ i, a i • ((Pi.single i 1, 0) : MetrisedLineBundle σ ι) = ((a · : ι → ℚ), 0) := by ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  have h : Y.Toric Y.block (Y.reduce ∘ X) (fun i => (Pi.single i 1, 0)) fun _ => Fintype.card σ := by
    refine ⟨fun s => ⟨X_mem s, fun v => by simpa using norm_le_one v s⟩, fun i v => ?_, by simp [Prod.fst_sum], fun g _ => by rw [sum, ← aeval_unique]; rfl⟩
    by_contra! h
    have := (v.2.2 i).ge.trans (sum_le_card_nsmul _ _ (exp (-Fintype.card σ)) fun s m =>
      (pow_le_of_le_one (norm_nonneg _) (norm_le_one v s) two_ne_zero).trans (by simpa using (h s (mem_filter.1 m).2).le))
    grw [nsmul_eq_mul, card_le_univ] at this
    simp [exp_neg, le_mul_inv_iff₀ (exp_pos _)] at this; linarith [add_one_le_exp (Fintype.card σ)]
  obtain ⟨d, ⟨j⟩⟩ := Finite.exists_equiv_fin σ
  obtain ⟨C, h⟩ := (h.comp j.symm).reduce one_pos
  refine ⟨|C| + Fintype.card σ + 1, fun a e f sec => ?_⟩
  obtain ⟨G, hom, rfl⟩ := sec.mem
  have eq : aeval ((Y.reduce ∘ X) ∘ j.symm) (rename j G) = Y.reduce.toLinearMap G := by rw [aeval_rename, Function.comp_assoc, j.symm_comp_self, Function.comp_id, ← aeval_unique]; rfl
  rw [← eq] at sec ⊢
  obtain ⟨F, k, eq, l⟩ := h a e (rename j G) (fun α n => by
    obtain ⟨α, rfl, c⟩ := coeff_rename_ne_zero _ _ _ n
    simpa [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj j.injective, wt] using hom c) (sec.cast (by rw [sum]; ext <;> simp))
  rw [← eq]
  refine ⟨rename j.symm F, fun α n => ?_, by nth_rw 1 [aeval_unique Y.reduce]; exact aeval_rename .., coeff_le fun z one => ?_⟩
  · obtain ⟨α, rfl, c⟩ := coeff_rename_ne_zero _ _ _ n
    simp [← k c, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj j.symm.injective, wt]
  · grw [eval_rename, eval_le_total zero_le_one (z := z ∘ j.symm) fun _ => (one _).le, l, exp_le_exp, ← sum_mul, ← Nat.cast_sum]
    nlinarith [le_abs_self C, abs_nonneg C, (∑ i, a i).cast_nonneg (α := ℝ)]

variable {Y} in
theorem exists_small {κ : τ → Type} (D : ∀ i, κ i → MetrisedLineBundle σ ι) {P : ∀ i, (κ i → A) → Prop}
    (h : ∀ ε > 0, ∀ᶠ i in τ.𝒰, ∃ g, (∀ k, Y.Sec (τ.N i • (D i k + .const ε)) (g k)) ∧ P i g) :
    ∃ g : ∀ i, κ i → A, (∀ ε > 0, ∀ᶠ i in τ.𝒰, ∀ k, Y.Sec (τ.N i • (D i k + .const ε)) (g i k)) ∧ ∀ᶠ i in τ.𝒰, P i (g i) := by
  obtain ⟨n, top, h⟩ := τ.exists_slow fun n => h (1 / (n + 1)) (by positivity)
  obtain ⟨g, h⟩ := skolem.1 h
  refine ⟨g, fun ε p => ?_, h.mono fun _ => And.right⟩
  filter_upwards [h, top.eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p)] with i h l k
  exact (h.1 k).mono fun _ => by simp; gcongr; simpa using l

variable {Y} in
theorem IsAxes.divide {x : Fin (r + 1) → τ → A} (h : Y.IsAxes x) {D f} (k : Y.Small D f) (pos : Y.Positive (D - (r + 2) • .unit)) :
    ∃ g : _ → τ → A, (∀ j, Y.Small (D - .unit) (g j)) ∧ ∀ᶠ i in τ.𝒰, ∑ j, x j i * g j i = f i := by
  obtain ⟨g, a, b⟩ := exists_small (Y := Y) (fun _ _ => D - .unit) (P := fun i g => ∑ j, x j i * g j = f i) fun ε p => by
    filter_upwards [h.exact (D := D - Fintype.card (Fin (r + 1)) • .unit) (pos.cast (by rw [Fintype.card_fin]; module)) _ (half_pos p), k _ (half_pos p)] with i h k
    simpa only [add_halves] using Exact.divide h k
  exact ⟨Function.swap g, fun j ε p => (a ε p).mono fun _ h => h j, b⟩

end Arakelov.Locus
