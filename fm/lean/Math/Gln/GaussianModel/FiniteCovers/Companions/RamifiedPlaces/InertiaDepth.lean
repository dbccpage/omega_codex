import Gln.GaussianModel.Foundations.Motives.Crossings.Main

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Motives Filter Topology MeasureTheory Set
open scoped Pointwise

variable {Z Z' : Flow}

theorem le_depth {H : Subgroup Z} {I : Finset Z} {k : Z → ℝ} {θ : Z} {A : ℝ} (mem : ∀ x, x ∈ I ↔ x ∈ H ∧ Z.pos x = 0) (m : θ ∈ H)
    (big : 2 * I.card ≤ Z.exp θ) (pos : ∀ x ∈ H, x ≠ 1 → 0 < k x) (inv : ∀ x, k x⁻¹ * Z.exp x = k x)
    (sum : ∀ j > (0 : ℕ), ∀ x ∈ H, Z.pos x = j * Z.pos θ → ∑ u ∈ I, k (x * u) = A)
    (mul : ∀ x ∈ H, ∀ y ∈ H, x ≠ 1 → y ≠ 1 → x * y ≠ 1 → (k (x * y))⁻¹ ≤ (k x)⁻¹ + (k y)⁻¹ / Z.exp x) {σ} (s : σ ∈ I) (ne : σ ≠ 1) :
    A ≤ 3 * I.card * k σ := by
  classical
  have one : (1 : ℝ) ≤ I.card := mod_cast Finset.card_pos.2 ⟨σ, s⟩
  have pθ : 0 < Z.pos θ := Real.one_lt_exp_iff.1 (show 1 < Z.exp θ by linarith)
  obtain ⟨F, mF, eF, top⟩ : ∃ F ∈ H, Z.pos F = Z.pos θ ∧ ∀ u ∈ I, k (F * u) ≤ k F := by
    obtain ⟨u₀, i₀, top⟩ := I.exists_max_image (fun u => k (θ * u)) ⟨σ, s⟩
    simp only [mem] at i₀ top ⊢
    exact ⟨_, mul_mem m i₀.1, by simp [i₀.2], fun u i => mul_assoc θ .. ▸ top _ ⟨mul_mem i₀.1 i.1, by simp [i.2, i₀.2]⟩⟩
  rw [← eF] at sum pθ; rw [Flow.exp, ← eF, ← Flow.exp] at big
  have off {x} (h : 0 < Z.pos x) : x ≠ 1 := by rintro rfl; simp at h
  have kF := pos F mF (off pθ); have p₁ : 0 < Z.exp F - 1 := by linarith
  have p₀ := Z.exp_pos F
  have memF (j : ℕ) {u} (i : u ∈ I) : F ^ (j + 1) * u ∈ H := mul_mem (pow_mem mF _) ((mem _).1 i).1
  have offF (j : ℕ) {u} (i : u ∈ I) : F ^ (j + 1) * u ≠ 1 := off (by simp [((mem _).1 i).2]; positivity)
  set a := Z.exp F / (Z.exp F - 1) / k F with ha
  have high {u} (i : u ∈ I) (j : ℕ) : (k (F ^ (j + 1) * u))⁻¹ ≤ a + (k (F * u))⁻¹ / Z.exp F ^ j := by
    induction j with
    | zero => simp; positivity
    | succ j ih =>
      have := offF (j + 1) i
      rw [pow_succ' F, mul_assoc] at this ⊢
      grw [mul F mF _ (memF j i) (off pθ) (offF j i) this, ih, ha]
      apply le_of_eq; field_simp; ring
  have low : ∑ _u ∈ I, (a + 0)⁻¹ ≤ A := le_of_tendsto' (x := atTop) (tendsto_finsetSum I fun u _ =>
    (((tendsto_pow_atTop_atTop_of_one_lt (sub_pos.1 p₁)).const_div_atTop (k (F * u))⁻¹).const_add a).inv₀ (by positivity)) fun j =>
      (Finset.sum_le_sum fun u i => inv_le_of_inv_le₀ (pos _ (memF j i) (offF j i)) (high i j)).trans
        (sum (j + 1) j.succ_pos _ (pow_mem mF _) (by simp)).le
  replace low : (I.card - 1 / 2) * k F ≤ A := le_trans (by simp [ha]; field_simp; linarith) low
  have i : F⁻¹ * σ * F ∈ I := (mem _).2 ⟨mul_mem (mul_mem (inv_mem mF) ((mem _).1 s).1) mF, by simp [((mem _).1 s).2]⟩
  have all := sum 1 one_pos F mF (by simp)
  have up : A ≤ I.card * k F := by simpa [all] using I.sum_le_card_nsmul _ _ top
  have half : k F / 2 ≤ k (σ * F) := by
    have := Finset.single_le_sum (f := fun u => k F - k (F * u)) (fun u i => sub_nonneg.2 (top u i)) i
    rw [Finset.sum_sub_distrib, all] at this
    simp only [mul_assoc, mul_inv_cancel_left, Finset.sum_const, nsmul_eq_mul] at this; linarith
  obtain ⟨mσ, zero⟩ := (mem _).1 s
  have kσ := pos σ mσ ne
  have := mul (σ * F) (mul_mem mσ mF) F⁻¹ (inv_mem mF) (off (by simpa [zero])) (inv_ne_one.2 (off pθ)) (by simpa)
  grw [mul_inv_cancel_right, ← half, eq_div_of_mul_eq p₀.ne' (inv F), show Z.exp (σ * F) = Z.exp F by simp [Flow.exp, zero]] at this
  field_simp at this
  nlinarith

variable {L : Lin} [World L] [Sheaves L] [Places L] (c : GaussianFoundations.Curve L Z) [Arith c] (q : Onto Z Z') (p : Nat.Primes)

theorem isCompact_fibre (x : Z') : IsCompact (q ⁻¹' {x}) :=
  (isCompact_level (Z'.pos x)).of_isClosed_subset (isClosed_singleton.preimage q.hom.continuous) fun z (e : _ = _) => by simp [← e, q.pos_hom]

theorem ae_depth : ∀ᵐ v, 0 < c.ord p v → ∀ Δ : Finset Z', (∀ u ∈ c.stab v, Z.pos u = 0 → q u ∈ Δ) → 2 * Δ.card ≤ (p : ℝ) →
    ∀ σ ∈ c.stab v, Z.pos σ = 0 → q σ ≠ 1 → Real.log p * c.ord p v ≤ 3 * Δ.card * (c.κ v).real (q ⁻¹' {q σ}) := by
  classical
  filter_upwards [ae_over c p, ae_all_iff.2 fun j : ℕ+ => level_eq c p j.ne_zero] with v o all pos Δ sub big σ s zero ne
  replace o := o pos
  let H := (c.stab v).map q.hom.toMonoidHom
  let I := Δ.filter fun x => x ∈ H ∧ Z'.pos x = 0
  have mem (x) : x ∈ I ↔ x ∈ H ∧ Z'.pos x = 0 :=
    Finset.mem_filter.trans (and_iff_right_of_imp (by rintro ⟨⟨u, m, rfl⟩, z⟩; exact sub u m ((q.pos_hom _).symm.trans z)))
  have card : (I.card : ℝ) ≤ Δ.card := mod_cast Finset.card_filter_le ..
  have off {x : Z'} (n : x ≠ 1) : 1 ∉ q ⁻¹' {x} := by simpa using n.symm
  have fin {x : Z'} (n : x ≠ 1) : c.κ v (q ⁻¹' {x}) ≠ ⊤ := (o.radon.finite (isCompact_fibre q x) (subset_compl_singleton_iff.2 (off n))).ne
  have lev (x) : q ⁻¹' {x} ⊆ level Z (Z'.pos x) := fun z (e : _ = _) => by simp [← e, q.pos_hom]
  have heavy (x) (m : x ∈ H) (n : x ≠ 1) : 0 < (c.κ v).real (q ⁻¹' {x}) := by
    refine ENNReal.toReal_pos (ne_of_gt ?_) (fin n)
    obtain ⟨u, m, rfl⟩ := m
    have near : ∀ᶠ z in 𝓝 u, |Z.pos (u⁻¹ * z)| < Real.log p := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using log_pos p)
    have apart : ∀ᶠ z in 𝓝 u, q (u⁻¹ * z) ∉ Δ.erase 1 :=
      ((Δ.erase 1).finite_toSet.isClosed.isOpen_compl.preimage (q.hom.continuous.comp (continuous_const_mul _))).mem_nhds (by simp)
    refine o.pos m (by rintro rfl; simp at n) ((near.and apart).mono fun z h k => ?_)
    have j := mul_mem (inv_mem m) k
    exact (inv_mul_eq_one.1 (by simpa using not_imp_comm.1 (Finset.mem_erase_of_ne_of_mem · (sub _ j (o.length.short _ j h.1))) h.2)).symm
  obtain ⟨θ, m, e⟩ := o.length.mem
  grw [← card]
  refine le_depth (θ := q θ) (k := fun x => (c.κ v).real (q ⁻¹' {x})) mem ⟨θ, m, rfl⟩ (by rw [Flow.exp, q.pos_hom, e, exp_log]; linarith) heavy
    (fun x => .trans (by congr 2; ext; simp [inv_eq_iff_eq_inv]) (o.real_inv (lev x))) (fun j n x m k => ?_) (fun x a y b i j k => ?_)
    ((mem _).2 ⟨⟨σ, s, rfl⟩, (q.pos_hom _).trans zero⟩) ne
  · rw [q.pos_hom, e] at k
    have ne {u} (i : u ∈ I) : x * u ≠ 1 := fun h => by simpa [k, ((mem _).1 i).2, n.ne', -Real.log_eq_zero, (log_pos p).ne'] using congrArg Z'.pos h
    rw [← measureReal_biUnion_finset (f := fun u => q ⁻¹' {x * u}) (fun a _ b _ h => .preimage _ (by simpa))
      (fun _ _ => (isCompact_fibre ..).measurableSet) fun _ i => fin (ne i), ← all ⟨j, n⟩]
    refine measureReal_congr (eventuallyEqSet_iff.2 (o.ae_mem.mono fun z h => ?_))
    simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem, PNat.mk_coe, ← q.pos_hom z]
    exact ⟨fun ⟨u, i, h⟩ => by simp [h, k, i.2], fun i => ⟨x⁻¹ * q z, ⟨mul_mem (inv_mem m) ⟨z, h, rfl⟩, by simp [i, k]⟩, by simp⟩⟩
  · have prod : q ⁻¹' {x} * q ⁻¹' {y} ⊆ q ⁻¹' {x * y} := mul_subset_iff.2 (by simp +contextual)
    have t := (binomial c).mul o.1.1 (isCompact_fibre q x) (isCompact_fibre q y) (off i) (off j) (fun m => off k (prod m)) (Z'.exp_pos x)
      (fun z m => (congrArg Real.exp (lev x m)).ge) (mul_inv_cancel₀ (heavy x a i).ne').ge (mul_inv_cancel₀ (heavy y b j).ne').ge
    have := Z'.exp_pos x
    grw [measureReal_mono prod (fin k)] at t
    exact (inv_le_iff_one_le_mul₀' (heavy _ (mul_mem a b) k)).2 t

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
