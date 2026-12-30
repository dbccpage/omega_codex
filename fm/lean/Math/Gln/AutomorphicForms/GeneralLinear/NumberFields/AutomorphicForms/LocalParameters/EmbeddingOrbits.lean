import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements

open NumberField Complex RamanujanSelberg MeasureTheory QuaternionForms MulAction
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local.EmbeddingsAndPlaces₂

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {F F' : LG p → ℂ} {g : LG p}

instance act : MulAction (WeilGroup p) (K →+* PadicAlgCl p) where
  smul := move
  one_smul t := RingHom.ext fun x => one_smul (WeilGroup p) (t x)
  mul_smul a b t := RingHom.ext fun x => mul_smul a b (t x)

theorem mem_embeddingStabilizer_iff_smul_eq {t : K →+* PadicAlgCl p} : g ∈ CompletionLanglandsSubgroup t ↔ g.1 • t = t := by
  simp only [CompletionLanglandsSubgroup, Subgroup.mem_comap, Subgroup.mem_iInf, mem_stabilizer_iff, RingHom.ext_iff]; rfl

theorem deg_mul (a b : WeilGroup p) : WeilGroup.deg (a * b) = WeilGroup.deg a + WeilGroup.deg b := rfl
theorem deg_inv (a : WeilGroup p) : WeilGroup.deg a⁻¹ = -WeilGroup.deg a := rfl
theorem deg_inertia (τ : WeilGroup.inertia p) : WeilGroup.deg τ.1 = 0 := Local.Fields.mem_inertia.1 τ.2

theorem cont (hF : Continuous F) (g : LG p) : Continuous fun τ : WeilGroup.inertia p => F (g * (τ.1, 1)) := by fun_prop

theorem intg {E : Type} [NormedAddCommGroup E] {f : WeilGroup.inertia p → E} (h : Continuous f) : Integrable f Measure.haar :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mean_sub (hF : Continuous F) (hF' : Continuous F') (a : ℂ) : mean (fun x => F x - a * F' x) g = mean F g - a * mean F' g := by
  simp only [mean, average_eq]
  rw [integral_sub (intg (cont hF g)) ((intg (cont hF' g)).const_mul a), integral_const_mul, smul_sub, mul_smul_comm]

theorem mean_congr {a : ℂ} (h : ∀ x : LG p, WeilGroup.deg x.1 = WeilGroup.deg g.1 → F x = a * F' x) : mean F g = a * mean F' g := by
  simp only [mean, average_eq]
  rw [mul_smul_comm, ← integral_const_mul]
  congr 2; funext τ
  exact h _ (by rw [Prod.fst_mul, deg_mul, deg_inertia, add_zero])

theorem mean_normSq (hF : Continuous F) : ∃ r : ℝ, 0 ≤ r ∧ mean (fun x => normSq (F x)) g = r ∧ (r = 0 → F g = 0) := by
  have c := continuous_normSq.comp (cont hF g)
  refine ⟨⨍ τ : WeilGroup.inertia p, normSq (F (g * (τ.1, 1))) ∂Measure.haar, average_nonneg fun _ => normSq_nonneg _,
    by simp only [mean, average_eq', integral_complex_ofReal], fun h => ?_⟩
  rw [average_eq, smul_eq_zero, inv_eq_zero, or_iff_right measureReal_univ_ne_zero,
    integral_eq_zero_iff_of_nonneg (fun _ => normSq_nonneg _) (intg c)] at h
  simpa [Prod.mk_one_one] using congrFun ((c.ae_eq_iff_eq _ continuous_zero).1 h) 1

theorem mean_conj (hF : Continuous F) (w : WeilGroup p) : mean (fun x => F ((w, 1) * x * (w, 1)⁻¹)) g = mean F g := by
  let c : WeilGroup.inertia p := ⟨g.1⁻¹ * (w * g.1 * w⁻¹), Local.Fields.mem_inertia.2 (by simp only [deg_mul, deg_inv]; ring)⟩
  have h := (measurePreserving_mul_left Measure.haar c).comp (MonoidHom.measurePreserving (μ := Measure.haar)
    (f := (MulAut.conjNormal w : MulAut (WeilGroup.inertia p)).toMonoidHom)
    (continuous_induced_rng.2 (show Continuous fun τ : WeilGroup.inertia p => w * τ.1 * w⁻¹ by fun_prop)) (MulEquiv.surjective _) rfl)
  have e := integral_map (μ := Measure.haar) h.measurable.aemeasurable (cont hF g).aestronglyMeasurable
  rw [h.map_eq] at e
  simp only [mean, average_eq, e]
  congr 2; funext τ; congr 1
  ext1 <;> simp [c, mul_assoc]

abbrev ram (t : K →+* PadicAlgCl p) : ℕ := (stabilizer (WeilGroup.inertia p) t).index

theorem avg {t : K →+* PadicAlgCl p} (ho : IsOpen (CompletionLanglandsSubgroup t : Set (LG p))) (hg : g ∈ CompletionLanglandsSubgroup t) (h : ∀ x ∉ CompletionLanglandsSubgroup t, F x = 0) :
    ⨍ τ in {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}, F (g * (τ.1, 1)) ∂Measure.haar = ram t * mean F g ∧
      ((∀ x ∈ CompletionLanglandsSubgroup t, F x = 1) → ram t * mean F g = 1) := by
  have m : MeasurableSet {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t} :=
    (ho.preimage (continuous_subtype_val.prodMk continuous_const)).measurableSet
  have e : {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t} = stabilizer (WeilGroup.inertia p) t := Set.ext fun τ => mem_embeddingStabilizer_iff_smul_eq
  have : (stabilizer (WeilGroup.inertia p) t).FiniteIndex := ⟨by rw [index_stabilizer]; exact Set.ncard_ne_zero_of_mem (mem_orbit_self t)⟩
  have i := (stabilizer (WeilGroup.inertia p) t).index_mul_measure (e ▸ m) Measure.haar
  rw [← e] at i
  have : ⨍ τ in {τ : WeilGroup.inertia p | (τ.1, 1) ∈ CompletionLanglandsSubgroup t}, F (g * (τ.1, 1)) ∂Measure.haar = ram t * mean F g := by
    rw [setAverage_eq, setIntegral_eq_integral_of_forall_compl_eq_zero (s := {τ | _}) fun τ hτ => by exact h _ (mt (mul_mem_cancel_left hg).1 hτ), mean, average_eq,
      measureReal_def _ Set.univ, ← i, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv, real_smul, real_smul]
    push_cast
    rw [mul_assoc, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 this.index_ne_zero), measureReal_def]
  refine ⟨this, fun h1 => ?_⟩
  rw [← this, setAverage_congr_fun m (g := fun _ => 1) (.of_forall fun τ hτ => h1 _ (mul_mem hg hτ)), setAverage_const _ (measure_ne_top _ _)]
  intro z
  simp [z, eq_comm (a := (0 : ENNReal)), NeZero.ne] at i

theorem count {A : Finset (K →+* PadicAlgCl p)} {t : K →+* PadicAlgCl p} {f : ℕ} (hA : ∀ w : WeilGroup p, w • t ∈ A ∧ ram (w • t) = ram t)
    (hf : ∀ w : WeilGroup p, w • t = t → (f : ℤ) ∣ WeilGroup.deg w) (h : ∑ s ∈ A, (ram s : ℝ)⁻¹ = f) : ∀ s ∈ A, ∃ w : WeilGroup p, w • t = s := by
  obtain ⟨Φ, hΦ⟩ := Local.deg_surjective (p := p) 1
  have pos : ∀ s : K →+* PadicAlgCl p, (0 : ℝ) < ram s := fun s => by
    rw [Nat.cast_pos, ram, index_stabilizer]; exact (Set.ncard_pos).2 ⟨s, mem_orbit_self s⟩
  let O := (orbit (WeilGroup p) t).toFinset
  have c : f * ram t ≤ O.card := by
    rw [ram, index_stabilizer, Set.ncard_eq_toFinset_card', ← Finset.card_range f, ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun x => Φ ^ x.1 • x.2) ?_ ?_
    · rintro ⟨i, s⟩ hs
      obtain ⟨τ, rfl⟩ := Set.mem_toFinset.1 (Finset.mem_product.1 hs).2
      exact Set.mem_toFinset.2 ⟨Φ ^ i * τ.1, mul_smul ..⟩
    · rintro ⟨i, s⟩ hs ⟨j, s'⟩ hs' (e : Φ ^ i • s = Φ ^ j • s')
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, Set.mem_toFinset] at hs hs'
      obtain ⟨hi, τ, rfl⟩ := hs
      obtain ⟨hj, τ', rfl⟩ := hs'
      have := hf ((Φ ^ j * τ'.1)⁻¹ * (Φ ^ i * τ.1)) (by rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul]; exact e)
      simp only [deg_mul, deg_inv, deg_inertia, Local.Fields.deg_pow, hΦ] at this
      obtain rfl : i = j := by have := Int.eq_zero_of_abs_lt_dvd this (abs_lt.2 (by omega)); omega
      exact Prod.ext rfl (smul_left_cancel _ e)
  intro s hs
  by_contra n
  have := Finset.sum_lt_sum_of_subset (s := O) (f := fun s => (ram s : ℝ)⁻¹) (fun _ h => by obtain ⟨w, rfl⟩ := Set.mem_toFinset.1 h; exact (hA w).1)
    hs (mt Set.mem_toFinset.1 n) (inv_pos.2 (pos s)) fun s _ _ => (inv_pos.2 (pos s)).le
  rw [h, Finset.sum_eq_card_nsmul (b := (ram t : ℝ)⁻¹) (fun _ h => by obtain ⟨w, rfl⟩ := Set.mem_toFinset.1 h; rw [(hA w).2]),
    nsmul_eq_mul, mul_inv_lt_iff₀ (pos t)] at this
  exact this.not_ge (by exact_mod_cast c)

end GeneralLinearForms.Local.EmbeddingsAndPlaces₂
