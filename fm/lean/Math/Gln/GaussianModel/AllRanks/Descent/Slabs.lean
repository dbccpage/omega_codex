import Gln.GaussianModel.AllRanks.Descent.AperiodicStep
import Gln.GaussianModel.AllRanks.Line.AdelicCoordinates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Order.Archimedean

noncomputable section
namespace Grand.Descent
open MeasureTheory Filter Topology Set 𝔸

variable {n : ℕ}

def unitBox (n : ℕ) : Set (Fin n → 𝔸) := pi univ fun _ => Ioo 0 1 ×ˢ Zhat

theorem isOpen_unitBox : IsOpen (unitBox n) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo.prod isOpen_Zhat

theorem volume_pi_Ioo_prod_Zhat (a : Fin n → ℝ) : volume (pi univ fun i => Ioo 0 (a i) ×ˢ (Zhat : Set 𝔸f)) = ∏ i, .ofReal (a i) := by
  rw [volume_pi_pi]; simp [Measure.volume_eq_prod]

theorem add_mem_Ioo {m i : ℕ} {t : ℝ} (h : t ∈ Ioo 0 (1 / m : ℝ)) : i • (1 / m : ℝ) + t ∈ Ioo (i / m : ℝ) ((i + 1) / m) := by
  rw [nsmul_eq_mul, mul_one_div, add_div]; exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem hasSlabs_unitBox [NeZero n] : HasSlabs (unitBox n) univ := fun m p => by
  refine ⟨Pi.single 0 (1 / m, 0), trivial, .mk' (fun u => ((u 0).1 : UnitAddCircle)) (by simp), pi univ fun i => Ioo 0 (if i = 0 then (1 / m : ℝ) else 1) ×ˢ Zhat,
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo.prod isOpen_Zhat, by rw [volume_pi_Ioo_prod_Zhat]; simp [apply_ite ENNReal.ofReal], fun i l u h => ?_⟩
  have z := add_mem_Ioo (i := i) (m := m) (t := (u 0).1) (by simpa using (h 0 trivial).1)
  refine ⟨fun k _ => ?_, _, z, congrArg _ (by simp)⟩
  obtain rfl | n := eq_or_ne k 0
  · refine ⟨?_, by simpa using (h 0 trivial).2⟩
    have sub : Ioo (i / m : ℝ) ((i + 1) / m) ⊆ Ioo 0 1 := Ioo_subset_Ioo (by positivity) ((div_le_one (by simpa)).2 (by exact_mod_cast l))
    simpa using sub z
  simpa [n] using h k trivial

theorem eq_zero_of_bounded {K : Set (Fin n → 𝔸)} (c : IsCompact K) {u} (h : ∀ q : ℚ, q • u ∈ K) : u = 0 := by
  ext i
  · obtain ⟨b, l⟩ := c.bddAbove_image (f := fun u => |(u i).1|) (by fun_prop)
    by_contra n
    obtain ⟨m, lt⟩ := exists_nat_gt (b / |(u i).1|)
    exact ((div_lt_iff₀ (abs_pos.2 n)).1 lt).not_ge (by simpa [Rat.smul_def] using l ⟨_, h m, rfl⟩)
  obtain ⟨M, l, z⟩ := ((eventually_subset_multiples (c.image (f := fun u => (u i).2) (by fun_prop))).and divisible_ne_zero).exists
  refine eq_zero_of_multiples fun N n => ?_
  simpa [z] using (smul_mem_multiples_iff (q := (N * M : ℚ)⁻¹) (by simp [n, z])).1 (l _ ⟨_, h _, rfl⟩)

theorem exists_character : ∃ χ : 𝕋 →+ UnitAddCircle, Continuous χ ∧ ∀ x, (∀ q : ℚ, χ (q • x) = 0) → x = 0 := by
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  have he x : e x = AddCircle.toCircle x := AddCircle.homeomorphCircle_apply ..
  let χ : 𝔸 →+ UnitAddCircle := .mk' (fun x => e.symm (psi x)) fun x y => by
    rw [e.symm_apply_eq, he, AddCircle.toCircle_add, ← he, ← he]; simp [AddChar.map_add_eq_mul]
  have zero {x} : χ x = 0 ↔ psi x = 1 := e.symm_apply_eq.trans (by simp [he])
  refine ⟨QuotientAddGroup.lift _ χ fun _ ⟨q, e⟩ => zero.2 (e ▸ psi_algebraMap q),
    isOpenQuotientMap_phase.continuous_comp_iff.1 (e.symm.continuous.comp continuous_psi), fun x h => ?_⟩
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_phase.surjective x
  have h (q r : ℚ) : psi (q • (x - algebraMap ℚ 𝔸 r)) = 1 := zero.1 (.trans (by
    rw [← sub_zero (phase x), ← phase_eq_zero.2 ⟨r, rfl⟩, ← map_sub, ← map_smul]; rfl) (h q))
  obtain ⟨r, m⟩ := exists_sub_mem_Zhat x.2
  obtain ⟨a, e⟩ := fourierChar_eq_one.1 ((psi_eq m).symm.trans (by simpa only [map_zero, sub_zero, one_smul] using h 1 0))
  have h q := h q (r + a)
  obtain ⟨y, e⟩ : ∃ y, x - algebraMap ℚ 𝔸 (r + a) = (0, y) := ⟨_, Prod.ext (by simp [e]) rfl⟩
  obtain rfl : y = 0 := eq_zero_of_multiples fun N n => (mem_multiples_iff (by simpa)).2 (psi_finite_eq_one.1 (by simpa only [e, Prod.smul_mk, smul_zero] using h _))
  exact phase_eq_zero.2 ⟨_, (sub_eq_zero.1 e).symm⟩

theorem hasSlabs_phases {K : Submodule ℚ 𝕋} (c : IsClosed (K : Set 𝕋)) (ne : K ≠ ⊥) : HasSlabs (unitBox n ×ˢ univ) ({0} ×ˢ (K : Set 𝕋)) := fun m p => by
  obtain ⟨χ, cont, sep⟩ := exists_character
  let H : AddSubgroup ℝ := (K.toAddSubgroup.map χ).comap (QuotientAddGroup.mk' _)
  have closed : IsClosed (H : Set ℝ) := (c.isCompact.image cont).isClosed.preimage (AddCircle.continuous_mk' 1)
  have onto (t : ℝ) : ∃ x ∈ K, χ x = t := closed.closure_subset ((H.dense_or_cyclic.resolve_right fun ⟨a, e⟩ => by
    obtain ⟨N, one⟩ := AddSubgroup.mem_closure_singleton.1 (e ▸ ⟨0, K.zero_mem, by simp [AddCircle.coe_period]⟩ : (1 : ℝ) ∈ AddSubgroup.closure {a})
    have n : (N : ℚ) ≠ 0 := by rw [Int.cast_ne_zero]; rintro rfl; simp at one
    refine ne (K.eq_bot_iff.2 fun x i => sep x fun q => ?_)
    obtain ⟨t, h⟩ := QuotientAddGroup.mk_surjective (χ ((q / N) • x))
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (e ▸ ⟨_, K.smul_mem _ i, h.symm⟩ : t ∈ AddSubgroup.closure {a})
    rw [← mul_div_cancel₀ q n, mul_smul, Int.cast_smul_eq_zsmul, map_zsmul, ← h, ← AddCircle.coe_zsmul, smul_comm, one, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]) t)
  have mp : MeasurePreserving χ := χ.measurePreserving cont (QuotientAddGroup.mk_surjective.forall.2 fun t => (onto t).imp fun _ => And.right) (by simp)
  obtain ⟨γ, mem, e⟩ := onto (1 / m)
  have o : IsOpen ((↑) '' Ioo 0 (1 / m : ℝ) : Set UnitAddCircle) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  refine ⟨(0, γ), ⟨rfl, mem⟩, χ.comp (.snd ..), _, isOpen_unitBox.prod (o.preimage cont), ?_, fun i _ u ⟨b, t, h, z⟩ =>
    ⟨by simpa using b, _, add_mem_Ioo h, by rw [AddCircle.coe_add, AddCircle.coe_nsmul, z, ← e]; simp⟩⟩
  have sub : Ioo 0 (1 / m : ℝ) ⊆ Ioc 0 (0 + 1) := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right (by simpa using Nat.cast_inv_le_one m))
  rw [Measure.volume_eq_prod, Measure.prod_prod, unitBox, volume_pi_Ioo_prod_Zhat, mp.measure_preimage o.nullMeasurableSet,
    AddCircle.add_projection_respects_measure 1 0 o.measurableSet,
    InjOn.preimage_image_inter (fun _ a _ b => (AddCircle.coe_eq_coe_iff_of_mem_Ioc a b).1) sub]
  simp

instance : Nontrivial 𝕋 := ⟨phase (1, 0), 0, fun h => by
  obtain ⟨q, e⟩ := phase_eq_zero.1 h
  obtain rfl : q = 0 := by simpa using congrArg Prod.snd e
  simpa using congrArg Prod.fst e⟩

end Grand.Descent
