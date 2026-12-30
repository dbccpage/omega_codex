import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.DegreeCharacters
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.UnitPowers
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.CoefficientAlgebra
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters
open KOfC
variable {p : ℕ} [Fact p.Prime]
private theorem pw (v : PadicAlgCl p) (hv : ‖v - 1‖ < 1) : ∃ κ : AddChar ℤ_[p] (PadicAlgCl p), Continuous κ ∧ κ 1 = v := by
  let E := IntermediateField.adjoin ℚ_[p] {v}
  have : FiniteDimensional ℚ_[p] E := fd1 v
  let : NormedAlgebra ℚ_[p] E := { (inferInstance : Algebra ℚ_[p] E) with norm_smul_le := fun a x => norm_smul_le a x.1 }
  have : CompleteSpace E := FiniteDimensional.complete ℚ_[p] E
  have : IsBoundedSMul ℤ_[p] E := IsBoundedSMul.of_norm_smul_le fun a x => by
    change ‖(a : ℚ_[p]) • x‖ ≤ _
    rw [norm_smul]; rfl
  have : IsUltrametricDist E := ⟨fun a b c => IsUltrametricDist.dist_triangle_max a.1 b.1 c.1⟩
  let r : E := ⟨v, IntermediateField.mem_adjoin_simple_self _ v⟩ - 1
  have hr := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := r) hv
  refine ⟨E.val.toRingHom.toMonoidHom.compAddChar (PadicInt.addChar_of_value_at_one r hr),
    continuous_subtype_val.comp (PadicInt.continuous_addChar_of_value_at_one hr), ?_⟩
  simp [r]
private theorem tf (v : PadicAlgCl p) (h1 : ‖v‖ = 1) (hv : ‖v - 1‖ < ‖(p : PadicAlgCl p)‖) (h : IsOfFinOrder v) : v = 1 := by
  by_contra hne
  obtain ⟨q, hq, k, hk⟩ := Nat.exists_prime_and_dvd (n := orderOf v) (by simpa using hne)
  have h0 := h.orderOf_pos
  have k0 : k ≠ 0 := by rintro rfl; omega
  have h2 : v ^ k ≠ 1 := pow_ne_one_of_lt_orderOf k0 (by rw [hk]; exact lt_mul_of_one_lt_left (by omega) hq.one_lt)
  have h3 : ∑ i ∈ Finset.range q, (v ^ k) ^ i = 0 := by
    have := mul_geom_sum (v ^ k) q
    rw [← pow_mul, mul_comm k, ← hk, pow_orderOf_eq_one, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h2)
  have h4 : ‖∑ i ∈ Finset.range q, ((v ^ k) ^ i - 1)‖ ≤ ‖v - 1‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => by rw [← pow_mul]; exact pw1 v h1 _
  rw [Finset.sum_sub_distrib, h3] at h4
  have h5 : ‖(q : PadicAlgCl p)‖ < ‖(p : PadicAlgCl p)‖ := lt_of_le_of_lt (by simpa using h4) hv
  have e : ∀ n : ℕ, ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := fun n => by rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
  rw [e, e] at h5
  have := Padic.norm_natCast_lt_one_iff.1 (h5.trans Padic.norm_p_lt_one)
  rw [← (Nat.prime_dvd_prime_iff_eq Fact.out hq).1 this] at h5
  exact h5.false
theorem k1_holds : K1 := by
  intro p _ T hT
  have h1 : ∀ ε > 0, ∃ M, 1 ≤ M ∧ ∀ u ∈ T, ‖(u : PadicAlgCl p) ^ M - 1‖ ≤ ε := fun ε hε => by
    choose! m a b using fun u (hu : u ∈ T) => KrasnerApproximation.exists_norm_pow_sub_one_le_of_isCompact u.1 (hT u hu) _ (cpt _ (fd1 u.1))
      (fun n => ⟨pow_mem (IntermediateField.mem_adjoin_simple_self _ _) n, by simp [hT u hu]⟩) ε hε
    refine ⟨∏ u ∈ T, m u, Nat.succ_le_of_lt (Finset.prod_pos a), fun u hu => ?_⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m hu
    rw [hk, pow_mul]
    exact (pw1 _ (by simp [hT u hu]) k).trans (b u hu)
  refine ⟨h1, ?_⟩
  have p0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨d, hd, h2⟩ := h1 _ (half_pos p0)
  have h3 : ∀ u ∈ Subgroup.closure (T : Set (PadicAlgCl p)ˣ), ‖u.1‖ = 1 ∧ ‖u.1 ^ d - 1‖ < ‖(p : PadicAlgCl p)‖ := fun u hu => by
    induction hu using Subgroup.closure_induction with
    | mem x hx => exact ⟨hT x hx, (h2 x hx).trans_lt (half_lt_self p0)⟩
    | one => simpa using p0
    | mul x y _ _ a b =>
      refine ⟨by simp [a.1, b.1], ?_⟩
      rw [show (x * y).1 ^ d - 1 = x.1 ^ d * (y.1 ^ d - 1) + (x.1 ^ d - 1) by rw [Units.val_mul, mul_pow]; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by simpa [a.1] using b.2) a.2)
    | inv x _ a =>
      refine ⟨by simp [a.1], ?_⟩
      rw [show (x⁻¹).1 ^ d - 1 = -(x⁻¹).1 ^ d * (x.1 ^ d - 1) by rw [mul_sub, neg_mul, ← mul_pow]; simp; ring]
      simpa [a.1] using a.2
  choose κ kc k1 using fun u : Subgroup.closure (T : Set (PadicAlgCl p)ˣ) => pw (u.1.1 ^ d) ((h3 _ u.2).2.trans_le (IsUltrametricDist.norm_natCast_le_one _ p))
  have un : ∀ {a b : AddChar ℤ_[p] (PadicAlgCl p)}, Continuous a → Continuous b → a 1 = b 1 → a = b := fun a b c =>
    PadicInt.denseRange_natCast.addChar_eq_of_eval_one_eq a b c
  refine ⟨d, MonoidHom.mk' (fun u t => (κ u).toMonoidHom.toHomUnits (Multiplicative.ofAdd t)) fun u v => funext fun t => Units.ext ?_, hd,
    fun u => ⟨kc u, fun s t => Units.ext ((κ u).map_add_eq_mul s t), Units.ext (k1 u), fun h => ?_, fun h s t e => ?_⟩⟩
  · exact DFunLike.congr_fun (un (b := κ u * κ v) (kc (u * v)) ((kc u).mul (kc v)) (by simp [k1, mul_pow])) t
  · exact Subtype.ext (Units.ext (tf _ (by simp [(h3 _ u.2).1]) (h3 _ u.2).2 (((Units.coeHom _).comp (Subgroup.subtype _)).isOfFinOrder h).pow))
  · by_contra hne
    have e : κ u s = κ u t := congrArg Units.val e
    have e1 : κ u (s - t) = 1 := by rw [AddChar.map_sub_eq_div, e, div_self ((κ u).val_isUnit _).ne_zero]
    have e2 := un (a := (κ u).mulShift (s - t)) (b := 1) ((kc u).comp (continuous_const_mul _)) continuous_const (by simpa using e1)
    have hs := sub_ne_zero.2 hne
    have e3 := DFunLike.congr_fun e2 ((PadicInt.unitCoeff hs)⁻¹).1
    rw [AddChar.mulShift_apply] at e3
    conv_lhs at e3 => enter [2, 1]; rw [PadicInt.unitCoeff_spec hs]
    rw [mul_right_comm, Units.mul_inv, one_mul, ← Nat.cast_pow, ← nsmul_one, AddChar.map_nsmul_eq_pow, k1, ← pow_mul] at e3
    exact h (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.mul_pos hd (pow_pos (Fact.out : p.Prime).pos _), Subtype.ext (Units.ext e3)⟩)
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters
