import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.WeilPairingDefs
noncomputable section
open Filter Topology Function Matrix
namespace ArtinSoluble.L.Vec
namespace Res
open Symbol
variable {I A B : Type} [Fintype I] [DecidableEq I] [CommRing B]

section Alg
variable {R : I → Subring B} {u v : I → B} {c c' : Matrix I I B}

theorem dot_mul_det (h : IsCof R u c) {a : I → B} (ha : ∀ i k, a i ∈ R k) : (a ⬝ᵥ u) * c.det ∈ triv R := by
  rw [mul_comm, ← cramer_one h.one]
  exact sum_mem fun k _ => h.update_mem fun j => ha j k

variable {H : Type} [CommRing H] (φ : H →+* B) (hφ : ∀ h k, φ h ∈ R k)

def ann (b : B) : Ideal H where
  carrier := {h | φ h * b ∈ triv R}
  zero_mem' := by simp
  add_mem' h k := by simpa [add_mul] using add_mem (show _ ∈ triv R from h) k
  smul_mem' a h k := by simpa [mul_assoc] using mul_mem_triv (hφ a) k

theorem mem_ann {b : B} {h : H} : h ∈ ann φ hφ b ↔ φ h * b ∈ triv R := Iff.rfl

theorem span_le_ann {u : I → H} (h : IsCof R (φ ∘ u) c) : Ideal.span (Set.range u) ≤ ann φ hφ c.det :=
  Ideal.span_le.2 (Set.range_subset_iff.2 h.mul_det)

theorem two_lists {u v G : I → H} {M : Matrix I I H} (e : ∀ i, (M *ᵥ v) i = G i * u i)
    (hM : IsUnit (Ideal.Quotient.mk (.span (Set.range u)) M.det)) :
    ∃ C : Matrix I I H, C *ᵥ u = v ∧ M.det * C.det - ∏ i, G i ∈ Ideal.span (Set.range v) := by
  obtain ⟨d, hd⟩ := hM.exists_left_inv
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨y, hy⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ideal.Quotient.eq.1 hd.symm)
  replace hy : y ⬝ᵥ u = 1 - d * M.det := hy
  have e' : diagonal G *ᵥ u = M *ᵥ v := funext fun i => by rw [e, mulVec_diagonal]
  refine ⟨d • (M.adjugate * diagonal G) + vecMulVec v y, ?_, ?_⟩
  · rw [add_mulVec, smul_mulVec, ← mulVec_mulVec, e', mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, vecMulVec_mulVec, hy]
    ext i; simp; ring
  rw [← Ideal.Quotient.eq]
  have hv (i) : Ideal.Quotient.mk (.span (Set.range v)) (v i) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  generalize Ideal.Quotient.mk (.span (Set.range v)) = π at hv
  have h1 : π.mapMatrix (M * (d • (M.adjugate * diagonal G) + vecMulVec v y)) = π.mapMatrix ((d * M.det) • diagonal G) := by
    rw [mul_add, Matrix.mul_smul, ← mul_assoc, mul_adjugate, smul_mul, one_mul, smul_smul, map_add, add_eq_left]
    ext i j; simp [mul_apply, vecMulVec_apply, hv]
  have h2 : π (y ⬝ᵥ u * ∏ i, G i) = 0 := by
    rw [dotProduct, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [← Finset.mul_prod_erase _ _ hi, mul_assoc, ← mul_assoc (u i), mul_comm (u i), ← e]
    simp [mulVec, dotProduct, hv]
  rw [← det_mul, π.map_det, h1, ← π.map_det, det_smul, det_diagonal]
  rw [hy, one_sub_mul, map_sub, sub_eq_zero] at h2
  induction Fintype.card I with
  | zero => rw [pow_zero, one_mul]
  | succ n ih => rw [pow_succ, mul_assoc, map_mul, ← h2, ← map_mul, ih]

end Alg

def mon (z : I → B) (m : I →₀ ℕ) : B := ∏ i, z i ^ m i

theorem mon_add (z : I → B) (m n) : mon z (m + n) = mon z m * mon z n := by simp [mon, pow_add, Finset.prod_mul_distrib]
@[simp] theorem mon_zero (z : I → B) : mon z 0 = 1 := by simp [mon]
@[simp] theorem mon_single (z : I → B) (i n) : mon z (.single i n) = z i ^ n := by simp [mon, Finsupp.single_apply]

@[elab_as_elim] theorem step_induction {P : (I →₀ ℕ) → Prop} (m) (zero : P 0) (step : ∀ m i, P m → P (m + .single i 1)) : P m := by
  induction m using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i n m _ h ih =>
    clear h
    induction n with
    | zero => simpa
    | succ n ih => simpa [add_assoc] using step _ i ih

variable [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] [Algebra A B]

theorem jet_bound (top : B →ₗ[A] A) {z₀ : I → A} {ν : I → B} (hν : ∀ i, IsNilpotent (ν i)) {r : ℝ} (hr : 0 < r)
    (hz : ∀ i, ‖z₀ i‖ ≤ r) : ∃ K, ∀ m, ‖top (mon (fun i => algebraMap A B (z₀ i) + ν i) m)‖ ≤ K * r ^ m.degree := by
  choose n hn using hν
  obtain ⟨K, hK⟩ : BddAbove (Set.range fun j => ‖top (mon ν j)‖ / r ^ j.degree) := by
    refine Tendsto.bddAbove_range_of_cofinite (a := 0) (tendsto_const_nhds.congr' ?_)
    filter_upwards [(Finset.Iic (Finsupp.equivFunOnFinite.symm n)).eventually_cofinite_notMem] with j hj
    obtain ⟨i, hi⟩ : ∃ i, n i < j i := by simpa [Finsupp.le_def] using hj
    simp [show mon ν j = 0 from Finset.prod_eq_zero (Finset.mem_univ i) (pow_eq_zero_of_le hi.le (hn i))]
  refine ⟨K, fun m => ?_⟩
  set z := fun i => algebraMap A B (z₀ i) + ν i
  suffices ∀ j, ‖top (mon ν j * mon z m)‖ ≤ K * r ^ j.degree * r ^ m.degree by simpa using this 0
  induction m using step_induction with
  | zero => intro j; simpa using (div_le_iff₀ (by positivity)).1 (hK ⟨j, rfl⟩)
  | step m i ih =>
    intro j
    rw [show mon ν j * mon z (m + .single i 1) = z₀ i • (mon ν j * mon z m) + mon ν (j + .single i 1) * mon z m by
      simp only [mon_add, mon_single, Algebra.smul_def, z]; ring, map_add, map_smul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_mul_le_of_le (hz i) (ih j)).trans_eq ?_) ((ih _).trans_eq ?_)) <;>
      simp only [map_add, Finsupp.degree_single] <;> ring

variable (I A) in
def bdd {C : ℝ} (hC : 0 ≤ C) : Subring (MvPowerSeries I A) where
  carrier := {F | ∀ m, ‖F.coeff m‖ ≤ C ^ m.degree}
  zero_mem' m := by simp [hC]
  one_mem' m := by rw [MvPowerSeries.coeff_one]; split_ifs with h <;> simp [h, hC]
  neg_mem' := by simp
  add_mem' h k m := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h m) (k m))
  mul_mem' h k m := by
    rw [MvPowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x hx => ?_
    rw [← show x.1 + x.2 = m by simpa using hx, map_add, pow_add]
    exact norm_mul_le_of_le (h _) (k _)

theorem isUnit_lin (c : I → A) : IsUnit (1 - ∑ j, MvPowerSeries.C (c j) * MvPowerSeries.X j) := by
  simp [MvPowerSeries.isUnit_iff_constantCoeff]

theorem inverse_mem {C : ℝ} (hC : 0 ≤ C) {c : I → A} (hc : ∀ j, ‖c j‖ ≤ C) :
    Ring.inverse (1 - ∑ j, MvPowerSeries.C (c j) * MvPowerSeries.X j) ∈ bdd I A hC := by
  have e := Ring.mul_inverse_cancel _ (isUnit_lin c)
  generalize Ring.inverse (1 - ∑ j, MvPowerSeries.C (c j) * MvPowerSeries.X j) = F at e
  rw [one_sub_mul, sub_eq_iff_eq_add, Finset.sum_mul] at e
  intro m
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    rw [e, map_add, map_sum]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((bdd I A hC).one_mem m)
      (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_))
    rw [mul_assoc, MvPowerSeries.coeff_C_mul, MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
    split_ifs with h
    · obtain ⟨n, rfl⟩ := exists_add_of_le h
      simpa [pow_add] using norm_mul_le_of_le (hc j) (ih n (lt_add_of_pos_left _ (pos_iff_ne_zero.2 (by simp))))
    · simp [hC]

theorem tendsto_degree : Tendsto (fun m : I →₀ ℕ => m.degree) cofinite atTop :=
  tendsto_atTop.2 fun n => (Finsupp.finite_of_degree_le (σ := I) n).eventually_cofinite_notMem.mono fun _ h => le_of_not_ge h

theorem hasSum_jet {z₀ : I → A} {z : I → B} (hν : ∀ i, IsNilpotent (z i - algebraMap A B (z₀ i))) {r C : ℝ} (hr : 0 < r)
    (hz : ∀ i, ‖z₀ i‖ ≤ r) (hC : 0 ≤ C) (hrC : r * C < 1) {c : Matrix I I A} (hc : ∀ i j, ‖c i j‖ ≤ C) :
    ∃ w : I → B, (∀ i, w i * (1 - ∑ j, c i j • z j) = 1) ∧ ∀ top : B →ₗ[A] A,
      HasSum (fun m => top (mon z m) * kap c m) (top (c.det • ∏ i, w i)) := by
  have hu (i) : IsUnit (1 - ∑ j, c i j • z j) := by
    have h1 : ‖∑ j, z₀ j * c i j‖ < 1 := (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      fun j _ => norm_mul_le_of_le (hz j) (hc i j)).trans_lt hrC
    convert (isNilpotent_sum (s := .univ) fun j _ => (hν j).smul (c i j)).neg.isUnit_add_left_of_commute
      ((isUnit_one_sub_of_norm_lt_one h1).map (algebraMap A B)) (.all _ _) using 1
    simp [Algebra.smul_def, mul_sub, mul_comm]
  choose w hw using fun i => (hu i).exists_left_inv
  refine ⟨w, hw, fun top => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F, F = ∏ i, Ring.inverse (1 - ∑ j, MvPowerSeries.C (c i j) * MvPowerSeries.X j) := ⟨_, rfl⟩
  have hb : F ∈ bdd I A hC := hF ▸ prod_mem fun i _ => inverse_mem hC (hc i)
  have hs (b : B) : Summable fun m => top (b * mon z m) * F.coeff m := by
    obtain ⟨K, hK⟩ := jet_bound (top ∘ₗ LinearMap.mulLeft A b) hν hr hz
    simp only [add_sub_cancel] at hK
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun m => norm_mul_le_of_le (hK m) (hb m)) ?_)
    simpa [mul_assoc, mul_pow] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrC).comp (tendsto_degree (I := I))).const_mul K
  have key (b : B) (P : MvPolynomial I A) : HasSum (fun m => top (b * mon z m) * ((P : MvPowerSeries I A) * F).coeff m)
      (∑' m, top (b * MvPolynomial.aeval z P * mon z m) * F.coeff m) := by
    induction P using MvPolynomial.induction_on' with
    | monomial n a =>
      simp only [MvPolynomial.coe_monomial, MvPowerSeries.coeff_monomial_mul]
      rw [← (add_right_injective n).hasSum_iff]
      · refine (hs _).hasSum.congr_fun fun m => ?_
        have : b * MvPolynomial.aeval z (MvPolynomial.monomial n a) * mon z m = a • (b * mon z (n + m)) := by
          rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow, mon_add, Algebra.smul_def]; unfold mon; ring
        simp [this]; ring
      · intro m hm
        rw [if_neg fun h => hm ⟨m - n, add_tsub_cancel_of_le h⟩, mul_zero]
    | add P Q h k =>
      have := h.add k
      rw [← (hs _).tsum_add (hs _)] at this
      simpa only [MvPolynomial.coe_add, map_add, add_mul, mul_add] using this
  have h := key (∏ i, w i) (∏ i, (1 - ∑ j, .C (c i j) * .X j))
  have e1 : ((∏ i, (1 - ∑ j, .C (c i j) * .X j) : MvPolynomial I A) : MvPowerSeries I A) * F = 1 := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod, hF, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    simp only [map_sub, map_sum]
    simpa using Ring.mul_inverse_cancel _ (isUnit_lin (c i))
  have e2 : (∏ i, w i) * MvPolynomial.aeval z (∏ i, (1 - ∑ j, .C (c i j) * .X j) : MvPolynomial I A) = 1 := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by simpa [Algebra.smul_def] using hw i
  rw [e1, e2] at h
  have := (hs 1).hasSum.mul_left c.det
  rw [h.unique (hasSum_single 0 fun m hm => by simp [MvPowerSeries.coeff_one, hm])] at this
  simpa [kap, ← hF, mul_left_comm] using this

end Res

end ArtinSoluble.L.Vec
