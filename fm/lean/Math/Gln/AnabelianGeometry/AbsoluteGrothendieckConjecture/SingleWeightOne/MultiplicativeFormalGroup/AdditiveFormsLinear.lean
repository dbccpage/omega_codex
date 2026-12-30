import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.IntermediateStatements

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem continuous_addMonoidHom_map_padicInt_smul (F : padicRationalSpace p S.h →+ Cp) (hF : Continuous F) (x : ℤ_[p])
    (v : padicRationalSpace p S.h) : F (((x : ℚ_[p])) • v) = S.ι x * F v := by
  have hc1 : Continuous fun y : ℤ_[p] => F (((y : ℚ_[p])) • v) :=
    hF.comp ((continuous_subtype_val (p := fun x : ℚ_[p] => ‖x‖ ≤ 1)).smul continuous_const)
  have hc2 : Continuous fun y : ℤ_[p] => S.ι y * F v := S.ι_cont.mul continuous_const
  have hd : DenseRange (Nat.cast : ℕ → ℤ_[p]) := PadicInt.denseRange_natCast
  have := hd.equalizer hc1 hc2 (by
    funext n
    simp only [Function.comp_apply, map_natCast]
    rw [show (((n : ℤ_[p]) : ℚ_[p])) = (n : ℚ_[p]) by push_cast; rfl, Nat.cast_smul_eq_nsmul,
      map_nsmul, nsmul_eq_mul])
  exact congrFun this x

def integralVectorCoord (a : padicRationalSpace p S.h) (j : Fin S.h) : ℤ_[p] :=
  if h : ‖a j‖ ≤ 1 then ⟨a j, h⟩ else 0

theorem integralVectorCoord_coe (a : padicRationalSpace p S.h) (j : Fin S.h) (h : ‖a j‖ ≤ 1) :
    ((integralVectorCoord S a j : ℤ_[p]) : ℚ_[p]) = a j := by
  simp [integralVectorCoord, h]

theorem padicRationalSpace_eq_sum_smul_single (a : padicRationalSpace p S.h) :
    a = ∑ j, a j • (Pi.single j 1 : padicRationalSpace p S.h) := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem form_lat0 (F : padicRationalSpace p S.h →+ Cp) (hF : Continuous F) (a : padicRationalSpace p S.h)
    (ha : a ∈ S.lat 0) :
    F a = ∑ j, S.ι (integralVectorCoord S a j) * F (Pi.single j 1) := by
  conv_lhs => rw [padicRationalSpace_eq_sum_smul_single S a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : ‖a j‖ ≤ 1 := by simpa using ha j
  rw [← continuous_addMonoidHom_map_padicInt_smul S F hF, integralVectorCoord_coe S a j hj]

theorem exists_pow_smul_mem_lat_zero (a : padicRationalSpace p S.h) : ∃ N : ℕ, (p : ℚ_[p]) ^ N • a ∈ S.lat 0 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (∑ j, ‖a j‖) hp1
  refine ⟨N, fun j => ?_⟩
  have hj : ‖a j‖ ≤ (p : ℝ) ^ N :=
    (Finset.single_le_sum (f := fun j => ‖a j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      hN.le
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p, pow_zero]
  rw [inv_pow]
  have hpN : (0 : ℝ) < (p : ℝ) ^ N := by positivity
  rw [inv_mul_le_iff₀ hpN, mul_one]
  exact hj

theorem addMonoidHom_eq_zero_of_apply_single_eq_zero (F : padicRationalSpace p S.h →+ Cp) (hF : Continuous F)
    (h0 : ∀ j, F (Pi.single j 1) = 0) (a : padicRationalSpace p S.h) : F a = 0 := by
  obtain ⟨N, hN⟩ := exists_pow_smul_mem_lat_zero S a
  have h1 : F ((p : ℚ_[p]) ^ N • a) = 0 := by
    rw [form_lat0 S F hF _ hN]
    exact Finset.sum_eq_zero fun j _ => by rw [h0 j, mul_zero]
  have h2 : F ((p : ℚ_[p]) ^ N • a) = ((p ^ N : ℕ) : Cp) * F a := by
    rw [show ((p : ℚ_[p]) ^ N) = ((p ^ N : ℕ) : ℚ_[p]) by push_cast; rfl, Nat.cast_smul_eq_nsmul,
      map_nsmul, nsmul_eq_mul]
  rw [h2] at h1
  have hpN : ((p ^ N : ℕ) : Cp) ≠ 0 := by
    exact_mod_cast (pow_pos (Fact.out : p.Prime).pos N).ne'
  exact (mul_eq_zero.mp h1).resolve_left hpN

theorem be_eq_c_zero_of_d_eq_zero (hd : S.d = 0) (a : padicRationalSpace p S.h) : S.be a = S.c 0 a := by
  unfold W4Base.be
  rw [Finset.sum_eq_single (0 : Fin (S.d + 1))]
  · rw [S.auxiliary_zero_case, mul_one]
  · intro j _ hj
    exact absurd (Fin.ext (by have := j.2; omega)) hj
  · intro h
    exact absurd (Finset.mem_univ _) h

def linearFormAddHom (j : Fin S.g) : padicRationalSpace p S.h →+ Cp where
  toFun a := S.lin a j
  map_zero' := by rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero]; rfl
  map_add' a b := by rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_add]; rfl

theorem linearFormAddHom_apply (j : Fin S.g) (a : padicRationalSpace p S.h) : linearFormAddHom S j a = S.lin a j :=
  rfl

theorem continuous_linearFormAddHom (j : Fin S.g) : Continuous (linearFormAddHom S j) := by
  induction j using Fin.cases with
  | zero =>
    show Continuous fun a => S.lin a 0
    simp only [W4Base.lin, Fin.cons_zero, W4Base.be]
    exact continuous_finsetSum _ fun j _ => (S.c_cont j).mul continuous_const
  | succ l =>
    show Continuous fun a => S.lin a l.succ
    simp only [W4Base.lin, Fin.cons_succ]
    exact S.up_cont l

theorem lin_apply_mem_C_of_d_eq_zero (hd : S.d = 0) (a : padicRationalSpace p S.h) (j : Fin S.g) : S.lin a j ∈ S.C := by
  induction j using Fin.cases with
  | zero =>
    simp only [W4Base.lin, Fin.cons_zero]
    rw [be_eq_c_zero_of_d_eq_zero S hd]
    exact S.c_mem 0 a
  | succ l =>
    simp only [W4Base.lin, Fin.cons_succ]
    exact S.up_mem l a

variable (hgh : S.g = S.h)

theorem sum_comp_finCast_eq_sum (f : Fin S.h → Cp) : ∑ i : Fin S.g, f (Fin.cast hgh i) = ∑ j, f j :=
  Fintype.sum_equiv (finCongr hgh) _ _ fun _ => rfl

theorem linear_form_matrix_invertible : linearFormMatrixIsUnit S hgh := by
  intro hd
  classical
  rw [isUnit_iff_ne_zero]
  intro hdet
  let M' : Matrix (Fin S.g) (Fin S.g) S.C := fun i j =>
    ⟨multLeafLinMatrix S hgh i j, lin_apply_mem_C_of_d_eq_zero S hd _ _⟩
  have hmap : (S.C.subtype.mapMatrix M') = multLeafLinMatrix S hgh := by
    ext i j; rfl
  have hdet' : M'.det = 0 := by
    apply S.C.subtype_injective
    rw [RingHom.map_det, hmap, hdet, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet'
  let F : padicRationalSpace p S.h →+ Cp := ∑ j, (v j : Cp) • linearFormAddHom S j
  have hFa : ∀ a, F a = ∑ j, (v j : Cp) * S.lin a j := by
    intro a
    simp [F, linearFormAddHom_apply]
  have hFc : Continuous F := by
    have : (F : padicRationalSpace p S.h → Cp) = fun a => ∑ j, (v j : Cp) * S.lin a j := funext hFa
    rw [this]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_linearFormAddHom S j)
  have hF0 : ∀ a, F a = 0 := by
    apply addMonoidHom_eq_zero_of_apply_single_eq_zero S F hFc
    intro j
    obtain ⟨i, rfl⟩ := (finCongr hgh).surjective j
    have := congrFun hv i
    rw [hFa]
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    have h2 := congrArg (S.C.subtype) this
    rw [map_sum, map_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Subfield.coe_subtype, M', multLeafLinMatrix, multLeafBasisVec, finCongr_apply]
    ring
  have hind := S.ht_indep (fun _ => (v 0 : Cp)) (fun l => (v l.succ : Cp)) (fun _ => (v 0).2)
    (fun l => (v l.succ).2) (by
      intro a
      have h := hF0 a
      rw [hFa, Fin.sum_univ_succ] at h
      rw [Finset.sum_eq_single (0 : Fin (S.d + 1))]
      · simp only [W4Base.lin, Fin.cons_zero, Fin.cons_succ, be_eq_c_zero_of_d_eq_zero S hd] at h
        exact h
      · intro j _ hj
        exact absurd (Fin.ext (by have := j.2; omega)) hj
      · intro h; exact absurd (Finset.mem_univ _) h)
  apply hv0
  funext j
  induction j using Fin.cases with
  | zero => exact Subtype.ext (congrFun hind.1 0)
  | succ l => exact Subtype.ext (congrFun hind.2 l)

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
