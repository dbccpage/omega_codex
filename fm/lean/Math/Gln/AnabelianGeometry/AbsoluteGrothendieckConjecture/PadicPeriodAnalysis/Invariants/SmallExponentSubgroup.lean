import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem gnorm_term_le (a : padicRationalSpace p S.h) (i : Fin S.g) :
    S.rad i * ‖S.lin a i‖ ≤ S.gnorm a :=
  le_ciSup (f := fun i => S.rad i * ‖S.lin a i‖) (Set.finite_range _).bddAbove i

theorem gnorm_le_of_forall_le {a : padicRationalSpace p S.h} {M : ℝ} (h : ∀ i, S.rad i * ‖S.lin a i‖ ≤ M) :
    S.gnorm a ≤ M :=
  ciSup_le (f := fun i => S.rad i * ‖S.lin a i‖) h

theorem gnorm_add_le (a b : padicRationalSpace p S.h) :
    S.gnorm (a + b) ≤ max (S.gnorm a) (S.gnorm b) := by
  refine gnorm_le_of_forall_le S fun i => ?_
  rw [aedeca_lin_add, Pi.add_apply]
  have hr := (aedeca_rad_pos S i).le
  calc S.rad i * ‖S.lin a i + S.lin b i‖
      ≤ S.rad i * max ‖S.lin a i‖ ‖S.lin b i‖ :=
        mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max _ _) hr
    _ = max (S.rad i * ‖S.lin a i‖) (S.rad i * ‖S.lin b i‖) := mul_max_of_nonneg _ _ hr
    _ ≤ max (S.gnorm a) (S.gnorm b) :=
        max_le_max (gnorm_term_le S a i) (gnorm_term_le S b i)

theorem gnorm_neg (a : padicRationalSpace p S.h) : S.gnorm (-a) = S.gnorm a := by
  simp only [W4Base.gnorm, aedeca_lin_neg, Pi.neg_apply, norm_neg]

theorem tate_gnorm_zero : S.gnorm 0 = 0 := by
  simp only [W4Base.gnorm, aedeca_lin_zero, Pi.zero_apply, norm_zero, mul_zero, ciSup_const]

theorem be_act_eq_chi_mul_smul (σ : G) (a : padicRationalSpace p S.h) :
    S.be (S.act σ a) = S.ι (S.chi σ : ℤ_[p]) * σ • S.be a := by
  simp only [W4Base.be]
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [S.c_equiv, smul_mul', S.H'_fix σ _ (S.pointCoordMem j), mul_assoc]

theorem norm_lin_act (σ : G) (a : padicRationalSpace p S.h) (i : Fin S.g) :
    ‖S.lin (S.act σ a) i‖ = ‖S.lin a i‖ := by
  induction i using Fin.cases with
  | zero =>
    simp only [W4Base.lin, Fin.cons_zero]
    rw [be_act_eq_chi_mul_smul, norm_mul, tateToGaussCompletion_unit, one_mul, S.isom]
  | succ l =>
    simp only [W4Base.lin, Fin.cons_succ]
    rw [S.up_equiv, S.isom]

theorem gnorm_act (σ : G) (a : padicRationalSpace p S.h) : S.gnorm (S.act σ a) = S.gnorm a := by
  simp only [W4Base.gnorm, norm_lin_act]

theorem zero_mem_small : (0 : padicRationalSpace p S.h) ∈ S.T := by
  show S.gnorm 0 < expConvergenceRadius p
  rw [tate_gnorm_zero]
  exact componentDecomposition_lemma1

theorem add_mem_small₂ {a b : padicRationalSpace p S.h} (ha : a ∈ S.T) (hb : b ∈ S.T) : a + b ∈ S.T :=
  lt_of_le_of_lt (gnorm_add_le S a b) (max_lt ha hb)

theorem neg_mem_small₂ {a : padicRationalSpace p S.h} (ha : a ∈ S.T) : -a ∈ S.T := by
  show S.gnorm (-a) < expConvergenceRadius p
  rw [gnorm_neg]
  exact ha

theorem act_mem_small (σ : G) {a : padicRationalSpace p S.h} (ha : a ∈ S.T) : S.act σ a ∈ S.T := by
  show S.gnorm (S.act σ a) < expConvergenceRadius p
  rw [gnorm_act]
  exact ha

def smallNormSubgroup : AddSubgroup (padicRationalSpace p S.h) where
  carrier := S.T
  zero_mem' := zero_mem_small S
  add_mem' := add_mem_small₂ S
  neg_mem' := neg_mem_small₂ S

theorem closure_T : AddSubgroup.closure S.T = smallNormSubgroup S :=
  AddSubgroup.closure_eq (smallNormSubgroup S)

theorem mem_closure_T {a : padicRationalSpace p S.h} : a ∈ AddSubgroup.closure S.T ↔ a ∈ S.T := by
  rw [closure_T]
  rfl

theorem mono_one_eq_mono_zero_expLin {t : padicRationalSpace p S.h} (ht : t ∈ S.T) :
    S.mono t 1 = S.mono 0 (S.expLin (S.lin t)) := by
  show Ideal.Quotient.mk (Ideal.span S.rel) (AddMonoidAlgebra.single t 1) =
    Ideal.Quotient.mk (Ideal.span S.rel) (AddMonoidAlgebra.single 0 (S.expLin (S.lin t)))
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨t, ht, rfl⟩

theorem mono_add_T {t : padicRationalSpace p S.h} (ht : t ∈ S.T) (a : padicRationalSpace p S.h) (f : S.PS) :
    S.mono (a + t) f = S.mono a (f * S.expLin (S.lin t)) := by
  calc S.mono (a + t) f = S.mono a f * S.mono t 1 := by rw [mono_mul_mono_eq, mul_one]
    _ = S.mono a f * S.mono 0 (S.expLin (S.lin t)) := by rw [mono_one_eq_mono_zero_expLin S ht]
    _ = S.mono a (f * S.expLin (S.lin t)) := by rw [mono_mul_mono_eq, add_zero]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm
