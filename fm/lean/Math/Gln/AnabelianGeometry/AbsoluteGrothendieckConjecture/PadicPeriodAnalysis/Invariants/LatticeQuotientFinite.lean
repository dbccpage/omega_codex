import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem zero_le_gnorm (a : padicRationalSpace p S.h) : 0 ≤ S.gnorm a :=
  Real.iSup_nonneg fun i => mul_nonneg (aedeca_rad_pos S i).le (norm_nonneg _)

theorem gnorm_lt_of_small {t : padicRationalSpace p S.h} (hs : t ∈ aedeca_small S) :
    S.gnorm t < expConvergenceRadius p := by
  rw [aedeca_mem_small] at hs
  unfold W4Base.gnorm
  rcases isEmpty_or_nonempty (Fin S.g) with hg | hg
  · rw [Real.iSup_of_isEmpty]; exact componentDecomposition_lemma1
  · obtain ⟨i, hi⟩ := Finite.exists_max fun j => S.rad j * ‖S.lin t j‖
    exact lt_of_le_of_lt (ciSup_le hi) (hs i)

theorem gnorm_lt_of_mem_closure_small : ∀ t ∈ AddSubgroup.closure S.T, S.gnorm t < expConvergenceRadius p := fun _ ht =>
  gnorm_lt_of_small S (aedeca_closure_le S ht)

theorem zero_mem_T : (0 : padicRationalSpace p S.h) ∈ S.T :=
  gnorm_lt_of_small S (aedeca_small S).zero_mem

theorem isOpen_small₂ : IsOpen S.T :=
  isOpen_lt (gnorm_cont S) continuous_const

theorem closure_open : IsOpen (AddSubgroup.closure S.T : Set (padicRationalSpace p S.h)) :=
  AddSubgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    ((isOpen_small₂ S).mem_nhds (zero_mem_T S)) AddSubgroup.subset_closure)

theorem finite_lat_quotient_closure_small (n : ℕ) :
    Finite (↥(S.lat n) ⧸ (AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) := by
  have : CompactSpace ↥(S.lat n) := isCompact_iff_compactSpace.1 (isCompact_lat₂ S n)
  refine AddSubgroup.quotient_finite_of_isOpen _ ?_
  rw [AddSubgroup.coe_addSubgroupOf]
  exact (closure_open S).preimage continuous_subtype_val

theorem kummerQuotient_torsion (n : ℕ) : ∀ a : ↥(S.lat n), ∃ k : ℕ,
    p ^ k • a ∈ (AddSubgroup.closure S.T).addSubgroupOf (S.lat n) := by
  intro a
  have hom : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hg := zero_le_gnorm S (a : padicRationalSpace p S.h)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hom (by linarith : (0:ℝ) < S.gnorm a + 1))
    (inv_lt_one_of_one_lt₀ hp)
  refine ⟨k, ?_⟩
  rw [AddSubgroup.mem_addSubgroupOf]
  apply AddSubgroup.subset_closure
  show S.gnorm (((p ^ k • a : ↥(S.lat n)) : padicRationalSpace p S.h)) < expConvergenceRadius p
  have hc : (((p ^ k • a : ↥(S.lat n)) : padicRationalSpace p S.h)) = (p ^ k : ℕ) • (a : padicRationalSpace p S.h) := by
    simp
  rw [hc, ← ppow_smul, gnorm_ppow]
  have hpk : 0 ≤ ((p : ℝ)⁻¹) ^ k := by positivity
  calc ((p : ℝ)⁻¹) ^ k * S.gnorm a ≤ ((p : ℝ)⁻¹) ^ k * (S.gnorm a + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hpk
    _ < expConvergenceRadius p / (S.gnorm a + 1) * (S.gnorm a + 1) :=
        mul_lt_mul_of_pos_right hk (by linarith)
    _ = expConvergenceRadius p := div_mul_cancel₀ _ (by linarith)

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
