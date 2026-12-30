import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.QuotientNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA MvPowerSeries Finset Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem repNorm_zero : S.repNorm 0 = 0 :=
  le_antisymm (repNorm_le_of_forall_gauss_le S le_rfl fun a => by
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, gauss_zero₂])
    (repNorm_nonneg S 0)

theorem qnorm_zero : S.qnorm 0 = 0 :=
  le_antisymm ((qnorm_le_rep S (y := 0) ⟨fun a => by
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact zero_mem _, map_zero _⟩).trans
      (repNorm_zero S).le) (zero_le_qnorm S 0)

theorem mono_mul_mono_eq (a b : padicRationalSpace p S.h) (f g : S.PS) :
    S.mono a f * S.mono b g = S.mono (a + b) (f * g) := by
  simp only [W4Base.mono, ← map_mul, AddMonoidAlgebra.single_mul_single]

theorem mono_zero_one : S.mono 0 1 = 1 := by
  rw [W4Base.mono, ← AddMonoidAlgebra.one_def, map_one]

theorem single_one_mem_tateRepresentatives : AddMonoidAlgebra.single 0 1 ∈ tateRepresentatives S 1 := by
  classical
  refine ⟨fun a => ?_, mono_zero_one S⟩
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem qnorm_one_le : S.qnorm 1 ≤ 1 := by
  classical
  refine (qnorm_le_rep S (single_one_mem_tateRepresentatives S)).trans (repNorm_le_of_forall_gauss_le S zero_le_one
    fun a => ?_)
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact gauss_one_le S
  · rw [gauss_zero₂]; exact zero_le_one

theorem snorm_nonneg (x : S.Ainf) : 0 ≤ S.snorm x :=
  Real.iInf_nonneg fun _ => Real.rpow_nonneg (zero_le_qnorm S _) _

theorem tate_snorm_le_qnorm (x : S.Ainf) : S.snorm x ≤ S.qnorm x := by
  have h := ciInf_le (f := fun k : ℕ => S.qnorm (x ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)))
    ⟨0, by rintro _ ⟨k, rfl⟩; exact Real.rpow_nonneg (zero_le_qnorm S _) _⟩ 0
  unfold W4Base.snorm
  simpa using h

theorem tate_qnorm_sum_mono_le (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (hf : ∀ a ∈ s, f a ∈ S.PolydiscTateAlgebra ⊤) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ a ∈ s, S.gauss (f a) ≤ M) :
    S.qnorm (∑ a ∈ s, S.mono a (f a)) ≤ M := by
  classical
  have key : ∀ b, (∑ a ∈ s, AddMonoidAlgebra.single a (f a)).coeff b ∈ S.PolydiscTateAlgebra ⊤ ∧
      S.gauss ((∑ a ∈ s, AddMonoidAlgebra.single a (f a)).coeff b) ≤ M := by
    intro b
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine sum_mem_restricted_and_gauss_le S _ _ hM fun a ha => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact ⟨hf a ha, hfM a ha⟩
    · exact ⟨zero_mem _, (gauss_zero₂ S).le.trans hM⟩
  refine (qnorm_le_rep S (y := ∑ a ∈ s, AddMonoidAlgebra.single a (f a))
    ⟨fun b => (key b).1, by rw [map_sum]; rfl⟩).trans (repNorm_le_of_forall_gauss_le S hM fun b => (key b).2)

theorem snorm_sum_mono_le (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (hf : ∀ a ∈ s, f a ∈ S.PolydiscTateAlgebra ⊤) {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ a ∈ s, S.gauss (f a) ≤ M) :
    S.snorm (∑ a ∈ s, S.mono a (f a)) ≤ M :=
  (tate_snorm_le_qnorm S _).trans (tate_qnorm_sum_mono_le S s f hf hM hfM)

theorem single_C_mul_mem_tateRepresentatives {x : S.Ainf} (c : Cp) {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hy : y ∈ tateRepresentatives S x) :
    AddMonoidAlgebra.single 0 (C c) * y ∈ tateRepresentatives S (S.mono 0 (C c) * x) ∧
      S.repNorm (AddMonoidAlgebra.single 0 (C c) * y) = ‖c‖ * S.repNorm y := by
  refine ⟨⟨fun a => ?_, by rw [map_mul, hy.2]; rfl⟩, ?_⟩
  · rw [AddMonoidAlgebra.coeff_single_zero_mul]
    exact mul_mem (C_mem_restricted_top S c) (hy.1 a)
  · simp only [W4Base.repNorm, AddMonoidAlgebra.coeff_single_zero_mul, gauss_C_mul₂]
    rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]

theorem mono_C_inv {c : Cp} (hc : c ≠ 0) (x : S.Ainf) :
    S.mono 0 (C c⁻¹) * (S.mono 0 (C c) * x) = x := by
  rw [← mul_assoc, mono_mul_mono_eq, add_zero, ← map_mul, inv_mul_cancel₀ hc, map_one,
    mono_zero_one, one_mul]

theorem qnorm_mono_C_mul_le (c : Cp) (x : S.Ainf) :
    S.qnorm (S.mono 0 (C c) * x) ≤ ‖c‖ * S.qnorm x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, W4Base.mono, AddMonoidAlgebra.single_zero, map_zero, zero_mul,
      qnorm_zero]
    exact mul_nonneg (norm_nonneg _) (zero_le_qnorm S x)
  · refine qnorm_transfer S (norm_nonneg c)
      (fun y => AddMonoidAlgebra.single 0 (C c) * y)
      (fun y hy => ⟨(single_C_mul_mem_tateRepresentatives S c hy).1, (single_C_mul_mem_tateRepresentatives S c hy).2.le⟩)
      (fun y => AddMonoidAlgebra.single 0 (C c⁻¹) * y) (fun y hy => ?_)
    have h := (single_C_mul_mem_tateRepresentatives S c⁻¹ hy).1
    rwa [mono_C_inv S hc] at h

theorem qnorm_mono_C_mul (c : Cp) (x : S.Ainf) :
    S.qnorm (S.mono 0 (C c) * x) = ‖c‖ * S.qnorm x := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine le_antisymm (qnorm_mono_C_mul_le S 0 x) ?_
    rw [norm_zero, zero_mul]; exact zero_le_qnorm S _
  · refine le_antisymm (qnorm_mono_C_mul_le S c x) ?_
    have h := qnorm_mono_C_mul_le S c⁻¹ (S.mono 0 (C c) * x)
    rw [mono_C_inv S hc, norm_inv] at h
    have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
    rwa [inv_mul_eq_div, le_div_iff₀ hc', mul_comm] at h

theorem mono_C_pow (c : Cp) (k : ℕ) : S.mono 0 (C c) ^ k = S.mono 0 (C (c ^ k)) := by
  rw [W4Base.mono, ← map_pow, AddMonoidAlgebra.single_pow, smul_zero, map_pow]; rfl

theorem snorm_mono_C_mul (c : Cp) (x : S.Ainf) :
    S.snorm (S.mono 0 (C c) * x) = ‖c‖ * S.snorm x := by
  simp only [W4Base.snorm]
  rw [Real.mul_iInf_of_nonneg (norm_nonneg c)]
  congr 1
  funext k
  rw [mul_pow, mono_C_pow, qnorm_mono_C_mul, norm_pow,
    Real.mul_rpow (pow_nonneg (norm_nonneg c) _) (zero_le_qnorm S _)]
  congr 1
  have hk : (1 : ℝ) / ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ := by push_cast; ring
  rw [hk, Real.pow_rpow_inv_natCast (norm_nonneg c) (Nat.succ_ne_zero k)]

theorem coeff_semilinearActPowerSeries₂ (σ : G) (f : S.PS) (I : Fin S.g →₀ ℕ) :
    coeff I (S.semilinearActPowerSeries σ f) = S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I f := rfl

theorem norm_coeff_semilinearActPowerSeries (σ : G) (f : S.PS) (I : Fin S.g →₀ ℕ) :
    ‖coeff I (S.semilinearActPowerSeries σ f)‖ = ‖coeff I f‖ := by
  rw [coeff_semilinearActPowerSeries₂, norm_mul, norm_pow, tateToGaussCompletion_unit, one_pow, one_mul, S.isom]

theorem gauss_semilinearActPowerSeries (σ : G) (f : S.PS) : S.gauss (S.semilinearActPowerSeries σ f) = S.gauss f := by
  simp only [W4Base.gauss, MvPowerSeries.gaussNorm, norm_coeff_semilinearActPowerSeries]

theorem semilinearActPowerSeries_mem_restricted_top (σ : G) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) : S.semilinearActPowerSeries σ f ∈ S.PolydiscTateAlgebra ⊤ := by
  refine Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩
  have h : MvPowerSeries.IsRestricted S.rad f := (Subring.mem_inf.1 hf).1
  show MvPowerSeries.IsRestricted S.rad (S.semilinearActPowerSeries σ f)
  unfold MvPowerSeries.IsRestricted at h ⊢
  simp_rw [norm_coeff_semilinearActPowerSeries]
  exact h

theorem semilinearActPowerSeries_inv_cancel (σ : G) (f : S.PS) : S.semilinearActPowerSeries σ (S.semilinearActPowerSeries σ⁻¹ f) = f := by
  have hu : S.ι (S.chi σ : ℤ_[p]) * S.ι (S.chi σ⁻¹ : ℤ_[p]) = 1 := by
    rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
  ext I
  rw [coeff_semilinearActPowerSeries₂, coeff_semilinearActPowerSeries₂, smul_mul', smul_pow', smul_iota₂,
    smul_inv_smul, ← mul_assoc, ← mul_pow, hu, one_pow, one_mul]

theorem act_act_inv₂ (σ : G) (a : padicRationalSpace p S.h) : S.act σ (S.act σ⁻¹ a) = a := by
  show (S.act σ * S.act σ⁻¹) a = a
  rw [← map_mul, mul_inv_cancel, map_one]
  rfl

def actOnRepresentative (τ : G) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    AddMonoidAlgebra S.PS (padicRationalSpace p S.h) :=
  ∑ a ∈ y.coeff.support, AddMonoidAlgebra.single (S.act τ a) (S.semilinearActPowerSeries τ (y.coeff a))

theorem actOnRepresentative_good (τ : G) {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hy : hasTateComponents S y) :
    hasTateComponents S (actOnRepresentative S τ y) ∧ S.repNorm (actOnRepresentative S τ y) ≤ S.repNorm y := by
  classical
  have hM := repNorm_nonneg S y
  have key : ∀ b, (actOnRepresentative S τ y).coeff b ∈ S.PolydiscTateAlgebra ⊤ ∧
      S.gauss ((actOnRepresentative S τ y).coeff b) ≤ S.repNorm y := by
    intro b
    rw [actOnRepresentative, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine sum_mem_restricted_and_gauss_le S _ _ hM fun a _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact ⟨semilinearActPowerSeries_mem_restricted_top S τ (hy a),
        (gauss_semilinearActPowerSeries S τ _).le.trans (gauss_le_repNorm S y a)⟩
    · exact ⟨zero_mem _, (gauss_zero₂ S).le.trans hM⟩
  exact ⟨fun b => (key b).1, repNorm_le_of_forall_gauss_le S hM fun b => (key b).2⟩

theorem mk_eq_sum (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    Ideal.Quotient.mk (Ideal.span S.rel) y = ∑ a ∈ y.coeff.support, S.mono a (y.coeff a) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single y]
  rw [Finsupp.sum, map_sum]
  rfl

theorem mk_actRep (D : LeafData S) (σ : G) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    Ideal.Quotient.mk (Ideal.span S.rel) (actOnRepresentative S σ y) =
      D.actA σ (Ideal.Quotient.mk (Ideal.span S.rel) y) := by
  rw [mk_eq_sum S y, map_sum, actOnRepresentative, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [D.actA_mono]
  rfl

theorem qnorm_actA_le (D : LeafData S) (σ τ : G) (hστ : τ = σ⁻¹) (x : S.Ainf) :
    S.qnorm (D.actA σ x) ≤ S.qnorm x ∧ S.qnorm x ≤ S.qnorm (D.actA σ x) := by
  subst hστ
  have hback : ∀ y ∈ tateRepresentatives S (D.actA σ x), actOnRepresentative S σ⁻¹ y ∈ tateRepresentatives S x := by
    intro y hy
    refine ⟨(actOnRepresentative_good S σ⁻¹ hy.1).1, (D.actA σ).injective ?_⟩
    rw [← hy.2, mk_actRep S D σ⁻¹ y, mk_eq_sum S y, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [D.actA_mono, D.actA_mono, act_act_inv₂, semilinearActPowerSeries_inv_cancel]
  have hfwd : ∀ y ∈ tateRepresentatives S x, actOnRepresentative S σ y ∈ tateRepresentatives S (D.actA σ x) :=
    fun y hy => ⟨(actOnRepresentative_good S σ hy.1).1, by rw [mk_actRep S D σ y, hy.2]⟩
  constructor
  · have h := qnorm_transfer S (x := x) (x' := D.actA σ x) zero_le_one
      (actOnRepresentative S σ) (fun y hy => ⟨hfwd y hy, by
        rw [one_mul]; exact (actOnRepresentative_good S σ hy.1).2⟩) (actOnRepresentative S σ⁻¹) hback
    rwa [one_mul] at h
  · have h := qnorm_transfer S (x := D.actA σ x) (x' := x) zero_le_one
      (actOnRepresentative S σ⁻¹) (fun y hy => ⟨hback y hy, by
        rw [one_mul]; exact (actOnRepresentative_good S σ⁻¹ hy.1).2⟩) (actOnRepresentative S σ) hfwd
    rwa [one_mul] at h

theorem qnorm_actA (D : LeafData S) (σ : G) (x : S.Ainf) :
    S.qnorm (D.actA σ x) = S.qnorm x :=
  le_antisymm (qnorm_actA_le S D σ σ⁻¹ rfl x).1 (qnorm_actA_le S D σ σ⁻¹ rfl x).2

theorem snorm_actA (D : LeafData S) (σ : G) (x : S.Ainf) :
    S.snorm (D.actA σ x) = S.snorm x := by
  simp only [W4Base.snorm, ← map_pow, qnorm_actA]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm
