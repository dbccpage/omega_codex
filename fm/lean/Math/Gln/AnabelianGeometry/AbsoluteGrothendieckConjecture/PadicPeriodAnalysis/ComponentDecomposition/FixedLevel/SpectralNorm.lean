import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.NormLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def isRestrictedRepresentative (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) : Prop := ∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤

def hasRestrictedRepresentative (x : S.Ainf) : Prop :=
  ∃ y, isRestrictedRepresentative S y ∧ Ideal.Quotient.mk (Ideal.span S.rel) y = x

theorem bddAbove_range_gauss_coeff (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    BddAbove (Set.range fun a => S.gauss (y.coeff a)) := by
  classical
  refine ⟨∑ a ∈ y.coeff.support, S.gauss (y.coeff a), ?_⟩
  rintro _ ⟨a, rfl⟩
  by_cases ha : a ∈ y.coeff.support
  · exact Finset.single_le_sum (fun c _ => gauss_nonneg₂ S _) ha
  · show S.gauss (y.coeff a) ≤ _
    rw [Finsupp.notMem_support_iff.1 ha, gauss_zero₂]
    exact Finset.sum_nonneg fun c _ => gauss_nonneg₂ S _

theorem repNorm_nonneg₂ (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) : 0 ≤ S.repNorm y :=
  Real.iSup_nonneg fun _ => gauss_nonneg₂ S _

theorem le_repNorm (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h) :
    S.gauss (y.coeff a) ≤ S.repNorm y :=
  le_ciSup (bddAbove_range_gauss_coeff S y) a

theorem repNorm_le {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a, S.gauss (y.coeff a) ≤ B) : S.repNorm y ≤ B :=
  Real.iSup_le h hB

theorem isRestrictedRepresentative_zero : isRestrictedRepresentative S 0 := fun _ => Subring.zero_mem _

theorem isRep_single {a : padicRationalSpace p S.h} {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    isRestrictedRepresentative S (AddMonoidAlgebra.single a f) := by
  classical
  intro b
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · exact hf
  · exact Subring.zero_mem _

theorem repNorm_single {a : padicRationalSpace p S.h} (f : S.PS) :
    S.repNorm (AddMonoidAlgebra.single a f) = S.gauss f := by
  classical
  apply le_antisymm
  · refine repNorm_le S (gauss_nonneg₂ S f) fun b => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact le_rfl
    · rw [gauss_zero₂]; exact gauss_nonneg₂ S f
  · have := le_repNorm S (AddMonoidAlgebra.single a f) a
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this

theorem isRestrictedRepresentative_add {y z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hy : isRestrictedRepresentative S y) (hz : isRestrictedRepresentative S z) : isRestrictedRepresentative S (y + z) := by
  intro a
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact add_mem (hy a) (hz a)

theorem repNorm_add {y z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hy : isRestrictedRepresentative S y) (hz : isRestrictedRepresentative S z) :
    S.repNorm (y + z) ≤ max (S.repNorm y) (S.repNorm z) := by
  refine repNorm_le S (le_max_of_le_left (repNorm_nonneg₂ S y)) fun a => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (gauss_add_le_max S (hy a) (hz a)).trans
    (max_le_max (le_repNorm S y a) (le_repNorm S z a))

theorem isRestrictedRepresentative_neg {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hy : isRestrictedRepresentative S y) : isRestrictedRepresentative S (-y) := by
  intro a
  have : (-y).coeff a = -(y.coeff a) := rfl
  rw [this]
  exact neg_mem (hy a)

theorem repNorm_neg₂ (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    S.repNorm (-y) = S.repNorm y := by
  have : ∀ a, (-y).coeff a = -(y.coeff a) := fun a => rfl
  simp only [W4Base.repNorm, this, gauss_neg]

theorem isRep_mul {y z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hy : isRestrictedRepresentative S y) (hz : isRestrictedRepresentative S z) : isRestrictedRepresentative S (y * z) := by
  classical
  intro a
  rw [AddMonoidAlgebra.coeff_mul]
  refine Subring.sum_mem _ fun b _ => Subring.sum_mem _ fun c _ => ?_
  beta_reduce
  split_ifs
  · exact mul_mem (hy b) (hz c)
  · exact Subring.zero_mem _

theorem repNorm_mul {y z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hy : isRestrictedRepresentative S y) (hz : isRestrictedRepresentative S z) :
    S.repNorm (y * z) ≤ S.repNorm y * S.repNorm z := by
  classical
  have hM := mul_nonneg (repNorm_nonneg₂ S y) (repNorm_nonneg₂ S z)
  refine repNorm_le S hM fun a => ?_
  rw [AddMonoidAlgebra.coeff_mul]
  refine (sum_mem_restricted_and_gauss_le S _ _ hM fun b _ => ?_).2
  refine sum_mem_restricted_and_gauss_le S _ _ hM fun c _ => ?_
  beta_reduce
  split_ifs
  · refine ⟨mul_mem (hy b) (hz c), (gauss_mul_le₂ S (hy b) (hz c)).trans ?_⟩
    exact mul_le_mul (le_repNorm S y b) (le_repNorm S z c)
      (gauss_nonneg₂ S _) (repNorm_nonneg₂ S y)
  · exact ⟨Subring.zero_mem _, by rw [gauss_zero₂]; exact hM⟩

theorem coeff_single_zero_C_mul (c : Cp) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h))
    (a : padicRationalSpace p S.h) :
    (AddMonoidAlgebra.single 0 (C c : S.PS) * y).coeff a = C c * y.coeff a := by
  rw [AddMonoidAlgebra.coeff_single_zero_mul]

theorem repNorm_C_mul (c : Cp) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    S.repNorm (AddMonoidAlgebra.single 0 (C c : S.PS) * y) = ‖c‖ * S.repNorm y := by
  simp only [W4Base.repNorm, coeff_single_zero_C_mul, gauss_C_mul₂]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]

theorem qnorm_nonneg (x : S.Ainf) : 0 ≤ S.qnorm x :=
  Real.iInf_nonneg fun y => repNorm_nonneg₂ S y.1

theorem qnorm_le_repNorm {x : S.Ainf} {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hy : isRestrictedRepresentative S y) (hx : Ideal.Quotient.mk (Ideal.span S.rel) y = x) :
    S.qnorm x ≤ S.repNorm y := by
  unfold W4Base.qnorm
  have hb : BddBelow (Set.range fun z : {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk (Ideal.span S.rel) y = x} =>
        S.repNorm z.1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact repNorm_nonneg₂ S z.1
  exact ciInf_le hb ⟨y, hy, hx⟩

theorem exists_rep_lt {x : S.Ainf} (hx : hasRestrictedRepresentative S x) {B : ℝ}
    (h : S.qnorm x < B) : ∃ y, isRestrictedRepresentative S y ∧ Ideal.Quotient.mk (Ideal.span S.rel) y = x ∧
      S.repNorm y < B := by
  obtain ⟨y₀, hy₀, hy₀x⟩ := hx
  have : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk (Ideal.span S.rel) y = x} :=
    ⟨⟨y₀, hy₀, hy₀x⟩⟩
  unfold W4Base.qnorm at h
  obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt h
  exact ⟨y.1, y.2.1, y.2.2, hy⟩

theorem le_mul_qnorm {x : S.Ainf} (hx : hasRestrictedRepresentative S x) {B c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, isRestrictedRepresentative S y → Ideal.Quotient.mk (Ideal.span S.rel) y = x →
      B ≤ c * S.repNorm y) : B ≤ c * S.qnorm x := by
  obtain ⟨y₀, hy₀, hy₀x⟩ := hx
  have : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk (Ideal.span S.rel) y = x} :=
    ⟨⟨y₀, hy₀, hy₀x⟩⟩
  unfold W4Base.qnorm
  rw [Real.mul_iInf_of_nonneg hc]
  exact le_ciInf fun y => h y.1 y.2.1 y.2.2

theorem le_qnorm_of_forall_le_repNorm {x : S.Ainf} (hx : hasRestrictedRepresentative S x) {B : ℝ}
    (h : ∀ y, isRestrictedRepresentative S y → Ideal.Quotient.mk (Ideal.span S.rel) y = x → B ≤ S.repNorm y) :
    B ≤ S.qnorm x := by
  simpa using le_mul_qnorm S hx zero_le_one (B := B) (fun y hy hyx => by
    simpa using h y hy hyx)

theorem hasRep_add {x x' : S.Ainf} (hx : hasRestrictedRepresentative S x) (hx' : hasRestrictedRepresentative S x') :
    hasRestrictedRepresentative S (x + x') := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hx'
  exact ⟨y + y', isRestrictedRepresentative_add S hy hy', map_add _ _ _⟩

theorem hasRep_mul {x x' : S.Ainf} (hx : hasRestrictedRepresentative S x) (hx' : hasRestrictedRepresentative S x') :
    hasRestrictedRepresentative S (x * x') := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hx'
  exact ⟨y * y', isRep_mul S hy hy', map_mul _ _ _⟩

theorem hasRep_neg {x : S.Ainf} (hx : hasRestrictedRepresentative S x) : hasRestrictedRepresentative S (-x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨-y, isRestrictedRepresentative_neg S hy, map_neg _ _⟩

theorem hasRep_mono {a : padicRationalSpace p S.h} {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    hasRestrictedRepresentative S (S.mono a f) :=
  ⟨_, isRep_single S hf, rfl⟩

theorem hasRep_zero : hasRestrictedRepresentative S 0 := ⟨0, isRestrictedRepresentative_zero S, map_zero _⟩

theorem hasRep_one : hasRestrictedRepresentative S 1 :=
  ⟨AddMonoidAlgebra.single 0 1, isRep_single S (Subring.one_mem _), by
    rw [← AddMonoidAlgebra.one_def, map_one]⟩

theorem hasRep_pow {x : S.Ainf} (hx : hasRestrictedRepresentative S x) (k : ℕ) :
    hasRestrictedRepresentative S (x ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact hasRep_one S
  | succ k ih => rw [pow_succ]; exact hasRep_mul S ih hx

theorem hasRep_of_mem {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n ⊤) : hasRestrictedRepresentative S x := by
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨a, _, f, hf, rfl⟩ := hx
    exact hasRep_mono S hf
  | zero => exact hasRep_zero S
  | one => exact hasRep_one S
  | add x y _ _ hx hy => exact hasRep_add S hx hy
  | neg x _ hx => exact hasRep_neg S hx
  | mul x y _ _ hx hy => exact hasRep_mul S hx hy

theorem qnorm_zero₂ : S.qnorm 0 = 0 := by
  refine le_antisymm ?_ (qnorm_nonneg S 0)
  refine (qnorm_le_repNorm S (isRestrictedRepresentative_zero S) (map_zero _)).trans ?_
  refine repNorm_le S le_rfl fun a => ?_
  show S.gauss ((0 : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)).coeff a) ≤ 0
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, gauss_zero₂]

theorem qnorm_one_le₂ : S.qnorm 1 ≤ 1 := by
  refine (qnorm_le_repNorm S (isRep_single S (a := 0) (Subring.one_mem _))
    (by rw [← AddMonoidAlgebra.one_def, map_one])).trans ?_
  rw [repNorm_single]
  exact gauss_one_le S

theorem qnorm_add {x x' : S.Ainf} (hx : hasRestrictedRepresentative S x) (hx' : hasRestrictedRepresentative S x') :
    S.qnorm (x + x') ≤ max (S.qnorm x) (S.qnorm x') := by
  by_contra hlt
  push Not at hlt
  have h1 : S.qnorm x < S.qnorm (x + x') := (le_max_left _ _).trans_lt hlt
  have h2 : S.qnorm x' < S.qnorm (x + x') := (le_max_right _ _).trans_lt hlt
  obtain ⟨y, hy, hyx, hy1⟩ := exists_rep_lt S hx h1
  obtain ⟨y', hy', hy'x, hy2⟩ := exists_rep_lt S hx' h2
  have := (qnorm_le_repNorm S (isRestrictedRepresentative_add S hy hy')
    (by rw [map_add, hyx, hy'x])).trans (repNorm_add S hy hy')
  exact absurd (this.trans_lt (max_lt hy1 hy2)) (lt_irrefl _)

theorem qnorm_mul {x x' : S.Ainf} (hx : hasRestrictedRepresentative S x) (hx' : hasRestrictedRepresentative S x') :
    S.qnorm (x * x') ≤ S.qnorm x * S.qnorm x' := by
  have step : ∀ y', isRestrictedRepresentative S y' → Ideal.Quotient.mk (Ideal.span S.rel) y' = x' →
      S.qnorm (x * x') ≤ S.qnorm x * S.repNorm y' := by
    intro y' hy' hy'x
    rw [mul_comm (S.qnorm x)]
    refine le_mul_qnorm S hx (repNorm_nonneg₂ S y') fun y hy hyx => ?_
    exact ((qnorm_le_repNorm S (isRep_mul S hy hy') (by rw [map_mul, hyx, hy'x])).trans
      (repNorm_mul S hy hy')).trans (le_of_eq (mul_comm _ _))
  exact le_mul_qnorm S hx' (qnorm_nonneg S x) step

theorem qnorm_neg₂ (x : S.Ainf) (hx : hasRestrictedRepresentative S x) : S.qnorm (-x) = S.qnorm x := by
  have key : ∀ z : S.Ainf, hasRestrictedRepresentative S z → S.qnorm (-z) ≤ S.qnorm z := by
    intro z hz
    refine le_qnorm_of_forall_le_repNorm S hz fun y hy hyz => ?_
    rw [← repNorm_neg₂]
    exact qnorm_le_repNorm S (isRestrictedRepresentative_neg S hy) (by rw [map_neg, hyz])
  refine le_antisymm (key x hx) ?_
  simpa using key (-x) (hasRep_neg S hx)

theorem mono_zero_C_mul (c : Cp) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    S.mono 0 (C c) * Ideal.Quotient.mk (Ideal.span S.rel) y =
      Ideal.Quotient.mk (Ideal.span S.rel) (AddMonoidAlgebra.single 0 (C c : S.PS) * y) := by
  rw [map_mul]
  rfl

theorem qnorm_C_mul_le (c : Cp) {x : S.Ainf} (hx : hasRestrictedRepresentative S x) :
    S.qnorm (S.mono 0 (C c) * x) ≤ ‖c‖ * S.qnorm x := by
  refine le_mul_qnorm S hx (norm_nonneg c) fun y hy hyx => ?_
  rw [← repNorm_C_mul]
  refine qnorm_le_repNorm S ?_ (by rw [← hyx, mono_zero_C_mul])
  intro a
  rw [coeff_single_zero_C_mul]
  exact mul_mem (C_mem_restricted_top S c) (hy a)

theorem mono_C_mul_mono_C (c c' : Cp) :
    S.mono 0 (C c) * S.mono 0 (C c') = S.mono 0 (C (c * c')) := by
  unfold W4Base.mono
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, map_mul]

theorem mono_zero_one₂ : S.mono 0 (C 1) = 1 := by
  unfold W4Base.mono
  rw [map_one, ← AddMonoidAlgebra.one_def, map_one]

theorem qnorm_C_mul (c : Cp) {x : S.Ainf} (hx : hasRestrictedRepresentative S x) :
    S.qnorm (S.mono 0 (C c) * x) = ‖c‖ * S.qnorm x := by
  refine le_antisymm (qnorm_C_mul_le S c hx) ?_
  by_cases hc : c = 0
  · subst hc
    rw [norm_zero, zero_mul]
    exact qnorm_nonneg S _
  have hcx : hasRestrictedRepresentative S (S.mono 0 (C c) * x) :=
    hasRep_mul S (hasRep_mono S (C_mem_restricted_top S c)) hx
  have h := qnorm_C_mul_le S c⁻¹ hcx
  rw [← mul_assoc, mono_C_mul_mono_C, inv_mul_cancel₀ hc, mono_zero_one₂,
    one_mul, norm_inv] at h
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  calc ‖c‖ * S.qnorm x ≤ ‖c‖ * (‖c‖⁻¹ * S.qnorm (S.mono 0 (C c) * x)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = S.qnorm (S.mono 0 (C c) * x) := by field_simp

theorem mono_pow_eq_mono_nsmul (b : padicRationalSpace p S.h) (f : S.PS) (k : ℕ) :
    S.mono b f ^ k = S.mono (k • b) (f ^ k) := by
  unfold W4Base.mono
  rw [← map_pow, AddMonoidAlgebra.single_pow]

theorem qnorm_mono (hW : W4Norm S) (b : padicRationalSpace p S.h) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    S.qnorm (S.mono b f) = S.gauss f := by
  refine le_antisymm ?_ ?_
  · exact (qnorm_le_repNorm S (isRep_single S hf) rfl).trans
      (repNorm_single S f).le
  · have := aedeca_partA'_thm S hW {b} (fun _ => f) (by simp) (by simpa using hf) b (by simp)
    simpa using this

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel
