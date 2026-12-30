import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.InvariantBasis.Norms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.CoefficientDensity

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

abbrev powerSeriesGroupRing : Type := AddMonoidAlgebra S.PS (padicRationalSpace p S.h)

def groupRingQuotMk (y : powerSeriesGroupRing S) : S.Ainf := Ideal.Quotient.mk (Ideal.span S.rel) y

def isRepresentative (n : ℕ) (y : powerSeriesGroupRing S) : Prop :=
  (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra S.F') ∧ ∀ a, a ∉ S.lat n → y.coeff a = 0

open Classical in
def classComponent (a0 : padicRationalSpace p S.h) (y : powerSeriesGroupRing S) : S.PS :=
  y.coeff.sum fun b f => if b - a0 ∈ S.T then f * S.expLin (S.lin (b - a0)) else 0

theorem groupRingQuotMk_single (a : padicRationalSpace p S.h) (f : S.PS) :
    groupRingQuotMk S (AddMonoidAlgebra.single a f) = S.mono a f := rfl

theorem groupRingQuotMk_add (y z : powerSeriesGroupRing S) : groupRingQuotMk S (y + z) = groupRingQuotMk S y + groupRingQuotMk S z :=
  map_add _ y z

theorem groupRingQuotMk_sub (y z : powerSeriesGroupRing S) : groupRingQuotMk S (y - z) = groupRingQuotMk S y - groupRingQuotMk S z :=
  map_sub _ y z

theorem groupRingQuotMk_mul (y z : powerSeriesGroupRing S) : groupRingQuotMk S (y * z) = groupRingQuotMk S y * groupRingQuotMk S z :=
  map_mul _ y z

theorem groupRingQuotMk_zero : groupRingQuotMk S 0 = 0 := map_zero _

theorem groupRingQuotMk_sum {ι : Type*} (s : Finset ι) (y : ι → powerSeriesGroupRing S) :
    groupRingQuotMk S (∑ i ∈ s, y i) = ∑ i ∈ s, groupRingQuotMk S (y i) := map_sum _ y s

theorem groupRingQuotMk_Phi (σ : G) (y : powerSeriesGroupRing S) :
    groupRingQuotMk S (groupRingActionHom S σ y) = ainfAction S σ (groupRingQuotMk S y) := by
  show _ = ainfActionHom S σ (Ideal.Quotient.mk _ y)
  rw [ainfActionHom_mk]
  rfl

open Classical in
theorem classComponent_single (a0 b : padicRationalSpace p S.h) (f : S.PS) :
    classComponent S a0 (AddMonoidAlgebra.single b f) =
      if b - a0 ∈ S.T then f * S.expLin (S.lin (b - a0)) else 0 := by
  unfold classComponent
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  split_ifs <;> simp

theorem classComponent_add (a0 : padicRationalSpace p S.h) (y z : powerSeriesGroupRing S) :
    classComponent S a0 (y + z) = classComponent S a0 y + classComponent S a0 z := by
  classical
  unfold classComponent
  rw [AddMonoidAlgebra.coeff_add]
  refine Finsupp.sum_add_index' (fun b => by split_ifs <;> simp) (fun b f g => ?_)
  split_ifs <;> ring

theorem classComponent_zero (a0 : padicRationalSpace p S.h) : classComponent S a0 0 = 0 := by
  unfold classComponent
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

theorem classComponent_neg (a0 : padicRationalSpace p S.h) (y : powerSeriesGroupRing S) :
    classComponent S a0 (-y) = -classComponent S a0 y := by
  have h := classComponent_add S a0 y (-y)
  rw [add_neg_cancel, classComponent_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem classComponent_sub (a0 : padicRationalSpace p S.h) (y z : powerSeriesGroupRing S) :
    classComponent S a0 (y - z) = classComponent S a0 y - classComponent S a0 z := by
  rw [sub_eq_add_neg, classComponent_add, classComponent_neg, ← sub_eq_add_neg]

theorem classComponent_sum (a0 : padicRationalSpace p S.h) {ι : Type*} (s : Finset ι) (y : ι → powerSeriesGroupRing S) :
    classComponent S a0 (∑ i ∈ s, y i) = ∑ i ∈ s, classComponent S a0 (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [classComponent_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, classComponent_add, ih]

theorem classComponent_mul0 (a0 : padicRationalSpace p S.h) (y : powerSeriesGroupRing S) (c : S.PS) :
    classComponent S a0 (y * AddMonoidAlgebra.single 0 c) = classComponent S a0 y * c := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, classComponent_zero, zero_mul]
  | add f g hf hg => rw [add_mul, classComponent_add, classComponent_add, hf, hg, add_mul]
  | single b f =>
    rw [AddMonoidAlgebra.single_mul_single, add_zero, classComponent_single, classComponent_single]
    split_ifs <;> ring

theorem classComponent_mul0' (a0 : padicRationalSpace p S.h) (y : powerSeriesGroupRing S) (c : S.PS) :
    classComponent S a0 (AddMonoidAlgebra.single 0 c * y) = c * classComponent S a0 y := by
  rw [mul_comm, classComponent_mul0, mul_comm]

theorem act_act_inv_apply (σ : G) (a : padicRationalSpace p S.h) : S.act σ (S.act σ⁻¹ a) = a := by
  rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

theorem sub_mem_T {a b : padicRationalSpace p S.h} (ha : a ∈ S.T) (hb : b ∈ S.T) : a - b ∈ S.T := by
  rw [sub_eq_add_neg]
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.add_mem_small₂ S ha (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.neg_mem_small₂ S hb)

theorem T_act_iff (σ : G) (a : padicRationalSpace p S.h) : S.act σ a ∈ S.T ↔ a ∈ S.T := by
  constructor
  · intro h
    have := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.act_mem_small S σ⁻¹ h
    rwa [rankOneCharacterAction_inv] at this
  · exact AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.act_mem_small S σ

theorem classComponent_Phi (σ : G) {a0 : padicRationalSpace p S.h} (ha : S.act σ a0 - a0 ∈ S.T)
    (y : powerSeriesGroupRing S) :
    classComponent S a0 (groupRingActionHom S σ y) =
      S.semilinearActPowerSeries σ (classComponent S a0 y) * S.expLin (S.lin (S.act σ a0 - a0)) := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, classComponent_zero, semilinearActPowerSeries_zero, zero_mul]
  | add f g hf hg =>
    rw [map_add, classComponent_add, classComponent_add, hf, hg, semilinearActPowerSeries_add, add_mul]
  | single b f =>
    rw [groupRingActionHom_single, classComponent_single, classComponent_single]
    have hsplit : S.act σ b - a0 = S.act σ (b - a0) + (S.act σ a0 - a0) := by
      rw [map_sub]; abel
    have hiff : S.act σ b - a0 ∈ S.T ↔ b - a0 ∈ S.T := by
      rw [← T_act_iff S σ (b - a0)]
      constructor
      · intro h
        have := sub_mem_T S h ha
        rwa [hsplit, add_sub_cancel_right] at this
      · intro h
        rw [hsplit]
        exact AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.add_mem_small₂ S h ha
    by_cases hb : b - a0 ∈ S.T
    · rw [if_pos (hiff.2 hb), if_pos hb, semilinearActPowerSeries_mul, semilinearActPowerSeries_expLin, hsplit,
        AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_add, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_add]
      ring
    · rw [if_neg (fun h => hb (hiff.1 h)), if_neg hb, semilinearActPowerSeries_zero, zero_mul]

variable {S}

theorem isRepresentative_zero {n : ℕ} : isRepresentative S n 0 :=
  ⟨fun a => by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact zero_mem _,
    fun a _ => by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]⟩

theorem isRepresentative_single {n : ℕ} {a : padicRationalSpace p S.h} {f : S.PS} (ha : a ∈ S.lat n)
    (hf : f ∈ S.PolydiscTateAlgebra S.F') : isRepresentative S n (AddMonoidAlgebra.single a f) := by
  classical
  refine ⟨fun b => ?_, fun b hb => ?_⟩
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact hf
    · exact zero_mem _
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    rintro rfl
    exact hb ha

theorem isRepresentative_add {n : ℕ} {y z : powerSeriesGroupRing S} (hy : isRepresentative S n y)
    (hz : isRepresentative S n z) : isRepresentative S n (y + z) :=
  ⟨fun a => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hy.1 a) (hz.1 a),
    fun a ha => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hy.2 a ha, hz.2 a ha,
      add_zero]⟩

theorem isRepresentative_neg {n : ℕ} {y : powerSeriesGroupRing S} (hy : isRepresentative S n y) :
    isRepresentative S n (-y) :=
  ⟨fun a => by rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hy.1 a),
    fun a ha => by rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hy.2 a ha, neg_zero]⟩

theorem isRepresentative_sub {n : ℕ} {y z : powerSeriesGroupRing S} (hy : isRepresentative S n y)
    (hz : isRepresentative S n z) : isRepresentative S n (y - z) := by
  rw [sub_eq_add_neg]
  exact isRepresentative_add hy (isRepresentative_neg hz)

theorem isRepresentative_sum {n : ℕ} {ι : Type*} (s : Finset ι) {y : ι → powerSeriesGroupRing S}
    (hy : ∀ i ∈ s, isRepresentative S n (y i)) : isRepresentative S n (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isRepresentative_zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact isRepresentative_add (hy j (Finset.mem_insert_self j s))
      (ih fun i hi => hy i (Finset.mem_insert_of_mem hi))

variable (S) in
theorem coeff_mul0 (c : S.PS) (y : powerSeriesGroupRing S) (b : padicRationalSpace p S.h) :
    (AddMonoidAlgebra.single 0 c * y).coeff b = c * y.coeff b := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, mul_add]
  | single a f =>
    rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

theorem isRepresentative_mul0 {n : ℕ} {c : S.PS} (hc : c ∈ S.PolydiscTateAlgebra S.F') {y : powerSeriesGroupRing S}
    (hy : isRepresentative S n y) : isRepresentative S n (AddMonoidAlgebra.single 0 c * y) :=
  ⟨fun a => by rw [coeff_mul0]; exact mul_mem hc (hy.1 a),
    fun a ha => by rw [coeff_mul0, hy.2 a ha, mul_zero]⟩

theorem isRepresentative_mul0' {n : ℕ} {c : S.PS} (hc : c ∈ S.PolydiscTateAlgebra S.F') {y : powerSeriesGroupRing S}
    (hy : isRepresentative S n y) : isRepresentative S n (y * AddMonoidAlgebra.single 0 c) := by
  rw [mul_comm]
  exact isRepresentative_mul0 hc hy

variable (S) in
theorem coeff_groupRingActionHom (σ : G) (y : powerSeriesGroupRing S) (b : padicRationalSpace p S.h) :
    (groupRingActionHom S σ y).coeff b = S.semilinearActPowerSeries σ (y.coeff (S.act σ⁻¹ b)) := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.zero_apply,
      semilinearActPowerSeries_zero]
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, semilinearActPowerSeries_add]
  | single a f =>
    rw [groupRingActionHom_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have hiff : S.act σ a = b ↔ a = S.act σ⁻¹ b := by
      constructor
      · rintro rfl; rw [rankOneCharacterAction_inv]
      · rintro rfl; rw [act_act_inv_apply]
    by_cases h : S.act σ a = b
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h')), semilinearActPowerSeries_zero]

theorem isRepresentative_Phi {n : ℕ} (σ : G) {y : powerSeriesGroupRing S} (hy : isRepresentative S n y) :
    isRepresentative S n (groupRingActionHom S σ y) := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [coeff_groupRingActionHom]
    exact semilinearActPowerSeries_mem_OP S σ (hy.1 _)
  · rw [coeff_groupRingActionHom, hy.2, semilinearActPowerSeries_zero]
    intro h
    apply ha
    have := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.act_mem_lat S σ h
    rwa [act_act_inv_apply] at this

variable (S) in
theorem exists_isRepresentative_of_mem_A {n : ℕ} {x : S.Ainf} (hx : x ∈ S.A n S.F') :
    ∃ y : powerSeriesGroupRing S, isRepresentative S n y ∧ groupRingQuotMk S y = x := by
  obtain ⟨s, f, hs, hf, rfl⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.exists_eq_sum_finset_mono S n S.F' hx
  refine ⟨∑ a ∈ s, AddMonoidAlgebra.single a (f a),
    isRepresentative_sum s fun a ha => isRepresentative_single (hs a ha) (hf a), ?_⟩
  rw [groupRingQuotMk_sum]
  rfl

theorem groupRingQuotMk_mem {n : ℕ} {y : powerSeriesGroupRing S} (hy : isRepresentative S n y) :
    groupRingQuotMk S y ∈ S.A n S.F' := by
  classical
  have e : y = ∑ b ∈ y.coeff.support, AddMonoidAlgebra.single b (y.coeff b) := by
    conv_lhs => rw [← AddMonoidAlgebra.ofCoeff_coeff y, ← Finsupp.sum_single y.coeff]
    rw [Finsupp.sum, AddMonoidAlgebra.ofCoeff_sum]
    rfl
  rw [e, groupRingQuotMk_sum]
  refine Subring.sum_mem _ fun b hb => ?_
  refine mono_mem_A_of_mem_lat₂ S ?_ (hy.1 b)
  by_contra h
  exact (Finsupp.mem_support_iff.1 hb) (hy.2 b h)

theorem classComponent_mem {n : ℕ} {y : powerSeriesGroupRing S} (hy : isRepresentative S n y) (a0 : padicRationalSpace p S.h) :
    classComponent S a0 y ∈ S.PolydiscTateAlgebra S.F' := by
  classical
  unfold classComponent
  refine Subring.sum_mem _ fun b _ => ?_
  dsimp only
  split_ifs with h
  · exact mul_mem (hy.1 b) (AbsoluteGrothendieck.PadicPeriodAnalysis.R.expLin_lin_mem_OP S h)
  · exact zero_mem _

variable (S) in
theorem gauss_classComponent_le (hW : W4Norm S) (hmono : S.taAreMonomialVariables) (hDec : gaussFieldComponentBound S) :
    ∃ CF : ℝ, 0 ≤ CF ∧ ∀ n : ℕ, S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) →
      ∀ y : powerSeriesGroupRing S, isRepresentative S n y → ∀ a0 : padicRationalSpace p S.h,
        S.gauss (classComponent S a0 y) ≤ CF * S.snorm (groupRingQuotMk S y) := by
  classical
  obtain ⟨CF, hCF⟩ := hDec hW hmono S.F' S.F'_closed le_rfl
    ⟨{1}, fun x hx => ⟨fun _ => x, fun _ => hx, by simp⟩⟩
  refine ⟨max CF 0, le_max_right _ _, fun n hT y hy a0 => ?_⟩
  set s := y.coeff.support with hs
  have hsl : ∀ b ∈ s, b ∈ S.lat n := fun b hb => by
    by_contra h
    exact (Finsupp.mem_support_iff.1 hb) (hy.2 b h)
  have e : y = ∑ b ∈ s, AddMonoidAlgebra.single b (y.coeff b) := by
    conv_lhs => rw [← AddMonoidAlgebra.ofCoeff_coeff y, ← Finsupp.sum_single y.coeff]
    rw [Finsupp.sum, AddMonoidAlgebra.ofCoeff_sum]
    rfl
  have T0 : (0 : padicRationalSpace p S.h) ∈ S.T := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.zero_mem_small S
  let r : padicRationalSpace p S.h → padicRationalSpace p S.h := fun b =>
    if b - a0 ∈ S.T then a0 else Classical.epsilon fun b' => b' ∈ s ∧ b - b' ∈ S.T
  have hr1 : ∀ b ∈ s, b - r b ∈ S.T := by
    intro b hb
    by_cases h : b - a0 ∈ S.T
    · simp only [r, if_pos h]; exact h
    · simp only [r, if_neg h]
      exact (Classical.epsilon_spec (p := fun b' => b' ∈ s ∧ b - b' ∈ S.T)
        ⟨b, hb, by rw [sub_self]; exact T0⟩).2
  have hr1' : ∀ b ∈ s, r b ∈ s ∨ r b = a0 := by
    intro b hb
    by_cases h : b - a0 ∈ S.T
    · right; simp only [r, if_pos h]
    · left; simp only [r, if_neg h]
      exact (Classical.epsilon_spec (p := fun b' => b' ∈ s ∧ b - b' ∈ S.T)
        ⟨b, hb, by rw [sub_self]; exact T0⟩).1
  have hr2 : ∀ b ∈ s, (r b = a0 ↔ b - a0 ∈ S.T) := by
    intro b hb
    constructor
    · intro h
      have := hr1 b hb
      rwa [h] at this
    · intro h; simp only [r, if_pos h]
  have hr3 : ∀ b ∈ s, ∀ b' ∈ s, b - b' ∈ S.T → r b = r b' := by
    intro b hb b' hb' hbb
    by_cases h : b - a0 ∈ S.T
    · have h' : b' - a0 ∈ S.T := by
        have := sub_mem_T S h hbb
        rwa [sub_sub_sub_cancel_left] at this
      simp only [r, if_pos h, if_pos h']
    · have h' : b' - a0 ∉ S.T := fun h' => h (by
        have := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.add_mem_small₂ S hbb h'
        rwa [sub_add_sub_cancel] at this)
      simp only [r, if_neg h, if_neg h']
      congr 1
      funext b''
      apply propext
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := sub_mem_T S h2 hbb
        rwa [sub_sub_sub_cancel_left] at this
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.add_mem_small₂ S hbb h2
        rwa [sub_add_sub_cancel] at this
  have hrl : ∀ b ∈ s, r b ∈ S.lat n := by
    intro b hb
    have h1 : b - r b ∈ S.lat n := hT (hr1 b hb)
    have := sub_mem (hsl b hb) h1
    rwa [sub_sub_cancel] at this
  set s' := s.image r with hs'
  let comp : padicRationalSpace p S.h → S.PS := fun β =>
    ∑ b ∈ s with r b = β, y.coeff b * S.expLin (S.lin (b - β))
  have hregroup : groupRingQuotMk S y = ∑ β ∈ s', S.mono β (comp β) := by
    rw [e, groupRingQuotMk_sum]
    simp only [groupRingQuotMk_single]
    rw [← Finset.sum_fiberwise_of_maps_to (g := r) (t := s')
      (fun b hb => Finset.mem_image_of_mem r hb)]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [comp]
    rw [ainf_mono_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := Finset.mem_filter.1 hb
    have := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.mono_add_T S (hb'.2 ▸ hr1 b hb'.1) β (y.coeff b)
    rwa [add_sub_cancel] at this
  have hcomp : ∀ β ∈ s', β ∈ S.lat n ∧ comp β ∈ S.PolydiscTateAlgebra S.F' := by
    intro β hβ
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hβ
    refine ⟨hrl b hb, Subring.sum_mem _ fun b' hb' => ?_⟩
    have hb'' := Finset.mem_filter.1 hb'
    exact mul_mem (hy.1 b') (AbsoluteGrothendieck.PadicPeriodAnalysis.R.expLin_lin_mem_OP S (hb''.2 ▸ hr1 b' hb''.1))
  have hdist : ∀ a ∈ s', ∀ b ∈ s', a - b ∈ AddSubgroup.closure S.T → a = b := by
    intro a ha b hb hab
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.mem_closure_T] at hab
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
    refine hr3 a' ha' b' hb' ?_
    have h1 := hr1 a' ha'
    have h2 := hr1 b' hb'
    have : a' - b' = (a' - r a') + (r a' - r b') - (b' - r b') := by abel
    rw [this]
    exact sub_mem_T S (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.add_mem_small₂ S h1 hab) h2
  have hpart : classComponent S a0 y = ∑ b ∈ s with r b = a0, y.coeff b * S.expLin (S.lin (b - a0)) := by
    unfold classComponent
    rw [Finsupp.sum, ← hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb => ?_
    by_cases h : b - a0 ∈ S.T
    · rw [if_pos h, if_pos ((hr2 b hb).2 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hr2 b hb).1 h'))]
  by_cases ha0 : a0 ∈ s'
  · have := hCF n hT s' comp hcomp hdist a0 ha0
    rw [← hregroup] at this
    rw [hpart]
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (spectral_snorm_nonneg S _))
  · have h0 : classComponent S a0 y = 0 := by
      rw [hpart]
      refine Finset.sum_eq_zero fun b hb => ?_
      exact absurd ((Finset.mem_filter.1 hb).2 ▸ Finset.mem_image_of_mem r (Finset.mem_filter.1 hb).1) ha0
    rw [h0, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_zero₂]
    exact mul_nonneg (le_max_right _ _) (spectral_snorm_nonneg S _)

end

end AbsoluteGrothendieck.UniformSenBounds.Core
