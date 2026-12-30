import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.Defs
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Decomposition
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section D1EG
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem polarIndexOrder_injective {p q : PolarIndex r} (h : PolarIndexOrder p = PolarIndexOrder q) : p = q := by
  have e1 : ∀ s : PolarIndex r, PolarIndexOrder s = s.1.val + (r + 1) * s.2 := fun s => by unfold PolarIndexOrder; ring
  rw [e1, e1] at h
  have hm := congrArg (· % (r + 1)) h
  have hd := congrArg (· / (r + 1)) h
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt] at hm
  simp only [Nat.add_mul_div_left _ _ (Nat.succ_pos r), Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt,
    zero_add] at hd
  exact Prod.ext (Fin.ext hm) hd

theorem snd_le_of_polarIndexOrder_lt {p q : PolarIndex r} (h : PolarIndexOrder q < PolarIndexOrder p) : q.2 ≤ p.2 := by
  by_contra hc
  push_neg at hc
  unfold PolarIndexOrder at h
  have h1 : (p.2 + 1) * (r + 1) ≤ q.2 * (r + 1) := Nat.mul_le_mul_right _ hc
  have := p.1.isLt
  nlinarith

def IsIntegralPolarFunction (X : DiscExpansionDatum M k τ r) (f : F) : Prop :=
  IsRegularOffDiscs X f ∧ HasFinitePolarPart X f ∧ (∀ j i, X.e f j i ∈ IntegerSubring₃ k) ∧ ∀ j i, ‖X.e f j i‖ ≤ 1

theorem discExpansion_zero (h0 : L0) (X : DiscExpansionDatum M k τ r) : X.e 0 = 0 := by
  have h := echelonSpanning_sub h0 X 0 0
  rwa [sub_self, sub_self] at h

theorem isRegularOffDiscs_add (X : DiscExpansionDatum M k τ r) {x y : F} (hx : IsRegularOffDiscs X x) (hy : IsRegularOffDiscs X y) : IsRegularOffDiscs X (x + y) :=
  (isRegularOffDiscs_iff X _).mpr fun P hP => add_mem ((isRegularOffDiscs_iff X x).mp hx P hP) ((isRegularOffDiscs_iff X y).mp hy P hP)

theorem isIntegralPolarFunction_zero (h0 : L0) (X : DiscExpansionDatum M k τ r) : IsIntegralPolarFunction X 0 := by
  refine ⟨(isRegularOffDiscs_iff X _).mpr fun P _ => zero_mem _, ⟨0, fun j i _ => ?_⟩, fun j i => ?_, fun j i => ?_⟩ <;>
    rw [discExpansion_zero h0 X]
  · rfl
  · exact zero_mem _
  · simp

theorem isIntegralPolarFunction_add (h0 : L0) (X : DiscExpansionDatum M k τ r) {f g : F} (hf : IsIntegralPolarFunction X f) (hg : IsIntegralPolarFunction X g) :
    IsIntegralPolarFunction X (f + g) := by
  have := (ul_padicComplex l).1
  obtain ⟨fA, ⟨Nf, fF⟩, fO, fN⟩ := hf
  obtain ⟨gA, ⟨Ng, gF⟩, gO, gN⟩ := hg
  refine ⟨isRegularOffDiscs_add X fA gA, ⟨max Nf Ng, fun j i hi => ?_⟩, fun j i => ?_, fun j i => ?_⟩ <;>
    rw [echelonSpanning_add h0] <;> simp only [Pi.add_apply]
  · have h1 : i < -(Nf : ℤ) := lt_of_lt_of_le hi (neg_le_neg (Nat.cast_le.2 (le_max_left _ _)))
    have h2 : i < -(Ng : ℤ) := lt_of_lt_of_le hi (neg_le_neg (Nat.cast_le.2 (le_max_right _ _)))
    rw [fF j i h1, gF j i h2, add_zero]
  · exact add_mem (fO j i) (gO j i)
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (fN j i) (gN j i))

theorem isIntegralPolarFunction_sub (h0 : L0) (X : DiscExpansionDatum M k τ r) {f g : F} (hf : IsIntegralPolarFunction X f) (hg : IsIntegralPolarFunction X g) :
    IsIntegralPolarFunction X (f - g) := by
  have := (ul_padicComplex l).1
  obtain ⟨fA, ⟨Nf, fF⟩, fO, fN⟩ := hf
  obtain ⟨gA, ⟨Ng, gF⟩, gO, gN⟩ := hg
  refine ⟨isRegularOffDiscs_sub X fA gA, ⟨max Nf Ng, fun j i hi => ?_⟩, fun j i => ?_, fun j i => ?_⟩ <;>
    rw [echelonSpanning_sub h0] <;> simp only [Pi.sub_apply]
  · have h1 : i < -(Nf : ℤ) := lt_of_lt_of_le hi (neg_le_neg (Nat.cast_le.2 (le_max_left _ _)))
    have h2 : i < -(Ng : ℤ) := lt_of_lt_of_le hi (neg_le_neg (Nat.cast_le.2 (le_max_right _ _)))
    rw [fF j i h1, gF j i h2, sub_zero]
  · exact sub_mem (fO j i) (gO j i)
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (fN j i) (by rw [norm_neg]; exact gN j i))

theorem isIntegralPolarFunction_const_mul (h0 : L0) (X : DiscExpansionDatum M k τ r) (c : Ω) (hc : b.j c ∈ IntegerSubring₃ k) (hc1 : ‖b.j c‖ ≤ 1) {f : F}
    (hf : IsIntegralPolarFunction X f) : IsIntegralPolarFunction X (algebraMap Ω F c * f) := by
  obtain ⟨fA, ⟨Nf, fF⟩, fO, fN⟩ := hf
  refine ⟨isRegularOffDiscs_smul X c fA, ⟨Nf, fun j i hi => ?_⟩, fun j i => ?_, fun j i => ?_⟩ <;> rw [echelonSpanning_smul h0]
  · rw [fF j i hi, mul_zero]
  · exact mul_mem hc (fO j i)
  · rw [norm_mul]; exact mul_le_one₀ hc1 (norm_nonneg _) (fN j i)

theorem isIntegralPolarFunction_const (X : DiscExpansionDatum M k τ r) (c : Ω) (hc : b.j c ∈ IntegerSubring₃ k) (hc1 : ‖b.j c‖ ≤ 1) :
    IsIntegralPolarFunction X (algebraMap Ω F c) := by
  refine ⟨isRegularOffDiscs_const X c, ⟨0, fun j i hi => ?_⟩, fun j i => ?_, fun j i => ?_⟩ <;> rw [X.xp.1 c]
  · have : i ≠ 0 := by omega
    simp [this]
  · dsimp only; split_ifs
    · exact hc
    · exact zero_mem _
  · dsimp only; split_ifs
    · exact hc1
    · simp

theorem isIntegralPolarFunction_sum (h0 : L0) (X : DiscExpansionDatum M k τ r) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, IsIntegralPolarFunction X (f i)) : IsIntegralPolarFunction X (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsIntegralPolarFunction X) (fun _ _ ha hb => isIntegralPolarFunction_add h0 X ha hb) (isIntegralPolarFunction_zero h0 X) h

theorem polar_coeff_sub_sum (h0 : L0) (X : DiscExpansionDatum M k τ r) (g : F) (Q : Finset (PolarIndex r)) (c : PolarIndex r → Ω) (f : PolarIndex r → F)
    (p : PolarIndex r) : po (X.e (g - ∑ q ∈ Q, algebraMap Ω F (c q) * f q)) p =
      po (X.e g) p - ∑ q ∈ Q, b.j (c q) * po (X.e (f q)) p := by
  unfold po
  rw [echelonSpanning_sub h0, echelonSpanning_sum h0]
  simp only [Pi.sub_apply, Finset.sum_apply, echelonSpanning_smul h0]

theorem exists_const_eq_polar_coeff (X : DiscExpansionDatum M k τ r) (g : F) (q : PolarIndex r) : ∃ c : Ω, b.j c = po (X.e g) q := by
  obtain ⟨k', hk'⟩ := echelonSpanning_alg X g
  obtain ⟨c, hc, _⟩ := hk' q.1 (-((q.2 : ℤ) + 1))
  exact ⟨c, hc⟩

theorem exists_reduced_pivot_function (h0 : L0) (X : DiscExpansionDatum M k τ r) (hL : ∀ p ∈ PivotSet X, ∃ g, IsRegularOffDiscs X g ∧ HasFinitePolarPart X g ∧
    (∀ j i, X.e g j i ∈ IntegerSubring₃ k) ∧ (∀ j i, ‖X.e g j i‖ ≤ 1) ∧ po (X.e g) p = 1 ∧
    ∀ p' ∈ PivotSet X, PolarIndexOrder p < PolarIndexOrder p' → po (X.e g) p' = 0) :
    ∀ m, ∀ p ∈ PivotSet X, PolarIndexOrder p = m → ∃ f, IsIntegralPolarFunction X f ∧ po (X.e f) p = 1 ∧
      ∀ p' ∈ PivotSet X, p' ≠ p → po (X.e f) p' = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro p hp hm
  obtain ⟨g, gA, gF, gO, gN, g1, g0⟩ := hL p hp
  have IH' : ∀ q : PolarIndex r, ∃ f : F, (q ∈ PivotSet X ∧ PolarIndexOrder q < m) → (IsIntegralPolarFunction X f ∧ po (X.e f) q = 1 ∧
      ∀ p' ∈ PivotSet X, p' ≠ q → po (X.e f) p' = 0) := by
    intro q
    by_cases hq : q ∈ PivotSet X ∧ PolarIndexOrder q < m
    · obtain ⟨f, hf⟩ := IH _ hq.2 q hq.1 rfl
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose fq hfq using IH'
  choose cq hcq using exists_const_eq_polar_coeff X g
  let Q : Finset (PolarIndex r) := (Finset.univ ×ˢ Finset.range (p.2 + 1)).filter (fun q => q ∈ PivotSet X ∧ PolarIndexOrder q < m)
  have hQ : ∀ q ∈ Q, q ∈ PivotSet X ∧ PolarIndexOrder q < m := fun q hq => (Finset.mem_filter.1 hq).2
  refine ⟨g - ∑ q ∈ Q, algebraMap Ω F (cq q) * fq q, ?_, ?_, ?_⟩
  · refine isIntegralPolarFunction_sub h0 X ⟨gA, gF, gO, gN⟩ (isIntegralPolarFunction_sum h0 X _ _ fun q hq => ?_)
    refine isIntegralPolarFunction_const_mul h0 X (cq q) ?_ ?_ (hfq q (hQ q hq)).1
    · rw [hcq q]; exact gO _ _
    · rw [hcq q]; exact gN _ _
  · rw [polar_coeff_sub_sum h0 X, g1]
    have : ∑ q ∈ Q, b.j (cq q) * po (X.e (fq q)) p = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hne : p ≠ q := fun h => by have := (hQ q hq).2; rw [← h, hm] at this; exact lt_irrefl _ this
      rw [(hfq q (hQ q hq)).2.2 p hp hne, mul_zero]
    rw [this, sub_zero]
  · intro p' hp' hne
    rw [polar_coeff_sub_sum h0 X]
    rcases lt_trichotomy (PolarIndexOrder p') m with hlt | heq | hgt
    · have hmem : p' ∈ Q := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 (Nat.lt_succ_of_le (snd_le_of_polarIndexOrder_lt (hm ▸ hlt)))⟩, hp', hlt⟩
      rw [Finset.sum_eq_single p', (hfq p' (hQ p' hmem)).2.1, mul_one, hcq p', sub_self]
      · intro q hq hqne
        rw [(hfq q (hQ q hq)).2.2 p' hp' (Ne.symm hqne), mul_zero]
      · intro h; exact absurd hmem h
    · exact absurd (polarIndexOrder_injective (heq.trans hm.symm)) hne
    · rw [g0 p' hp' (hm ▸ hgt)]
      have : ∑ q ∈ Q, b.j (cq q) * po (X.e (fq q)) p' = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hne' : p' ≠ q := fun h => by
          have := (hQ q hq).2; rw [← h] at this; exact lt_asymm this hgt
        rw [(hfq q (hQ q hq)).2.2 p' hp' hne', mul_zero]
      rw [this, sub_zero]

theorem norm_polar_coeff_lt_one_of_pivots (h0 : L0) (X : DiscExpansionDatum M k τ r) (a : F) (ha : IsRegularOffDiscs X a) (h1 : ∀ j n, ‖X.e a j n‖ ≤ 1)
    (hs : ∀ p ∈ PivotSet X, ‖po (X.e a) p‖ < 1) : ∀ p, ‖po (X.e a) p‖ < 1 := by
  have hT := (echelonSpanning_dec h0 X a).2
  have hN : ∀ j, ∃ N : ℤ, ∀ i ≤ N, ‖X.e a j i‖ < 1 := fun j => by
    have := (hT j).eventually (Metric.ball_mem_nhds (0 : ℂ_[l]) one_pos)
    obtain ⟨N, hN⟩ := Filter.eventually_atBot.1 this
    exact ⟨N, fun i hi => by simpa using hN i hi⟩
  choose N hN using hN
  let B : ℕ := Finset.univ.sup (fun j => (N j).natAbs) + 1
  have hB : ∀ p : PolarIndex r, ‖po (X.e a) p‖ = 1 → p.2 < B := fun p hp => by
    by_contra hc
    push_neg at hc
    have hj : (N p.1).natAbs ≤ Finset.univ.sup (fun j => (N j).natAbs) := Finset.le_sup (f := fun j => (N j).natAbs) (Finset.mem_univ p.1)
    have hle : -((p.2 : ℤ) + 1) ≤ N p.1 := by omega
    have := hN p.1 _ hle
    unfold po at hp
    rw [hp] at this
    exact lt_irrefl _ this
  by_contra hcon
  push_neg at hcon
  obtain ⟨p0, hp0⟩ := hcon
  have hp0' : ‖po (X.e a) p0‖ = 1 := le_antisymm (h1 _ _) hp0
  let T : Finset (PolarIndex r) := (Finset.univ ×ˢ Finset.range B).filter (fun p => ‖po (X.e a) p‖ = 1)
  have hTn : T.Nonempty := ⟨p0, Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
    Finset.mem_range.2 (hB p0 hp0')⟩, hp0'⟩⟩
  obtain ⟨q, hqT, hqmax⟩ := T.exists_max_image PolarIndexOrder hTn
  have hq1 : ‖po (X.e a) q‖ = 1 := (Finset.mem_filter.1 hqT).2
  have hqS : q ∈ PivotSet X := by
    refine ⟨a, ha, h1, hq1, fun p' hp' => ?_⟩
    rcases lt_or_eq_of_le (h1 p'.1 (-((p'.2 : ℤ) + 1))) with h | h
    · exact h
    · exfalso
      have hmem : p' ∈ T := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 (hB p' h)⟩, h⟩
      exact absurd (hqmax p' hmem) (not_le.2 hp')
  exact absurd hq1 (ne_of_lt (hs q hqS))

end D1EG

theorem existsPivotGapEchelonDatum_isAwayFromConstantTerms (h0 : L0) (hF : FinitelyManyGaps) (hL : PivotLift) : ExistsPivotGapEchelonDatum := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X
  have hfin := hF l Ω κ F b M k τ hG r X
  have hred := exists_reduced_pivot_function h0 X (hL l Ω κ F b M k τ hG r X)
  have hred2 : ∀ p ∈ PivotSet X, ∃ f, IsIntegralPolarFunction X f ∧ X.e f 0 0 = 0 ∧
      ∀ p' ∈ PivotSet X, po (X.e f) p' = if p' = p then 1 else 0 := by
    intro p hp
    obtain ⟨f, hf, hf1, hf0⟩ := hred _ p hp rfl
    obtain ⟨k', hk'⟩ := echelonSpanning_alg X f
    obtain ⟨c, hc, _⟩ := hk' 0 0
    refine ⟨f - algebraMap Ω F c, isIntegralPolarFunction_sub h0 X hf
      (isIntegralPolarFunction_const X c (hc ▸ hf.2.2.1 0 0) (hc ▸ hf.2.2.2 0 0)), ?_, fun p' hp' => ?_⟩
    · rw [echelonSpanning_sub h0, X.xp.1 c]
      simp [hc]
    · have hpo : po (X.e (f - algebraMap Ω F c)) p' = po (X.e f) p' := by
        unfold po
        rw [echelonSpanning_sub h0, X.xp.1 c]
        have : -((p'.2 : ℤ) + 1) ≠ 0 := by omega
        simp only [Pi.sub_apply]
        rw [if_neg this, sub_zero]
      rw [hpo]
      split_ifs with h
      · rw [h]; exact hf1
      · exact hf0 p' hp' h
  choose! fn0 hfn0 using hred2
  have hmem : ∀ p, p ∉ hfin.toFinset ↔ p ∈ PivotSet X := fun p => by simp
  have hz := isIntegralPolarFunction_zero h0 X
  refine ⟨hfin.toFinset, fun p => if p ∈ PivotSet X then fn0 p else 0, ?_⟩
  unfold IsPivotGapEchelonDatum IsEchelonDatum
  refine ⟨⟨fun p => ?_, fun p hp => ?_, fun p => ?_, fun p' hp' p hp => ?_, fun p j i => ?_, fun p j i => ?_,
    fun p => ?_⟩, fun a ha h1 hoff => norm_polar_coeff_lt_one_of_pivots h0 X a ha h1 (fun p hp => hoff p ((hmem p).2 hp))⟩
  · dsimp only; split_ifs with h
    · exact (hfn0 p h).1.1
    · exact hz.1
  · have h : p ∉ PivotSet X := fun h => (hmem p).2 h hp
    dsimp only; rw [if_neg h]; exact discExpansion_zero h0 X
  · dsimp only; split_ifs with h
    · exact (hfn0 p h).2.1
    · rw [discExpansion_zero h0 X]; rfl
  · rw [hmem] at hp' hp
    dsimp only; rw [if_pos hp]; exact (hfn0 p hp).2.2 p' hp'
  · dsimp only; split_ifs with h
    · exact (hfn0 p h).1.2.2.1 j i
    · exact hz.2.2.1 j i
  · dsimp only; split_ifs with h
    · exact (hfn0 p h).1.2.2.2 j i
    · exact hz.2.2.2 j i
  · dsimp only; split_ifs with h
    · exact (hfn0 p h).1.2.1
    · exact hz.2.1
end PadicSections.G.LocalCurveModels
