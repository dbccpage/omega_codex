import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.BaseChange.Homogenisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscGaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory MvPowerSeries
  Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem monomial_mem_OP (S : W4Base p Cp G) {F : Subfield Cp} (I : Fin S.g →₀ ℕ) {c : Cp}
    (hc : c ∈ F) : (monomial I c : S.PS) ∈ S.PolydiscTateAlgebra F := by
  classical
  refine ⟨isRestricted_monomial S.rad I c, fun J => ?_⟩
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · exact zero_mem F

theorem parameterPolySubring_le_F' (S : W4Base p Cp G) :
    parameterPolySubring S (closedGaussVariableField S) ≤ (S.F').toSubring := by
  refine Subring.closure_le.2 ?_
  rintro x (hx | ⟨j, rfl⟩)
  · exact closedBaseFunctionField_le_F' S (closedGaussVariableField_le_E S hx)
  · exact S.H'_le_F' (S.pointCoordMem _)

theorem gen_le_Rta (S : W4Base p Cp G) (hmono : S.taAreMonomialVariables) :
    Subring.closure ((S.C : Set Cp) ∪ Set.range S.y) ≤ parameterPolySubring S (closedGaussVariableField S) := by
  refine Subring.closure_le.2 ?_
  rintro x (hx | ⟨i, rfl⟩)
  · exact Subring.subset_closure (Or.inl (C_le_C1 S hx))
  · refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · rw [hmono j]; exact Subring.subset_closure (Or.inr ⟨j, rfl⟩)
    · exact Subring.subset_closure (Or.inl (Subfield.le_topologicalClosure _
        (Subfield.subset_closure (Or.inr ⟨l, rfl⟩))))

theorem exists_eq_div_of_mem_baseFunctionField (S : W4Base p Cp G) (hmono : S.taAreMonomialVariables) {b : Cp}
    (hb : b ∈ Subfield.closure ((S.C : Set Cp) ∪ Set.range S.y)) :
    ∃ x ∈ parameterPolySubring S (closedGaussVariableField S), ∃ z ∈ parameterPolySubring S (closedGaussVariableField S), z ≠ 0 ∧ b = x / z := by
  obtain ⟨x, hx, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hb
  by_cases h0 : z = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [h0, div_zero, zero_div]⟩
  · exact ⟨x, gen_le_Rta S hmono hx, z, gen_le_Rta S hmono hz, h0, rfl⟩

theorem radPow_pos (S : W4Base p Cp G) (I : Fin S.g →₀ ℕ) : 0 < I.prod (S.rad · ^ ·) :=
  w_radPow_pos S I

theorem monomial_mul_eq (S : W4Base p Cp G) (D : ℕ) (I : Fin S.g →₀ ℕ) (c : Cp) :
    (monomial (Finsupp.single 0 D + I) c : S.PS) = (C c * X 0 ^ D) * monomial I 1 := by
  rw [← monomial_zero_eq_C_apply, X_pow_eq, monomial_mul_monomial, monomial_mul_monomial,
    zero_add, mul_one, mul_one]

theorem approxByLieCoordPoly_thm (S : W4Base p Cp G) (hmono : S.taAreMonomialVariables) :
    approxByLieCoordPoly S (closedBaseFunctionField S) (closedGaussVariableField S) := by
  classical
  intro s f hf ε hε
  set R := parameterPolySubring S (closedGaussVariableField S) with hR
  have hfT : ∀ a ∈ s, f a ∈ S.PolydiscTateAlgebra ⊤ := fun a ha => OP_le_top S _ (hf a ha)
  have hN : ∀ a, ∃ N : Finset (Fin S.g →₀ ℕ), a ∈ s → ∀ I ∉ N, gaussWeightTerm S (f a) I < ε := by
    intro a
    by_cases ha : a ∈ s
    · have hev : ∀ᶠ t in cofinite, gaussWeightTerm S (f a) t < ε :=
        (gaussWeightTerm_tendsto S (hfT a ha)).eventually (gt_mem_nhds hε)
      have hfin : {t | ¬ gaussWeightTerm S (f a) t < ε}.Finite := Filter.eventually_cofinite.1 hev
      refine ⟨hfin.toFinset, fun _ I hI => ?_⟩
      by_contra h
      exact hI (hfin.mem_toFinset.2 h)
    · exact ⟨∅, fun h => absurd h ha⟩
  choose N hNlt using hN
  have hα : ∀ (a : padicRationalSpace p S.h) (I : Fin S.g →₀ ℕ), ∃ x ∈ R, ∃ z ∈ R, z ≠ 0 ∧
      (a ∈ s → ‖coeff I (f a) - x / z‖ * I.prod (S.rad · ^ ·) < ε) := by
    intro a I
    by_cases ha : a ∈ s
    · have hc : coeff I (f a) ∈ _root_.closure
          ((Subfield.closure ((S.C : Set Cp) ∪ Set.range S.y) : Subfield Cp) : Set Cp) :=
        (Subring.mem_inf.1 (hf a ha)).2 I
      have hpos := radPow_pos S I
      obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hc (ε / I.prod (S.rad · ^ ·))
        (div_pos hε hpos)
      obtain ⟨x, hx, z, hz, hz0, rfl⟩ := exists_eq_div_of_mem_baseFunctionField S hmono hb
      refine ⟨x, hx, z, hz, hz0, fun _ => ?_⟩
      rw [dist_eq_norm] at hdist
      rwa [lt_div_iff₀ hpos] at hdist
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, fun h => absurd h ha⟩
  choose x hxR z hzR hz0 hxz using hα
  set P : Finset (padicRationalSpace p S.h × (Fin S.g →₀ ℕ)) := s.sigma N |>.image (fun q => (q.1, q.2))
    with hP
  set Q : Cp := ∏ q ∈ P, z q.1 q.2 with hQ
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => hz0 q.1 q.2
  have hQR : Q ∈ R := prod_mem fun q _ => hzR q.1 q.2
  have hQα : ∀ q ∈ P, Q * (x q.1 q.2 / z q.1 q.2) ∈ R := by
    intro q hq
    have : Q * (x q.1 q.2 / z q.1 q.2) = x q.1 q.2 * ∏ r ∈ P.erase q, z r.1 r.2 := by
      rw [hQ, ← Finset.mul_prod_erase P (fun r => z r.1 r.2) hq]
      field_simp [hz0 q.1 q.2]
    rw [this]
    exact mul_mem (hxR _ _) (prod_mem fun r _ => hzR r.1 r.2)
  have hDex : ∀ q : padicRationalSpace p S.h × (Fin S.g →₀ ℕ), ∃ D : ℕ, q ∈ P → ∀ D' : ℕ, D ≤ D' →
      (C (Q * (x q.1 q.2 / z q.1 q.2)) * X 0 ^ D' : S.PS) ∈ lieCoordPolySubring S (closedGaussVariableField S) := by
    intro q
    by_cases hq : q ∈ P
    · obtain ⟨D, hD⟩ := exists_C_mul_X_pow_mem_lieCoordPolySubring S (closedGaussVariableField S) (hQα q hq)
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose Dq hDq using hDex
  set D : ℕ := P.sup Dq with hD
  set q : S.PS := monomial (Finsupp.single 0 D) Q with hqdef
  have hQF' : Q ∈ S.F' := parameterPolySubring_le_F' S hQR
  have hqOP : q ∈ S.PolydiscTateAlgebra S.F' := monomial_mem_OP S _ hQF'
  have hqT : q ∈ S.PolydiscTateAlgebra ⊤ := OP_le_top S _ hqOP
  have hq0 : 0 < S.gauss q := by
    have h1 := gaussWeightTerm_le S hqT (Finsupp.single 0 D)
    have h2 : 0 < gaussWeightTerm S q (Finsupp.single 0 D) := by
      unfold gaussWeightTerm
      rw [hqdef, coeff_monomial, if_pos rfl]
      exact mul_pos (norm_pos_iff.2 hQ0) (radPow_pos S _)
    linarith
  let h : padicRationalSpace p S.h → S.PS := fun a => ∑ I ∈ N a, monomial I (x a I / z a I)
  have hcoeff_h : ∀ a J, coeff J (h a) = if J ∈ N a then x a J / z a J else 0 := by
    intro a J
    simp only [h, map_sum, coeff_monomial]
    rw [Finset.sum_ite_eq]
  have hhT : ∀ a, h a ∈ S.PolydiscTateAlgebra ⊤ := fun a =>
    sum_mem fun I _ => monomial_mem_OP S I (Subfield.mem_top _)
  refine ⟨q, hqOP, hq0, fun a => q * h a, fun a ha => ⟨?_, ?_⟩⟩
  · simp only [h, Finset.mul_sum]
    refine sum_mem fun I hI => ?_
    rw [hqdef, monomial_mul_monomial, monomial_mul_eq]
    have hmem : (a, I) ∈ P := by
      rw [hP, Finset.mem_image]
      exact ⟨⟨a, I⟩, Finset.mem_sigma.2 ⟨ha, hI⟩, rfl⟩
    refine mul_mem ?_ (monomial_one_mem S _ I)
    exact hDq (a, I) hmem D (Finset.le_sup hmem)
  · rw [← mul_sub, w_gauss_mul_eq S hqT (sub_mem (hfT a ha) (hhT a)), mul_comm ε]
    refine mul_le_mul_of_nonneg_left ?_ hq0.le
    refine w_gauss_le S fun I => ?_
    unfold gaussWeightTerm
    rw [map_sub, hcoeff_h]
    split_ifs with hI
    · exact (hxz a I ha).le
    · rw [sub_zero]
      exact (hNlt a ha I hI).le

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
