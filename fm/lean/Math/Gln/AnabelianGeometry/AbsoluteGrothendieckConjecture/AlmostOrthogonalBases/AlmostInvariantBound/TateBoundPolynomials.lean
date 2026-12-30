import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.BoundStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.PolynomialNormAttained

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.R MvPolynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def coeffSubringPoly (S : W4Base p Cp G) (τ : Type) : Subring (MvPolynomial τ Cp) where
  carrier := {Q | ∀ J, coeff J Q ∈ S.C}
  zero_mem' := by intro J; rw [CompatibilityTheory.MvPolynomial.coeff_zero]; exact zero_mem _
  one_mem' := by
    classical
    intro J; rw [CompatibilityTheory.MvPolynomial.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := by intro a b ha hb J; rw [CompatibilityTheory.MvPolynomial.coeff_add]; exact add_mem (ha J) (hb J)
  neg_mem' := by intro a ha J; rw [CompatibilityTheory.MvPolynomial.coeff_neg]; exact neg_mem (ha J)
  mul_mem' := by
    classical
    intro a b ha hb J; rw [CompatibilityTheory.MvPolynomial.coeff_mul]
    exact sum_mem fun x _ => mul_mem (ha _) (hb _)

theorem monomial_mem_coeffSubringPoly (S : W4Base p Cp G) {τ : Type} (m : τ →₀ ℕ) {c : Cp} (hc : c ∈ S.C) :
    monomial m c ∈ coeffSubringPoly S τ := by
  classical
  intro J; rw [CompatibilityTheory.MvPolynomial.coeff_monomial]
  split_ifs
  · exact hc
  · exact zero_mem _

theorem C_mem_coeffSubringPoly (S : W4Base p Cp G) {τ : Type} {c : Cp} (hc : c ∈ S.C) :
    MvPolynomial.C c ∈ coeffSubringPoly S τ := by
  rw [← monomial_zero']; exact monomial_mem_coeffSubringPoly S 0 hc

theorem X_mem_coeffSubringPoly (S : W4Base p Cp G) {τ : Type} (j : τ) :
    (X j : MvPolynomial τ Cp) ∈ coeffSubringPoly S τ :=
  monomial_mem_coeffSubringPoly S _ (one_mem _)

theorem map_mem_coeffSubringPoly (S : W4Base p Cp G) {τ : Type} (σ : G) {Q : MvPolynomial τ Cp}
    (hQ : Q ∈ coeffSubringPoly S τ) : map (MulSemiringAction.toRingHom G Cp σ) Q ∈ coeffSubringPoly S τ := by
  intro J; rw [CompatibilityTheory.MvPolynomial.coeff_map]; exact S.C_stable σ _ (hQ J)

theorem rename_mem_coeffSubringPoly (S : W4Base p Cp G) {τ υ : Type} (f : τ → υ) {Q : MvPolynomial τ Cp}
    (hQ : Q ∈ coeffSubringPoly S τ) : rename f Q ∈ coeffSubringPoly S υ := by
  rw [Q.as_sum, map_sum]
  refine sum_mem fun u _ => ?_
  rw [rename_monomial]
  exact monomial_mem_coeffSubringPoly S _ (hQ u)

def dehomogenizeFirstVar (d : ℕ) (R : MvPolynomial (Fin (d + 1)) Cp) : MvPolynomial (Fin d) Cp :=
  aeval (Fin.cons (1 : MvPolynomial (Fin d) Cp) (fun j => X j)) R

theorem eval_eq_eval_dehomogenize {d : ℕ} (R : MvPolynomial (Fin (d + 1)) Cp) (t : Fin (d + 1) → Cp)
    (ht : t 0 = 1) : eval t R = eval (fun j => t j.succ) (dehomogenizeFirstVar d R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [dehomogenizeFirstVar]
  | add P Q hP hQ => rw [map_add, hP, hQ, dehomogenizeFirstVar, dehomogenizeFirstVar, dehomogenizeFirstVar, map_add, map_add]
  | mul_X P i hP =>
    rw [map_mul, hP, dehomogenizeFirstVar, dehomogenizeFirstVar, map_mul, map_mul, eval_X, aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => simp [ht]
    | succ j => simp

theorem dehomogenizeFirstVar_mem (S : W4Base p Cp G) {d : ℕ} {R : MvPolynomial (Fin (d + 1)) Cp}
    (hR : R ∈ coeffSubringPoly S (Fin (d + 1))) : dehomogenizeFirstVar d R ∈ coeffSubringPoly S (Fin d) := by
  rw [dehomogenizeFirstVar, R.as_sum, map_sum]
  refine sum_mem fun u _ => ?_
  rw [aeval_monomial]
  refine mul_mem ?_ ?_
  · rw [algebraMap_eq]; exact C_mem_coeffSubringPoly S (hR u)
  · rw [Finsupp.prod]
    refine prod_mem fun i _ => pow_mem ?_ _
    induction i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact one_mem _
    | succ j => simp only [Fin.cons_succ]; exact X_mem_coeffSubringPoly S j

theorem bddAbove_range_norm_coeff₂ {τ : Type} (R : MvPolynomial τ Cp) :
    BddAbove (Set.range fun I => ‖coeff I R‖) := by
  refine ⟨∑ K ∈ R.support, ‖coeff K R‖, ?_⟩
  rintro _ ⟨I, rfl⟩
  by_cases hI : I ∈ R.support
  · exact Finset.single_le_sum (f := fun K => ‖coeff K R‖) (fun K _ => norm_nonneg _) hI
  · show ‖coeff I R‖ ≤ _
    rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hI, norm_zero]
    exact Finset.sum_nonneg fun K _ => norm_nonneg _

theorem norm_y_eq_one_of_admissibleBase (S : W4Base p Cp G) (hB : admissibleBase S) (i : Fin (S.d + S.m2)) :
    ‖S.y i‖ = 1 := by
  induction i using Fin.addCases with
  | left j => rw [hB.tmono j]; exact hB.normPointCoordEqOne _
  | right j => exact S.y_gauss j

theorem norm_eval_ta_eq_iSup_norm_coeff (S : W4Base p Cp G) (hB : admissibleBase S) (Q : MvPolynomial (Fin S.d) Cp)
    (hQ : Q ∈ coeffSubringPoly S (Fin S.d)) :
    ‖eval (fun j => S.ta j.succ) Q‖ = ⨆ I, ‖coeff I (rename (Fin.castAdd S.m2) Q)‖ := by
  have h1 : eval (fun j => S.ta j.succ) Q = eval S.y (rename (Fin.castAdd S.m2) Q) := by
    have : (S.y ∘ Fin.castAdd S.m2) = fun j => S.ta j.succ := funext fun j => hB.tmono j
    rw [eval_rename, this]
  rw [h1, S.y_monomialC _ (rename_mem_coeffSubringPoly S _ hQ)]
  congr 1; funext I
  rw [Finset.prod_eq_one (fun i _ => by rw [norm_y_eq_one_of_admissibleBase S hB i, one_pow]), mul_one]

theorem norm_coeff_le_norm_eval_ta (S : W4Base p Cp G) (hB : admissibleBase S) (Q : MvPolynomial (Fin S.d) Cp)
    (hQ : Q ∈ coeffSubringPoly S (Fin S.d)) (u : Fin S.d →₀ ℕ) :
    ‖coeff u Q‖ ≤ ‖eval (fun j => S.ta j.succ) Q‖ := by
  rw [norm_eval_ta_eq_iSup_norm_coeff S hB Q hQ, ← CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective S.d S.m2)]
  exact le_ciSup (bddAbove_range_norm_coeff₂ _) _

theorem norm_eval_le_norm_eval_ta (S : W4Base p Cp G) (hB : admissibleBase S) (Q : MvPolynomial (Fin S.d) Cp)
    (hQ : Q ∈ coeffSubringPoly S (Fin S.d)) (w : Fin S.d → Cp) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ‖eval w Q‖ ≤ ‖eval (fun j => S.ta j.succ) Q‖ := by
  rw [CompatibilityTheory.MvPolynomial.eval_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun u _ => ?_
  rw [norm_mul, norm_prod]
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ?_)) (norm_coeff_le_norm_eval_ta S hB Q hQ u)
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw i)

theorem exists_norm_eval_eq_norm_eval_ta (S : W4Base p Cp G) (hB : admissibleBase S) (Q : MvPolynomial (Fin S.d) Cp)
    (hQ : Q ∈ coeffSubringPoly S (Fin S.d)) (hQ0 : Q ≠ 0) :
    ∃ w : Fin S.d → Cp, (∀ j, w j ∈ S.K' ∧ ‖w j‖ ≤ 1) ∧
      ‖eval w Q‖ = ‖eval (fun j => S.ta j.succ) Q‖ := by
  classical
  set R' := rename (Fin.castAdd S.m2) Q with hR'
  set f : (Fin (S.d + S.m2) →₀ ℕ) → ℝ := fun I => ‖coeff I R'‖ with hf
  have hfin : (Set.range f).Finite := by
    refine Set.Finite.subset ((R'.support.image f).finite_toSet.insert 0) ?_
    rintro _ ⟨I, rfl⟩
    by_cases hI : I ∈ R'.support
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hI))
    · have : f I = 0 := by rw [hf]; simp only; rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.mp hI, norm_zero]
      rw [this]; exact Set.mem_insert _ _
  have hmem : (⨆ I, f I) ∈ Set.range f := Set.Nonempty.csSup_mem (Set.range_nonempty f) hfin
  obtain ⟨I0, hI0⟩ := hmem
  have hM : ‖eval (fun j => S.ta j.succ) Q‖ = ⨆ I, f I := norm_eval_ta_eq_iSup_norm_coeff S hB Q hQ
  obtain ⟨u1, hu1⟩ : ∃ u, coeff u Q ≠ 0 := by
    by_contra h; push Not at h; exact hQ0 (CompatibilityTheory.MvPolynomial.ext _ _ fun u => by rw [h u, CompatibilityTheory.MvPolynomial.coeff_zero])
  have hMpos : 0 < ⨆ I, f I := by
    have h1 : ‖coeff u1 Q‖ ≤ ⨆ I, f I := by rw [← hM]; exact norm_coeff_le_norm_eval_ta S hB Q hQ u1
    exact lt_of_lt_of_le (norm_pos_iff.mpr hu1) h1
  have hc0 : coeff I0 R' ≠ 0 := by
    intro h; have : f I0 = 0 := by rw [hf]; simp only; rw [h, norm_zero]
    rw [hI0] at this; linarith
  have hsupp : I0 ∈ R'.support := CompatibilityTheory.MvPolynomial.mem_support_iff.mpr hc0
  rw [hR', support_rename_of_injective (Fin.castAdd_injective S.d S.m2)] at hsupp
  obtain ⟨u0, -, hu0⟩ := Finset.mem_image.mp hsupp
  set c0 := coeff u0 Q with hyp372
  have hyp373 : coeff I0 R' = c0 := by
    rw [← hu0, hR', CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective S.d S.m2)]
  have hnc0 : ‖c0‖ = ⨆ I, f I := by rw [← hyp373, ← hI0]
  have hyp375 : c0 ≠ 0 := by rw [← hyp373]; exact hc0
  set Q' := MvPolynomial.C c0⁻¹ * Q with hQ'
  have hcoef : ∀ J, coeff J Q' = c0⁻¹ * coeff J Q := fun J => CompatibilityTheory.MvPolynomial.coeff_C_mul _ _ _
  obtain ⟨w, hw, hwQ⟩ := exists_norm_mvPolynomial_eval_eq_one S S.d Q' (fun J => by
      rw [hcoef, norm_mul, norm_inv, hnc0, ← hM]
      have hpos : 0 < ‖eval (fun j => S.ta j.succ) Q‖ := by rw [hM]; exact hMpos
      rw [inv_mul_le_iff₀ hpos, mul_one]; exact norm_coeff_le_norm_eval_ta S hB Q hQ J)
    u0 (by rw [hcoef, hyp372, inv_mul_cancel₀ hyp375, norm_one])
  refine ⟨w, hw, ?_⟩
  have : eval w Q' = c0⁻¹ * eval w Q := by rw [hQ', map_mul, eval_C]
  rw [this, norm_mul, norm_inv] at hwQ
  have hpos : 0 < ‖c0‖ := norm_pos_iff.mpr hyp375
  rw [hM, ← hnc0]
  field_simp at hwQ
  linarith

end

end AbsoluteGrothendieck.UniformSenBounds.Core
