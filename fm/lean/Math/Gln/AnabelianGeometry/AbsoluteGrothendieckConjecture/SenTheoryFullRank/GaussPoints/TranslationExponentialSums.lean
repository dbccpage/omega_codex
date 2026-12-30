import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TruncatedExponentials
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.TranslationPolynomialStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.IntegerApproximation

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Exp AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PolynomialTranslation
  Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem norm_continuous_addHom_le_of_mem_lat (F : padicRationalSpace p S.h →+ Cp) (hF : Continuous F) (n0 : ℕ) {t : padicRationalSpace p S.h}
    (ht : t ∈ S.lat n0) : ‖F t‖ ≤ (p : ℝ) ^ n0 * ∑ i, ‖F (Pi.single i 1)‖ := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h := lin_small_bound S F hF 0 ((p ^ n0 : ℕ) • t) fun i => by
    rw [Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p]
    simp only [CharP.cast_eq_zero, neg_zero, zpow_zero]
    calc ((p : ℝ)⁻¹) ^ n0 * ‖t i‖ ≤ ((p : ℝ)⁻¹) ^ n0 * (p : ℝ) ^ n0 :=
          mul_le_mul_of_nonneg_left (ht i) (by positivity)
      _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hp0.ne')]
  rw [map_nsmul, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, S.norm_p] at h
  simp only [CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul] at h
  have hq : (0 : ℝ) < ((p : ℝ)⁻¹) ^ n0 := by positivity
  calc ‖F t‖ = (p : ℝ) ^ n0 * (((p : ℝ)⁻¹) ^ n0 * ‖F t‖) := by
        rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hp0.ne'), one_mul]
    _ ≤ (p : ℝ) ^ n0 * ∑ i, ‖F (Pi.single i 1)‖ :=
        mul_le_mul_of_nonneg_left h (by positivity)

theorem exists_bound_lieCoords_on_small (hW : W4Norm S) : ∃ Kb : ℝ, 0 ≤ Kb ∧ ∀ t ∈ aedeca_small S,
    (∀ j, ‖S.c j t‖ ≤ Kb) ∧ (∀ l, ‖S.up l t‖ ≤ Kb) := by
  obtain ⟨n0, hn0⟩ := hW.T_sub
  set Kb := (p : ℝ) ^ n0 * (∑ j, ∑ i, ‖S.c j (Pi.single i 1)‖ + ∑ l, ∑ i, ‖S.up l (Pi.single i 1)‖)
    with hKb
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hs1 : ∀ j, ∑ i, ‖S.c j (Pi.single i 1)‖ ≤ ∑ j, ∑ i, ‖S.c j (Pi.single i 1)‖ := fun j =>
    single_le_sum (f := fun j => ∑ i, ‖S.c j (Pi.single i 1)‖)
      (fun j _ => sum_nonneg fun i _ => norm_nonneg _) (mem_univ j)
  have hs2 : ∀ l, ∑ i, ‖S.up l (Pi.single i 1)‖ ≤ ∑ l, ∑ i, ‖S.up l (Pi.single i 1)‖ := fun l =>
    single_le_sum (f := fun l => ∑ i, ‖S.up l (Pi.single i 1)‖)
      (fun l _ => sum_nonneg fun i _ => norm_nonneg _) (mem_univ l)
  have hA : 0 ≤ ∑ j, ∑ i, ‖S.c j (Pi.single i 1)‖ := sum_nonneg fun j _ => sum_nonneg fun i _ =>
    norm_nonneg _
  have hB : 0 ≤ ∑ l, ∑ i, ‖S.up l (Pi.single i 1)‖ := sum_nonneg fun j _ => sum_nonneg fun i _ =>
    norm_nonneg _
  refine ⟨Kb, by positivity, fun t ht => ⟨fun j => ?_, fun l => ?_⟩⟩
  · have htl : t ∈ S.lat n0 := hn0 ((mem_smallExponents_iff S).2 ht)
    refine (norm_continuous_addHom_le_of_mem_lat S (S.c j) (S.c_cont j) n0 htl).trans ?_
    exact mul_le_mul_of_nonneg_left ((hs1 j).trans (le_add_of_nonneg_right hB)) (by positivity)
  · have htl : t ∈ S.lat n0 := hn0 ((mem_smallExponents_iff S).2 ht)
    refine (norm_continuous_addHom_le_of_mem_lat S (S.up l) (S.up_cont l) n0 htl).trans ?_
    exact mul_le_mul_of_nonneg_left ((hs2 l).trans (le_add_of_nonneg_left hA)) (by positivity)

section Lie

def truncExpPolynomial (K : ℕ) (f : MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp) :
    MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp :=
  ∑ m ∈ range (K + 1), MvPolynomial.C ((m.factorial : Cp)⁻¹) * f ^ m

def truncExpProduct (K : ℕ) (t : padicRationalSpace p S.h) : MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp :=
  truncExpPolynomial S K (∑ j, MvPolynomial.C (S.c j t) * MvPolynomial.X (Sum.inl j)) *
    ∏ l, truncExpPolynomial S K (MvPolynomial.C (S.up l t) * MvPolynomial.X (Sum.inr l))

def translationLinearForms (t : padicRationalSpace p S.h) (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp) : Fin S.g → Cp :=
  Fin.cons (∑ j, S.c j t * δ j) fun l => S.up l t * δ' l

theorem translatedLieEval_C (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp) (a : Cp) :
    translatedLieEval S δ δ' (MvPolynomial.C a) = MvPowerSeries.C a := by
  rw [translatedLieEval, MvPolynomial.aeval_C]
  rfl

theorem translatedLieEval_eKp (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp) (K : ℕ)
    (f : MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp) :
    translatedLieEval S δ δ' (truncExpPolynomial S K f) = truncExpSeries S K (translatedLieEval S δ δ' f) := by
  unfold truncExpPolynomial truncExpSeries
  rw [map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [map_mul, map_pow, translatedLieEval_C]

theorem translatedLieEval_s (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp) (t : padicRationalSpace p S.h) :
    translatedLieEval S δ δ' (∑ j, MvPolynomial.C (S.c j t) * MvPolynomial.X (Sum.inl j)) =
      MvPowerSeries.C (∑ j, S.c j t * δ j) + MvPowerSeries.C (S.be t) * MvPowerSeries.X 0 := by
  rw [map_sum]
  have e : ∀ j, translatedLieEval S δ δ' (MvPolynomial.C (S.c j t) * MvPolynomial.X (Sum.inl j)) =
      MvPowerSeries.C (S.c j t * S.ta j) * MvPowerSeries.X 0 + MvPowerSeries.C (S.c j t * δ j) := by
    intro j
    rw [map_mul, translatedLieEval_C, translatedLieEval, MvPolynomial.aeval_X, Sum.elim_inl, map_mul, map_mul]
    ring
  simp_rw [e]
  rw [sum_add_distrib, ← sum_mul, ← map_sum, ← map_sum, add_comm]
  rfl

theorem translatedLieEval_u (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp) (t : padicRationalSpace p S.h) (l : Fin S.e) :
    translatedLieEval S δ δ' (MvPolynomial.C (S.up l t) * MvPolynomial.X (Sum.inr l)) =
      MvPowerSeries.C (S.up l t * δ' l) + MvPowerSeries.C (S.up l t) * MvPowerSeries.X l.succ := by
  rw [map_mul, translatedLieEval_C, translatedLieEval, MvPolynomial.aeval_X, Sum.elim_inr, map_mul]
  ring

theorem translatedLieEval_W (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp) (K : ℕ) (t : padicRationalSpace p S.h) :
    translatedLieEval S δ δ' (truncExpProduct S K t) = ∏ i : Fin S.g,
      truncExpSeries S K (MvPowerSeries.C (translationLinearForms S t δ δ' i) +
        MvPowerSeries.C (S.lin t i) * MvPowerSeries.X i) := by
  unfold truncExpProduct
  rw [map_mul, map_prod, Fin.prod_univ_succ, translatedLieEval_eKp, translatedLieEval_s]
  congr 1
  refine prod_congr rfl fun l _ => ?_
  rw [translatedLieEval_eKp, translatedLieEval_u]
  rfl

theorem expLin_sum {ι : Type} (s : Finset ι) (f : ι → Fin S.g → Cp) :
    S.expLin (∑ i ∈ s, f i) = ∏ i ∈ s, S.expLin (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty, aedeca_expLin_zero]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, aedeca_expLin_add, ih]

theorem target_prod (t : padicRationalSpace p S.h) (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp)
    (hκ : ∀ i, ‖translationLinearForms S t δ δ' i‖ < expConvergenceRadius p) :
    MvPowerSeries.C (normedFieldExpSeries (lieCoordPairing S t δ δ')) * S.expLin (S.lin t) =
      ∏ i : Fin S.g, MvPowerSeries.C (normedFieldExpSeries (translationLinearForms S t δ δ' i)) *
        S.expLin (Pi.single i (S.lin t i)) := by
  have hp : lieCoordPairing S t δ δ' = ∑ i, translationLinearForms S t δ δ' i := by
    rw [Fin.sum_univ_succ]
    rfl
  rw [prod_mul_distrib, ← map_prod, ← normedFieldExpSeries_sum S.norm_p univ _ fun i _ => hκ i, ← hp,
    ← expLin_sum, Finset.univ_sum_single]

end Lie

section Core

variable {S}

theorem gauss_sum_le_of_forall_le {ι : Type} (F : Finset ι) (f : ι → S.PS) (hf : ∀ b ∈ F, f b ∈ S.PolydiscTateAlgebra ⊤)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ b ∈ F, S.gauss (f b) ≤ B) : S.gauss (∑ b ∈ F, f b) ≤ B := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [sum_empty, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_zero₂]; exact hB
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_add_le_max S (hf a (mem_insert_self _ _))
      (Subring.sum_mem _ fun b hb => hf b (mem_insert_of_mem hb))).trans
      (max_le (h a (mem_insert_self _ _))
        (ih (fun b hb => hf b (mem_insert_of_mem hb)) (fun b hb => h b (mem_insert_of_mem hb))))

def polynomialsOverSubfield (C1 : Subfield Cp) : Subring (MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp) :=
  (MvPolynomial.map C1.subtype).range

theorem polynomialsOverSubfield_C {C1 : Subfield Cp} {a : Cp} (ha : a ∈ C1) :
    (MvPolynomial.C a : MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp) ∈ polynomialsOverSubfield (S := S) C1 :=
  ⟨MvPolynomial.C ⟨a, ha⟩, by simp⟩

theorem polynomialsOverSubfield_X (C1 : Subfield Cp) (x : Fin (S.d + 1) ⊕ Fin S.e) :
    (MvPolynomial.X x : MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp) ∈ polynomialsOverSubfield (S := S) C1 :=
  ⟨MvPolynomial.X x, by simp⟩

theorem polynomialsOverSubfield_coeff {C1 : Subfield Cp} {P : MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp}
    (hP : P ∈ polynomialsOverSubfield (S := S) C1) (I) : P.coeff I ∈ C1 := by
  obtain ⟨Q, rfl⟩ := hP
  rw [CompatibilityTheory.MvPolynomial.coeff_map]
  exact (Q.coeff I).2

theorem truncExpPolynomial_mem {C1 : Subfield Cp} (K : ℕ) {f : MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp}
    (hf : f ∈ polynomialsOverSubfield (S := S) C1) : truncExpPolynomial S K f ∈ polynomialsOverSubfield (S := S) C1 :=
  Subring.sum_mem _ fun m _ => Subring.mul_mem _
    (polynomialsOverSubfield_C (inv_mem (natCast_mem C1 _))) (Subring.pow_mem _ hf m)

theorem truncExpProduct_mem {C1 : Subfield Cp} (hC1 : S.C ≤ C1) (K : ℕ) (t : padicRationalSpace p S.h) :
    truncExpProduct S K t ∈ polynomialsOverSubfield (S := S) C1 := by
  refine Subring.mul_mem _ (truncExpPolynomial_mem K (Subring.sum_mem _ fun j _ => Subring.mul_mem _
    (polynomialsOverSubfield_C (hC1 (S.c_mem j t))) (polynomialsOverSubfield_X C1 _))) (Subring.prod_mem _ fun l _ =>
    truncExpPolynomial_mem K (Subring.mul_mem _ (polynomialsOverSubfield_C (hC1 (S.up_mem l t))) (polynomialsOverSubfield_X C1 _)))

theorem translationLinearForms_zero (t : padicRationalSpace p S.h) (i : Fin S.g) : translationLinearForms S t 0 0 i = 0 := by
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [translationLinearForms]
  · simp [translationLinearForms]

theorem good_translation_of_polynomial_translation {ρ0 : ℝ}
    (hP : ∀ (δ : Fin (S.d + 1) → Cp) (δ' : Fin S.e → Cp),
      (∀ j, δ j ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) → (∀ l, δ' l ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) →
      (∀ j, ‖δ j‖ ≤ ρ0) → (∀ l, ‖δ' l‖ ≤ ρ0) →
      ∀ P : MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp,
        (∀ I, P.coeff I ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) →
        S.gauss (translatedLieEval S δ δ' P) = S.gauss (translatedLieEval S 0 0 P))
    {δ : Fin (S.d + 1) → Cp} {δ' : Fin S.e → Cp}
    (hδC : ∀ j, δ j ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) (hδ'C : ∀ l, δ' l ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S)
    (hδr : ∀ j, ‖δ j‖ ≤ ρ0) (hδ'r : ∀ l, ‖δ' l‖ ≤ ρ0)
    (hsm : ∀ t ∈ aedeca_small S, (∀ j, ‖S.c j t * δ j‖ < expConvergenceRadius p) ∧
      (∀ l, ‖S.up l t * δ' l‖ < expConvergenceRadius p)) :
    AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Asm.isNormPreservingTranslation S (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S) δ δ' := by
  classical
  have hom := componentDecomposition_lemma1 (p := p)
  have hκ : ∀ t ∈ aedeca_small S, ∀ i, ‖translationLinearForms S t δ δ' i‖ < expConvergenceRadius p := by
    intro t ht i
    refine Fin.cases ?_ (fun l => ?_) i
    · show ‖∑ j, S.c j t * δ j‖ < _
      exact ultrametric_norm_sum_lt_of_forall_lt _ _ hom fun j _ => (hsm t ht).1 j
    · exact (hsm t ht).2 l
  have hκ0 : ∀ t, ∀ i, ‖translationLinearForms S t 0 0 i‖ < expConvergenceRadius p := fun t i => by
    rw [translationLinearForms_zero, norm_zero]; exact hom
  refine ⟨fun t ht => ?_, fun F t a ht ha => ?_⟩
  · unfold lieCoordPairing
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (ultrametric_norm_sum_lt_of_forall_lt _ _ hom fun j _ => (hsm t ht).1 j)
      (ultrametric_norm_sum_lt_of_forall_lt _ _ hom fun l _ => (hsm t ht).2 l))
  set T : padicRationalSpace p S.h → (Fin (S.d + 1) → Cp) → (Fin S.e → Cp) → Fin S.g → S.PS :=
    fun u η η' i => MvPowerSeries.C (normedFieldExpSeries (translationLinearForms S u η η' i)) *
      S.expLin (Pi.single i (S.lin u i)) with hTdef
  set A : ℕ → padicRationalSpace p S.h → (Fin (S.d + 1) → Cp) → (Fin S.e → Cp) → Fin S.g → S.PS :=
    fun K u η η' i => truncExpSeries S K (MvPowerSeries.C (translationLinearForms S u η η' i) +
      MvPowerSeries.C (S.lin u i) * MvPowerSeries.X i) with hAdef
  have hFd : ∑ b ∈ F, MvPowerSeries.C (a b * normedFieldExpSeries (lieCoordPairing S (t b) δ δ')) *
      S.expLin (S.lin (t b)) = ∑ b ∈ F, MvPowerSeries.C (a b) * ∏ i, T (t b) δ δ' i := by
    refine sum_congr rfl fun b hb => ?_
    rw [map_mul, mul_assoc, target_prod S (t b) δ δ' (hκ (t b) (ht b hb))]
  have hF0 : ∑ b ∈ F, MvPowerSeries.C (a b) * S.expLin (S.lin (t b)) =
      ∑ b ∈ F, MvPowerSeries.C (a b) * ∏ i, T (t b) 0 0 i := by
    refine sum_congr rfl fun b _ => ?_
    rw [← target_prod S (t b) 0 0 (hκ0 (t b))]
    have : lieCoordPairing S (t b) 0 0 = 0 := by simp [lieCoordPairing]
    rw [this, normedFieldExpSeries_zero, map_one, one_mul]
  rw [hFd, hF0]
  set Q : ℕ → MvPolynomial (Fin (S.d + 1) ⊕ Fin S.e) Cp :=
    fun K => ∑ b ∈ F, MvPolynomial.C (a b) * truncExpProduct S K (t b) with hQdef
  have hQC : ∀ K I, (Q K).coeff I ∈ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.closedGaussVariableField S := fun K I =>
    polynomialsOverSubfield_coeff (Subring.sum_mem _ fun b hb => Subring.mul_mem _ (polynomialsOverSubfield_C (ha b hb))
      (truncExpProduct_mem (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift.C_le_C1 S) K (t b))) I
  have hevQ : ∀ K (η : Fin (S.d + 1) → Cp) (η' : Fin S.e → Cp), translatedLieEval S η η' (Q K) =
      ∑ b ∈ F, MvPowerSeries.C (a b) * ∏ i, A K (t b) η η' i := by
    intro K η η'
    rw [hQdef, map_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [map_mul, translatedLieEval_C, translatedLieEval_W]
  have hsmall : ∀ b ∈ F, ∀ i, S.rad i * ‖S.lin (t b) i‖ < expConvergenceRadius p :=
    fun b hb i => (aedeca_mem_small S).1 (ht b hb) i
  have hfac : ∀ (η : Fin (S.d + 1) → Cp) (η' : Fin S.e → Cp),
      (∀ b ∈ F, ∀ i, ‖translationLinearForms S (t b) η η' i‖ < expConvergenceRadius p) →
      ∀ ε : ℝ, 0 < ε → ∃ K0 : ℕ, ∀ K, K0 ≤ K → ∀ b ∈ F,
        S.gauss (∏ i, A K (t b) η η' i - ∏ i, T (t b) η η' i) ≤ ε ∧
        (∏ i, T (t b) η η' i) ∈ S.PolydiscTateAlgebra ⊤ ∧ (∏ i, A K (t b) η η' i) ∈ S.PolydiscTateAlgebra ⊤ := by
    intro η η' hk ε hε
    have hq : ∀ b ∈ F, ∀ i, ∀ᶠ K in Filter.atTop,
        (max ‖translationLinearForms S (t b) η η' i‖ (S.rad i * ‖S.lin (t b) i‖) / expConvergenceRadius p) ^ (K + 1) ≤ ε := by
      intro b hb i
      have h0 : 0 ≤ max ‖translationLinearForms S (t b) η η' i‖ (S.rad i * ‖S.lin (t b) i‖) / expConvergenceRadius p :=
        div_nonneg (le_max_of_le_left (norm_nonneg _)) hom.le
      have h1 : max ‖translationLinearForms S (t b) η η' i‖ (S.rad i * ‖S.lin (t b) i‖) / expConvergenceRadius p < 1 :=
        (div_lt_one hom).2 (max_lt (hk b hb i) (hsmall b hb i))
      exact ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp
        (Filter.tendsto_add_atTop_nat 1)).eventually (Iic_mem_nhds hε)
    have hall : ∀ᶠ K in Filter.atTop, ∀ b ∈ F, ∀ i,
        (max ‖translationLinearForms S (t b) η η' i‖ (S.rad i * ‖S.lin (t b) i‖) / expConvergenceRadius p) ^ (K + 1) ≤ ε := by
      rw [Filter.eventually_all_finset]
      intro b hb
      rw [Filter.eventually_all]
      exact hq b hb
    obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 hall
    refine ⟨K0, fun K hK b hb => ?_⟩
    have hpa := gauss_prod_sub_prod_le S univ (A K (t b) η η') (T (t b) η η')
      (fun i _ => ⟨truncExpSeries_mem S K (C_add_C_mul_X_mem_OP S i _ _),
        truncExpSeries_le S i (hk b hb i) (hsmall b hb i) K⟩)
      (fun i _ => ⟨C_exp_mul_expLin_mem_OP S i (hsmall b hb i), gauss_C_exp_mul_expLin_le_one S i (hk b hb i)
        (hsmall b hb i)⟩) hε.le
      (fun i _ => (truncExpSeries_approx S i (hk b hb i) (hsmall b hb i) K).trans (hK0 K hK b hb i))
    exact ⟨hpa.1, hpa.2.1, hpa.2.2.2.1⟩
  have hkδ : ∀ b ∈ F, ∀ i, ‖translationLinearForms S (t b) δ δ' i‖ < expConvergenceRadius p := fun b hb => hκ (t b) (ht b hb)
  have hk0 : ∀ b ∈ F, ∀ i, ‖translationLinearForms S (t b) 0 0 i‖ < expConvergenceRadius p := fun b _ => hκ0 (t b)
  set Am : ℝ := ∑ b ∈ F, ‖a b‖ with hAm
  have hAm0 : 0 ≤ Am := sum_nonneg fun b _ => norm_nonneg _
  have happ : ∀ (η : Fin (S.d + 1) → Cp) (η' : Fin S.e → Cp),
      (∀ b ∈ F, ∀ i, ‖translationLinearForms S (t b) η η' i‖ < expConvergenceRadius p) → ∀ ε : ℝ, 0 < ε →
      ∃ K0 : ℕ, ∀ K, K0 ≤ K →
        S.gauss (translatedLieEval S η η' (Q K) - ∑ b ∈ F, MvPowerSeries.C (a b) * ∏ i, T (t b) η η' i) ≤
          Am * ε ∧
        (∑ b ∈ F, MvPowerSeries.C (a b) * ∏ i, T (t b) η η' i) ∈ S.PolydiscTateAlgebra ⊤ ∧
        translatedLieEval S η η' (Q K) ∈ S.PolydiscTateAlgebra ⊤ := by
    intro η η' hk ε hε
    obtain ⟨K0, hK0⟩ := hfac η η' hk ε hε
    refine ⟨K0, fun K hK => ?_⟩
    rw [hevQ]
    refine ⟨?_, Subring.sum_mem _ fun b hb => Subring.mul_mem _ (C_mem_OP S _)
      (hK0 K hK b hb).2.1, Subring.sum_mem _ fun b hb => Subring.mul_mem _ (C_mem_OP S _)
      (hK0 K hK b hb).2.2⟩
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine gauss_sum_le_of_forall_le F _ (fun b hb => Subring.mul_mem _ (C_mem_OP S _)
      (Subring.sub_mem _ (hK0 K hK b hb).2.2 (hK0 K hK b hb).2.1))
      (mul_nonneg hAm0 hε.le) fun b hb => ?_
    rw [gaussNorm_C_mul_eq_norm_mul]
    exact mul_le_mul (single_le_sum (f := fun b => ‖a b‖) (fun b _ => norm_nonneg _) hb)
      (hK0 K hK b hb).1 (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) hAm0
  set Xd := ∑ b ∈ F, MvPowerSeries.C (a b) * ∏ i, T (t b) δ δ' i with hXd
  set X0 := ∑ b ∈ F, MvPowerSeries.C (a b) * ∏ i, T (t b) 0 0 i with hX0
  have key : ∀ ε : ℝ, 0 < ε → S.gauss Xd ≤ max (S.gauss X0) (Am * ε) ∧
      S.gauss X0 ≤ max (S.gauss Xd) (Am * ε) := by
    intro ε hε
    obtain ⟨K1, hK1⟩ := happ δ δ' hkδ ε hε
    obtain ⟨K2, hK2⟩ := happ 0 0 hk0 ε hε
    obtain ⟨hd1, hXdm, hQdm⟩ := hK1 (max K1 K2) (le_max_left _ _)
    obtain ⟨hd2, hX0m, hQ0m⟩ := hK2 (max K1 K2) (le_max_right _ _)
    have hEq := hP δ δ' hδC hδ'C hδr hδ'r (Q (max K1 K2)) (hQC _)
    set Pd := translatedLieEval S δ δ' (Q (max K1 K2))
    set P0 := translatedLieEval S 0 0 (Q (max K1 K2))
    have hs1 : S.gauss (Xd - Pd) ≤ Am * ε := by
      rw [← neg_sub, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_neg S]; exact hd1
    have hs2 : S.gauss (X0 - P0) ≤ Am * ε := by
      rw [← neg_sub, AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_neg S]; exact hd2
    have eXd : Xd = Pd + (Xd - Pd) := by ring
    have eX0 : X0 = P0 + (X0 - P0) := by ring
    have gPd : S.gauss Pd ≤ max (S.gauss X0) (Am * ε) := by
      rw [hEq, show P0 = X0 + (P0 - X0) by ring]
      exact (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_add_le_max S hX0m (Subring.sub_mem _ hQ0m hX0m)).trans
        (max_le_max le_rfl hd2)
    have gP0 : S.gauss P0 ≤ max (S.gauss Xd) (Am * ε) := by
      rw [← hEq, show Pd = Xd + (Pd - Xd) by ring]
      exact (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_add_le_max S hXdm (Subring.sub_mem _ hQdm hXdm)).trans
        (max_le_max le_rfl hd1)
    refine ⟨?_, ?_⟩
    · rw [eXd]
      refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_add_le_max S hQdm (Subring.sub_mem _ hXdm hQdm)).trans
        (max_le (gPd) (hs1.trans (le_max_right _ _)))
    · rw [eX0]
      refine (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_add_le_max S hQ0m (Subring.sub_mem _ hX0m hQ0m)).trans
        (max_le (gP0) (hs2.trans (le_max_right _ _)))
  have hle : ∀ x y : ℝ, 0 ≤ y → (∀ ε : ℝ, 0 < ε → x ≤ max y (Am * ε)) → x ≤ y := by
    intro x y hy h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := h (ε / (Am + 1)) (div_pos hε (by linarith))
    have h2 : Am * (ε / (Am + 1)) ≤ ε := by
      rw [mul_div_assoc']
      exact (div_le_iff₀ (by linarith)).2 (by nlinarith)
    exact h1.trans (max_le (by linarith) (h2.trans (by linarith)))
  exact le_antisymm (hle _ _ (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) fun ε hε => (key ε hε).1)
    (hle _ _ (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.gauss_nonneg₂ S _) fun ε hε => (key ε hε).2)

end Core

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.F2Core
