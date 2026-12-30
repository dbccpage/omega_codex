import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FlowIndependence
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Statements
section
open scoped Matrix Topology
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowProjection
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  (S : Sym G A ι κ)

variable {S} {Gf : Type} [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]

theorem dec_indep (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) {q k : G} (hq : q ∈ p.P) (hk : k ∈ S.K) :
    p.xi (q * k) = (S.adp k)ᵀ *ᵥ p.a ∧ (∀ t, q * k * (p.kk (q * k))⁻¹ * S.ex p.A0 t * p.kk (q * k) = q * S.ex p.A0 t * k) ∧
      ∀ t, (S.adp (p.kk (q * k)))ᵀ * (D t)ᵀ * S.adp (p.kk (q * k)) = (S.adp k)ᵀ * (D t)ᵀ * S.adp k := by
  obtain ⟨h1, h2, h3⟩ := compactPart_spec p (q * k)
  have := indep p hD h1 hq h2 hk h3.symm
  exact ⟨this.1, this.2.1, this.2.2⟩

theorem xi_parabolic_mul_compact (p : ParabolicData S) {q k : G} (hq : q ∈ p.P) (hk : k ∈ S.K) : p.xi (q * k) = (S.adp k)ᵀ *ᵥ p.a :=
  (dec_indep p (isD p) hq hk).1

theorem flow_parabolic_mul_compact (p : ParabolicData S) {q k : G} (hq : q ∈ p.P) (hk : k ∈ S.K) (t : ℝ) (y : Gf) :
    p.flow t (q * k, y) = (q * S.ex p.A0 t * k, y) := by
  simp only [ParabolicData.flow, (dec_indep p (isD p) hq hk).2.1 t]

theorem phiModuleDegree_mv {k : ℕ} {M : Matrix ι ι ℝ} {v : Finset ι → ℂ} (hv : ∀ P, P.card ≠ k → v P = 0) :
    ∀ P, P.card ≠ k → (complexify₂ (Lam M) *ᵥ v) P = 0 := by
  intro P hP
  refine Finset.sum_eq_zero fun Q _ => ?_
  by_cases h : P.card = Q.card
  · rw [hv Q (h ▸ hP), mul_zero]
  · simp [Lam_deg M P Q h]

theorem phiModuleDegree_contr {k : ℕ} (u : ι → ℝ) {v : Finset ι → ℂ} (hv : ∀ P, P.card ≠ k → v P = 0) :
    ∀ P, P.card ≠ k - 1 ∨ k = 0 → (contr u *ᵥ v) P = 0 := by
  intro P hP
  simp only [contr, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  suffices (((eps ℂ i)ᵀ *ᵥ v) P) = 0 by rw [this, smul_zero]
  refine Finset.sum_eq_zero fun Q _ => ?_
  show (eps ℂ i)ᵀ P Q * v Q = 0
  by_cases h : (eps ℂ i)ᵀ P Q = 0
  · rw [h, zero_mul]
  · have hc := eps_deg i Q P (by simpa using h)
    rw [hv Q (by omega), mul_zero]

theorem int_comp (f : ℝ → Finset ι → ℂ) (t : ℝ) (P : Finset ι) (h : ∀ s, f s P = 0) :
    (∫ s in (0 : ℝ)..t, f s) P = 0 := by
  by_cases hi : IntervalIntegrable f MeasureTheory.volume 0 t
  · have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset ι => ℂ) P).intervalIntegral_comp_comm hi
    simp only [ContinuousLinearMap.proj_apply] at this
    rw [← this]; simp [h]
  · rw [intervalIntegral.integral_undef hi]; rfl

theorem phiModuleDegree_pull (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (t : ℝ) {k : ℕ} {c : Frm G Gf ι} (hc : HasDegree₂ k c) :
    HasDegree₂ k (p.pull D t c) := fun x P hP => by
  unfold ParabolicData.pull; exact phiModuleDegree_mv (fun Q hQ => hc _ Q hQ) P hP

theorem hasDegree_contraction_xi (p : ParabolicData S) {k : ℕ} {c : Frm G Gf ι} (hc : HasDegree₂ k c) :
    HasDegree₂ (k - 1) (fun z => contr (p.xi z.1) *ᵥ c z) ∧ (k = 0 → (fun z => contr (p.xi z.1) *ᵥ c z) = 0) := by
  refine ⟨fun x P hP => phiModuleDegree_contr _ (fun Q hQ => hc x Q hQ) P (Or.inl hP), fun hk => ?_⟩
  funext x; funext P; exact phiModuleDegree_contr _ (fun Q hQ => hc x Q hQ) P (Or.inr hk)

theorem phiModuleDegree_htpy (p : ParabolicData S) (D : ℝ → Matrix ι ι ℝ) (t : ℝ) {k : ℕ} {c : Frm G Gf ι} (hc : HasDegree₂ k c) :
    HasDegree₂ (k - 1) (p.htpy D t c) ∧ (k = 0 → p.htpy D t c = 0) := by
  obtain ⟨h1, h2⟩ := hasDegree_contraction_xi p hc
  refine ⟨fun x P hP => int_comp _ t P fun s => phiModuleDegree_pull p D s h1 x P hP, fun hk => ?_⟩
  funext x; funext P
  refine int_comp _ t P fun s => ?_
  rw [h2 hk]; simp [ParabolicData.pull]
end FlowProjection
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowProjection
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  (S : Sym G A ι κ)

theorem orth_entry {O : Matrix ι ι ℝ} (h : Oᵀ * O = 1) (i j : ι) : |O i j| ≤ 1 := by
  have e := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at e
  have : O i j * O i j ≤ 1 := e ▸ Finset.single_le_sum (f := fun l => O l j * O l j) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact abs_le_one_iff_mul_self_le_one.2 this

theorem abs_entry_le_one_of_norm_nonincreasing {D : Matrix ι ι ℝ} (h : ∀ y, (D *ᵥ y) ⬝ᵥ (D *ᵥ y) ≤ y ⬝ᵥ y) (i j : ι) : |D i j| ≤ 1 := by
  have e := h (Pi.single j 1)
  have hv : D *ᵥ Pi.single j 1 = fun i => D i j := by funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hs : Pi.single j (1 : ℝ) ⬝ᵥ Pi.single j 1 = 1 := by simp [dotProduct, Pi.single_apply]
  rw [hv, hs] at e; simp only [dotProduct] at e
  have : D i j * D i j ≤ 1 := le_trans (Finset.single_le_sum (f := fun l => D l j * D l j) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)) e
  exact abs_le_one_iff_mul_self_le_one.2 this

theorem mul_entry {M N : Matrix ι ι ℝ} {a b : ℝ} (ha : ∀ i j, |M i j| ≤ a) (hb : ∀ i j, |N i j| ≤ b) (i j : ι) :
    |(M * N) i j| ≤ Fintype.card ι * (a * b) := by
  rw [Matrix.mul_apply]
  calc |∑ l, M i l * N l j| ≤ ∑ l, |M i l * N l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : ι, a * b := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]; exact mul_le_mul (ha _ _) (hb _ _) (abs_nonneg _) ((abs_nonneg _).trans (ha i l))
    _ = _ := by simp

theorem lam_entry {M : Matrix ι ι ℝ} {c : ℝ} (hc1 : 1 ≤ c) (h : ∀ i j, |M i j| ≤ c) (P Q : Finset ι) :
    |Lam M P Q| ≤ (Fintype.card ι).factorial * c ^ Fintype.card ι := by
  unfold Lam; simp only [Matrix.of_apply]; split_ifs with hQ
  · have := Matrix.det_le (abv := AbsoluteValue.abs) (A := M.submatrix (P.orderEmbOfFin rfl) (Q.orderEmbOfFin hQ))
      (x := c) (fun i j => h _ _)
    simp only [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at this
    refine this.trans ?_
    have hP : P.card ≤ Fintype.card ι := Finset.card_le_univ P
    have h1 : ((P.card).factorial : ℝ) ≤ (Fintype.card ι).factorial := by exact_mod_cast Nat.factorial_le hP
    exact mul_le_mul h1 (pow_le_pow_right₀ hc1 hP) (by positivity) (by positivity)
  · simp; positivity

theorem mv_norm {L : Matrix (Finset ι) (Finset ι) ℂ} {B : ℝ} (hB : ∀ P Q, ‖L P Q‖ ≤ B) (v : Finset ι → ℂ) :
    ‖L *ᵥ v‖ ≤ Fintype.card (Finset ι) * B * ‖v‖ := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB ∅ ∅)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun P => ?_
  show ‖∑ Q, L P Q * v Q‖ ≤ _
  calc ‖∑ Q, L P Q * v Q‖ ≤ ∑ Q, ‖L P Q * v Q‖ := norm_sum_le _ _
    _ ≤ ∑ Q : Finset ι, B * ‖v‖ := Finset.sum_le_sum fun Q _ => by
        rw [norm_mul]; exact mul_le_mul (hB _ _) (norm_le_pi_norm v Q) (norm_nonneg _) B0
    _ = _ := by simp [mul_assoc]

theorem eps_entry (i : ι) (P Q : Finset ι) : ‖(eps ℂ i)ᵀ P Q‖ ≤ 1 := by
  simp only [Matrix.transpose_apply, eps, Matrix.of_apply]; split_ifs <;> simp

theorem contr_entry (u : ι → ℝ) (P Q : Finset ι) : ‖contr u P Q‖ ≤ ∑ i, |u i| := by
  simp only [contr, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (eps_entry i P Q)

variable {S} {Gf : Type} [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]

theorem xi_entry (p : ParabolicData S) (x : G) (i : ι) : |p.xi x i| ≤ ∑ j, |p.a j| := by
  have hO := orth_entry (S.adjointP_orthogonal _ (compactPart_spec p x).2.1)
  simp only [ParabolicData.xi, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hO j i)

theorem norm_pull_le_norm_flow (p : ParabolicData S) {D : ℝ → Matrix ι ι ℝ} (hD : p.IsAdjointFlowMatrix D) (hc : p.IsContracting) : ∃ C : ℝ, ∀ t, 0 ≤ t →
    ∀ (c : Frm G Gf ι) x, ‖p.pull D t c x‖ ≤ C * ‖c (p.flow t x)‖ ∧
      ‖p.pull D t (fun z => contr (p.xi z.1) *ᵥ c z) x‖ ≤ C * ‖c (p.flow t x)‖ := by
  set n : ℝ := (Fintype.card ι : ℝ)
  set N : ℝ := (Fintype.card (Finset ι) : ℝ)
  set c0 : ℝ := n * (n * (1 * 1) * 1) + 1
  set B1 : ℝ := (Fintype.card ι).factorial * c0 ^ Fintype.card ι
  set Sa : ℝ := ∑ j, |p.a j|
  have hc0 : 1 ≤ c0 := le_add_of_nonneg_left (by positivity)
  have hB1 : 0 ≤ B1 := by positivity
  have hSa : 0 ≤ Sa := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨N * B1 * (1 + N * (n * Sa)), fun t ht c x => ?_⟩
  have hk := (compactPart_spec p x.1).2.1
  set O := S.adp (p.kk x.1)
  have hO := orth_entry (S.adjointP_orthogonal _ hk)
  have hOT : ∀ i j, |Oᵀ i j| ≤ 1 := fun i j => hO j i
  have hDt : ∀ i j, |(D t)ᵀ i j| ≤ 1 := fun i j => by
    rw [eq_flowMatrix_of_isD p hD]; exact abs_entry_le_one_of_norm_nonincreasing (Dm_mulVec_dotProduct_le p hc t ht) j i
  have hM : ∀ i j, |(Oᵀ * (D t)ᵀ * O) i j| ≤ c0 := fun i j =>
    (mul_entry (mul_entry hOT hDt) hO i j).trans (le_add_of_nonneg_right zero_le_one)
  have hL : ∀ P Q, ‖complexify₂ (Lam (Oᵀ * (D t)ᵀ * O)) P Q‖ ≤ B1 := fun P Q => by
    simp only [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
    exact lam_entry hc0 hM P Q
  have hX := norm_nonneg (c (p.flow t x))
  have hN : 0 ≤ N := by positivity
  have hE : 0 ≤ N * (n * Sa) := by positivity
  have hK : 0 ≤ N * B1 := by positivity
  have h1 := mv_norm hL (c (p.flow t x))
  have hcn : ‖contr (p.xi (p.flow t x).1) *ᵥ c (p.flow t x)‖ ≤ N * (n * Sa) * ‖c (p.flow t x)‖ :=
    mv_norm (fun P Q => (contr_entry _ P Q).trans ((Finset.sum_le_sum fun i _ => xi_entry p _ i).trans (by simp [n, Sa]))) _
  have h2 := mv_norm hL (contr (p.xi (p.flow t x).1) *ᵥ c (p.flow t x))
  constructor
  · show ‖complexify₂ (Lam (Oᵀ * (D t)ᵀ * O)) *ᵥ c (p.flow t x)‖ ≤ _
    nlinarith [mul_nonneg (mul_nonneg hK hE) hX]
  · show ‖complexify₂ (Lam (Oᵀ * (D t)ᵀ * O)) *ᵥ (contr (p.xi (p.flow t x).1) *ᵥ c (p.flow t x))‖ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hcn hK, mul_nonneg hK hX]
end FlowProjection
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
def FlowTop : Prop := AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (p : ParabolicData S) D, p.IsAdjointFlowMatrix D → Continuous D →
  UnitaryBaseChange.IsLocallySmoothRestriction S.toLG p.xi ∧ Continuous (fun z : ℝ × G × Gf => p.flow z.1 z.2) ∧
  ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf), (∀ γ ∈ Γ, γ.1 ∈ p.P) → ∀ c, IsContinuousForm S Γ L c →
    (∀ y, Continuous fun z : ℝ × G => p.pull D z.1 c (z.2, y)) ∧
    (∀ t, IsContinuousForm S Γ L (p.pull D t c) ∧ IsContinuousForm S Γ L (p.htpy D t c)) ∧ IsContinuousForm S Γ L (fun z => contr (p.xi z.1) *ᵥ c z)
def FlowCartanHomotopy : Prop := AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (p : ParabolicData S) D, p.IsAdjointFlowMatrix D → Continuous D →
  D 0 = 1 → (∀ s t, D (s + t) = D s * D t) →
  ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf), (∀ γ ∈ Γ, γ.1 ∈ p.P) →
    ∀ c t, Form S Γ L c → Form S Γ L (p.pull D t c) ∧ Form S Γ L (p.htpy D t c) ∧ dExt S (p.pull D t c) = p.pull D t (dExt S c) ∧
      dExt S (p.htpy D t c) + p.htpy D t (dExt S c) = p.pull D t c - c
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FlowProjection
theorem flowC_of_flowTop_of_flowCartanHomotopy (hT : FlowTop) (hC : FlowCartanHomotopy) : GeodesicActionProperties := by
  intro G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hGf p
  obtain ⟨hxi, hfl, hF0⟩ := hT G A ι κ Gf S hGf p (AdjointFlowMatrix p) (isD p) (continuous_flowMatrix p)
  have hCa := hC G A ι κ Gf S hGf p (AdjointFlowMatrix p) (isD p) (continuous_flowMatrix p) (flowMatrix_zero p) (flowMatrix_add p)
  refine ⟨AdjointFlowMatrix p, isD p, continuous_flowMatrix p, flowMatrix_zero p, flowMatrix_add p, fun hc t ht y => Dm_mulVec_dotProduct_le p hc t ht y,
    fun q hq k hk => ⟨xi_parabolic_mul_compact p hq hk, fun t y => flow_parabolic_mul_compact p hq hk t y⟩, hxi, hfl,
    fun hc => norm_pull_le_norm_flow p (isD p) hc, fun Γ L hΓ => ⟨fun c hc => ?_, fun c t hc => hCa Γ L hΓ c t hc⟩⟩
  obtain ⟨h1, h2, h3⟩ := hF0 Γ L hΓ c hc
  exact ⟨h1, h2, h3, fun k t hk => ⟨phiModuleDegree_pull p _ t hk, (phiModuleDegree_htpy p _ t hk).1, (phiModuleDegree_htpy p _ t hk).2⟩⟩
end FlowProjection
end LocallySymmetricDeRham
end
end
