import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.FibreSurjectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.CharacterTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.RungeTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.QuotientCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeLowerBound

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

def shiftedDerivation (Y : leafFunctionData S L) (n : ℕ) (y : Cp) (c : S.Ainf) : S.Ainf :=
  Y.dA n c + S.mono 0 (C y) * c

def polyShiftedDerivation (Y : leafFunctionData S L) (n : ℕ) (P : Polynomial Cp) (y : Cp) (c : S.Ainf) : S.Ainf :=
  P.sum fun j a => S.mono 0 (C a) * (shiftedDerivation Y n y)^[j] c

open Classical in
def discIndicatorUniformLimit (Y : leafFunctionData S L) : Prop :=
  W4Norm S → ∀ XX : Finset Cp, (∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → x - y ∉ leafClassLattice S) →
    ∃ n1 : ℕ, L.n0 ≤ n1 ∧ ∀ n, n1 ≤ n → ∀ x ∈ XX, ∀ ε : ℝ, 0 < ε → ∃ P : Polynomial Cp,
      ∀ x' ∈ XX, ∀ c ∈ S.A n ⊤,
        S.snorm ((if x' = x then c else 0) - polyShiftedDerivation Y n P x' c) ≤ ε * S.snorm c

variable {Y : leafFunctionData S L}

theorem mono_zero_C_mem_A₃ (n : ℕ) (a : Cp) : S.mono 0 (C a) ∈ S.A n ⊤ :=
  mono_mem_A_of_mem_lat_of_mem_OP (zero_mem _) (Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _,
    fun _ => Subfield.mem_top _⟩)

theorem shiftedDerivation_mem (n : ℕ) (y : Cp) {c : S.Ainf} (hc : c ∈ S.A n ⊤) :
    shiftedDerivation Y n y c ∈ S.A n ⊤ :=
  Subring.add_mem _ (dA_mem_A n n hc) (Subring.mul_mem _ (mono_zero_C_mem_A₃ n y) hc)

theorem iterate_shiftedDerivation_mem_A (n : ℕ) (y : Cp) {c : S.Ainf} (hc : c ∈ S.A n ⊤) (j : ℕ) :
    (shiftedDerivation Y n y)^[j] c ∈ S.A n ⊤ := by
  induction j with
  | zero => simpa using hc
  | succ j ih => rw [Function.iterate_succ_apply']; exact shiftedDerivation_mem n y ih

theorem polyShiftedDerivation_mem (n : ℕ) (P : Polynomial Cp) (y : Cp) {c : S.Ainf} (hc : c ∈ S.A n ⊤) :
    polyShiftedDerivation Y n P y c ∈ S.A n ⊤ := by
  unfold polyShiftedDerivation Polynomial.sum
  exact Subring.sum_mem _ fun j _ => Subring.mul_mem _ (mono_zero_C_mem_A₃ n _) (iterate_shiftedDerivation_mem_A n y hc j)

theorem addMonoidHom_iterate_finset_sum {X : Type*} [AddCommMonoid X] (f : X →+ X) {ι : Type*} (s : Finset ι)
    (u : ι → X) (j : ℕ) : (⇑f)^[j] (∑ i ∈ s, u i) = ∑ i ∈ s, (⇑f)^[j] (u i) := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem polyA_sum {k : ℕ} (P : Polynomial Cp) (f : (Fin k → S.Ainf) →+ (Fin k → S.Ainf))
    {ι : Type*} (s : Finset ι) (u : ι → Fin k → S.Ainf) :
    polynomialOperatorApply S P f (∑ i ∈ s, u i) = ∑ i ∈ s, polynomialOperatorApply S P f (u i) := by
  unfold polynomialOperatorApply Polynomial.sum
  simp only [addMonoidHom_iterate_finset_sum, Finset.smul_sum]
  rw [Finset.sum_comm]

section Gen

variable (N : leafBundle S L Y)

theorem naA_iter (n : ℕ) (y : Cp) (W : Fin N.B.n → S.Ainf)
    (hWe : ((N.B.e (Y.rho n)).map (Y.jt n)).mulVec W = W)
    (hW : levelConnection N n W = S.mono 0 (C y) • W) (c : S.Ainf) (j : ℕ) :
    (⇑(levelConnection N n))^[j] (c • W) = (shiftedDerivation Y n y)^[j] c • W := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, levelConnection_smul N n _ _ hWe, hW,
      smul_smul, ← add_smul, shiftedDerivation, mul_comm (S.mono 0 (C y))]

theorem polyA_smul (n : ℕ) (y : Cp) (W : Fin N.B.n → S.Ainf)
    (hWe : ((N.B.e (Y.rho n)).map (Y.jt n)).mulVec W = W)
    (hW : levelConnection N n W = S.mono 0 (C y) • W) (P : Polynomial Cp) (c : S.Ainf) :
    polynomialOperatorApply S P (levelConnection N n) (c • W) = polyShiftedDerivation Y n P y c • W := by
  unfold polynomialOperatorApply polyShiftedDerivation Polynomial.sum
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [naA_iter N n y W hWe hW c j, smul_smul]

end Gen

theorem mul_le_mul_mul_of_chain_bounds (d w c A Kf Kw K e : ℝ) (hd : d ≤ e * c) (hc : c ≤ A * Kf) (hw : w ≤ Kw)
    (hK : Kf * Kw ≤ K) (hd0 : 0 ≤ d) (he : 0 ≤ e) (hA : 0 ≤ A) (hKf : 0 ≤ Kf) (hw0 : 0 ≤ w) :
    d * w ≤ e * K * A := by
  have hKw : 0 ≤ Kw := hw0.trans hw
  calc d * w ≤ (e * (A * Kf)) * Kw :=
        mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left hc he)) hw hw0
          (mul_nonneg he (mul_nonneg hA hKf))
    _ = e * (Kf * Kw) * A := by ring
    _ ≤ e * K * A := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK he) hA

section Gauss

open AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm

theorem norm_coeff_mul_pow_le_gaussNorm (R : Polynomial Cp) {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    ‖R.coeff k‖ * μ ^ k ≤ R.gaussNorm (NormedField.toAbsoluteValue Cp) μ := by
  by_cases hk : k ∈ R.support
  · unfold Polynomial.gaussNorm
    rw [dif_pos ⟨k, hk⟩]
    exact Finset.le_sup' (fun i => (NormedField.toAbsoluteValue Cp) (R.coeff i) * μ ^ i) hk
  · rw [Polynomial.notMem_support_iff.1 hk, norm_zero, zero_mul]
    exact Polynomial.gaussNorm_nonneg (NormedField.toAbsoluteValue Cp) R hμ

theorem C_mem_OP_top (a : Cp) : (C a : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩

theorem op_bound (D0 : S.PS →ₗ[Cp] S.PS) {μ : ℝ} (hμ : 0 ≤ μ)
    (hD : ∀ f ∈ S.PolydiscTateAlgebra ⊤, D0 f ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (D0 f) ≤ μ * S.gauss f)
    (R : Polynomial Cp) (f : S.PS) (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    Polynomial.aeval D0 R f ∈ S.PolydiscTateAlgebra ⊤ ∧
      S.gauss (Polynomial.aeval D0 R f) ≤ R.gaussNorm (NormedField.toAbsoluteValue Cp) μ * S.gauss f := by
  have hpow : ∀ k : ℕ, (D0 ^ k) f ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss ((D0 ^ k) f) ≤ μ ^ k * S.gauss f := by
    intro k
    induction k with
    | zero => simp [hf]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      obtain ⟨h1, h2⟩ := hD _ ih.1
      refine ⟨h1, h2.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih.2 hμ
  rw [Polynomial.aeval_endomorphism]
  unfold Polynomial.sum
  refine sum_mem_restricted_and_gauss_le (S := S) _ _
    (mul_nonneg (Polynomial.gaussNorm_nonneg (NormedField.toAbsoluteValue Cp) R hμ) (gauss_nonneg₂ (S := S) f)) fun k _ => ?_
  dsimp only
  rw [MvPowerSeries.smul_eq_C_mul]
  refine ⟨Subring.mul_mem _ (C_mem_OP_top _) (hpow k).1, ?_⟩
  rw [gauss_C_mul₂]
  calc ‖R.coeff k‖ * S.gauss ((D0 ^ k) f) ≤ ‖R.coeff k‖ * (μ ^ k * S.gauss f) :=
        mul_le_mul_of_nonneg_left (hpow k).2 (norm_nonneg _)
    _ = (‖R.coeff k‖ * μ ^ k) * S.gauss f := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (norm_coeff_mul_pow_le_gaussNorm R hμ k) (gauss_nonneg₂ (S := S) f)

theorem shift_bound (D0 : S.PS →ₗ[Cp] S.PS) (γ : Cp) {μ : ℝ} (hμ : 0 ≤ μ)
    (hD : ∀ f ∈ S.PolydiscTateAlgebra ⊤, D0 f ∈ S.PolydiscTateAlgebra ⊤ ∧ S.gauss (D0 f) ≤ μ * S.gauss f)
    (Q : Polynomial Cp) (f : S.PS) (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    Polynomial.aeval (algebraMap Cp (Module.End Cp S.PS) γ + D0) Q f ∈ S.PolydiscTateAlgebra ⊤ ∧
      S.gauss (Polynomial.aeval (algebraMap Cp (Module.End Cp S.PS) γ + D0) Q f) ≤
        AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm γ μ Q * S.gauss f := by
  have hQ : Q = (Q.comp (Polynomial.X + Polynomial.C γ)).comp (Polynomial.X - Polynomial.C γ) := by
    rw [Polynomial.comp_assoc]; simp
  have heq : Polynomial.aeval (algebraMap Cp (Module.End Cp S.PS) γ + D0) Q =
      Polynomial.aeval D0 (Q.comp (Polynomial.X + Polynomial.C γ)) := by
    conv_lhs => rw [hQ]
    rw [Polynomial.aeval_comp]
    congr 1
    simp
  rw [heq]
  exact op_bound D0 hμ hD _ f hf

end Gauss

section Mono

open AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm

def scaledPartialDeriv (n : ℕ) : Module.End Cp S.PS :=
  ((p : Cp) ^ n) • (MvPowerSeries.pderiv (R := Cp) (0 : Fin S.g)).toLinearMap

def componentShiftedDerivation (n : ℕ) (y : Cp) (a : padicRationalSpace p S.h) : Module.End Cp S.PS :=
  algebraMap Cp (Module.End Cp S.PS) (y + (p : Cp) ^ n * S.be a) + scaledPartialDeriv (S := S) n

theorem shiftedDerivation_mono (n : ℕ) (y : Cp) (a : padicRationalSpace p S.h) (f : S.PS) :
    shiftedDerivation Y n y (S.mono a f) = S.mono a (componentShiftedDerivation (S := S) n y a f) := by
  rw [shiftedDerivation, Y.levelDeriv_monomial, mono_mul_mono_eq_mono_add_mul, zero_add, ← mono_add₂]
  congr 1
  change _ = (y + (p : Cp) ^ n * S.be a) • f + ((p : Cp) ^ n) • MvPowerSeries.pderiv (R := Cp) 0 f
  rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul]
  simp only [map_add, map_mul, map_pow]
  ring

theorem shiftedDerivation_iter (n : ℕ) (y : Cp) (a : padicRationalSpace p S.h) (f : S.PS) (j : ℕ) :
    (shiftedDerivation Y n y)^[j] (S.mono a f) = S.mono a ((componentShiftedDerivation (S := S) n y a ^ j) f) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, shiftedDerivation_mono, pow_succ', Module.End.mul_apply]

theorem polyShiftedDerivation_mono (n : ℕ) (P : Polynomial Cp) (y : Cp) (a : padicRationalSpace p S.h) (f : S.PS) :
    polyShiftedDerivation Y n P y (S.mono a f) = S.mono a (Polynomial.aeval (componentShiftedDerivation (S := S) n y a) P f) := by
  rw [Polynomial.aeval_endomorphism]
  unfold polyShiftedDerivation Polynomial.sum
  rw [mono_sum₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [shiftedDerivation_iter, mono_mul_mono_eq_mono_add_mul, zero_add, MvPowerSeries.smul_eq_C_mul]

theorem scaledPartialDeriv_bound (n : ℕ) : ∀ f ∈ S.PolydiscTateAlgebra ⊤, scaledPartialDeriv (S := S) n f ∈ S.PolydiscTateAlgebra ⊤ ∧
    S.gauss (scaledPartialDeriv (S := S) n f) ≤ (‖(p : Cp)‖ ^ n / S.rad 0) * S.gauss f := by
  intro f hf
  have h := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateDerivBound_thm S.rad (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S) 0 f
    (Subring.mem_inf.1 hf).1
  have hOP := pderiv_OP hf
  change ((p : Cp) ^ n) • MvPowerSeries.pderiv (R := Cp) 0 f ∈ S.PolydiscTateAlgebra ⊤ ∧
    S.gauss (((p : Cp) ^ n) • MvPowerSeries.pderiv (R := Cp) 0 f) ≤ _
  rw [MvPowerSeries.smul_eq_C_mul, gauss_C_mul₂]
  refine ⟨Subring.mul_mem _ (C_mem_OP_top _) hOP, ?_⟩
  have h2 : S.gauss (MvPowerSeries.pderiv (R := Cp) 0 f) ≤ S.gauss f / S.rad 0 := h.2
  rw [norm_pow]
  calc ‖(p : Cp)‖ ^ n * S.gauss (MvPowerSeries.pderiv (R := Cp) 0 f)
      ≤ ‖(p : Cp)‖ ^ n * (S.gauss f / S.rad 0) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg _) _)
    _ = _ := by ring

theorem polyShiftedDerivation_mono_bound (hW : W4Norm S) (n : ℕ) (P : Polynomial Cp) (y : Cp) (a : padicRationalSpace p S.h)
    (f : S.PS) (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    Polynomial.aeval (componentShiftedDerivation (S := S) n y a) P f ∈ S.PolydiscTateAlgebra ⊤ ∧
      S.snorm (polyShiftedDerivation Y n P y (S.mono a f)) ≤
        AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm (y + (p : Cp) ^ n * S.be a) (‖(p : Cp)‖ ^ n / S.rad 0) P * S.gauss f := by
  have hμ : 0 ≤ ‖(p : Cp)‖ ^ n / S.rad 0 :=
    div_nonneg (pow_nonneg (norm_nonneg _) _) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S 0).le
  have h := shift_bound (scaledPartialDeriv (S := S) n) (y + (p : Cp) ^ n * S.be a) hμ
    (scaledPartialDeriv_bound n) P f hf
  refine ⟨h.1, ?_⟩
  rw [polyShiftedDerivation_mono]
  exact (snorm_mono S hW a h.1).le.trans h.2

end Mono

section Sep

theorem isClosed_leafClassLattice : IsClosed (leafClassLattice S) := by
  have hK : IsCompact (S.lat 0 : Set (padicRationalSpace p S.h)) := by
    rw [coe_lat_eq_closedBall S 0]; exact isCompact_closedBall _ _
  exact (hK.image (AbsoluteGrothendieck.PadicPeriodAnalysis.R.continuous_be S)).isClosed

theorem exists_pos_le_norm_sub_sub_leafClassLattice (XX : Finset Cp) (hd : ∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → x - y ∉ leafClassLattice S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → ∀ l ∈ leafClassLattice S, δ ≤ ‖x - y - l‖ := by
  classical
  have hc := isClosed_leafClassLattice (S := S)
  have hpair : ∀ q : XX × XX, ∃ δ : ℝ, 0 < δ ∧
      ((q.1 : Cp) ≠ q.2 → ∀ l ∈ leafClassLattice S, δ ≤ ‖(q.1 : Cp) - q.2 - l‖) := by
    intro q
    by_cases hq : (q.1 : Cp) = q.2
    · exact ⟨1, one_pos, fun h => absurd hq h⟩
    · have hnot := hd _ q.1.2 _ q.2.2 hq
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hc.isOpen_compl _ hnot
      refine ⟨δ, hδ, fun _ l hl => ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : l ∈ Metric.ball ((q.1 : Cp) - q.2) δ := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt
      exact hball hmem hl
  choose δ hδ hsep using hpair
  obtain ⟨δ0, hδ0, hle⟩ : ∃ δ0 : ℝ, 0 < δ0 ∧ ∀ q, δ0 ≤ δ q := by
    rcases isEmpty_or_nonempty (XX × XX) with h | h
    · exact ⟨1, one_pos, fun q => (IsEmpty.false q).elim⟩
    · obtain ⟨q0, -, hq0⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
      exact ⟨δ q0, hδ q0, fun q => hq0 q (Finset.mem_univ q)⟩
  exact ⟨δ0, hδ0, fun x hx y hy hxy l hl =>
    (hle (⟨x, hx⟩, ⟨y, hy⟩)).trans (hsep (⟨x, hx⟩, ⟨y, hy⟩) hxy l hl)⟩

theorem mu_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ n1 : ℕ, ∀ n, n1 ≤ n → ‖(p : Cp)‖ ^ n / S.rad 0 < δ := by
  have hr := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S 0
  have hp1 : ‖(p : Cp)‖ < 1 := by
    rw [S.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨n1, hn1⟩ := exists_pow_lt_of_lt_one (mul_pos hδ hr) hp1
  refine ⟨n1, fun n hn => ?_⟩
  rw [div_lt_iff₀ hr]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) hp1.le hn) hn1

end Sep

section Recenter

theorem gauss_norm_le_of_recenter {μ : ℝ} (hμ : 0 < μ) (c c' : Cp) (h : ‖c' - c‖ ≤ μ) (Q : Polynomial Cp) :
    AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm c' μ Q ≤ AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm c μ Q := by
  set R := Q.comp (Polynomial.X + Polynomial.C c) with hR
  have hQ : Q = R.comp (Polynomial.X - Polynomial.C c) := by
    rw [hR, Polynomial.comp_assoc]; simp
  rw [Polynomial.comp_eq_sum_left] at hQ
  conv_lhs => rw [hQ]
  unfold Polynomial.sum
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm_sum hμ c' _ _ (AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm_nonneg₃ hμ c Q) fun k _ => ?_
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm_mul₂ hμ, AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm_C hμ, AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm_pow hμ]
  have hX : AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm c' μ (Polynomial.X - Polynomial.C c) ≤ μ :=
    (AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm_X_sub hμ c' c).trans (max_le h le_rfl)
  calc ‖R.coeff k‖ * AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm c' μ (Polynomial.X - Polynomial.C c) ^ k
      ≤ ‖R.coeff k‖ * μ ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.discGaussNorm_nonneg₃ hμ _ _) hX k)
          (norm_nonneg _)
    _ ≤ _ := norm_coeff_mul_pow_le_gaussNorm R hμ.le k

end Recenter

section Decomp

theorem exists_sum_mono_add_mono_eq_sum_distinct (n : ℕ) (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (hs : ∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra ⊤)
    (hd : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b)
    (b : padicRationalSpace p S.h) (g : S.PS) (hb : b ∈ S.lat n) (hg : g ∈ S.PolydiscTateAlgebra ⊤) :
    ∃ (s' : Finset (padicRationalSpace p S.h)) (f' : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s', a ∈ S.lat n ∧ f' a ∈ S.PolydiscTateAlgebra ⊤) ∧
      (∀ a ∈ s', ∀ a' ∈ s', a - a' ∈ AddSubgroup.closure S.T → a = a') ∧
      ∑ a ∈ s', S.mono a (f' a) = ∑ a ∈ s, S.mono a (f a) + S.mono b g := by
  classical
  by_cases hex : ∃ a ∈ s, b - a ∈ AddSubgroup.closure S.T
  · obtain ⟨a, ha, hba⟩ := hex
    have ht : b - a ∈ S.T := (Snorm.mem_closure_T (S := S)).1 hba
    set e := g * S.expLin (S.lin (b - a)) with he
    refine ⟨s, fun c => f c + (if c = a then e else 0), fun c hc => ⟨(hs c hc).1, ?_⟩, hd, ?_⟩
    · dsimp only
      split_ifs
      · exact Subring.add_mem _ (hs c hc).2 (Subring.mul_mem _ hg (expLin_mem S ht))
      · simpa using (hs c hc).2
    · have hmb : S.mono b g = S.mono a e := by
        have h := Snorm.mono_add_T S ht a g
        rwa [add_sub_cancel] at h
      simp only [mono_add₂, Finset.sum_add_distrib]
      congr 1
      rw [hmb]
      have h2 : ∀ c ∈ s, S.mono c (if c = a then e else 0) = if c = a then S.mono a e else 0 := by
        intro c _
        split_ifs with h
        · rw [h]
        · exact mono_zero₂ S _
      rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' s a, if_pos ha]
  · push Not at hex
    have hbs : b ∉ s := fun hb' => hex b hb' (by simp)
    refine ⟨insert b s, fun c => if c = b then g else f c, fun c hc => ?_, fun c hc c' hc' hcc => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hc with h1 | h1
      · rw [h1]; simp [hb, hg]
      · have hcb : c ≠ b := fun h => hbs (h ▸ h1)
        simpa [hcb] using hs c h1
    · rcases Finset.mem_insert.1 hc with h1 | h1 <;> rcases Finset.mem_insert.1 hc' with h2 | h2
      · rw [h1, h2]
      · rw [h1] at hcc; exact absurd hcc (hex c' h2)
      · rw [h2] at hcc
        have h3 := neg_mem hcc
        rw [neg_sub] at h3
        exact absurd h3 (hex c h1)
      · exact hd c h1 c' h2 hcc
    · rw [Finset.sum_insert hbs]
      dsimp only
      rw [if_pos rfl, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcb : c ≠ b := fun h => hbs (h ▸ hc)
      simp [hcb]

theorem exists_eq_sum_mono_distinct_mod_T (n : ℕ) {x : S.Ainf} (hx : x ∈ S.A n ⊤) :
    ∃ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra ⊤) ∧
      (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) ∧
      x = ∑ a ∈ s, S.mono a (f a) := by
  classical
  obtain ⟨N, a, g, h, rfl⟩ := exists_eq_sum_fin_mono S n ⊤ hx
  have key : ∀ t : Finset (Fin N), ∃ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
      (∀ b ∈ s, b ∈ S.lat n ∧ f b ∈ S.PolydiscTateAlgebra ⊤) ∧
      (∀ b ∈ s, ∀ b' ∈ s, b - b' ∈ AddSubgroup.closure S.T → b = b') ∧
      ∑ i ∈ t, S.mono (a i) (g i) = ∑ b ∈ s, S.mono b (f b) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨∅, fun _ => 0, by simp, by simp, by simp⟩
    | insert i t hi ih =>
      obtain ⟨s, f, hs, hd, heq⟩ := ih
      obtain ⟨s', f', hs', hd', heq'⟩ := exists_sum_mono_add_mono_eq_sum_distinct n s f hs hd (a i) (g i) (h i).1 (h i).2
      exact ⟨s', f', hs', hd', by rw [Finset.sum_insert hi, heq', heq, add_comm]⟩
  exact key Finset.univ

end Decomp

theorem six_of (N : leafBundle S L Y) (hsc : discIndicatorUniformLimit Y) : projectorLimitOfTriangular N := by
  classical
  intro hW XX E mx hS h1
  obtain ⟨hdist, -, -, hblk, -, hsum⟩ := hS
  obtain ⟨n1, hn1, hsc'⟩ := hsc hW XX hdist
  refine ⟨n1, hn1, fun n hn x hx ε hε => ?_⟩
  have hn0 : L.n0 ≤ n := hn1.trans hn
  have hρ := Y.rho_mem n
  have h0La : ∀ x' : Cp, x' - x' ∈ leafClassLattice S := fun x' => by
    rw [sub_self]; exact ⟨0, zero_mem _, be_map_zero⟩
  have hgen : ∀ x' : XX, ∃ k : ℕ, ∃ ws : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp,
      (∀ j, ws j ∈ subbundleSections N (E x' (Y.rho n)) (Y.rho n) ∧
        N.B.na (ws j) = (MvPowerSeries.C (x' : Cp) : MvPowerSeries (Fin S.g) Cp) • ws j) ∧
      ∀ w ∈ subbundleSections N (E x' (Y.rho n)) (Y.rho n), ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp,
        (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) ∧ w = ∑ j, f j • ws j :=
    fun x' => h1 x' x'.2 x' (h0La x') _ hρ
  choose k ws hws hgw using hgen
  have hEcol : ∀ (x' : XX) (l : Fin N.B.n),
      (fun i => E x' (Y.rho n) i l) ∈ subbundleSections N (E x' (Y.rho n)) (Y.rho n) := by
    intro x' l
    obtain ⟨hEmem, hEE, heE, -, -, -, -⟩ := hblk _ hρ x' x'.2
    refine ⟨⟨fun i => hEmem i l, ?_⟩, ?_⟩
    · funext i
      have h := congrFun (congrFun heE i) l
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    · funext i
      have h := congrFun (congrFun hEE i) l
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  choose f hf hfeq using fun x' l => hgw x' _ (hEcol x' l)
  set W : ∀ x' : XX, Fin (k x') → Fin N.B.n → S.Ainf := fun x' j i => Y.jt n (ws x' j i) with hWdef
  have hwsec : ∀ x' j, ws x' j ∈ idempotentBundleSections (N.B.e (Y.rho n)) (Y.rho n) := fun x' j => (hws x' j).1.1
  have hWmem : ∀ x' j i, W x' j i ∈ S.A n ⊤ := fun x' j i => Y.levelRestriction_mem₂ n hn0 _ ((hwsec x' j).1 i)
  have hWfix_e : ∀ x' j, ((N.B.e (Y.rho n)).map (Y.jt n)).mulVec (W x' j) = W x' j :=
    fun x' j => map_jt_mulVec_eq_of_fixed N n hn0 _ (N.B.e_mem _ hρ) _ (hwsec x' j).1 (hwsec x' j).2
  have hWna : ∀ x' j, levelConnection N n (W x' j) = S.mono 0 (C (x' : Cp)) • W x' j := by
    intro x' j
    rw [hWdef]
    simp only
    rw [levelConnection_jt N n hn0 _ (hwsec x' j), (hws x' j).2]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Y.jt_mul n hn0 _ (MvPowerSeries.isRestricted_C _ _) _ ((hwsec x' j).1 i), Y.jt_C n hn0]
  have hcol : ∀ (x' : XX) i l, Y.jt n (E x' (Y.rho n) i l) = ∑ j, Y.jt n (f x' l j) * W x' j i := by
    intro x' i l
    have h3 := congrFun (hfeq x' l) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
    rw [h3, jt_map_sum n hn0 _ _ fun j _ => Subring.mul_mem _ (hf x' l j) ((hwsec x' j).1 i)]
    exact Finset.sum_congr rfl fun j _ => Y.jt_mul n hn0 _ (hf x' l j) _ ((hwsec x' j).1 i)
  have hfmem : ∀ x' l j, Y.jt n (f x' l j) ∈ S.A n ⊤ := fun x' l j => Y.levelRestriction_mem₂ n hn0 _ (hf x' l j)
  set cf : (Fin N.B.n → S.Ainf) → ∀ x' : XX, Fin (k x') → S.Ainf :=
    fun v x' j => ∑ l, v l * Y.jt n (f x' l j) with hcf
  have hdec : ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)),
      v = ∑ x' : XX, ∑ j, cf v x' j • W x' j := by
    intro v hv
    funext i
    have h2 := congrFun hv.2 i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h2
    have hEs : ∀ l, Y.jt n (N.B.e (Y.rho n) i l) = ∑ x' : XX, Y.jt n (E x' (Y.rho n) i l) := by
      intro l
      rw [← hsum _ hρ, Matrix.sum_apply,
        jt_map_sum n hn0 XX (fun x => E x (Y.rho n) i l) fun x hx => (hblk _ hρ x hx).1 i l,
        ← Finset.sum_coe_sort XX]
    rw [← h2]
    simp only [hEs, hcol, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcf]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hcfmem : ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)), ∀ x' j, cf v x' j ∈ S.A n ⊤ :=
    fun v hv x' j => Subring.sum_mem _ fun l _ => Subring.mul_mem _ (hv.1 l) (hfmem x' l j)
  set Kf : ∀ x' : XX, Fin (k x') → ℝ := fun x' j => ∑ l, S.snorm (Y.jt n (f x' l j)) with hKf
  set Kw : ∀ x' : XX, Fin (k x') → ℝ := fun x' j => ∑ i, S.snorm (W x' j i) with hKw
  set K : ℝ := ∑ x' : XX, ∑ j, Kf x' j * Kw x' j with hK
  have hKf0 : ∀ x' j, 0 ≤ Kf x' j := fun x' j => Finset.sum_nonneg fun l _ => snorm_nonneg₂ S _
  have hKw0 : ∀ x' j, 0 ≤ Kw x' j := fun x' j => Finset.sum_nonneg fun i _ => snorm_nonneg₂ S _
  have hKle : ∀ x' j, Kf x' j * Kw x' j ≤ K := by
    intro x' j
    refine le_trans ?_ (Finset.single_le_sum (f := fun x'' => ∑ j, Kf x'' j * Kw x'' j)
      (fun x'' _ => Finset.sum_nonneg fun j _ => mul_nonneg (hKf0 x'' j) (hKw0 x'' j)) (Finset.mem_univ x'))
    exact Finset.single_le_sum (f := fun j => Kf x' j * Kw x' j)
      (fun j _ => mul_nonneg (hKf0 x' j) (hKw0 x' j)) (Finset.mem_univ j)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun x' _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hKf0 x' j) (hKw0 x' j)
  have hε' : 0 < ε / (K + 1) := div_pos hε (by linarith)
  obtain ⟨P, hP⟩ := hsc' n hn x hx _ hε'
  refine ⟨P, fun v hv => ?_⟩
  have ha0 : 0 ≤ vectorSpectralNorm S v := Real.iSup_nonneg fun i => snorm_nonneg₂ S _
  have hvle : ∀ l, S.snorm (v l) ≤ vectorSpectralNorm S v := fun l => by
    unfold vectorSpectralNorm; exact le_ciSup (f := fun i => S.snorm (v i)) (Finite.bddAbove_range _) l
  have hcfle : ∀ x' j, S.snorm (cf v x' j) ≤ vectorSpectralNorm S v * Kf x' j := by
    intro x' j
    refine (hasRestrictedRepresentative_sum_and_snorm_le (S := S) Finset.univ _
      (fun l _ => hasRep_of_mem S (n := n) (Subring.mul_mem _ (hv.1 l) (hfmem x' l j)))
      (mul_nonneg ha0 (hKf0 x' j)) fun l _ => ?_).2
    refine (Snorm.snorm_mul_le S (Snorm.A_le_R0 S n (hv.1 l))
      (Snorm.A_le_R0 S n (hfmem x' l j))).trans ?_
    refine mul_le_mul (hvle l) ?_ (snorm_nonneg₂ S _) ha0
    exact Finset.single_le_sum (f := fun l => S.snorm (Y.jt n (f x' l j)))
      (fun l _ => snorm_nonneg₂ S _) (Finset.mem_univ l)
  have hEx : ((E x (Y.rho n)).map (Y.jt n)).mulVec v = ∑ j, cf v ⟨x, hx⟩ j • W ⟨x, hx⟩ j := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hcf]
    have := fun l => hcol ⟨x, hx⟩ i l
    simp only at this
    simp only [this, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hPv : polynomialOperatorApply S P (levelConnection N n) v =
      ∑ x' : XX, ∑ j, polyShiftedDerivation Y n P x' (cf v x' j) • W x' j := by
    conv_lhs => rw [hdec v hv]
    rw [polyA_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [polyA_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact polyA_smul N n x' (W x' j) (hWfix_e x' j) (hWna x' j) P _
  have hdiff : ((E x (Y.rho n)).map (Y.jt n)).mulVec v - polynomialOperatorApply S P (levelConnection N n) v =
      ∑ x' : XX, ∑ j, ((if (x' : Cp) = x then cf v x' j else 0) -
        polyShiftedDerivation Y n P x' (cf v x' j)) • W x' j := by
    rw [hEx, hPv]
    simp only [sub_smul, Finset.sum_sub_distrib]
    congr 1
    rw [eq_comm, Finset.sum_eq_single (⟨x, hx⟩ : XX)]
    · simp
    · intro b _ hb
      have hb' : (b : Cp) ≠ x := fun h => hb (Subtype.ext h)
      simp [hb']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiff]
  refine Real.iSup_le (fun i => ?_) (mul_nonneg hε.le ha0)
  have hterm : ∀ x' : XX, ∀ j, S.snorm ((((if (x' : Cp) = x then cf v x' j else 0) -
      polyShiftedDerivation Y n P x' (cf v x' j)) • W x' j) i) ≤ ε / (K + 1) * K * vectorSpectralNorm S v := by
    intro x' j
    have hd : ((if (x' : Cp) = x then cf v x' j else 0) - polyShiftedDerivation Y n P x' (cf v x' j)) ∈ S.A n ⊤ := by
      refine Subring.sub_mem _ ?_ (polyShiftedDerivation_mem n P _ (hcfmem v hv x' j))
      split_ifs
      exacts [hcfmem v hv x' j, zero_mem _]
    simp only [Pi.smul_apply, smul_eq_mul]
    refine (Snorm.snorm_mul_le S (Snorm.A_le_R0 S n hd)
      (Snorm.A_le_R0 S n (hWmem x' j i))).trans ?_
    have h1' := hP x' x'.2 _ (hcfmem v hv x' j)
    have hWi : S.snorm (W x' j i) ≤ Kw x' j :=
      Finset.single_le_sum (f := fun i => S.snorm (W x' j i)) (fun i _ => snorm_nonneg₂ S _)
        (Finset.mem_univ i)
    exact mul_le_mul_mul_of_chain_bounds _ _ _ _ _ _ _ _ h1' (hcfle x' j) hWi (hKle x' j) (snorm_nonneg₂ S _)
      hε'.le ha0 (hKf0 x' j) (snorm_nonneg₂ S _)
  have hKε : ε / (K + 1) * K ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hmem : ∀ x' : XX, ∀ j, ((((if (x' : Cp) = x then cf v x' j else 0) -
      polyShiftedDerivation Y n P x' (cf v x' j)) • W x' j) i) ∈ S.A n ⊤ := by
    intro x' j
    simp only [Pi.smul_apply, smul_eq_mul]
    refine Subring.mul_mem _ (Subring.sub_mem _ ?_ (polyShiftedDerivation_mem n P _ (hcfmem v hv x' j))) (hWmem x' j i)
    split_ifs
    exacts [hcfmem v hv x' j, zero_mem _]
  have hB0 : 0 ≤ ε / (K + 1) * K * vectorSpectralNorm S v := mul_nonneg (mul_nonneg hε'.le hK0) ha0
  rw [Finset.sum_apply]
  refine ((hasRestrictedRepresentative_sum_and_snorm_le (S := S) Finset.univ _ (fun x' _ => ?_) hB0 fun x' _ => ?_).2).trans
    (mul_le_mul_of_nonneg_right hKε ha0)
  · rw [Finset.sum_apply]
    exact hasRep_of_mem S (n := n) (Subring.sum_mem _ fun j _ => hmem x' j)
  · rw [Finset.sum_apply]
    exact (hasRestrictedRepresentative_sum_and_snorm_le (S := S) Finset.univ _
      (fun j _ => hasRep_of_mem S (n := n) (hmem x' j)) hB0 fun j _ => hterm x' j).2

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
