import Gln.Functoriality.SmallRank.LFunctions.Asai.FlickerIntegral
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexOrder
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open RankinSelbergTheory.D (IsSmallAgainstPowers)
open FlickerIntegralFamily
theorem dominatedFamilyContinuation_holds : DominatedFamilyContinuation := by
  intro K _ _ n μ DP μ₁ D₁ Y _ _ _ _ ν _ F Φ z L hn hμ hP hμ₁ hD₁ hL hz Fc Φc Fi Fa hΦ hb
  have : NeZero n := ⟨hn.ne'⟩
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ EqualRankIntegral.gSig
  obtain ⟨c, c0, hc⟩ := RankinSelbergTheory.D.split μ μ₁
  obtain ⟨hD, hc⟩ := hc D₁ hD₁
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D₁ hμ₁ hD₁).1
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  have nc : (nd K (Fin n) : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  choose α β αi hb using hb
  have m1p : ∀ g : G K n, 0 < m1 g := KirillovKernel.m1_pos
  have m1l : ∀ g : G K n, m1 g ≤ 1 := fun g => min_le_left _ _
  have β0 : ∀ k y, 0 ≤ β k y := fun k y => by
    have := (norm_nonneg _).trans ((hb k y).1 1)
    exact le_of_mul_le_mul_right (by rwa [zero_mul]) (pow_pos (m1p 1) k)
  have Fn : ∀ k y g, ‖F y g‖ ≤ β k y := fun k y g =>
    ((hb k y).1 g).trans (mul_le_of_le_one_right (β0 k y) (pow_le_one₀ (m1p g).le (m1l g)))
  have Fcy : ∀ y, Continuous (F y) := fun y => Fc.comp (continuous_const.prodMk continuous_id)
  have Fb : ∀ y, ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers (F y) r M := fun y r r0 => ⟨_, growthBound_of_norm_le_pow (hb ⌈r⌉₊ y).1 r0 (Nat.le_ceil r)⟩
  let H := fun y s => CompletedFlickerIntegral D₁ μ₁ c (F y) (Φ y) z s
  have He : ∀ y s, 1 < s.re → H y s = (nd K (Fin n) * (s - 1) + z) * ∫ g in DP, F y g * (Φ y (lr g) * (ad g : ℂ) ^ s) ∂μ :=
    fun y s hs => HH_eq_mul_integral hD hc fin hP (Fcy y) (Fi y) hz (Fa y) (Fb y) (Fn 0 y) (hΦ y).1 (hΦ y).2 hs
  have cn : ∀ s : ℂ, Continuous fun p : Y × G K n => F p.1 p.2 * (Φ p.1 (lr p.2) * (ad p.2 : ℂ) ^ s) := fun s =>
    Fc.mul ((Φc.comp (continuous_fst.prodMk (C2.lr_cont.comp continuous_snd))).mul ((EqualRankIntegral.ad_cpow_cont s).comp continuous_snd))
  have hm : ∀ s : ℂ, 1 < s.re → Measurable fun y => H y s := fun s hs => by
    have e : (fun y => H y s) = fun y => (nd K (Fin n) * (s - 1) + z) * ∫ g in DP, F y g * (Φ y (lr g) * (ad g : ℂ) ^ s) ∂μ :=
      funext fun y => He y s hs
    rw [e]
    exact (StronglyMeasurable.integral_prod_right (f := fun y g => F y g * (Φ y (lr g) * (ad g : ℂ) ^ s))
      (cn s).stronglyMeasurable).measurable.const_mul _
  have fub : ∀ s : ℂ, 1 < s.re → Integrable (fun p : Y × G K n => F p.1 p.2 * (Φ p.1 (lr p.2) * (ad p.2 : ℂ) ^ s))
      (ν.prod (μ.restrict DP)) := fun s hs => by
    obtain ⟨N, hN⟩ := KirillovKernel.fin_int hP hL hs
    have m : Measurable fun g : G K n => KirillovKernel.mF N g * (((wt L N (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (s.re : ℂ)) :=
      (KirillovKernel.measurable_mF N).mul ((Complex.measurable_ofReal.comp (C2.wt_meas L N)).mul (EqualRankIntegral.ad_cpow_cont _).measurable)
    have i : Integrable (fun g : G K n => KirillovKernel.mF N g * (((wt L N (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (s.re : ℂ))) (μ.restrict DP) :=
      ⟨m.aestronglyMeasurable, hN⟩
    refine ((αi N).mul_prod i.norm).mono' (cn s).aestronglyMeasurable (.of_forall fun p => ?_)
    have a := (hb N p.1).1 p.2
    have b := (hb N p.1).2.1.le (lr p.2)
    have a0 : 0 ≤ ad p.2 ^ s.re := (Real.rpow_pos_of_pos (RankinSelbergTheory.ad_pos p.2) _).le
    rw [norm_mul, norm_mul, norm_mul, norm_mul, KirillovKernel.norm_mF_eq_pow, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _),
      EqualRankIntegral.norm_cpow_ad, EqualRankIntegral.norm_cpow_ad, Complex.ofReal_re]
    calc _ ≤ (β N p.1 * m1 p.2 ^ N) * ((α N p.1 * wt L N (lr p.2)) * ad p.2 ^ s.re) :=
          mul_le_mul a (mul_le_mul_of_nonneg_right b a0) (mul_nonneg (norm_nonneg _) a0) ((norm_nonneg _).trans a)
      _ = _ := by ring
  have hbd : ∀ a b : ℝ, ∃ (g : Y → ℝ) (P : ℂ → ℝ), Integrable g ν ∧ (∀ y, 0 ≤ g y) ∧ Continuous P ∧
      ∀ y (s : ℂ), a ≤ s.re → s.re ≤ b → ‖H y s‖ ≤ g y * P s := fun a b => by
    obtain ⟨k, hk⟩ := exists_nat_ge (nd K (Fin n) * (|a| + |b| + 1) + 2)
    have a0 := abs_nonneg a; have a1 := neg_abs_le a; have b0 := abs_nonneg b; have b1 := le_abs_self b
    refine ⟨fun y => β k y * α k y, fun s => ((c : ℝ) * μ₁.real D₁) * (‖(nd K (Fin n) : ℂ) * (s - 1) + z‖ * (2 * cT K (Fin n) k * L ^ (k : ℝ)) + 1),
      αi k, fun y => mul_nonneg (β0 k y) (hb k y).2.1.nonneg, by fun_prop, fun y s h1 h2 =>
      norm_HH_le fin hL ?_ (hb k y).2.1 (hb k y).2.2 (growthBound_of_norm_le_pow (hb k y).1 k.cast_nonneg le_rfl) (Fn k y) hz ?_ ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
  refine ⟨fun s => ∫ y, H y s ∂ν, EqualRankIntegral.int_ent (fun y => differentiable_HH fin (Fcy y) hz (Fb y) (hΦ y).1) hm hbd, fun s hs => ?_, fun h0 => ?_⟩
  · have ii := fub s hs
    have e : ∀ g, (∫ y, F y g * (Φ y (lr g) * (ad g : ℂ) ^ s) ∂ν) = (∫ y, F y g * Φ y (lr g) ∂ν) * (ad g : ℂ) ^ s := fun g => by
      rw [← integral_mul_const]; simp only [mul_assoc]
    constructor
    · refine ii.swap.integral_prod_left.congr (Eventually.of_forall fun g => ?_)
      exact e g
    · show ∫ y, H y s ∂ν = _
      rw [integral_congr_ae (.of_forall fun y => He y s hs), integral_const_mul,
        integral_integral_swap (f := fun y g => F y g * (Φ y (lr g) * (ad g : ℂ) ^ s)) ii]
      congr 1
      exact integral_congr_ae (.of_forall e)
  · show ∫ y, H y _ ∂ν = 0
    have e : (nd K (Fin n) : ℂ) * ((1 - z / nd K (Fin n)) - 1) + z = 0 := by field_simp; ring
    have : ∀ y, H y (1 - z / nd K (Fin n)) = 0 := fun y => by
      simp only [H, FlickerIntegralFamily.CompletedFlickerIntegral, e, zero_mul, h0 y, mul_zero, add_zero]
    simp [this]
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbeddingBound
open SymplecticTransfer AdelicSymplecticBasics AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg WeilRepresentationPresentation SymplecticTransfer.LB Jac CMBaseChange.AsaiIntegralAuxiliary
section ring
variable {A : Type} [CommRing A] {a b k n : ℕ} (σ : Fin a ⊕ Fin b ≃ Fin k)
theorem blockEmbedding_inl_inl (g : GL (Fin a) A) (g' : GL (Fin b) A) (i j) : (BlockEmbedding σ g g').val (σ (.inl i)) (σ (.inl j)) = g.val i j := by
  simp [BlockEmbedding]
theorem blockEmbedding_inr_inr (g : GL (Fin a) A) (g' : GL (Fin b) A) (i j) : (BlockEmbedding σ g g').val (σ (.inr i)) (σ (.inr j)) = g'.val i j := by
  simp [BlockEmbedding]
theorem J_lr (g : GL (Fin a) A) (g' : GL (Fin b) A) (i j) : (BlockEmbedding σ g g').val (σ (.inl i)) (σ (.inr j)) = 0 := by
  simp [BlockEmbedding]
theorem blockEmbedding_inr_inl (g : GL (Fin a) A) (g' : GL (Fin b) A) (i j) : (BlockEmbedding σ g g').val (σ (.inr i)) (σ (.inl j)) = 0 := by
  simp [BlockEmbedding]
theorem J_inj {g h : GL (Fin a) A} {g' h' : GL (Fin b) A} (e : BlockEmbedding σ g g' = BlockEmbedding σ h h') : g = h ∧ g' = h' :=
  ⟨Units.ext (Matrix.ext fun i j => by rw [← blockEmbedding_inl_inl σ g g', ← blockEmbedding_inl_inl σ h h', e]),
    Units.ext (Matrix.ext fun i j => by rw [← blockEmbedding_inr_inr σ g g', ← blockEmbedding_inr_inr σ h h', e])⟩
theorem ex_blk (P : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) A) (h1 : ∀ i j, P (.inl i) (.inr j) = 0)
    (h2 : ∀ i j, P (.inr j) (.inl i) = 0) : P = fromBlocks P.toBlocks₁₁ 0 0 P.toBlocks₂₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks P]
  congr 1
  · ext i j; exact h1 i j
  · ext i j; exact h2 j i
theorem blk_of (X : GL (Fin k) A) (h : ∀ i j, X.val (σ (.inl i)) (σ (.inr j)) = 0 ∧ X.val (σ (.inr j)) (σ (.inl i)) = 0)
    (h' : ∀ i j, (X⁻¹).val (σ (.inl i)) (σ (.inr j)) = 0 ∧ (X⁻¹).val (σ (.inr j)) (σ (.inl i)) = 0) :
    ∃ g g', X = BlockEmbedding σ g g' := by
  obtain ⟨P, hP⟩ : ∃ P, P = X.val.submatrix σ σ := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (X⁻¹).val.submatrix σ σ := ⟨_, rfl⟩
  have PQ : P * Q = 1 := by
    rw [hP, hQ, submatrix_mul_equiv, ← Units.val_mul, mul_inv_cancel]; simp
  have QP : Q * P = 1 := by
    rw [hP, hQ, submatrix_mul_equiv, ← Units.val_mul, inv_mul_cancel]; simp
  obtain ⟨A1, D1, eP⟩ : ∃ A1 D1, P = fromBlocks A1 0 0 D1 :=
    ⟨_, _, ex_blk P (fun i j => by rw [hP]; exact (h i j).1) (fun i j => by rw [hP]; exact (h i j).2)⟩
  obtain ⟨A2, D2, eQ⟩ : ∃ A2 D2, Q = fromBlocks A2 0 0 D2 :=
    ⟨_, _, ex_blk Q (fun i j => by rw [hQ]; exact (h' i j).1) (fun i j => by rw [hQ]; exact (h' i j).2)⟩
  rw [eP, eQ, fromBlocks_multiply, ← fromBlocks_one] at PQ QP
  have c1 := fromBlocks_inj.1 PQ
  have c2 := fromBlocks_inj.1 QP
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at c1 c2
  refine ⟨⟨A1, A2, c1.1, c2.1⟩, ⟨D1, D2, c1.2.2.2, c2.2.2.2⟩, Units.ext ?_⟩
  show X.val = reindex σ σ (fromBlocks A1 0 0 D1)
  rw [← eP, hP]; simp
def IsLowerTriangularGL₂ (x : GL (Fin n) A) : Prop := ∀ i j, i < j → x.val i j = 0
theorem IsLowerTriangularGL₂.mul {x y : GL (Fin n) A} (hx : IsLowerTriangularGL₂ x) (hy : IsLowerTriangularGL₂ y) : IsLowerTriangularGL₂ (x * y) := fun i j l => by
  rw [Units.val_mul, mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases e : r < j
  · rw [hy r j e, mul_zero]
  · rw [hx i r (lt_of_lt_of_le l (not_lt.1 e)), zero_mul]
theorem IsLowerTriangularGL₂.inv {x : GL (Fin n) A} (hx : IsLowerTriangularGL₂ x) : IsLowerTriangularGL₂ x⁻¹ := fun i j l => by
  have _i := x.invertible
  have B : BlockTriangular x.val OrderDual.toDual := fun p q e => hx _ _ e
  have := blockTriangular_inv_of_blockTriangular B
  rw [coe_units_inv]
  exact this l
theorem IsLowerTriangularGL₂.one_of {x : GL (Fin n) A} (hx : IsLowerTriangularGL₂ x) (hu : UniT x) : x = 1 := Units.ext (Matrix.ext fun i j => by
  rcases lt_or_ge i j with l | l
  · rw [hx i j l]; simp [l.ne]
  · exact hu i j l)
theorem unipotent_mul_lowerTriangular_unique {U1 U2 L1 L2 : GL (Fin n) A} (h1 : UniT U1) (h2 : IsLowerTriangularGL₂ L1) (h3 : UniT U2) (h4 : IsLowerTriangularGL₂ L2)
    (e : U1 * L1 = U2 * L2) : U1 = U2 ∧ L1 = L2 := by
  have E : U2⁻¹ * U1 = L2 * L1⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]; exact e
  have X : U2⁻¹ * U1 = 1 := IsLowerTriangularGL₂.one_of (E ▸ h4.mul h2.inv) (h3.inv.mul h1)
  have Y : U1 = U2 := by rwa [inv_mul_eq_one, eq_comm] at X
  subst Y
  exact ⟨rfl, mul_left_cancel e⟩
end ring
section field
variable {A : Type} [Field A] {a b k n : ℕ} (σ : Fin a ⊕ Fin b ≃ Fin k)
def sg : Fin k → Aˣ := fun i => Sum.elim (fun _ => 1) (fun _ => -1) (σ.symm i)
theorem dJ (g : GL (Fin a) A) (g' : GL (Fin b) A) : dg (sg σ) * BlockEmbedding σ g g' * (dg (sg σ))⁻¹ = BlockEmbedding σ g g' :=
  Units.ext (Matrix.ext fun i j => by
    rw [diagonalGL_conj_val₂]
    obtain ⟨x, rfl⟩ := σ.surjective i
    obtain ⟨y, rfl⟩ := σ.surjective j
    rcases x with x | x <;> rcases y with y | y <;> simp [sg, blockEmbedding_inl_inl, J_lr, blockEmbedding_inr_inl, blockEmbedding_inr_inr])
theorem offDiagonal_eq_zero_of_sign_conj (h2 : (2 : A) ≠ 0) {X : GL (Fin k) A} (h : dg (sg σ) * X * (dg (sg σ))⁻¹ = X) (i j) :
    X.val (σ (.inl i)) (σ (.inr j)) = 0 ∧ X.val (σ (.inr j)) (σ (.inl i)) = 0 := by
  have e := fun p q => (diagonalGL_conj_val₂ (sg σ) X p q).symm.trans (congrArg (fun Y : GL (Fin k) A => Y.val p q) h)
  have e1 := e (σ (.inl i)) (σ (.inr j))
  have e2 := e (σ (.inr j)) (σ (.inl i))
  simp only [sg, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] at e1 e2
  simp at e1 e2
  constructor
  · exact (mul_eq_zero.1 (show (2 : A) * _ = 0 by linear_combination -e1)).resolve_left h2
  · exact (mul_eq_zero.1 (show (2 : A) * _ = 0 by linear_combination -e2)).resolve_left h2
theorem unitriangular_diagonal_conj₂ (t : Fin n → Aˣ) {u : GL (Fin n) A} (hu : UniT u) : UniT (dg t * u * (dg t)⁻¹) := fun i j l => by
  rw [diagonalGL_conj_val₂, hu i j l]
  by_cases e : i = j
  · subst e; simp
  · simp [e]
theorem isLowerTriangularGL_diagonal_conj (t : Fin n → Aˣ) {u : GL (Fin n) A} (hu : IsLowerTriangularGL₂ u) : IsLowerTriangularGL₂ (dg t * u * (dg t)⁻¹) := fun i j l => by
  rw [diagonalGL_conj_val₂, hu i j l]; simp
end field
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbeddingBound
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbeddingBound
open SymplecticTransfer AdelicSymplecticBasics AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg WeilRepresentationPresentation SymplecticTransfer.LB Jac CMBaseChange.AsaiIntegralAuxiliary
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {a b k : ℕ}
theorem lt0 {ξ : Fin (k + 1) → Fv F v} {g : GL (Fin (k + 1)) (Fv F v)} (h : g.val = 1 + vecMulVec (eA _ _) (ξ - eA _ _)) : IsLowerTriangularGL₂ g := fun i j l => by
  have : ¬ ((i : ℕ) = k) := by have := j.2; have : i.val < j.val := l; omega
  rw [h, Matrix.add_apply, vecMulVec_apply]
  simp [eA, this, l.ne]
theorem lt_emb {g : GL (Fin k) (Fv F v)} (h : IsLowerTriangularGL₂ g) : IsLowerTriangularGL₂ (emb k.le_succ g) := fun i j l => by
  rw [emb_val, upperLeftEmbedMatrix_apply]
  split_ifs with c
  · exact h _ _ l
  · simp [l.ne]
theorem exists_upper_mul_lower_principalCongruence {m : ℕ} (m0 : 0 < m) : ∀ (n : ℕ) (κ : GL (Fin n) (Fv F v)), κ ∈ PrincipalCongruenceSubgroupGL v (Fin n) m →
    ∃ u l, UniT u ∧ IsLowerTriangularGL₂ l ∧ u ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ l ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ∧ κ = u * l := by
  intro n
  induction n with
  | zero => exact fun κ h => ⟨1, κ, UniT.one, fun i => i.elim0, one_mem _, h, by simp⟩
  | succ n ih =>
    intro κ hκ
    obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = eA (n + 1) (Fv F v) ᵥ* κ.val := ⟨_, rfl⟩
    have q1 : (qv v)⁻¹ ^ m < 1 := pow_lt_one₀ (inv_pos.2 (residueCard_pos₃ v)).le (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v)) m0.ne'
    have small : ∀ c, ‖(ξ - eA (n + 1) (Fv F v)) c‖ ≤ (qv v)⁻¹ ^ m := fun c => by
      have := ((mem_principalCongruenceSubgroupGL_pos m0).1 hκ) (Fin.last n) c
      rw [hξ, Pi.sub_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂]
      convert this using 3
      simp [eA, one_apply, Fin.ext_iff, eq_comm]
    obtain ⟨l0, e0, e1⟩ := tr0 (ξ := ξ) fun c => by
      have := small (Fin.last n)
      rw [Pi.sub_apply, c, lastBasisVector_last, zero_sub, norm_neg, norm_one] at this
      exact absurd this (not_le.2 q1)
    have k0 : l0 ∈ PrincipalCongruenceSubgroupGL v (Fin (n + 1)) m := (mem_principalCongruenceSubgroupGL_pos m0).2 fun x y => by
      rw [e0, add_sub_cancel_left, vecMulVec_apply, norm_mul]
      have : ‖eA (n + 1) (Fv F v) x‖ ≤ 1 := by unfold eA; split_ifs <;> simp
      calc _ ≤ 1 * (qv v)⁻¹ ^ m := mul_le_mul this (small y) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hp : eA (n + 1) (Fv F v) ᵥ* (κ * l0⁻¹).val = eA _ _ := by
      rw [Units.val_mul, ← vecMul_vecMul, ← hξ, ← e1, vecMul_vecMul, ← Units.val_mul]; simp
    obtain ⟨g, u, e⟩ := mirabolic_decomposition₂ hp
    have P := mul_mem hκ (inv_mem k0)
    rw [e] at P
    have C := (mem_principalCongruenceSubgroupGL_pos m0).1 P
    have E : ∀ x y, (xk (Nat.lt_succ_self n) u * emb (Nat.le_succ n) g).val x y = upperLeftEmbedMatrix (n + 1) g.val x y +
        (LeadingInclusionMatrix (Fv F v) (n + 1) n *ᵥ u) x * upperLeftEmbedMatrix (n + 1) g.val ⟨n, n.lt_succ_self⟩ y := fun x y => by
      rw [Units.val_mul, xk_val_eq_xM, emb_val, columnUnipotentMatrix_mul_apply]
    have hg : g ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := (mem_principalCongruenceSubgroupGL_pos m0).2 fun i j => by
      have := C i.castSucc j.castSucc
      rw [Matrix.sub_apply, E, upperLeftEmbedMatrix_apply, upperLeftEmbedMatrix_apply, dif_pos (by simp), dif_neg (by simp)] at this
      simpa [one_apply, Fin.ext_iff, j.2.ne'] using this
    have hu : xk (Nat.lt_succ_self n) u ∈ PrincipalCongruenceSubgroupGL v (Fin (n + 1)) m := (mem_principalCongruenceSubgroupGL_pos m0).2 fun x y => by
      rw [Matrix.sub_apply, xk_val_eq_xM, xM_apply_eq_dite]
      split_ifs with c
      · have := C x y
        rw [Matrix.sub_apply, E, upperLeftEmbedMatrix_apply, upperLeftEmbedMatrix_apply, dif_neg (by omega), dif_neg (by simp), leadingInclusionMatrix_mulVec] at this
        simpa [c.1, one_apply, Fin.ext_iff, c.2, (by omega : x.val ≠ y.val), c.1.ne] using this
      · simpa using (pow_nonneg (inv_pos.2 (residueCard_pos₃ v)).le m)
    obtain ⟨u1, l1, c1, c2, c3, c4, rfl⟩ := ih g hg
    refine ⟨xk _ u * emb n.le_succ u1, emb n.le_succ l1 * l0, (uniT_xk _ _).mul (emb_uni _ c1), (lt_emb c2).mul (lt0 e0), mul_mem hu (BaseChangeAndInduction.S3.emb_mem_principalCongruenceSubgroupGL _ m0 c3),
      mul_mem (BaseChangeAndInduction.S3.emb_mem_principalCongruenceSubgroupGL _ m0 c4) k0, ?_⟩
    have : κ = (κ * l0⁻¹) * l0 := by group
    rw [this, e, map_mul]; simp only [mul_assoc]
theorem J_uni (σ : Fin a ⊕ Fin b ≃ Fin k) (hσ : IsInterleaving σ) {U1 : GL (Fin a) (Fv F v)} {U2 : GL (Fin b) (Fv F v)} (h : UniT (BlockEmbedding σ U1 U2)) : UniT U1 ∧ UniT U2 := by
  constructor
  · intro i j l
    have l' : σ (.inl j) ≤ σ (.inl i) := by
      have := hσ.1 i; have := hσ.1 j; have : j.val ≤ i.val := l
      show (σ (.inl j)).val ≤ (σ (.inl i)).val; omega
    rw [← blockEmbedding_inl_inl σ U1 U2, h _ _ l']; simp [one_apply]
  · intro i j l
    have l' : σ (.inr j) ≤ σ (.inr i) := by
      have := hσ.2 i; have := hσ.2 j; have : j.val ≤ i.val := l
      show (σ (.inr j)).val ≤ (σ (.inr i)).val; omega
    rw [← blockEmbedding_inr_inr σ U1 U2, h _ _ l']; simp [one_apply]
theorem J_K (σ : Fin a ⊕ Fin b ≃ Fin k) {m : ℕ} (m0 : 0 < m) {l1 : GL (Fin a) (Fv F v)} {l2 : GL (Fin b) (Fv F v)} (h : BlockEmbedding σ l1 l2 ∈ PrincipalCongruenceSubgroupGL v (Fin k) m) :
    l1 ∈ PrincipalCongruenceSubgroupGL v (Fin a) m ∧ l2 ∈ PrincipalCongruenceSubgroupGL v (Fin b) m := by
  have C := (mem_principalCongruenceSubgroupGL_pos m0).1 h
  refine ⟨(mem_principalCongruenceSubgroupGL_pos m0).2 fun i j => ?_, (mem_principalCongruenceSubgroupGL_pos m0).2 fun i j => ?_⟩
  · have := C (σ (.inl i)) (σ (.inl j))
    rw [Matrix.sub_apply, blockEmbedding_inl_inl] at this
    simpa [one_apply] using this
  · have := C (σ (.inr i)) (σ (.inr j))
    rw [Matrix.sub_apply, blockEmbedding_inr_inr] at this
    simpa [one_apply] using this
theorem K_J (σ : Fin a ⊕ Fin b ≃ Fin k) {m : ℕ} (m0 : 0 < m) {κ : GL (Fin a) (Fv F v)} (h : κ ∈ PrincipalCongruenceSubgroupGL v (Fin a) m) :
    BlockEmbedding σ κ (1 : GL (Fin b) (Fv F v)) ∈ PrincipalCongruenceSubgroupGL v (Fin k) m := by
  have C := (mem_principalCongruenceSubgroupGL_pos m0).1 h
  have z : (0 : ℝ) ≤ (qv v)⁻¹ ^ m := pow_nonneg (inv_pos.2 (residueCard_pos₃ v)).le m
  refine (mem_principalCongruenceSubgroupGL_pos m0).2 fun i j => ?_
  obtain ⟨x, rfl⟩ := σ.surjective i
  obtain ⟨y, rfl⟩ := σ.surjective j
  rw [Matrix.sub_apply]
  rcases x with x | x <;> rcases y with y | y
  · rw [blockEmbedding_inl_inl]; simpa [one_apply] using C x y
  · rw [J_lr]; simpa [one_apply] using z
  · rw [blockEmbedding_inr_inl]; simpa [one_apply] using z
  · rw [blockEmbedding_inr_inr]; simpa [one_apply, sub_self] using (by simpa using z : ‖((1 : Matrix (Fin b) (Fin b) (Fv F v)) - 1) x y‖ ≤ (qv v)⁻¹ ^ m)
theorem trans (hM : CmM) (σ : Fin a ⊕ Fin b ≃ Fin k) (hσ : IsInterleaving σ) {m : ℕ} (m0 : 0 < m) {g : GL (Fin a) (Fv F v)} {g' : GL (Fin b) (Fv F v)}
    {u κ : GL (Fin k) (Fv F v)} (hu : UniT u) (hκ : κ ∈ PrincipalCongruenceSubgroupGL v (Fin k) m) (e : BlockEmbedding σ g g' = u * κ) :
    ∃ U1 U2 l1 l2 t, UniT U1 ∧ UniT U2 ∧ UniT t ∧ l1 ∈ PrincipalCongruenceSubgroupGL v (Fin a) m ∧ l2 ∈ PrincipalCongruenceSubgroupGL v (Fin b) m ∧ t ∈ PrincipalCongruenceSubgroupGL v (Fin k) m ∧
      g = U1 * l1 ∧ g' = U2 * l2 ∧ u = BlockEmbedding σ U1 U2 * t := by
  obtain ⟨mulJ, -, -, -⟩ := hM (Fv F v) a b k σ hσ
  obtain ⟨u', l, a1, a2, a3, a4, rfl⟩ := exists_upper_mul_lower_principalCongruence m0 k κ hκ
  have h2 : (2 : Fv F v) ≠ 0 := two_ne_zero
  have e1 : BlockEmbedding σ g g' = (u * u') * l := by rw [e, mul_assoc]
  have e2 : (dg (sg σ) * (u * u') * (dg (sg σ))⁻¹) * (dg (sg σ) * l * (dg (sg σ))⁻¹) = (u * u') * l := by
    have := dJ σ g g'
    rw [e1] at this
    rw [← this]; group
  obtain ⟨b1, b2⟩ := unipotent_mul_lowerTriangular_unique (unitriangular_diagonal_conj₂ _ (hu.mul a1)) (isLowerTriangularGL_diagonal_conj _ a2) (hu.mul a1) a2 e2
  have iv : ∀ {X : GL (Fin k) (Fv F v)}, dg (sg σ) * X * (dg (sg σ))⁻¹ = X → dg (sg σ) * X⁻¹ * (dg (sg σ))⁻¹ = X⁻¹ := fun {X} h => by
    conv_rhs => rw [← h]
    group
  obtain ⟨U1, U2, hU⟩ := blk_of σ (u * u') (offDiagonal_eq_zero_of_sign_conj σ h2 b1) (offDiagonal_eq_zero_of_sign_conj σ h2 (iv b1))
  obtain ⟨l1, l2, hl⟩ := blk_of σ l (offDiagonal_eq_zero_of_sign_conj σ h2 b2) (offDiagonal_eq_zero_of_sign_conj σ h2 (iv b2))
  have un := hu.mul a1
  rw [hU] at un
  have ee : BlockEmbedding σ g g' = BlockEmbedding σ (U1 * l1) (U2 * l2) := by rw [e1, hU, hl, mulJ]
  obtain ⟨c1, c2⟩ := J_inj σ ee
  obtain ⟨d1, d2⟩ := J_K σ m0 (hl ▸ a4)
  obtain ⟨f1, f2⟩ := J_uni σ hσ un
  exact ⟨U1, U2, l1, l2, u'⁻¹, f1, f2, a1.inv, d1, d2, inv_mem a3, c1, c2, by rw [← hU]; group⟩
end loc
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbeddingBound
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbeddingBound
open SymplecticTransfer AdelicSymplecticBasics AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg WeilRepresentationPresentation SymplecticTransfer.LB Jac CMBaseChange.AsaiIntegralAuxiliary
open AutomorphicComparison (GLv)
open RankinSelbergTheory.WhittakerEstimates (unipotentMulIntegralSet isClopen_unipotentMulIntegralSet t_mem)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {a b n : ℕ}
theorem z_one {z : ℂ} (h : ∀ n : ℕ, ‖z ^ (2 ^ n) - 1‖ < 1 / 2) : z = 1 := by
  by_contra hz
  have d0 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have G : ∀ n : ℕ, (3 / 2 : ℝ) ^ n * ‖z - 1‖ ≤ ‖z ^ (2 ^ n) - 1‖ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : z ^ (2 ^ (n + 1)) - 1 = (z ^ (2 ^ n) - 1) * (z ^ (2 ^ n) + 1) := by
        rw [pow_succ 2 n, pow_mul]; ring
      have b : (3 / 2 : ℝ) ≤ ‖z ^ (2 ^ n) + 1‖ := by
        have t := norm_sub_le (z ^ (2 ^ n) + 1) (z ^ (2 ^ n) - 1)
        rw [show z ^ (2 ^ n) + 1 - (z ^ (2 ^ n) - 1) = 2 by ring] at t
        have := h n
        simp only [Complex.norm_ofNat] at t
        linarith
      rw [e, norm_mul]
      calc _ = ((3 / 2 : ℝ) ^ n * ‖z - 1‖) * (3 / 2) := by ring
        _ ≤ _ := mul_le_mul ih b (by norm_num) (norm_nonneg _)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖z - 1‖) (by norm_num : (1 : ℝ) < 3 / 2)
  have := G n
  have := h n
  rw [div_lt_iff₀ d0] at hn
  linarith
theorem c_small {c : (Fv F v)ˣ → ℂ} (hc : Continuous c) (hm : ∀ y y', c (y * y') = c y * c y') (h1 : c 1 = 1) (n : ℕ) :
    ∃ r, ∀ x ∈ PrincipalCongruenceSubgroupGL v (Fin n) r, c (GeneralLinearGroup.det x) = 1 := by
  have cont : Continuous fun x : GL (Fin n) (Fv F v) => c (GeneralLinearGroup.det x) := hc.comp continuous_generalLinearGroup_det
  have : (fun x : GL (Fin n) (Fv F v) => c (GeneralLinearGroup.det x)) ⁻¹' {z | ‖z - 1‖ < 1 / 2} ∈ 𝓝 1 :=
    cont.continuousAt.preimage_mem_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [h1]))
  obtain ⟨r, hr⟩ := exists_principalCongruenceSubgroupGL this
  refine ⟨r, fun x hx => z_one fun j => ?_⟩
  have P : ∀ j : ℕ, c (GeneralLinearGroup.det (x ^ j)) = c (GeneralLinearGroup.det x) ^ j := fun j => by
    induction j with
    | zero => simp [h1]
    | succ j ih => rw [pow_succ, map_mul, hm, ih, pow_succ]
  rw [← P]
  exact hr _ (pow_mem hx _)
theorem sFinite_mN (n : ℕ) (v : Pl F) : SFinite (mN n v) := by
  have _i : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) := haarN_univ_prob
  unfold mN
  infer_instance
theorem mN_nkS_lt_top (n : ℕ) (v : Pl F) : mN n v (unipotentMulIntegralSet v) < ⊤ := by
  have _i : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) := haarN_univ_prob
  have ms : MeasurableSet (unipotentMulIntegralSet (n := n) v) := (isClopen_unipotentMulIntegralSet v).isOpen.measurableSet
  rw [mN, Measure.sum_apply _ ms, tsum_eq_single 0 fun μ h => ?_]
  · rw [Measure.smul_apply, Measure.map_apply (mt 0) ms]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  · have : (fun k : IntegralGLSubgroup v (Fin n) => tμ n v μ * k.1) ⁻¹' unipotentMulIntegralSet v = ∅ :=
      Set.eq_empty_of_forall_notMem fun k z => h (t_mem k.2 z)
    rw [Measure.smul_apply, Measure.map_apply (mt μ) ms, this, measure_empty, smul_zero]
theorem unipotentQuotientMeasure_ne_zero_of_isOpen {U : Set (GLv (Fin n) v)} (o : IsOpen U) (h1 : (1 : GLv (Fin n) v) ∈ U) : mN n v U ≠ 0 := fun z => by
  have := (Measure.le_sum _ 0 U).trans z.le
  rw [Measure.smul_apply, Measure.map_apply (mt 0) o.measurableSet, Sph.δnh_zero] at this
  exact ((o.preimage (f := fun k : IntegralGLSubgroup v (Fin n) => tμ n v 0 * k.1) (by fun_prop)).measure_pos
    (normalizedHaar _ Set.univ) ⟨1, by simp [h1]⟩).ne' (by simpa using this)
theorem prod_val {f : GLv (Fin a) v × GLv (Fin b) v → ℂ} (hc : Continuous f) (h1 : f 1 = 1)
    (hs : ∀ p, f p = 0 ∨ (f p = 1 ∧ p.1 ∈ unipotentMulIntegralSet v ∧ p.2 ∈ unipotentMulIntegralSet v)) :
    Integrable f (localPairMeasure a b v) ∧ ∫ p, f p ∂localPairMeasure a b v ≠ 0 := by
  have _i1 := sFinite_mN a v
  have _i2 := sFinite_mN b v
  let S := f ⁻¹' {0}ᶜ
  have o : IsOpen S := isOpen_compl_singleton.preimage hc
  have ms : MeasurableSet S := o.measurableSet
  have ef : f = S.indicator fun _ => 1 := funext fun g => by
    rcases hs g with z | z <;> simp [S, z]
  have sub : S ⊆ unipotentMulIntegralSet v ×ˢ unipotentMulIntegralSet v := fun p hp => by
    rcases hs p with z | z
    · exact absurd z hp
    · exact z.2
  have fin : localPairMeasure a b v S < ⊤ := (measure_mono sub).trans_lt (by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top (mN_nkS_lt_top a v) (mN_nkS_lt_top b v))
  have mem1 : ((1, 1) : GLv (Fin a) v × GLv (Fin b) v) ∈ S := by
    show f 1 ≠ 0
    rw [h1]; exact one_ne_zero
  obtain ⟨U, V, oU, oV, hU, hV, hUV⟩ := isOpen_prod_iff.1 o _ _ mem1
  have pos : localPairMeasure a b v S ≠ 0 := fun z => by
    have : localPairMeasure a b v (U ×ˢ V) = 0 := measure_mono_null hUV z
    rw [Measure.prod_prod] at this
    rcases mul_eq_zero.1 this with y | y
    exacts [unipotentQuotientMeasure_ne_zero_of_isOpen oU hU y, unipotentQuotientMeasure_ne_zero_of_isOpen oV hV y]
  refine ⟨?_, ?_⟩
  · rw [ef]
    exact (integrable_indicator_iff ms).2 ((integrableOn_const_iff (C := (1 : ℂ))).2 (.inr fin))
  · rw [ef, integral_indicator_const _ ms]
    simpa [Measure.real] using ENNReal.toReal_ne_zero.2 ⟨pos, fin.ne⟩
end CyclicBaseChange.BumpFriedbergIntegral.BumpFriedbergEmbeddingBound
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.BumpFriedbergIntegral
open SymplecticTransfer AdelicSymplecticBasics AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg WeilRepresentationPresentation SymplecticTransfer.LB Jac CMBaseChange.AsaiIntegralAuxiliary BumpFriedbergEmbeddingBound
open AutomorphicComparison (GLv)
open RankinSelbergTheory.WhittakerEstimates (unipotentMulIntegralSet)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
theorem BumpFriedbergEmbeddingBound.J_cont {F : Type} [Field F] [NumberField F] {v : Pl F} {a b k : ℕ} (σ : Fin a ⊕ Fin b ≃ Fin k) :
    Continuous fun p : GLv (Fin a) v × GLv (Fin b) v => BlockEmbedding σ p.1 p.2 := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun p : GLv (Fin a) v × GLv (Fin b) v => reindex σ σ (fromBlocks p.1.val 0 0 p.2.val)
    exact Continuous.matrix_reindex ((Units.continuous_val.comp continuous_fst).matrix_fromBlocks continuous_const
      continuous_const (Units.continuous_val.comp continuous_snd)) _ _
  · show Continuous fun p : GLv (Fin a) v × GLv (Fin b) v => reindex σ σ (fromBlocks (p.1⁻¹).val 0 0 (p.2⁻¹).val)
    exact Continuous.matrix_reindex ((Units.continuous_coe_inv.comp continuous_fst).matrix_fromBlocks continuous_const
      continuous_const (Units.continuous_coe_inv.comp continuous_snd)) _ _
theorem BumpFriedbergEmbeddingBound.norm_det_of_mem_unipotentMulIntegralSet {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {g : GLv (Fin n) v} (h : g ∈ unipotentMulIntegralSet v) : ‖g.val.det‖ = 1 := by
  obtain ⟨u, κ, a, b, rfl⟩ := h
  rw [Units.val_mul, det_mul, a.det, one_mul]; exact norm_det_integralGLSubgroup b
theorem finitePlaceLocalIntegral_of (hE : InterleavingExists) (hM : CmM) : FinitePlaceLocalIntegral := by
  intro K _ _ a b k σ hσ v ρ c a0 S hc hmul h1
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := (σ (.inl ⟨0, a0⟩)).2; omega⟩
  obtain ⟨mulJ, exists_whittaker_integral_one_of_lt, rowJ, uniJ⟩ := hM (Fv K v) (a + 1) b (k + 1) σ hσ
  have pc : Continuous (psi v) ∧ psi v ≠ 1 := let ⟨_, T⟩ := S; ⟨T.c, T.c1⟩
  obtain ⟨r1, hr1⟩ := psi_small (n := k + 1) (psi v) pc.1 pc.2
  obtain ⟨r2, hr2⟩ := c_small hc hmul h1 b
  obtain ⟨m, hm⟩ : ∃ m, m = max r1 r2 + 1 := ⟨_, rfl⟩
  have m0 : 0 < m := by omega
  obtain ⟨W, hW, W1, Wp⟩ := exW S m0
  obtain ⟨r3, hr3⟩ := whittaker_invariant_principalCongruenceSubgroup S hW
  obtain ⟨M, hMd⟩ : ∃ M, M = r3 + 1 := ⟨_, rfl⟩
  have M0 : 0 < M := by omega
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = (bl (eA (a + 1) (Fv K v)) (-(M : ℤ))).1 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : GLv (Fin (a + 1)) v × GLv (Fin b) v → ℂ, f = fun p => W (BlockEmbedding σ p.1 p.2) * Φ (SymplecticTransfer.eA (a + 1) _ ᵥ* p.1.val) *
    c (GeneralLinearGroup.det p.2) := ⟨_, rfl⟩
  have key : ∀ p, f p = 0 ∨ (f p = 1 ∧ p.1 ∈ unipotentMulIntegralSet v ∧ p.2 ∈ unipotentMulIntegralSet v) := by
    rintro ⟨g, g'⟩
    by_cases b1 : ‖eA (a + 1) (Fv K v) ᵥ* g.val - eA _ _‖ ≤ qv v ^ (-(M : ℤ))
    swap; · left; simp only [hf, hΦ, ballIndicator_apply, if_neg b1, mul_zero, zero_mul]
    obtain ⟨κ, k1, k2⟩ := trK M0 b1
    obtain ⟨p, hp'⟩ : ∃ p, p = g * κ⁻¹ := ⟨_, rfl⟩
    have hp : eA (a + 1) (Fv K v) ᵥ* p.val = eA _ _ := by
      rw [hp', Units.val_mul, ← vecMul_vecMul, ← k2, vecMul_vecMul, ← Units.val_mul]; simp
    have hg : g = p * κ := by simp [hp']
    have Jg : BlockEmbedding σ g g' = BlockEmbedding σ p g' * BlockEmbedding σ κ 1 := by rw [← mulJ, ← hg, mul_one]
    have Wg : W (BlockEmbedding σ g g') = W (BlockEmbedding σ p g') := by
      rw [Jg]; exact hr3 _ (principalCongruenceSubgroupGL_anti (by omega) (K_J σ M0 k1)) _
    have mir : eA (k + 1) (Fv K v) ᵥ* (BlockEmbedding σ p g').val = eA _ _ := by
      have a1 := (rowJ p g').2 (Nat.succ_pos a)
      have a2 := (rowJ 1 1).2 (Nat.succ_pos a)
      rw [exists_whittaker_integral_one_of_lt] at a2
      simp only [Units.val_one, vecMul_one] at a2
      rw [a1, hp]; exact a2.symm
    rcases Wp _ mir with z | ⟨u, κ', c1, c2, c3, c4⟩
    · left; simp only [hf]; rw [Wg, z]; simp
    obtain ⟨U1, U2, l1, l2, t, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := trans hM σ hσ m0 c1 c2 c3
    obtain ⟨e1, e2⟩ := uniJ U1 U2 d1 d2
    have v1 : W (BlockEmbedding σ g g') = 1 := by
      rw [Wg, c4, d9, superdiagonalSum_mul e1 d3, e2, zero_add, hr1 t (principalCongruenceSubgroupGL_anti (by omega) d6)]; simp
    have v2 : Φ (SymplecticTransfer.eA (a + 1) _ ᵥ* g.val) = 1 := by rw [hΦ, ballIndicator_apply, if_pos b1]
    have v3 : c (GeneralLinearGroup.det g') = 1 := by
      have : GeneralLinearGroup.det U2 = 1 := Units.ext d2.det
      rw [d8, map_mul, hmul, this, h1, one_mul]
      exact hr2 l2 (principalCongruenceSubgroupGL_anti (by omega) d5)
    right
    refine ⟨by simp only [hf]; rw [v1, v2, v3]; simp, ⟨U1, l1 * κ, d1, mul_mem (principalCongruenceSubgroupGL_le₄ _ d4) (principalCongruenceSubgroupGL_le₄ _ k1), by rw [hg, d7, mul_assoc]⟩,
      ⟨U2, l2, d2, principalCongruenceSubgroupGL_le₄ _ d5, d8⟩⟩
  have f1 : f 1 = 1 := by
    simp only [hf, Prod.fst_one, Prod.snd_one]
    rw [exists_whittaker_integral_one_of_lt, W1, hΦ, ballIndicator_apply, if_pos (by simpa using pow_nonneg (residueCard_pos₃ v).le M)]
    simp [h1]
  have fc : Continuous f := by
    rw [hf]
    exact (((RankinSelbergTheory.IsIrreducibleGeneric₂.cont S hW).comp (J_cont σ)).mul (by
      rw [hΦ]
      exact (bl (eA _ _) (-(M : ℤ))).2.1.continuous.comp
        (continuous_const.matrix_vecMul (Units.continuous_val.comp continuous_fst)))).mul
      (hc.comp (continuous_generalLinearGroup_det.comp continuous_snd))
  obtain ⟨I1, I2⟩ := prod_val fc f1 key
  have fl : ∀ s t, Fl σ W Φ c s t = f := fun s t => funext fun p => by
    have E : Fl σ W Φ c s t p = f p * ((‖p.1.val.det‖ : ℝ) : ℂ) ^ s * ((‖p.2.val.det‖ : ℝ) : ℂ) ^ t := by
      simp only [hf, Fl]; ring
    rcases key p with z | ⟨z, n1, n2⟩
    · rw [E, z, zero_mul, zero_mul]
    · rw [E, norm_det_of_mem_unipotentMulIntegralSet n1, norm_det_of_mem_unipotentMulIntegralSet n2]; simp
  refine ⟨W, Φ, _, I2, hW, by rw [hΦ]; exact (bl _ _).2, fun s t => ?_⟩
  rw [fl]
  exact ⟨I1, rfl⟩
end CyclicBaseChange.BumpFriedbergIntegral
end
end
