import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EntireIntegral
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.IwasawaForm
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.DualGauge
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.SimpleRootWhittakerAction
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (xk xM xk_val_eq_xM xM_apply_eq_dite uniT_xk supA_xk_eq_dotProduct xk_map_zero)
open RankinSelbergTheory (G ArchimedeanGL₃ GF PartialWhittakerCoefficient χb em Fix Au IsSmoothBoundedCuspidal RightDerivativesBounded₂ lc rI)
open RankinSelbergTheory.C2 (yk jH_yk_eq_xk yk_mem_VV superdiagonalSum_columnUnipotent₂ W_V pa_of_au ps_b yk_finite_part continuous_columnUnipotent₄ additiveCharacter_finite_component fix_W Λl rI_yk_smul yk_archimedean_part chi_inf exists_linearMap_norm_bound norm_one_smulRight_le iteratedDeriv_const_mul_cexp cj norm_sq_le_archimedeanTrace norm_archimedeanConj)
open RankinSelbergTheory.ArchimedeanIwasawa (ArchimedeanMaximalCompact₂)
variable {K : Type} [Field K] [NumberField K] {n j : ℕ}
def sg {A : Type} [Zero A] (ζ : A) : Fin (j + 1) → A := Pi.single (Fin.last j) ζ
theorem xM_sg_apply {A : Type} [CommRing A] (l : j + 1 < n) (ζ : A) (a b : Fin n) :
    xM l (sg ζ) a b = if a.val = j ∧ b.val = j + 1 then ζ else (1 : Matrix _ _ A) a b := by
  rw [xM_apply_eq_dite]
  by_cases hb : b.val = j + 1
  · by_cases ha : a.val = j
    · rw [dif_pos ⟨by omega, hb⟩, if_pos ⟨ha, hb⟩]
      have : (⟨a.val, by omega⟩ : Fin (j + 1)) = Fin.last j := Fin.ext ha
      rw [this]; simp [sg]
    · rw [if_neg (fun h => ha h.1)]
      by_cases ha' : a.val < j + 1
      · rw [dif_pos ⟨ha', hb⟩]
        have e : (⟨a.val, ha'⟩ : Fin (j + 1)) ≠ Fin.last j := fun c => ha (by simpa using congrArg Fin.val c)
        have e2 : a ≠ b := fun c => by rw [c] at ha'; omega
        rw [Matrix.one_apply_ne e2]; simp [sg, Pi.single_eq_of_ne e]
      · rw [dif_neg (fun h => ha' h.1)]
  · rw [dif_neg (fun h => hb h.2), if_neg (fun h => hb h.2)]
theorem diagonal_mul_simpleRoot {A : Type} [CommRing A] {D : GL (Fin n) A} (hD : D.val.IsDiag) (l : j + 1 < n) (ζ : A) :
    D * xk l (sg ζ) = xk l (sg (D.val ⟨j, by omega⟩ ⟨j, by omega⟩ * ζ * (D⁻¹).val ⟨j + 1, l⟩ ⟨j + 1, l⟩)) * D := by
  have hj : j < n := by omega
  refine Units.ext (Matrix.ext fun a b => ?_)
  have e1 : (D.val * xM l (sg ζ)) a b = D.val a a * xM l (sg ζ) a b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a (fun c _ e => by rw [hD e.symm, zero_mul]) (by simp)]
  have e2 : ∀ X : Matrix (Fin n) (Fin n) A, (X * D.val) a b = X a b * D.val b b := fun X => by
    rw [Matrix.mul_apply, Finset.sum_eq_single b (fun c _ e => by rw [hD e, mul_zero]) (by simp)]
  show (D.val * xM l (sg ζ)) a b = (xM l (sg (D.val ⟨j, by omega⟩ ⟨j, by omega⟩ * ζ * (D⁻¹).val ⟨j + 1, l⟩ ⟨j + 1, l⟩)) * D.val) a b
  rw [e1, e2, xM_sg_apply, xM_sg_apply]
  by_cases h : a.val = j ∧ b.val = j + 1
  · rw [if_pos h, if_pos h]
    have ea : a = ⟨j, hj⟩ := Fin.ext h.1
    have eb : b = ⟨j + 1, l⟩ := Fin.ext h.2
    have := (UnitaryConverseTheorem.Cp.LocalGauges.inv_diag hD ⟨j + 1, l⟩).1
    subst ea eb
    rw [mul_assoc _ ((D⁻¹).val _ _), this, mul_one]
  · rw [if_neg h, if_neg h]
    by_cases e : a = b
    · subst e; simp
    · rw [Matrix.one_apply_ne e]; simp
def al (T : G K n) (l : j + 1 < n) : AdeleRingProduct K := (jG T).val ⟨j, by omega⟩ ⟨j, by omega⟩ * (jG T⁻¹).val ⟨j + 1, l⟩ ⟨j + 1, l⟩
theorem conj_G {T : G K n} (hT : (jG T).val.IsDiag) (l : j + 1 < n) (ζ : AdeleRingProduct K) :
    T * (yk l (sg ζ)).1 = (yk l (sg (al T l * ζ))).1 * T := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by
  rw [map_mul, map_mul, show jG (yk l (sg ζ)).1 = xk l (sg ζ) from jH_yk_eq_xk l _,
    show jG (yk l (sg (al T l * ζ))).1 = xk l (sg (al T l * ζ)) from jH_yk_eq_xk l _, diagonal_mul_simpleRoot hT l]
  congr 3
  rw [← map_inv, al]; ring)
theorem yk_sg_mem_VV (l : j + 1 < n) (ζ : AdeleRingProduct K) : yk l (sg ζ) ∈ AdelicColumnRadical n K 1 := adelicColumnRadical_anti (by omega) (yk_mem_VV l _)
theorem superdiagonalSum_simpleRoot (l : j + 1 < n) (ζ : AdeleRingProduct K) : sA (yk l (sg ζ)) = ζ := by
  rw [superdiagonalSum_columnUnipotent₂, sg, single_dotProduct]
  simp [SymplecticTransfer.eA]
theorem W_root {χ : AddChar (AdeleRingProduct K) ℂ} (hχ : IsNondegenerateAdeleCharacter χ) {φ : G K n → ℂ} (hφ : Au φ) {T : G K n} (hT : (jG T).val.IsDiag)
    (l : j + 1 < n) (ζ : AdeleRingProduct K) (Q : G K n) :
    PartialWhittakerCoefficient χ 1 φ (T * (yk l (sg ζ)).1 * Q) = χ (al T l * ζ) * PartialWhittakerCoefficient χ 1 φ (T * Q) := by
  rw [conj_G hT, mul_assoc, W_V hχ (pa_of_au hφ) (yk_sg_mem_VV l _), superdiagonalSum_simpleRoot]
theorem c1 (l : j + 1 < n) : Continuous fun z : FiniteAdeles₄ K => xk l (sg z : Fin (j + 1) → FiniteAdeles₄ K) := by
  have h : Continuous (sg : FiniteAdeles₄ K → Fin (j + 1) → FiniteAdeles₄ K) := by
    refine continuous_pi fun i => ?_
    by_cases e : i = Fin.last j
    · subst e
      have : (fun a : FiniteAdeles₄ K => (sg a : Fin (j + 1) → FiniteAdeles₄ K) (Fin.last j)) = id := funext fun a => by simp [sg]
      rw [this]; exact continuous_id
    · have : (fun a : FiniteAdeles₄ K => (sg a : Fin (j + 1) → FiniteAdeles₄ K) i) = fun _ => 0 := funext fun a => by simp [sg, Pi.single_eq_of_ne e]
      rw [this]; exact continuous_const
  exact (continuous_columnUnipotent₄ l).comp h
theorem c2 (l : j + 1 < n) : Continuous fun p : GF K n × FiniteAdeles₄ K => p.1⁻¹ * xk l (sg p.2) * p.1 := by
  have h1 : Continuous fun p : GF K n × FiniteAdeles₄ K => p.1⁻¹ := continuous_inv.comp continuous_fst
  have h2 : Continuous fun p : GF K n × FiniteAdeles₄ K => xk l (sg p.2 : Fin (j + 1) → FiniteAdeles₄ K) := (c1 l).comp continuous_snd
  exact (h1.mul h2).mul continuous_fst
theorem exists_nhds_tube_of_isCompact {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} (hs : IsCompact s) {y : Y}
    {S : Set (X × Y)} (hS : IsOpen S) (h : ∀ x ∈ s, (x, y) ∈ S) : ∃ v ∈ 𝓝 y, ∀ x ∈ s, ∀ z ∈ v, (x, z) ∈ S := by
  obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ := generalized_tube_lemma hs (isCompact_singleton (x := y)) hS (by
    rintro ⟨a, b⟩ ⟨h1, h2⟩
    obtain rfl : b = y := h2
    exact h a h1)
  exact ⟨v, hv.mem_nhds (h0v (Set.mem_singleton y)), fun x hx z hz => huv (Set.mk_mem_prod (hKu hx) hz)⟩
theorem tube {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (l : j + 1 < n) :
    ∃ v : Set (FiniteAdeles₄ K), v ∈ 𝓝 0 ∧ ∀ Q ∈ Kf K (Fin n), ∀ z ∈ v, Q⁻¹ * xk l (sg z) * Q ∈ U := by
  have e' : (sg (0 : FiniteAdeles₄ K) : Fin (j + 1) → FiniteAdeles₄ K) = 0 := by simp [sg]
  have oS : IsOpen ((fun p : GF K n × FiniteAdeles₄ K => p.1⁻¹ * xk l (sg p.2) * p.1) ⁻¹' (U : Set (GF K n))) :=
    hU.preimage (c2 (K := K) (n := n) l)
  obtain ⟨v, hv, h⟩ := exists_nhds_tube_of_isCompact (AutomorphicRepresentationsGL.Loc.Kf_compact (K := K) (ι := Fin n)) (y := (0 : FiniteAdeles₄ K)) oS (fun q _ => by
    rw [Set.mem_preimage, SetLike.mem_coe]
    show q⁻¹ * xk l (sg (0 : FiniteAdeles₄ K)) * q ∈ U
    rw [e', xk_map_zero, mul_one, inv_mul_cancel]
    exact one_mem U)
  exact ⟨v, hv, fun Q hQ z hz => SetLike.mem_coe.1 (Set.mem_preimage.1 (h Q hQ z hz))⟩
theorem fin_root {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (l : j + 1 < n) : ∃ L : ℕ, 0 < L ∧
    ∀ (b : Bool) (φ : G K n → ℂ), Au φ → Fix U φ → ∀ T Q : G K n, (jG T).val.IsDiag → Q.2 ∈ Kf K (Fin n) →
      PartialWhittakerCoefficient (χb K b) 1 φ (T * Q) ≠ 0 → (L : FiniteAdeles₄ K) * (al T l).2 ∈ IntegralFiniteAdeles₃ K := by
  obtain ⟨v, hv, huv⟩ := tube hU l
  obtain ⟨M, M0, hM⟩ := RankinSelbergTheory.D.small (K := K) hv
  obtain ⟨N, N0, hN⟩ := RankinSelbergTheory.D.exists_level_annihilator_integers (K := K)
  refine ⟨N * M, Nat.mul_pos N0 M0, fun b φ hφ hf T Q hT hQ hne => ?_⟩
  set y := (al T l).2
  have key : ∀ w ∈ IntegralFiniteAdeles₃ K, finiteAdeleAddChar (w * ((M : FiniteAdeles₄ K) * y)) = 1 := fun w hw => by
    have hz := hM w hw
    set z := (M : FiniteAdeles₄ K) * w
    have hin : Q.2⁻¹ * xk l (sg z) * Q.2 ∈ U := huv _ hQ _ hz
    have e1 := W_root (ps_b b) hφ hT l ((0 : ArchimedeanCompletionProduct K), z) Q
    have e2 : (yk l (sg (((0 : ArchimedeanCompletionProduct K), z) : AdeleRingProduct K))).1 = (1, xk l (sg z)) := by
      rw [← yk_finite_part l (sg z)]
      congr 2
      funext i
      by_cases h : i = Fin.last j
      · subst h; simp [sg]
      · simp [sg, Pi.single_eq_of_ne h]; rfl
    have e3 : T * (1, xk l (sg z)) * Q = T * Q * (1, Q.2⁻¹ * xk l (sg z) * Q.2) := by
      rw [mul_assoc, mul_assoc]
      congr 1
      refine Prod.ext (by simp) (by simp [mul_assoc])
    rw [e2, e3, fix_W hf _ 1 _ hin] at e1
    have e4 := (mul_eq_right₀ hne).1 e1.symm
    have e5 : al T l * (((0 : ArchimedeanCompletionProduct K), z) : AdeleRingProduct K) = ((0 : ArchimedeanCompletionProduct K), y * z) := Prod.ext (by simp) rfl
    rw [e5, additiveCharacter_finite_component] at e4
    have e6 : finiteAdeleAddChar (y * z) = 1 := by
      split_ifs at e4 with hb
      · exact Circle.ext e4
      · have h2 : finiteAdeleAddChar (-(y * z)) = 1 := Circle.ext e4
        rw [AddChar.map_neg_eq_inv, inv_eq_one] at h2
        exact h2
    rwa [show y * z = w * ((M : FiniteAdeles₄ K) * y) by simp only [z]; ring] at e6
  have := hN _ key
  rwa [show ((N * M : ℕ) : FiniteAdeles₄ K) * y = (N : FiniteAdeles₄ K) * ((M : FiniteAdeles₄ K) * y) by push_cast; ring]
theorem exists_norm_le_on_maximalCompact : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ q ∈ ArchimedeanMaximalCompact₂ K n, ‖(rI q : RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n)‖ ≤ κ ∧ ‖(rI q⁻¹ : RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n)‖ ≤ κ := by
  have c : Continuous (rI : ArchimedeanGL₃ K n → RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n) := RankinSelbergTheory.A1.isEmbedding_rI.continuous
  obtain ⟨B1, h1⟩ := (RankinSelbergTheory.ArchimedeanIwasawa.isCompact_archimedeanMaximalCompact (K := K) (n := n)).image (c.norm) |>.bddAbove
  obtain ⟨B2, h2⟩ := (RankinSelbergTheory.ArchimedeanIwasawa.isCompact_archimedeanMaximalCompact (K := K) (n := n)).image (c.norm.comp continuous_inv) |>.bddAbove
  refine ⟨max (max B1 B2) 0, le_max_right _ _, fun q hq => ⟨?_, ?_⟩⟩
  · exact (h1 ⟨q, hq, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h2 ⟨q, hq, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
theorem arch_root (l : j + 1 < n) : ∃ κ ≥ (0 : ℝ), ∀ (b : Bool) (φ : G K n → ℂ), IsSmoothBoundedCuspidal φ → ∀ (J : ℕ) (B : ℝ), RightDerivativesBounded₂ J B φ →
    ∀ T Q : G K n, (jG T).val.IsDiag → Q.1 ∈ ArchimedeanMaximalCompact₂ K n → ‖PartialWhittakerCoefficient (χb K b) 1 φ (T * Q)‖ * ‖(al T l).1‖ ^ J ≤ B * κ ^ J := by
  obtain ⟨K0, K00, hK0⟩ := exists_linearMap_norm_bound (Λl (F := K) l)
  obtain ⟨κ₁, κ₁0, hκ₁⟩ := exists_norm_le_on_maximalCompact (K := K) (n := n)
  refine ⟨κ₁ * K0 * κ₁ / (2 * Real.pi), by positivity, fun b φ hφ J B hB T Q hT hQ => ?_⟩
  have hχ := ps_b (F := K) b
  obtain ⟨smψ, semψ⟩ := RankinSelbergTheory.A1.sm_WK_and_sem_WK hχ hφ.cont hφ.sm hφ.bd 1
  set ψ := PartialWhittakerCoefficient (χb K b) 1 φ with hψ
  have hBψ := semψ J B hB
  set g := T * Q
  set X : ArchimedeanCompletionProduct K := (al T l).1
  set y : ArchimedeanCompletionProduct K := cj X
  set Y : Fin (j + 1) → ArchimedeanCompletionProduct K := sg y
  set A := ψ g
  set θ := trI (X * y)
  have hθ : ‖X‖ ^ 2 ≤ θ := norm_sq_le_archimedeanTrace X
  have θ0 : 0 ≤ θ := (sq_nonneg _).trans hθ
  set σ : ℝ := if b then 1 else -1
  set c : ℂ := ((σ * (2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I
  set R : RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n := rI Q.1
  set R' : RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n := rI Q.1⁻¹
  set Z : RankinSelbergTheory.ArchimedeanMatrixAlgebra₂ K n := R' * Λl l Y * R
  have key : ∀ τ : ℝ, lc ψ g (τ • Z + 1) = A * Complex.exp (c * τ) := fun τ => by
    set k : ArchimedeanGL₃ K n := (yk l fun i => ((τ • Y i : ArchimedeanCompletionProduct K), (0 : FiniteAdeles₄ K))).1.1
    have e1 : rI (Q.1⁻¹ * k * Q.1) = τ • Z + 1 := by
      rw [map_mul, map_mul, rI_yk_smul]
      show R' * (τ • Λl l Y + 1) * R = _
      have : R' * R = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      simp only [Z, mul_add, add_mul, mul_one, this, mul_smul_comm, smul_mul_assoc]
    have e2 : (yk l (sg (((τ • y : ArchimedeanCompletionProduct K), (0 : FiniteAdeles₄ K)) : AdeleRingProduct K))).1 = (k, 1) := by
      have : (sg (((τ • y : ArchimedeanCompletionProduct K), (0 : FiniteAdeles₄ K)) : AdeleRingProduct K) : Fin (j + 1) → AdeleRingProduct K) = fun i => ((τ • Y i : ArchimedeanCompletionProduct K), (0 : FiniteAdeles₄ K)) := by
        funext i
        by_cases h : i = Fin.last j
        · subst h; simp [sg, Y]
        · simp [sg, Y, Pi.single_eq_of_ne h]; rfl
      rw [this]; exact yk_archimedean_part l _
    have e3 : g * (Q.1⁻¹ * k * Q.1, 1) = T * (k, 1) * Q := by
      simp only [g]
      rw [mul_assoc T Q, mul_assoc T (k, 1)]
      congr 1
      refine Prod.ext (by simp [mul_assoc]) (by simp)
    have e4 := W_root hχ hφ.toAu hT l (((τ • y : ArchimedeanCompletionProduct K), (0 : FiniteAdeles₄ K)) : AdeleRingProduct K) Q
    rw [e2] at e4
    rw [← e1, RankinSelbergTheory.A1.localChart_matrixRealisation, e3, hψ, e4, mul_comm]
    congr 1
    have e5 : al T l * (((τ • y : ArchimedeanCompletionProduct K), (0 : FiniteAdeles₄ K)) : AdeleRingProduct K) = ((τ • (X * y) : ArchimedeanCompletionProduct K), (0 : FiniteAdeles₄ K)) :=
      Prod.ext (by simp [X, mul_smul_comm]) (by simp)
    rw [e5, chi_inf, RankinSelbergTheory.C2.archimedeanTrace_smul₂]
    congr 1; simp only [c, σ, θ]; push_cast; ring
  have hy : ‖Y‖ ≤ ‖X‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    by_cases h : i = Fin.last j
    · subst h; simp [Y, sg, y, norm_archimedeanConj]
    · simp [Y, sg, Pi.single_eq_of_ne h]
  have hZ : ‖Z‖ ≤ κ₁ * K0 * κ₁ * ‖X‖ := by
    obtain ⟨q1, q2⟩ := hκ₁ Q.1 hQ
    calc ‖Z‖ ≤ ‖R'‖ * ‖Λl l Y‖ * ‖R‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ κ₁ * (K0 * ‖X‖) * κ₁ := by
          gcongr
          exact (hK0 Y).trans (mul_le_mul_of_nonneg_left hy K00)
      _ = _ := by ring
  have d := RankinSelbergTheory.A1.norm_aff RankinSelbergTheory.A1.isOpen_range_rI (smψ g) ((1 : ℝ →L[ℝ] ℝ).smulRight Z) 1 (x := 0)
    (by simpa using RankinSelbergTheory.A1.one_mem_range_matrixRealisation) J
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, zero_smul, zero_add, key] at d
  replace d := d.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_one_smulRight_le _) J) (norm_nonneg _))
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul_cexp] at d
  have nc : ‖c‖ = 2 * Real.pi * θ := by
    simp only [c, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have s1 : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
    rw [s1, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_nonneg θ0, one_mul]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, norm_mul, norm_pow, nc] at d
  set κ := κ₁ * K0 * κ₁
  have κ0 : 0 ≤ κ := by positivity
  have d2 : (2 * Real.pi * θ) ^ J * ‖A‖ ≤ B * (κ * ‖X‖) ^ J :=
    d.trans (mul_le_mul (hBψ J le_rfl g) (pow_le_pow_left₀ (norm_nonneg _) hZ J) (by positivity)
      ((norm_nonneg _).trans (hBψ J le_rfl g)))
  have B0 : 0 ≤ B := RankinSelbergTheory.A1.RightDerivativesBounded.nn hBψ
  rcases eq_or_lt_of_le (norm_nonneg X) with hX | hX
  · rw [← hX]
    rcases Nat.eq_zero_or_pos J with rfl | hj
    · simpa using RankinSelbergTheory.A1.RightDerivativesBounded.norm hBψ g
    · rw [zero_pow hj.ne', mul_zero]; positivity
  · have p0 : 0 < (2 * Real.pi) ^ J * ‖X‖ ^ J := by positivity
    rw [← mul_le_mul_iff_of_pos_left p0]
    calc (2 * Real.pi) ^ J * ‖X‖ ^ J * (‖A‖ * ‖X‖ ^ J) = (2 * Real.pi * ‖X‖ ^ 2) ^ J * ‖A‖ := by ring
      _ ≤ (2 * Real.pi * θ) ^ J * ‖A‖ := by gcongr
      _ ≤ B * (κ * ‖X‖) ^ J := d2
      _ = (2 * Real.pi) ^ J * ‖X‖ ^ J * (B * (κ / (2 * Real.pi)) ^ J) := by
          rw [div_pow, mul_pow]; field_simp
end CyclicBaseChange.E.S.SimpleRootWhittakerAction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.SimpleRootWhittakerAction
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix upperLeftEmbedMatrix_apply emb_val)
open RankinSelbergTheory (G ArchimedeanGL₃ GF PartialWhittakerCoefficient χb em Fix Au IsSmoothBoundedCuspidal RightDerivativesBounded₂ lc rI lr act inf Lev Bd Rap)
open RankinSelbergTheory.ArchimedeanIwasawa (ArchimedeanMaximalCompact₂ ent)
open UnitaryConverseTheorem.UnfoldingMajorants (RealOrComplexPlace dv rtd)
open UnitaryConverseTheorem.Cp (rtF)
variable {K : Type} [Field K] [NumberField K] {n j : ℕ}
theorem em2 (T : G K n) (p q : Fin n) : (em n.le_succ T).2.val p.castSucc q.castSucc = ((jG T).val p q).2 := by
  have e : (em n.le_succ T).2.val p.castSucc q.castSucc = ((jG (em n.le_succ T)).val p.castSucc q.castSucc).2 := rfl
  rw [e, UnitaryConverseTheorem.UnfoldingMajorants.adelicMatrix_upperLeftEmbedding, emb_val, upperLeftEmbedMatrix_apply, dif_pos (by simp)]
  rfl
theorem embed_finite_last_last (T : G K n) : (em n.le_succ T).2.val (Fin.last n) (Fin.last n) = 1 := by
  have e : (em n.le_succ T).2.val (Fin.last n) (Fin.last n) = ((jG (em n.le_succ T)).val (Fin.last n) (Fin.last n)).2 := rfl
  rw [e, UnitaryConverseTheorem.UnfoldingMajorants.adelicMatrix_upperLeftEmbedding, emb_val, upperLeftEmbedMatrix_apply, dif_neg (by simp)]
  simp
theorem em_inv2 (T : G K n) : ((em n.le_succ T).2)⁻¹ = (em n.le_succ T⁻¹).2 := by rw [map_inv]; rfl
theorem finiteRoot_embed_of_lt (T : G K n) (l : j + 1 < n) :
    rtF (em n.le_succ T).2 ⟨j, by omega⟩ = (al T l).2 := by
  have e1 : (⟨j, by omega⟩ : Fin n).succ = (⟨j + 1, l⟩ : Fin n).castSucc := rfl
  rw [rtF, e1, em2, em_inv2, em2]
  rfl
theorem finiteRoot_embed_last (T : G K n) {i : Fin n} (hi : i.val + 1 = n) : rtF (em n.le_succ T).2 i = ((jG T).val i i).2 := by
  have e1 : i.succ = Fin.last n := Fin.ext (by simp [hi])
  rw [rtF, e1, em2, em_inv2, embed_finite_last_last, mul_one]
theorem nd {𝕜 : Type} [NormedField 𝕜] {D : GL (Fin n) 𝕜} (hD : D.val.IsDiag) (p c : Fin n) :
    ‖D.val p p‖ / ‖D.val c c‖ = ‖D.val p p * (D⁻¹).val c c‖ := by
  have h := (UnitaryConverseTheorem.Cp.LocalGauges.inv_diag hD c).1
  rw [eq_inv_of_mul_eq_one_left h, norm_mul, norm_inv, div_eq_mul_inv]
theorem dg1 {T : G K n} (hT : (jG T).val.IsDiag) (w) : (T.1.1 w).val.IsDiag := fun p q e =>
  congrArg (fun x : AdeleRingProduct K => x.1.1 w) (hT e)
theorem dg2 {T : G K n} (hT : (jG T).val.IsDiag) (w) : (T.1.2 w).val.IsDiag := fun p q e =>
  congrArg (fun x : AdeleRingProduct K => x.1.2 w) (hT e)
theorem le1 (x : ArchimedeanCompletionProduct K) (w) : ‖x.1 w‖ ≤ ‖x‖ := (norm_le_pi_norm _ w).trans (norm_fst_le x)
theorem le2 (x : ArchimedeanCompletionProduct K) (w) : ‖x.2 w‖ ≤ ‖x‖ := (norm_le_pi_norm _ w).trans (norm_snd_le x)
theorem rootRatio_le_norm_of_lt {T : G K n} (hT : (jG T).val.IsDiag) (l : j + 1 < n) (w : RealOrComplexPlace K) :
    rtd (dv T.1) w ⟨j, by omega⟩ ≤ ‖(al T l).1‖ := by
  have e1 : (⟨j, by omega⟩ : Fin n).succ = (⟨j + 1, l⟩ : Fin n).castSucc := rfl
  rw [rtd, e1, Fin.snoc_castSucc, Fin.snoc_castSucc]
  rcases w with w | w
  · show ‖(T.1.1 w).val ⟨j, _⟩ ⟨j, _⟩‖ / ‖(T.1.1 w).val ⟨j + 1, l⟩ ⟨j + 1, l⟩‖ ≤ _
    rw [nd (dg1 hT w)]
    exact le1 (al T l).1 w
  · show ‖(T.1.2 w).val ⟨j, _⟩ ⟨j, _⟩‖ / ‖(T.1.2 w).val ⟨j + 1, l⟩ ⟨j + 1, l⟩‖ ≤ _
    rw [nd (dg2 hT w)]
    exact le2 (al T l).1 w
theorem rootRatio_le_norm_last (T : G K n) {i : Fin n} (hi : i.val + 1 = n) (w : RealOrComplexPlace K) :
    rtd (dv T.1) w i ≤ ‖((jG T).val i i).1‖ := by
  have e1 : i.succ = Fin.last n := Fin.ext (by simp [hi])
  rw [rtd, e1, Fin.snoc_last, Fin.snoc_castSucc, div_one]
  rcases w with w | w
  · exact le1 ((jG T).val i i).1 w
  · exact le2 ((jG T).val i i).1 w
theorem lr_diag {T : G K n} (hT : (jG T).val.IsDiag) {i : Fin n} (hi : i.val + 1 = n) (k : Fin n) :
    lr T k = if k = i then (jG T).val i i else 0 := by
  rw [RankinSelbergTheory.MirabolicNormOneGroup.lastRow_eq_vecMul, vecMul, dotProduct, Finset.sum_eq_single i (fun b _ e => by simp [SymplecticTransfer.eA, show ¬ b.val + 1 = n from fun c => e (Fin.ext (by omega))]) (by simp)]
  simp only [SymplecticTransfer.eA, hi, if_true, one_mul]
  split_ifs with e
  · rw [e]
  · exact hT (Ne.symm e)
theorem c_lr {T : G K n} (hT : (jG T).val.IsDiag) {i : Fin n} (hi : i.val + 1 = n) (Q : G K n) :
    (jG T).val i i = ∑ k, lr (T * Q) k * (jG Q⁻¹).val k i := by
  have e : lr T = act (lr (T * Q)) Q⁻¹ := by rw [RankinSelbergTheory.MirabolicNormOneGroup.lr_mul', RankinSelbergTheory.act_inv]
  have := congrFun e i
  rw [lr_diag hT hi, if_pos rfl] at this
  rw [this]; rfl
theorem kf_ent {g : GF K n} (hg : g ∈ Kf K (Fin n)) (p q) : g.val p q ∈ IntegralFiniteAdeles₃ K :=
  mem_integralFiniteAdeles.2 fun v => (SymplecticTransfer.mem_integralGLSubgroup.1 (mem_Kf.1 hg v)).1 p q
theorem fin_last {T : G K n} (hT : (jG T).val.IsDiag) {i : Fin n} (hi : i.val + 1 = n) {Q : G K n} (hQ : Q.2 ∈ Kf K (Fin n))
    {N : ℕ} (h : Lev N (lr (T * Q))) : (N : FiniteAdeles₄ K) * ((jG T).val i i).2 ∈ IntegralFiniteAdeles₃ K := by
  rw [c_lr hT hi Q, Prod.snd_sum, Finset.mul_sum]
  refine sum_mem fun k _ => ?_
  rw [Prod.snd_mul, ← mul_assoc]
  exact mul_mem (h k) (kf_ent (inv_mem hQ) k i)
theorem arch_last (i : Fin n) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ T Q : G K n, (jG T).val.IsDiag → i.val + 1 = n → Q.1 ∈ ArchimedeanMaximalCompact₂ K n →
    ‖((jG T).val i i).1‖ ≤ κ * ‖inf (lr (T * Q))‖ := by
  have cE : ∀ k, Continuous fun q : ArchimedeanGL₃ K n => ‖ent q⁻¹ k i‖ := fun k =>
    ((RankinSelbergTheory.ArchimedeanIwasawa.ent_cont k i).comp continuous_inv).norm
  choose B hB using fun k => ((RankinSelbergTheory.ArchimedeanIwasawa.isCompact_archimedeanMaximalCompact (K := K) (n := n)).image (cE k)).bddAbove
  refine ⟨∑ k, |B k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun T Q hT hi hQ => ?_⟩
  rw [c_lr hT hi Q, Prod.fst_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Prod.fst_mul]
  refine (norm_mul_le _ _).trans ?_
  have a1 : ‖(lr (T * Q) k).1‖ ≤ ‖inf (lr (T * Q))‖ := norm_le_pi_norm (inf (lr (T * Q))) k
  have a2 : ‖((jG Q⁻¹).val k i).1‖ ≤ |B k| := (hB k ⟨Q.1, hQ, rfl⟩).trans (le_abs_self _)
  calc _ ≤ ‖inf (lr (T * Q))‖ * |B k| := mul_le_mul a1 a2 (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_comm _ _
end CyclicBaseChange.E.S.SimpleRootWhittakerAction
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.SimpleRootWhittakerAction
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp Kf mem_Kf)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open RankinSelbergTheory (G ArchimedeanGL₃ GF PartialWhittakerCoefficient χb em Fix Au IsSmoothBoundedCuspidal RightDerivativesBounded₂ lc rI lr act inf Lev Bd Rap)
open RankinSelbergTheory.ArchimedeanIwasawa (ArchimedeanMaximalCompact₂ ent)
open UnitaryConverseTheorem.UnfoldingMajorants (RealOrComplexPlace dv rtd)
open UnitaryConverseTheorem.Cp (rtF)
variable {K : Type} [Field K] [NumberField K] {n j : ℕ}
theorem two_pow {r : ℝ} (h0 : 0 ≤ r) (J : ℕ) : (1 + r) ^ J ≤ 2 ^ J * (1 + r ^ J) := by
  have hp : 0 ≤ r ^ J := pow_nonneg h0 _
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ J ≤ 2 ^ J := pow_le_pow_left₀ (by linarith) (by linarith) J
      _ ≤ 2 ^ J * (1 + r ^ J) := le_mul_of_one_le_right (by positivity) (by linarith)
  · calc (1 + r) ^ J ≤ (2 * r) ^ J := pow_le_pow_left₀ (by linarith) (by linarith) J
      _ = 2 ^ J * r ^ J := mul_pow _ _ _
      _ ≤ 2 ^ J * (1 + r ^ J) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem mul_prod_le_of_mul_pow_card_le {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, 1 ≤ f i) {X D : ℝ} (X0 : 0 ≤ X) (hX : X ≤ D)
    (h : ∀ i, X * f i ^ Fintype.card ι ≤ D) : X * ∏ i, f i ≤ D := by
  rcases isEmpty_or_nonempty ι with e | e
  · simpa using hX
  · obtain ⟨i₀, hi⟩ := Finite.exists_max f
    refine (mul_le_mul_of_nonneg_left ?_ X0).trans (h i₀)
    calc ∏ i, f i ≤ ∏ _i : ι, f i₀ := Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (hf i)) fun i _ => hi i
      _ = _ := by simp [Finset.card_univ]
theorem diagonalNorm_nonneg (T : ArchimedeanGL₃ K n) (w : RealOrComplexPlace K) (i) : 0 ≤ dv T w i := by
  rcases w with w | w <;> exact norm_nonneg _
theorem rootRatio_nonneg (T : ArchimedeanGL₃ K n) (w : RealOrComplexPlace K) (a : Fin n) : 0 ≤ rtd (dv T) w a := by
  have h : ∀ p : Fin (n + 1), 0 ≤ (Fin.snoc (dv T w) 1 : Fin (n + 1) → ℝ) p := fun p => by
    refine Fin.lastCases ?_ (fun i => ?_) p
    · simp
    · rw [Fin.snoc_castSucc]; exact diagonalNorm_nonneg T w i
  exact div_nonneg (h _) (h _)
theorem pt (hn : 0 < n) {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) {Φ : RankinSelbergTheory.AdelicRowVector K (Fin n) → ℂ} (hΦ : Rap Φ) (M : ℕ) :
    ∃ (m L : ℕ) (C : ℝ), 0 < L ∧ 0 ≤ C ∧ ∀ (b : Bool) (φ : G K n → ℂ) (B : ℝ), IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ m B φ →
      ∀ T Q : G K n, (jG T).val.IsDiag → Q.1 ∈ ArchimedeanMaximalCompact₂ K n → Q.2 ∈ Kf K (Fin n) →
      (‖PartialWhittakerCoefficient (χb K b) 1 φ (T * Q)‖ * ‖Φ (lr (T * Q))‖ ≠ 0 → ∀ i, (L : FiniteAdeles₄ K) * rtF (em n.le_succ T).2 i ∈ IntegralFiniteAdeles₃ K) ∧
      ‖PartialWhittakerCoefficient (χb K b) 1 φ (T * Q)‖ * ‖Φ (lr (T * Q))‖ * ∏ w, ∏ i, (1 + rtd (dv T.1) w i) ^ M ≤ C * B := by
  obtain ⟨-, N, N0, hB⟩ := hΦ
  set J := M * Fintype.card (RealOrComplexPlace K × Fin n) with hJ
  obtain ⟨C0, h0⟩ := hB 0
  obtain ⟨CJ, hJ'⟩ := hB J
  have H : ∀ i : Fin n, ∃ (κ : ℝ) (L : ℕ), 0 ≤ κ ∧ 0 < L ∧
      (∀ (b : Bool) (φ : G K n → ℂ), Au φ → Fix U φ → ∀ T Q : G K n, (jG T).val.IsDiag → Q.2 ∈ Kf K (Fin n) →
        PartialWhittakerCoefficient (χb K b) 1 φ (T * Q) ≠ 0 → i.val + 1 < n → (L : FiniteAdeles₄ K) * rtF (em n.le_succ T).2 i ∈ IntegralFiniteAdeles₃ K) ∧
      (∀ (b : Bool) (φ : G K n → ℂ), IsSmoothBoundedCuspidal φ → ∀ (J : ℕ) (B : ℝ), RightDerivativesBounded₂ J B φ → ∀ T Q : G K n, (jG T).val.IsDiag → Q.1 ∈ ArchimedeanMaximalCompact₂ K n →
        i.val + 1 < n → ∀ w, ‖PartialWhittakerCoefficient (χb K b) 1 φ (T * Q)‖ * rtd (dv T.1) w i ^ J ≤ B * κ ^ J) ∧
      (∀ T Q : G K n, (jG T).val.IsDiag → Q.1 ∈ ArchimedeanMaximalCompact₂ K n → i.val + 1 = n → ∀ w, rtd (dv T.1) w i ≤ κ * ‖inf (lr (T * Q))‖) := fun i => by
    by_cases hi : i.val + 1 < n
    · obtain ⟨κ, κ0, hκ⟩ := arch_root (K := K) hi
      obtain ⟨L, L0, hL⟩ := fin_root hU hi
      refine ⟨κ, L, κ0, L0, fun b φ hφ hf T Q hT hQ hne _ => ?_, fun b φ hφ J B hs T Q hT hQ _ w => ?_, fun T Q _ _ e => absurd e hi.ne⟩
      · have := hL b φ hφ hf T Q hT hQ hne
        rwa [← finiteRoot_embed_of_lt T hi] at this
      · refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rootRatio_nonneg _ _ _) (rootRatio_le_norm_of_lt hT hi w) J) (norm_nonneg _)) ?_
        exact hκ b φ hφ J B hs T Q hT hQ
    · obtain ⟨κ, κ0, hκ⟩ := arch_last (K := K) (n := n) i
      refine ⟨κ, 1, κ0, one_pos, fun b φ _ _ T Q _ _ _ e => absurd e hi, fun b φ _ J B _ T Q _ _ e => absurd e hi, fun T Q hT hQ e w => ?_⟩
      exact (rootRatio_le_norm_last T e w).trans (hκ T Q hT e hQ)
  choose κ L hκ hL h1 h2 h3 using H
  set κs := ∑ i, κ i with hκs
  have κs0 : 0 ≤ κs := Finset.sum_nonneg fun i _ => hκ i
  have κle : ∀ i, κ i ≤ κs := fun i => Finset.single_le_sum (f := κ) (fun i _ => hκ i) (Finset.mem_univ i)
  set E1 := 2 ^ J * (1 + κs ^ J) * |C0|
  set E2 := |CJ| * (1 + κs) ^ J
  have E10 : 0 ≤ E1 := by positivity
  have E20 : 0 ≤ E2 := by positivity
  refine ⟨J, N * ∏ i, L i, E1 + E2 + |C0|, Nat.mul_pos N0 (Finset.prod_pos fun i _ => hL i), by positivity,
    fun b φ B hφ hf hs T Q hT hQ1 hQ2 => ⟨fun hne i => ?_, ?_⟩⟩
  · have ne1 : PartialWhittakerCoefficient (χb K b) 1 φ (T * Q) ≠ 0 := fun c => hne (by rw [c]; simp)
    have ne2 : Φ (lr (T * Q)) ≠ 0 := fun c => hne (by rw [c]; simp)
    by_cases hi : i.val + 1 < n
    · have := h1 i b φ hφ.toAu hf T Q hT hQ2 ne1 hi
      have e : ((N * ∏ i, L i : ℕ) : FiniteAdeles₄ K) * rtF (em n.le_succ T).2 i =
          ((N * ∏ j ∈ Finset.univ.erase i, L j : ℕ) : FiniteAdeles₄ K) * ((L i : FiniteAdeles₄ K) * rtF (em n.le_succ T).2 i) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; push_cast; ring
      rw [e]
      exact mul_mem (natCast_mem _ _) this
    · have e0 : i.val + 1 = n := by have := i.2; omega
      have := fin_last hT e0 hQ2 ((hJ' (lr (T * Q))).2 ne2)
      rw [← finiteRoot_embed_last T e0] at this
      have e : ((N * ∏ i, L i : ℕ) : FiniteAdeles₄ K) * rtF (em n.le_succ T).2 i =
          ((∏ j, L j : ℕ) : FiniteAdeles₄ K) * ((N : FiniteAdeles₄ K) * rtF (em n.le_succ T).2 i) := by
        push_cast; ring
      rw [e]
      exact mul_mem (natCast_mem _ _) this
  · set A := ‖PartialWhittakerCoefficient (χb K b) 1 φ (T * Q)‖
    set P := ‖Φ (lr (T * Q))‖
    set y := ‖inf (lr (T * Q))‖
    have y0 : 0 ≤ y := norm_nonneg _
    have A0 : 0 ≤ A := norm_nonneg _
    have P0 : 0 ≤ P := norm_nonneg _
    have B0 : 0 ≤ B := RankinSelbergTheory.A1.RightDerivativesBounded.nn hs
    have hAB : A ≤ B := RankinSelbergTheory.A1.RightDerivativesBounded.norm ((RankinSelbergTheory.A1.sm_WK_and_sem_WK (RankinSelbergTheory.C2.ps_b b) hφ.cont hφ.sm hφ.bd 1).2 J B hs) (T * Q)
    have hP0 : P ≤ |C0| := by
      have := (h0 (lr (T * Q))).1
      rw [neg_zero, Real.rpow_zero, mul_one] at this
      exact this.trans (le_abs_self _)
    have hPJ : P * (1 + y) ^ J ≤ |CJ| := by
      have := (hJ' (lr (T * Q))).1
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast] at this
      have p : 0 < (1 + y) ^ J := by positivity
      calc P * (1 + y) ^ J ≤ CJ * ((1 + y) ^ J)⁻¹ * (1 + y) ^ J := mul_le_mul_of_nonneg_right this p.le
        _ = CJ := by field_simp
        _ ≤ |CJ| := le_abs_self _
    have hXD : A * P ≤ (E1 + E2 + |C0|) * B := by
      calc A * P ≤ B * |C0| := mul_le_mul hAB hP0 P0 B0
        _ = |C0| * B := mul_comm _ _
        _ ≤ _ := by gcongr; linarith
    rw [← Fintype.prod_prod_type' (f := fun w i => (1 + rtd (dv T.1) w i) ^ M)]
    refine mul_prod_le_of_mul_pow_card_le _ (fun p => one_le_pow₀ (by have := rootRatio_nonneg T.1 p.1 p.2; linarith)) (by positivity) hXD fun p => ?_
    obtain ⟨w, i⟩ := p
    rw [← pow_mul, ← hJ]
    have r0 := rootRatio_nonneg T.1 w i
    set r := rtd (dv T.1) w i
    by_cases hi : i.val + 1 < n
    · have a1 := h2 i b φ hφ J B hs T Q hT hQ1 hi w
      have a2 : A * r ^ J ≤ B * κs ^ J := a1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hκ i) (κle i) J) B0)
      have a3 : A * (1 + r) ^ J ≤ 2 ^ J * (1 + κs ^ J) * B := calc
        A * (1 + r) ^ J ≤ A * (2 ^ J * (1 + r ^ J)) := mul_le_mul_of_nonneg_left (two_pow r0 J) A0
        _ = 2 ^ J * (A + A * r ^ J) := by ring
        _ ≤ 2 ^ J * (B + B * κs ^ J) := mul_le_mul_of_nonneg_left (add_le_add hAB a2) (by positivity)
        _ = _ := by ring
      calc A * P * (1 + r) ^ J = (A * (1 + r) ^ J) * P := by ring
        _ ≤ (2 ^ J * (1 + κs ^ J) * B) * |C0| := mul_le_mul a3 hP0 P0 (by positivity)
        _ = E1 * B := by simp only [E1]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C0]) B0
    · have e0 : i.val + 1 = n := by have := i.2; omega
      have a1 := h3 i T Q hT hQ1 e0 w
      have a2 : r ≤ κs * y := a1.trans (mul_le_mul_of_nonneg_right (κle i) y0)
      have a3 : 1 + r ≤ (1 + κs) * (1 + y) := by nlinarith
      calc A * P * (1 + r) ^ J ≤ A * P * ((1 + κs) * (1 + y)) ^ J :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) a3 J) (by positivity)
        _ = A * (P * (1 + y) ^ J) * (1 + κs) ^ J := by rw [mul_pow]; ring
        _ ≤ B * |CJ| * (1 + κs) ^ J := mul_le_mul_of_nonneg_right (mul_le_mul hAB hPJ (by positivity) B0) (by positivity)
        _ = E2 * B := by simp only [E2]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C0]) B0
end CyclicBaseChange.E.S.SimpleRootWhittakerAction
end
end
