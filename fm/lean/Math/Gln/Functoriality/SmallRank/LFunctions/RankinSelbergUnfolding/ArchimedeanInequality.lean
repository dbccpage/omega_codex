import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.ModerateGrowthHeight
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.WeightedSeminorms
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.HeightIntegrability
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EntireIntegral
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RapidDecay
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2 ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.Ker
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
def rr (s : IdeleGroup₃ F) : ℝ := (∏ w, |(s.1.1 w : ℝ)|) * ∏ w, ‖(s.1.2 w : ℂ)‖ ^ 2
theorem ideleNorm_eq_archNorm_mul_finiteNorm (s : IdeleGroup₃ F) : abI s = rr s * abF s.2 := ideleNorm_eq_prod s
theorem pR (s : IdeleGroup₃ F) (w) : 0 < |(s.1.1 w : ℝ)| := abs_pos.2 (s.1.1 w).ne_zero
theorem norm_complexComponent_pos₂ (s : IdeleGroup₃ F) (w) : 0 < ‖(s.1.2 w : ℂ)‖ := norm_pos_iff.2 (s.1.2 w).ne_zero
theorem ideleArchNorm_pos (s : IdeleGroup₃ F) : 0 < rr s :=
  mul_pos (Finset.prod_pos fun w _ => pR s w) (Finset.prod_pos fun w _ => pow_pos (norm_complexComponent_pos₂ s w) 2)
theorem ideleArchNorm_inv (s : IdeleGroup₃ F) : rr s⁻¹ = (rr s)⁻¹ := by
  simp only [rr, Prod.fst_inv, Prod.snd_inv, Pi.inv_apply, Units.val_inv_eq_inv_val, abs_inv, norm_inv, inv_pow,
    Finset.prod_inv_distrib, mul_inv]
theorem nR (s : IdeleGroup₃ F) (w) : |(s.1.1 w : ℝ)| ≤ ‖(ideleToAdele s).1‖ :=
  (norm_le_pi_norm (ideleToAdele s).1.1 w).trans (norm_fst_le (ideleToAdele s).1)
theorem nC (s : IdeleGroup₃ F) (w) : ‖(s.1.2 w : ℂ)‖ ≤ ‖(ideleToAdele s).1‖ :=
  (norm_le_pi_norm (ideleToAdele s).1.2 w).trans (norm_snd_le (ideleToAdele s).1)
theorem ideleArchNorm_le_pow_degree {s : IdeleGroup₃ F} {P : ℝ} (P1 : 1 ≤ P) (h : ‖(ideleToAdele s).1‖ ≤ P) : rr s ≤ P ^ dK F := by
  have P0 : 0 ≤ P := by linarith
  calc rr s ≤ (∏ w : RP F, P) * ∏ w : CP F, P ^ 2 := by
        refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ => (pR s w).le) fun w _ => (nR s w).trans h)
          (Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ =>
            pow_le_pow_left₀ (norm_nonneg _) ((nC s w).trans h) 2) (Finset.prod_nonneg fun w _ => by positivity)
          (Finset.prod_nonneg fun w _ => P0)
    _ = _ := by simp [dK, pow_add, pow_mul, mul_comm]
theorem ideleArchNorm_mul_norm_inv_le {s : IdeleGroup₃ F} {P : ℝ} (P1 : 1 ≤ P) (h : ‖(ideleToAdele s).1‖ ≤ P) : rr s * ‖(ideleToAdele s⁻¹).1‖ ≤ P ^ dK F := by
  have P0 : 0 ≤ P := by linarith
  have r0 := ideleArchNorm_pos s
  have cR : ∀ (T : Finset (RP F)), ∏ w ∈ T, |(s.1.1 w : ℝ)| ≤ P ^ Fintype.card (RP F) := fun T =>
    (Finset.prod_le_prod₀ (fun w _ => (pR s w).le) fun w _ => (nR s w).trans h).trans (by
      rw [Finset.prod_const]; exact pow_le_pow_right₀ P1 (Finset.card_le_univ _))
  have cC : ∀ (T : Finset (CP F)), ∏ w ∈ T, ‖(s.1.2 w : ℂ)‖ ^ 2 ≤ (P ^ 2) ^ Fintype.card (CP F) := fun T =>
    (Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => pow_le_pow_left₀ (norm_nonneg _) ((nC s w).trans h) 2).trans (by
      rw [Finset.prod_const]; exact pow_le_pow_right₀ (one_le_pow₀ P1) (Finset.card_le_univ _))
  have eD : P ^ dK F = P ^ Fintype.card (RP F) * (P ^ 2) ^ Fintype.card (CP F) := by rw [dK, pow_add, pow_mul]
  rw [mul_comm, ← le_div_iff₀ r0, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_)
  · rw [le_div_iff₀ r0]
    have e : ‖(ideleToAdele s⁻¹).1.1 w‖ = |(s.1.1 w : ℝ)|⁻¹ := by
      show ‖(((s⁻¹).1.1 w : ℝˣ) : ℝ)‖ = _
      simp [Units.val_inv_eq_inv_val]
    have q := pR s w
    rw [e, rr, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w), eD]
    calc _ = (∏ w' ∈ Finset.univ.erase w, |(s.1.1 w' : ℝ)|) * ∏ w, ‖(s.1.2 w : ℂ)‖ ^ 2 := by field_simp
      _ ≤ _ := mul_le_mul (cR _) (cC _) (Finset.prod_nonneg fun w _ => by positivity) (by positivity)
  · rw [le_div_iff₀ r0]
    have e : ‖(ideleToAdele s⁻¹).1.2 w‖ = ‖(s.1.2 w : ℂ)‖⁻¹ := by
      show ‖(((s⁻¹).1.2 w : ℂˣ) : ℂ)‖ = _
      simp [Units.val_inv_eq_inv_val]
    have q := norm_complexComponent_pos₂ s w
    have hw := (nC s w).trans h
    have P2 : ∏ w' ∈ Finset.univ.erase w, ‖(s.1.2 w' : ℂ)‖ ^ 2 ≤ (P ^ 2) ^ (Fintype.card (CP F) - 1) := by
      refine (Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => pow_le_pow_left₀ (norm_nonneg _) ((nC s w).trans h) 2).trans ?_
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
    have c1 : 1 ≤ Fintype.card (CP F) := Fintype.card_pos_iff.2 ⟨w⟩
    have e3 : (P ^ 2) ^ Fintype.card (CP F) = (P ^ 2) ^ (Fintype.card (CP F) - 1) * P ^ 2 := by
      rw [← pow_succ]; congr 1; omega
    rw [e, rr, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w), eD, e3]
    calc _ = (∏ w' : RP F, |(s.1.1 w' : ℝ)|) * (‖(s.1.2 w : ℂ)‖ * ∏ w' ∈ Finset.univ.erase w, ‖(s.1.2 w' : ℂ)‖ ^ 2) := by
          field_simp
      _ ≤ P ^ Fintype.card (RP F) * (P * (P ^ 2) ^ (Fintype.card (CP F) - 1)) := by
          refine mul_le_mul (by simpa using cR Finset.univ) (mul_le_mul hw P2 (Finset.prod_nonneg fun w _ => by positivity) P0)
            (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun w _ => by positivity)) (by positivity)
      _ ≤ P ^ Fintype.card (RP F) * ((P ^ 2) ^ (Fintype.card (CP F) - 1) * P ^ 2) := by
          have : P ≤ P ^ 2 := by nlinarith
          have h2 : (0 : ℝ) ≤ (P ^ 2) ^ (Fintype.card (CP F) - 1) := by positivity
          have h3 : (0 : ℝ) ≤ P ^ Fintype.card (RP F) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h3 h2)]
theorem norm_le_simpleRootProduct (τ : Fin n → IdeleGroup₃ F) (i : Fin n) : ‖(ideleToAdele (τ i)).1‖ ≤ SimpleRootProduct₂ τ := by
  set f : ℕ → ℝ := fun i => if h : i < n then ‖(ideleToAdele (τ ⟨i, h⟩)).1‖ else 1 with hf
  set g : ℕ → ℝ := fun i => if h : i < n then 1 + ‖(ideleToAdele (be τ ⟨i, h⟩)).1‖ else 1 with hg
  have g1 : ∀ i, 1 ≤ g i := fun i => by
    simp only [hg]; split_ifs
    · linarith [norm_nonneg (ideleToAdele (be τ ⟨i, ‹_›⟩)).1]
    · exact le_rfl
  have main : ∀ k i, i + k = n → f i ≤ ∏ j ∈ Finset.Ico i n, g j := by
    intro k
    induction k with
    | zero => intro i e; simp [hf, show ¬ i < n by omega, show n ≤ i by omega]
    | succ k ih =>
      intro i e
      have hi : i < n := by omega
      rw [Finset.prod_eq_prod_Ico_succ_bot hi]
      have p := ih (i + 1) (by omega)
      have f0 : 0 ≤ f (i + 1) := by
        simp only [hf]; split_ifs
        · exact norm_nonneg _
        · exact zero_le_one
      have st : f i ≤ g i * f (i + 1) := by
        simp only [hf, hg, dif_pos hi]
        by_cases h : i + 1 < n
        · have e1 : ideleToAdele (τ ⟨i, hi⟩) = ideleToAdele (be τ ⟨i, hi⟩) * ideleToAdele (τ ⟨i + 1, h⟩) := by
            rw [← map_mul, be, dif_pos h]; congr 1; group
          rw [dif_pos h, e1]
          refine (norm_mul_le (ideleToAdele (be τ ⟨i, hi⟩)).1 _).trans ?_
          gcongr
          linarith
        · have e1 : be τ ⟨i, hi⟩ = τ ⟨i, hi⟩ := by rw [be, dif_neg h]
          rw [dif_neg h, e1, mul_one]; linarith
      exact st.trans (mul_le_mul_of_nonneg_left p (by linarith [g1 i]))
  have h1 := main (n - i.val) i.val (by have := i.2; omega)
  have e0 : f i.val = ‖(ideleToAdele (τ i)).1‖ := by simp [hf]
  have e1 : SimpleRootProduct₂ τ = ∏ j ∈ Finset.range n, g j := by
    rw [SimpleRootProduct₂, Finset.prod_range]
    exact Finset.prod_congr rfl fun j _ => by simp [hg]
  rw [e0] at h1
  rw [e1, Finset.range_eq_Ico]
  refine h1.trans ?_
  rw [← Finset.prod_Ico_consecutive g (Nat.zero_le i.val) i.2.le]
  refine le_mul_of_one_le_left (Finset.prod_nonneg fun j _ => by linarith [g1 j]) (one_le_prod' _ _ fun j _ => g1 j)
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2 ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.Ker
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem ideleDiagonal_inv (τ : Fin n → IdeleGroup₃ F) : (dA τ)⁻¹ = dA fun i => (τ i)⁻¹ := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext (by
  rw [map_inv, toAdelicGL_diagonal, toAdelicGL_diagonal]; simp only [dU, inv_inv]; rfl))
theorem norm_arch_ideleDiagonal_le (τ : Fin n → IdeleGroup₃ F) {B : ℝ} (B0 : 0 ≤ B) (h : ∀ i, ‖(ideleToAdele (τ i)).1‖ ≤ B) : ‖rI (dA τ).1‖ ≤ B := by
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg B0).2 fun w => ?_) ((pi_norm_le_iff_of_nonneg B0).2 fun w => ?_)
  · have e : (rI (dA τ).1).1 w = Matrix.diagonal fun i => ((τ i).1.1 w : ℝ) := by
      show ((dA τ).1.1 w).val = _
      refine Matrix.ext fun a b => ?_
      show LocalHarmonicAnalysis.FlathNumberField.eR w ((dU τ).val a b) = _
      by_cases e : a = b
      · subst e; simp [dU, LocalHarmonicAnalysis.FlathNumberField.eR, ideleToAdele]
      · simp [dU, Matrix.diagonal_apply_ne _ e]
    rw [e, Matrix.linfty_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg B0).2 fun i => (nR (τ i) w).trans (h i)
  · have e : (rI (dA τ).1).2 w = Matrix.diagonal fun i => ((τ i).1.2 w : ℂ) := by
      show ((dA τ).1.2 w).val = _
      refine Matrix.ext fun a b => ?_
      show LocalHarmonicAnalysis.FlathNumberField.eC w ((dU τ).val a b) = _
      by_cases e : a = b
      · subst e; simp [dU, LocalHarmonicAnalysis.FlathNumberField.eC, ideleToAdele]
      · simp [dU, Matrix.diagonal_apply_ne _ e]
    rw [e, Matrix.linfty_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg B0).2 fun i => (nC (τ i) w).trans (h i)
theorem arch (R M : ℕ) {σ : ℝ} (hσ : ((dK F * R + M : ℕ) : ℝ) ≤ σ) : ∃ N : ℕ, ∀ τ : Fin n → IdeleGroup₃ F,
    (∏ i, max (rr (τ i)) (rr (τ i))⁻¹) ^ R * (∏ i, rr (τ i)) ^ σ * ht (dA τ).1 ^ M ≤ 3 ^ M * SimpleRootProduct₂ τ ^ N := by
  set D := dK F
  set t₁ := ⌈σ⌉₊
  set t₀ := ⌊σ⌋₊
  have σ0 : 0 ≤ σ := (Nat.cast_nonneg _).trans hσ
  have ht0 : D * R + M ≤ t₀ := Nat.le_floor hσ
  refine ⟨n * D * R + n * D * t₁ + M, fun τ => ?_⟩
  set P := SimpleRootProduct₂ τ
  have P1 : 1 ≤ P := one_le_simpleRootProduct τ
  have P0 : 0 < P := by linarith
  set mi : Fin n → ℝ := fun i => max 1 ‖(ideleToAdele (τ i)⁻¹).1‖
  have m1 : ∀ i, 1 ≤ mi i := fun i => le_max_left _ _
  set A := ∏ i, mi i
  have A1 : 1 ≤ A := one_le_prod' _ _ fun i _ => m1 i
  have A0 : 0 < A := by linarith
  have mA : ∀ i, mi i ≤ A := fun i => le_prod' _ _ (fun i _ => m1 i) (Finset.mem_univ i)
  have r0 := fun i => ideleArchNorm_pos (τ i)
  have r1 : ∀ i, rr (τ i) ≤ P ^ D := fun i => ideleArchNorm_le_pow_degree P1 (norm_le_simpleRootProduct τ i)
  have r2 : ∀ i, (rr (τ i))⁻¹ ≤ mi i ^ D := fun i => by
    rw [← ideleArchNorm_inv]; exact ideleArchNorm_le_pow_degree (m1 i) (le_max_right _ _)
  have r3 : ∀ i, rr (τ i) * mi i ≤ P ^ D := fun i => by
    rcases le_total 1 ‖(ideleToAdele (τ i)⁻¹).1‖ with h | h
    · simp only [mi, max_eq_right h]; exact ideleArchNorm_mul_norm_inv_le P1 (norm_le_simpleRootProduct τ i)
    · simp only [mi, max_eq_left h, mul_one]; exact r1 i
  set x := ∏ i, rr (τ i)
  have x0 : 0 < x := Finset.prod_pos fun i _ => r0 i
  have xA : x * A ≤ (P ^ D) ^ n := by
    rw [← Finset.prod_mul_distrib]
    calc _ ≤ ∏ i : Fin n, P ^ D := Finset.prod_le_prod₀ (fun i _ => mul_nonneg (r0 i).le (by linarith [m1 i])) fun i _ => r3 i
      _ = _ := by simp
  have pd1 : 1 ≤ (P ^ D) ^ n := one_le_pow₀ (one_le_pow₀ P1)
  have hx : x ^ σ * A ^ t₀ ≤ ((P ^ D) ^ n) ^ t₁ := by
    have a1 : A ^ t₀ ≤ A ^ σ := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le A1 (Nat.floor_le σ0)
    calc x ^ σ * A ^ t₀ ≤ x ^ σ * A ^ σ := by gcongr
      _ = (x * A) ^ σ := (Real.mul_rpow x0.le A0.le).symm
      _ ≤ ((P ^ D) ^ n) ^ σ := Real.rpow_le_rpow (by positivity) xA σ0
      _ ≤ ((P ^ D) ^ n) ^ (t₁ : ℝ) := Real.rpow_le_rpow_of_exponent_le pd1 (Nat.le_ceil σ)
      _ = _ := Real.rpow_natCast _ _
  have hY : ∏ i, max (rr (τ i)) (rr (τ i))⁻¹ ≤ (P ^ n * A) ^ D := by
    calc _ ≤ ∏ i, (P * mi i) ^ D := Finset.prod_le_prod₀ (fun i _ => (zero_le_one.trans (one_le_max_inv (r0 i)))) fun i _ => max_le
          ((r1 i).trans (pow_le_pow_left₀ P0.le (le_mul_of_one_le_right P0.le (m1 i)) D))
          ((r2 i).trans (pow_le_pow_left₀ (by linarith [m1 i]) (le_mul_of_one_le_left (by linarith [m1 i]) P1) D))
      _ = _ := by
          rw [Finset.prod_pow, Finset.prod_mul_distrib]; simp [A]
  have hH : ht (dA τ).1 ≤ 3 * P * A := by
    have h1 : ‖rI (dA τ).1‖ ≤ P := norm_arch_ideleDiagonal_le τ P0.le (norm_le_simpleRootProduct τ)
    have h2 : ‖rI (dA τ).1⁻¹‖ ≤ A := by
      have : (dA τ).1⁻¹ = (dA fun i => (τ i)⁻¹).1 := by rw [← ideleDiagonal_inv]; rfl
      rw [this]
      exact norm_arch_ideleDiagonal_le _ A0.le fun i => (le_max_right _ _).trans (mA i)
    unfold ht
    nlinarith [mul_le_mul P1 A1 zero_le_one P0.le]
  have ht1 := ht_pos (dA τ).1
  have yn : 0 ≤ ∏ i, max (rr (τ i)) (rr (τ i))⁻¹ := Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_max_inv (r0 i))
  have xs : 0 ≤ x ^ σ := Real.rpow_nonneg x0.le _
  have At : 0 < A ^ t₀ := by positivity
  refine le_of_mul_le_mul_right ?_ At
  calc _ = (∏ i, max (rr (τ i)) (rr (τ i))⁻¹) ^ R * (x ^ σ * A ^ t₀) * ht (dA τ).1 ^ M := by ring
    _ ≤ ((P ^ n * A) ^ D) ^ R * ((P ^ D) ^ n) ^ t₁ * (3 * P * A) ^ M := by gcongr
    _ = 3 ^ M * P ^ (n * D * R + n * D * t₁ + M) * A ^ (D * R + M) := by
        simp only [mul_pow, ← pow_mul, pow_add]; ring_nf
    _ ≤ _ := by
        have : A ^ (D * R + M) ≤ A ^ t₀ := pow_le_pow_right₀ A1 ht0
        gcongr
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2 ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.Ker
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
variable (F n) in
def CompactRightFactors : Set (G F n) := (_root_.RankinSelbergTheory.ArchimedeanIwasawa.ArchimedeanMaximalCompact₂ F n)⁻¹ ×ˢ (AutomorphicRepresentationsGL.Loc.Kf F (Fin n) : Set (GF F n))
theorem isCompact_Sn : IsCompact (CompactRightFactors F n) := _root_.RankinSelbergTheory.ArchimedeanIwasawa.isCompact_archimedeanMaximalCompact.inv.prod AutomorphicRepresentationsGL.Loc.Kf_compact
section
variable {d : ArchimedeanGL₃ F n} (hd : _root_.RankinSelbergTheory.ArchimedeanIwasawa.IsDiagonalElement₃ d) (hd' : _root_.RankinSelbergTheory.ArchimedeanIwasawa.IsDiagonalElement₃ d⁻¹)
include hd hd'
theorem diag_mul_inv_diag_real (w) (i : Fin n) : (d.1 w).val i i * (d⁻¹.1 w).val i i = 1 := by
  have := congrArg (fun x : GL (Fin n) ℝ => x.val i i) (show d.1 w * d⁻¹.1 w = 1 by
    show (d * d⁻¹).1 w = 1
    rw [mul_inv_cancel]; rfl)
  simp only [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply_eq] at this
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)] at this
  · exact this
  · have : (d.1 w).val i j = 0 := congrFun (congrArg Prod.fst (hd i j hj.symm)) w
    rw [this, zero_mul]
theorem dC (w) (i : Fin n) : (d.2 w).val i i * (d⁻¹.2 w).val i i = 1 := by
  have := congrArg (fun x : GL (Fin n) ℂ => x.val i i) (show d.2 w * d⁻¹.2 w = 1 by
    show (d * d⁻¹).2 w = 1
    rw [mul_inv_cancel]; rfl)
  simp only [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply_eq] at this
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)] at this
  · exact this
  · have : (d.2 w).val i j = 0 := congrFun (congrArg Prod.snd (hd i j hj.symm)) w
    rw [this, zero_mul]
def tau (a : Eu.IwasawaCellIndex F n) (i : Fin n) : IdeleGroup₃ F :=
  ((fun w => ⟨(d.1 w).val i i, (d⁻¹.1 w).val i i, diag_mul_inv_diag_real hd hd' w i, by rw [mul_comm, diag_mul_inv_diag_real hd hd']⟩,
    fun w => ⟨(d.2 w).val i i, (d⁻¹.2 w).val i i, dC hd hd' w i, by rw [mul_comm, dC hd hd']⟩), tF a i)
theorem dA_tau_eq (a : Eu.IwasawaCellIndex F n) : dA (tau hd hd' a) = (d, Eu.tA a) := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext (Matrix.ext fun i j => by
  rw [toAdelicGL_diagonal]
  show Matrix.diagonal _ i j = adelicMatrixHom₂ (d, Eu.tA a) i j
  by_cases e : i = j
  · subst e; rw [Matrix.diagonal_apply_eq]; rfl
  · rw [Matrix.diagonal_apply_ne _ e]
    refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_
    · exact (congrFun (congrArg Prod.fst (hd i j e)) w).symm
    · exact (congrFun (congrArg Prod.snd (hd i j e)) w).symm
    · exact (tA_apply_of_ne a e).symm))
end
theorem dec (x : ArchimedeanGL₃ F n) (a : Eu.IwasawaCellIndex F n) {k : GF F n} (hk : k ∈ AutomorphicRepresentationsGL.Loc.Kf F (Fin n)) : ∃ (u c : G F n) (τ : Fin n → IdeleGroup₃ F),
    SymplecticTransfer.UniT (jG u) ∧ c ∈ CompactRightFactors F n ∧ (x, Eu.tA a * k) = u * dA τ * c ∧ ∀ i, (τ i).2 = tF a i := by
  obtain ⟨κ, hκ, u₁, d, hu, hd, hd', e⟩ := _root_.RankinSelbergTheory.ArchimedeanIwasawa.exists_mul_compact_eq_unipotent_mul_diagonal x
  refine ⟨(u₁, 1), (κ⁻¹, k), tau hd hd' a, Eu.uniT_jG_iff_mem_UA.2 (Eu.mem_UA_iff.2 ⟨hu, ?_⟩), ⟨by simpa using hκ, hk⟩, ?_, fun i => rfl⟩
  · intro i j _; rfl
  · rw [dA_tau_eq]
    refine Prod.ext ?_ ?_
    · show x = u₁ * d * κ⁻¹
      rw [← e]; group
    · show Eu.tA a * k = 1 * Eu.tA a * k
      rw [one_mul]
def UnipotentHeightIntegral (l : Measure (ArchUnipotent F n)) (M : ℕ) (x : ArchimedeanGL₃ F n) : ℝ≥0∞ := ∫⁻ u, ENNReal.ofReal (ht (u.1 * x) ^ M)⁻¹ ∂l
theorem Ex_low (l : Measure (ArchUnipotent F n)) [l.IsHaarMeasure] (M : ℕ) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ (x : ArchimedeanGL₃ F n) (u₁ d : ArchimedeanGL₃ F n) (κ : ArchimedeanGL₃ F n), IsArchimedeanUnitriangular u₁ →
    κ ∈ (_root_.RankinSelbergTheory.ArchimedeanIwasawa.ArchimedeanMaximalCompact₂ F n)⁻¹ → x = u₁ * d * κ → ENNReal.ofReal (ht d ^ M)⁻¹ ≤ c * UnipotentHeightIntegral l M x := by
  have := RankinSelbergTheory.L1.archimedeanUnipotent_haar_isMulRightInvariant (K := F) (n := n) l
  obtain ⟨C, hC⟩ := (_root_.RankinSelbergTheory.ArchimedeanIwasawa.isCompact_archimedeanMaximalCompact (K := F) (n := n)).inv.image ht_cont |>.bddAbove
  set C' := max C 1
  have C1 : 1 ≤ C' := le_max_right _ _
  obtain ⟨s, s1, so, sf⟩ := l.exists_isOpen_measure_lt_top (1 : ArchUnipotent F n)
  set S : Set (ArchUnipotent F n) := s ∩ {u | ht u.1 < ht (1 : ArchimedeanGL₃ F n) + 1}
  have So : IsOpen S := so.inter (isOpen_lt (ht_cont.comp continuous_subtype_val) continuous_const)
  have Sm : (1 : ArchUnipotent F n) ∈ S := ⟨s1, by simp⟩
  have p0 : l S ≠ 0 := (So.measure_pos l ⟨1, Sm⟩).ne'
  have pf : l S ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt sf).ne
  set H := ht (1 : ArchimedeanGL₃ F n) + 1
  have H0 : 0 < H := by have := ht_pos (1 : ArchimedeanGL₃ F n); positivity
  refine ⟨(l S)⁻¹ * ENNReal.ofReal ((H * C') ^ M), ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 p0) ENNReal.ofReal_ne_top, fun x u₁ d κ hu hκ e => ?_⟩
  set v : ArchUnipotent F n := ⟨u₁, RankinSelbergTheory.L1.mem_archimedeanUnipotent_iff.2 hu⟩
  have e1 : UnipotentHeightIntegral l M x = ∫⁻ w : ArchUnipotent F n, ENNReal.ofReal (ht (w.1 * (d * κ)) ^ M)⁻¹ ∂l := by
    rw [UnipotentHeightIntegral, ← lintegral_mul_right_eq_self (μ := l) (fun w : ArchUnipotent F n => ENNReal.ofReal (ht (w.1 * (d * κ)) ^ M)⁻¹) v]
    refine lintegral_congr fun u => ?_
    simp only [Subgroup.coe_mul, v, e, mul_assoc]
  have hb : ht κ ≤ C' := (hC ⟨κ, hκ, rfl⟩).trans (le_max_left _ _)
  have d0 := ht_pos d
  have k1 : ∀ w ∈ S, ENNReal.ofReal (((H * C') ^ M)⁻¹ * (ht d ^ M)⁻¹) ≤ ENNReal.ofReal (ht (w.1 * (d * κ)) ^ M)⁻¹ := fun w hw => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_inv, ← mul_pow]
    refine inv_anti₀ (pow_pos (ht_pos _) M) (pow_le_pow_left₀ (ht_pos _).le ?_ M)
    calc ht (w.1 * (d * κ)) ≤ ht w.1 * (ht d * ht κ) :=
          (ht_mul _ _).trans (mul_le_mul_of_nonneg_left (ht_mul _ _) (ht_pos _).le)
      _ ≤ H * (ht d * C') := by
          have h5 : ht w.1 < H := hw.2
          have h6 := ht_pos κ
          gcongr
      _ = _ := by ring
  have k2 : l S * ENNReal.ofReal (((H * C') ^ M)⁻¹ * (ht d ^ M)⁻¹) ≤ UnipotentHeightIntegral l M x := by
    rw [e1]
    calc _ = ∫⁻ w in S, ENNReal.ofReal (((H * C') ^ M)⁻¹ * (ht d ^ M)⁻¹) ∂l := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ w in S, ENNReal.ofReal (ht (w.1 * (d * κ)) ^ M)⁻¹ ∂l :=
          setLIntegral_mono' So.measurableSet k1
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have HC : 0 < (H * C') ^ M := by positivity
  calc ENNReal.ofReal (ht d ^ M)⁻¹ = ENNReal.ofReal ((H * C') ^ M) * ENNReal.ofReal (((H * C') ^ M)⁻¹ * (ht d ^ M)⁻¹) := by
        rw [← ENNReal.ofReal_mul HC.le, ← mul_assoc, mul_inv_cancel₀ HC.ne', one_mul]
    _ = (l S)⁻¹ * ENNReal.ofReal ((H * C') ^ M) * (l S * ENNReal.ofReal (((H * C') ^ M)⁻¹ * (ht d ^ M)⁻¹)) := by
        have : (l S)⁻¹ * ENNReal.ofReal ((H * C') ^ M) * (l S * ENNReal.ofReal (((H * C') ^ M)⁻¹ * (ht d ^ M)⁻¹)) =
            ((l S)⁻¹ * l S) * (ENNReal.ofReal ((H * C') ^ M) * ENNReal.ofReal (((H * C') ^ M)⁻¹ * (ht d ^ M)⁻¹)) := by ring
        rw [this, ENNReal.inv_mul_cancel p0 pf, one_mul]
    _ ≤ _ := by gcongr
def Lam (φ : G F n → ℂ) (g : G F n) : ℝ≥0∞ := ⨆ u : {u : G F n // SymplecticTransfer.UniT (jG u)}, ‖φ (u.1 * g)‖ₑ
theorem Lam_meas {φ : G F n → ℂ} (h : Continuous φ) : Measurable (Lam φ) :=
  (lowerSemicontinuous_iSup fun u => (continuous_enorm.comp (h.comp (continuous_const.mul continuous_id))).lowerSemicontinuous).measurable
theorem Lam_N (φ : G F n → ℂ) : IsAdelicUnipotentInvariant (Lam φ) := fun v hv g => by
  have mulU : ∀ {a b : G F n}, SymplecticTransfer.UniT (jG a) → SymplecticTransfer.UniT (jG b) → SymplecticTransfer.UniT (jG (a * b)) := fun a b =>
    Eu.uniT_jG_iff_mem_UA.2 (mul_mem (Eu.uniT_jG_iff_mem_UA.1 a) (Eu.uniT_jG_iff_mem_UA.1 b))
  have invU : ∀ {a : G F n}, SymplecticTransfer.UniT (jG a) → SymplecticTransfer.UniT (jG a⁻¹) := fun a => Eu.uniT_jG_iff_mem_UA.2 (inv_mem (Eu.uniT_jG_iff_mem_UA.1 a))
  refine le_antisymm (iSup_le fun u => ?_) (iSup_le fun u => ?_)
  · rw [← mul_assoc]; exact le_iSup (fun u : {u : G F n // SymplecticTransfer.UniT (jG u)} => ‖φ (u.1 * g)‖ₑ) ⟨u.1 * v, mulU u.2 hv⟩
  · refine le_trans (le_of_eq ?_) (le_iSup (fun u : {u : G F n // SymplecticTransfer.UniT (jG u)} => ‖φ (u.1 * (v * g))‖ₑ) ⟨u.1 * v⁻¹, mulU u.2 (invU hv)⟩)
    simp [mul_assoc]
theorem le_Lam (φ : G F n → ℂ) (g) : ‖φ g‖ₑ ≤ Lam φ g := by
  refine le_trans (le_of_eq ?_) (le_iSup (fun u : {u : G F n // SymplecticTransfer.UniT (jG u)} => ‖φ (u.1 * g)‖ₑ) ⟨1, ?_⟩)
  · simp
  · exact Eu.uniT_jG_iff_mem_UA.2 (one_mem _)
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2 ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.Ker
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem max_mul_inv_le_mul {x y : ℝ} (x0 : 0 < x) (y0 : 0 < y) : max (x * y) (x * y)⁻¹ ≤ max x x⁻¹ * max y y⁻¹ := by
  have a := one_le_max_inv x0
  have b := one_le_max_inv y0
  refine max_le ?_ ?_
  · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) y0.le (by linarith)
  · rw [mul_inv]; exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity) (by linarith)
theorem Yv_le_archimedean_mul_finite (τ : Fin n → IdeleGroup₃ F) :
    DiagonalHeight τ ≤ (∏ i, max (rr (τ i)) (rr (τ i))⁻¹) * ∏ i, max (abF (τ i).2) (abF (τ i).2)⁻¹ := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (one_le_max_inv (ideleNorm_pos₂ _))) fun i _ => ?_
  rw [ideleNorm_eq_archNorm_mul_finiteNorm]
  exact max_mul_inv_le_mul (ideleArchNorm_pos _) (finiteIdeleNorm_pos₂ _)
theorem real_bd {w Y Yr Yf x y hm CW CM Bb c₂ P t : ℝ} {N R : ℕ} (r : ℕ) (w0 : 0 ≤ w) (P0 : 0 < P) (hm0 : 0 < hm) (Y1 : 1 ≤ Y) (Yr1 : 1 ≤ Yr) (Yf1 : 1 ≤ Yf)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (CM0 : 0 ≤ CM) (Bb0 : 0 ≤ Bb) (c0 : 0 ≤ c₂) (hR : R = 2 * n * r) (hY : Y ≤ Yr * Yf)
    (hw : w * P ^ N ≤ CW) (ha : Yr ^ R * x * hm ≤ t * P ^ N) (t0 : 0 ≤ t) :
    w * (Bb * (CM * Y ^ (2 * n)) ^ r) * (x * y * c₂) ≤ (Bb * CM ^ r * c₂ * t * CW) * hm⁻¹ * (Yf ^ R * y) := by
  have e1 : (CM * Y ^ (2 * n)) ^ r = CM ^ r * Y ^ R := by rw [mul_pow, ← pow_mul, hR]
  have e2 : Y ^ R ≤ Yr ^ R * Yf ^ R := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hY R
  have p : 0 ≤ Bb * CM ^ r * c₂ := by positivity
  have q : 0 ≤ Yf ^ R * y := by positivity
  have k : w * (Yr ^ R * x) ≤ t * CW * hm⁻¹ := by
    have a : (Yr ^ R * x) ≤ t * P ^ N * hm⁻¹ := by rwa [le_mul_inv_iff₀ hm0]
    calc w * (Yr ^ R * x) ≤ w * (t * P ^ N * hm⁻¹) := by gcongr
      _ = t * (w * P ^ N) * hm⁻¹ := by ring
      _ ≤ _ := by gcongr
  rw [e1]
  calc _ ≤ w * (Bb * (CM ^ r * (Yr ^ R * Yf ^ R))) * (x * y * c₂) := by gcongr
    _ = (Bb * CM ^ r * c₂) * (w * (Yr ^ R * x)) * (Yf ^ R * y) := by ring
    _ ≤ (Bb * CM ^ r * c₂) * (t * CW * hm⁻¹) * (Yf ^ R * y) := by gcongr
    _ = _ := by ring
theorem pointwise_whittaker_bound {W : G F n → ℂ} (hW : ∀ u, SymplecticTransfer.UniT (jG u) → ∀ g, ‖W (u * g)‖ = ‖W g‖)
    {φ' : G F n → ℂ} {B CW CM c₂ σ : ℝ} {r N M R : ℕ} (hR : R = 2 * n * r) (hσ : 0 ≤ σ) (hG : HasModerateGrowth₃ r B φ') (CM0 : 0 ≤ CM) (c0 : 0 ≤ c₂)
    (h1 : ∀ (τ : Fin n → IdeleGroup₃ F) c, c ∈ CompactRightFactors F n → ‖W (dA τ * c)‖ * SimpleRootProduct₂ τ ^ N ≤ CW)
    (h2 : ∀ τ : Fin n → IdeleGroup₃ F, (∏ i, max (rr (τ i)) (rr (τ i))⁻¹) ^ R * (∏ i, rr (τ i)) ^ σ * ht (dA τ).1 ^ M ≤ 3 ^ M * SimpleRootProduct₂ τ ^ N)
    (h3 : ∀ (u : G F n) (τ : Fin n → IdeleGroup₃ F) c, SymplecticTransfer.UniT (jG u) → c ∈ CompactRightFactors F n → MM (u * dA τ * c) ≤ CM * DiagonalHeight τ ^ (2 * n))
    (h4 : ∀ c ∈ CompactRightFactors F n, ad c ^ σ ≤ c₂) (u : G F n) (τ : Fin n → IdeleGroup₃ F) (c) (hu : SymplecticTransfer.UniT (jG u)) (hc : c ∈ CompactRightFactors F n) :
    ‖W (u * dA τ * c)‖ₑ * Lam φ' (u * dA τ * c) * ENNReal.ofReal (ad (u * dA τ * c) ^ σ) ≤
      ENNReal.ofReal ((|B| * CM ^ r * c₂ * 3 ^ M * CW) * (ht (dA τ).1 ^ M)⁻¹ *
        ((∏ i, max (abF (τ i).2) (abF (τ i).2)⁻¹) ^ R * (∏ i, abF (τ i).2) ^ σ)) := by
  set g := u * dA τ * c with hg
  have Wn : ‖W g‖ = ‖W (dA τ * c)‖ := by
    rw [hg, mul_assoc, hW u hu]
  have hL : Lam φ' g ≤ ENNReal.ofReal (|B| * (CM * DiagonalHeight τ ^ (2 * n)) ^ r) := iSup_le fun v => by
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have hv : SymplecticTransfer.UniT (jG (v.1 * u)) := Eu.uniT_jG_iff_mem_UA.2 (mul_mem (Eu.uniT_jG_iff_mem_UA.1 v.2) (Eu.uniT_jG_iff_mem_UA.1 hu))
    have e : v.1 * g = v.1 * u * dA τ * c := by rw [hg]; simp only [mul_assoc]
    have k := h3 _ τ c hv hc
    rw [← e] at k
    have k0 := zero_le_MM (v.1 * g)
    calc ‖φ' (v.1 * g)‖ ≤ B * MM (v.1 * g) ^ r := hG _
      _ ≤ |B| * MM (v.1 * g) ^ r := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  have a0 := ad_pos (dA τ)
  have ac := ad_pos c
  have ea : ad g = ad (dA τ) * ad c := by rw [hg, ad_mul, ad_N u hu]
  have eD : ad (dA τ) = (∏ i, rr (τ i)) * ∏ i, abF (τ i).2 := by
    rw [absDet_ideleDiagonal, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => ideleNorm_eq_archNorm_mul_finiteNorm _
  have x0 : 0 ≤ ∏ i, rr (τ i) := Finset.prod_nonneg fun i _ => (ideleArchNorm_pos _).le
  have y0 : 0 ≤ ∏ i, abF (τ i).2 := Finset.prod_nonneg fun i _ => (finiteIdeleNorm_pos₂ _).le
  have eS : ad g ^ σ ≤ (∏ i, rr (τ i)) ^ σ * (∏ i, abF (τ i).2) ^ σ * c₂ := by
    rw [ea, Real.mul_rpow a0.le ac.le, eD, Real.mul_rpow x0 y0]
    have := h4 c hc
    gcongr
  have bd := real_bd (w := ‖W (dA τ * c)‖) (Y := DiagonalHeight τ) (Yr := ∏ i, max (rr (τ i)) (rr (τ i))⁻¹)
    (Yf := ∏ i, max (abF (τ i).2) (abF (τ i).2)⁻¹) (x := (∏ i, rr (τ i)) ^ σ) (y := (∏ i, abF (τ i).2) ^ σ)
    (hm := ht (dA τ).1 ^ M) (CW := CW) (CM := CM) (Bb := |B|) (c₂ := c₂) (P := SimpleRootProduct₂ τ) (t := 3 ^ M) (N := N) (R := R) r
    (norm_nonneg _) (by linarith [one_le_simpleRootProduct τ]) (pow_pos (ht_pos _) M) (one_le_Yv τ) (one_le_prod' _ _ fun i _ => one_le_max_inv (ideleArchNorm_pos _))
    (one_le_prod' _ _ fun i _ => one_le_max_inv (finiteIdeleNorm_pos₂ _)) (Real.rpow_nonneg x0 _) (Real.rpow_nonneg y0 _) CM0 (abs_nonneg _) c0 hR
    (Yv_le_archimedean_mul_finite τ) (h1 τ c hc) (h2 τ) (by positivity)
  calc _ ≤ ENNReal.ofReal ‖W g‖ * ENNReal.ofReal (|B| * (CM * DiagonalHeight τ ^ (2 * n)) ^ r) *
        ENNReal.ofReal ((∏ i, rr (τ i)) ^ σ * (∏ i, abF (τ i).2) ^ σ * c₂) := by
        rw [ofReal_norm]
        gcongr
    _ = ENNReal.ofReal (‖W (dA τ * c)‖ * (|B| * (CM * DiagonalHeight τ ^ (2 * n)) ^ r) * ((∏ i, rr (τ i)) ^ σ * (∏ i, abF (τ i).2) ^ σ * c₂)) := by
        have := one_le_Yv τ
        rw [Wn, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (bd.trans_eq ?_)
        ring
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2 ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.Ker
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem vI_be_snd_eq_bf {τ : Fin n → IdeleGroup₃ F} {a : Eu.IwasawaCellIndex F n} (h : ∀ i, (τ i).2 = tF a i) (i : Fin n) : (ideleToAdele (be τ i)).2 = (bf a i).val := by
  show (be τ i).2.val = _
  rw [be, bf]
  split_ifs with e
  · show ((τ i).2 * ((τ ⟨i + 1, e⟩).2)⁻¹).val = _
    rw [h, h]
  · rw [h]
set_option synthInstance.maxHeartbeats 400000 in
theorem kf_prob : IsProbabilityMeasure (SymplecticTransfer.normalizedHaar (AutomorphicRepresentationsGL.Loc.Kf F (Fin n)) univ) := inferInstance
theorem gauge_abs (hn : 0 < n) (r : ℕ) : ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ {μ : Measure (G F n)} [μ.IsHaarMeasure] {DN}, IsRationalFundamentalDomain 0 μ DN →
    ∀ {Wf : G F n → ℂ} {φ' : G F n → ℂ} {B : ℝ}, Measurable Wf → (∀ u, SymplecticTransfer.UniT (jG u) → ∀ g, ‖Wf (u * g)‖ = ‖Wf g‖) →
    (∀ N : ℕ, ∃ CW ≥ (0 : ℝ), ∀ (τ : Fin n → IdeleGroup₃ F) c, c ∈ CompactRightFactors F n → ‖Wf (dA τ * c)‖ * SimpleRootProduct₂ τ ^ N ≤ CW) →
    (∃ L : ℕ, 0 < L ∧ ∀ (τ : Fin n → IdeleGroup₃ F) c, c ∈ CompactRightFactors F n → Wf (dA τ * c) ≠ 0 → ∀ i, (L : FiniteAdeles₄ F) * (ideleToAdele (be τ i)).2 ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) →
    Au φ' → HasModerateGrowth₃ r B φ' → ∫⁻ g in DN, ‖Wf g‖ₑ * Lam φ' g * ENNReal.ofReal (ad g ^ σ) ∂μ ≠ ⊤ := by
  obtain ⟨⟨ν, hν⟩, -⟩ := RankinSelbergTheory.L1.sec F n
  obtain ⟨hs, μi, lI, hμi, hlI, hsec⟩ := id hν
  obtain ⟨M, hM⟩ := htInt F n μi hμi
  set R := 2 * n * r with hR
  refine ⟨max ((dK F * R + M : ℕ) : ℝ) ((R : ℝ) + n + 2), fun σ hσ μ _ DN hD Wf φ' B mW wN HW HL a' hG => ?_⟩
  have hμ : μ.IsHaarMeasure := inferInstance
  have : NeZero n := ⟨hn.ne'⟩
  have σ1 := (le_max_left _ _).trans hσ
  have σ2 := (le_max_right _ _).trans hσ
  have σ0 : 0 ≤ σ := (Nat.cast_nonneg _).trans σ1
  obtain ⟨N, hN⟩ := arch (F := F) (n := n) R M σ1
  obtain ⟨CW, CW0, h1⟩ := HW N
  obtain ⟨L, L0, hlev⟩ := HL
  obtain ⟨CM, CM0, h3⟩ := MM_le_mul_Yv_pow hn (isCompact_Sn (F := F) (n := n))
  obtain ⟨cE, cE1, hE⟩ := Ex_low lI M
  obtain ⟨Q, Q1, hQ⟩ := fin_sum (F := F) (n := n) L0 R σ2
  have cad : Continuous fun g : G F n => ad g ^ σ := ad_cont.rpow_const fun g => .inr σ0
  obtain ⟨c₁, hc₁⟩ := ((isCompact_Sn (F := F) (n := n)).image cad).bddAbove
  set c₂ := max c₁ 0
  have c0 : 0 ≤ c₂ := le_max_right _ _
  have h4 : ∀ c ∈ CompactRightFactors F n, ad c ^ σ ≤ c₂ := fun c hc => (hc₁ ⟨c, hc, rfl⟩).trans (le_max_left _ _)
  have pt := pointwise_whittaker_bound wN hR σ0 hG CM0.le c0 h1 hN h3 h4
  set K₀ := |B| * CM ^ r * c₂ * 3 ^ M * CW
  have K00 : 0 ≤ K₀ := by positivity
  set Fg : G F n → ℝ≥0∞ := fun g => ‖Wf g‖ₑ * Lam φ' g * ENNReal.ofReal (ad g ^ σ) with eF
  have mF : Measurable Fg := (mW.enorm.mul (Lam_meas a'.cont)).mul cad.measurable.ennreal_ofReal
  have nF : IsAdelicUnipotentInvariant Fg := fun u hu g => by
    simp only [eF]
    rw [Lam_N φ' u hu g, ad_N u hu g, ← ofReal_norm, ← ofReal_norm, wN u hu]
  have key : ∀ (x : ArchimedeanGL₃ F n) (a : Eu.IwasawaCellIndex F n) (k : GF F n), k ∈ AutomorphicRepresentationsGL.Loc.Kf F (Fin n) →
      Eu.dA a * Fg (x, Eu.tA a * k) ≤ ENNReal.ofReal K₀ * (cE * UnipotentHeightIntegral lI M x) * Q a := fun x a k hk => by
    obtain ⟨u, c, τ, hu, hc, e, hτ⟩ := dec x a hk
    rw [e]
    by_cases lv : ∀ i, (L : FiniteAdeles₄ F) * (bf a i).val ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F
    · have p₁ := pt u τ c hu hc
      simp only [hτ] at p₁
      have hx : x = u.1 * (dA τ).1 * c.1 := congrArg Prod.fst e
      have p₂ := hE x u.1 (dA τ).1 c.1 (RankinSelbergTheory.IntegralFactorisation.inN_fst_of_uniT_jG hu) hc.1 hx
      have p₃ := hQ a lv
      have hp : 0 ≤ (ht (dA τ).1 ^ M)⁻¹ := (inv_pos.2 (pow_pos (ht_pos _) M)).le
      calc Eu.dA a * Fg (u * dA τ * c) ≤ Eu.dA a * ENNReal.ofReal (K₀ * (ht (dA τ).1 ^ M)⁻¹ *
            ((∏ i, max (abF (tF a i)) (abF (tF a i))⁻¹) ^ R * (∏ i, abF (tF a i)) ^ σ)) := by gcongr
        _ = ENNReal.ofReal K₀ * ENNReal.ofReal (ht (dA τ).1 ^ M)⁻¹ * (Eu.dA a * ENNReal.ofReal
            ((∏ i, max (abF (tF a i)) (abF (tF a i))⁻¹) ^ R * (∏ i, abF (tF a i)) ^ σ)) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul K00]; ring
        _ ≤ _ := by
            gcongr
            exact p₃
    · have z : Wf (dA τ * c) = 0 := by
        by_contra h
        exact lv fun i => by
          have := hlev τ c hc h i
          rwa [vI_be_snd_eq_bf hτ] at this
      have z2 : Wf (u * dA τ * c) = 0 := by
        rw [← norm_eq_zero, mul_assoc, wN u hu, z, norm_zero]
      simp [eF, z2]
  obtain ⟨c, -, c1, H⟩ := Eu.mid F n μ DN ν hμ hD hν
  have := kf_prob (F := F) (n := n)
  rw [H Fg mF nF]
  set Sg := ∑' a, Q a
  have dAt : ∀ a : Eu.IwasawaCellIndex F n, Eu.dA a ≠ ⊤ := fun a => ENNReal.ofReal_ne_top
  have bound : ∀ x, ∑' a : Eu.IwasawaCellIndex F n, Eu.dA a * ∫⁻ k, Fg (x, Eu.tA a * k.1) ∂SymplecticTransfer.normalizedHaar (AutomorphicRepresentationsGL.Loc.Kf F (Fin n)) univ ≤
      (ENNReal.ofReal K₀ * cE * Sg) * UnipotentHeightIntegral lI M x := fun x => by
    have : (ENNReal.ofReal K₀ * cE * Sg) * UnipotentHeightIntegral lI M x = ∑' a, ENNReal.ofReal K₀ * (cE * UnipotentHeightIntegral lI M x) * Q a := by
      rw [ENNReal.tsum_mul_left]; ring
    rw [this]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [← lintegral_const_mul' _ _ (dAt a)]
    calc _ ≤ ∫⁻ k : AutomorphicRepresentationsGL.Loc.Kf F (Fin n), ENNReal.ofReal K₀ * (cE * UnipotentHeightIntegral lI M x) * Q a ∂SymplecticTransfer.normalizedHaar (AutomorphicRepresentationsGL.Loc.Kf F (Fin n)) univ :=
          lintegral_mono fun k => key x a k.1 k.2
      _ = _ := by simp
  refine ENNReal.mul_ne_top c1 (ne_top_of_le_ne_top ?_ (lintegral_mono bound))
  have mf : Measurable fun g : ArchimedeanGL₃ F n => ENNReal.ofReal (ht g ^ M)⁻¹ := ((ht_cont.pow M).inv₀ fun g => (pow_pos (ht_pos g) M).ne').measurable.ennreal_ofReal
  have e2 : ∫⁻ x, UnipotentHeightIntegral lI M x ∂ν = ∫⁻ g, ENNReal.ofReal (ht g ^ M)⁻¹ ∂μi := (hsec _ mf).symm
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top cE1) Q1), e2]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top cE1) Q1) hM.lintegral_lt_top.ne
theorem gauge (l : n < m) (b : Bool) (hn : 0 < n) (r : ℕ) : ∃ σ₀ : ℝ, ∀ σ, σ₀ ≤ σ → ∀ {μ : Measure (G F n)} [μ.IsHaarMeasure] {DN}, IsRationalFundamentalDomain 0 μ DN →
    ∀ {φ : G F m → ℂ} {φ' : G F n → ℂ} {B : ℝ}, IsSmoothBoundedCuspidal φ → Au φ' → HasModerateGrowth₃ r B φ' →
    ∫⁻ g in DN, ‖PartialWhittakerCoefficient (χb F b) 1 φ (em l.le g)‖ₑ * Lam φ' g * ENNReal.ofReal (ad g ^ σ) ∂μ ≠ ⊤ := by
  obtain ⟨σ₀, H⟩ := gauge_abs (F := F) hn r
  refine ⟨σ₀, fun σ hσ μ _ DN hD φ φ' B hφ a' hG => ?_⟩
  have hχ := ps_b (F := F) b
  have p := pa_of_au hφ.toAu
  have hA := mirabolicAutomorphic_whittaker_blockEmbedding hχ p hn l
  have hW : ∀ g, PartialWhittakerCoefficient (χb F b) 1 (fun x => PartialWhittakerCoefficient (χb F b) n φ (em l.le x)) g = PartialWhittakerCoefficient (χb F b) 1 φ (em l.le g) :=
    W_em hχ p l (n - 1) 0 (by omega)
  have mW : Continuous fun g => PartialWhittakerCoefficient (χb F b) 1 φ (em l.le g) := (W_cont hχ hφ.cont 1).comp (em_cont l.le)
  exact H σ hσ hD mW.measurable (fun u hu g => by simp only [← hW]; exact W_norm hχ hA hu g)
    (fun N => W_bd hn l b hφ isCompact_Sn N) (W_lev l b hφ isCompact_Sn) a' hG
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA mem_adelicColumnRadical)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
theorem uni_V (u : AdelicColumnRadical n F 1) : SymplecticTransfer.UniT (jG u.1.1) := Eu.col_one.1 (mem_adelicColumnRadical.1 u.2)
theorem enorm_partialWhittakerCoefficient_le_majorant {χ : AddChar (AdeleRingProduct F) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) {Φ φ' : G F n → ℂ} (h : ∀ g, ‖Φ g‖ ≤ ‖φ' g‖) (g : G F n) :
    ‖PartialWhittakerCoefficient χ 1 Φ g‖ₑ ≤ Lam φ' g := by
  have q := qV (F := F) (n := n) 1
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc _ ≤ ∫⁻ u in ColumnRadicalFundamentalDomain n F 1, Lam φ' g ∂νV n F 1 := lintegral_mono fun u => by
        rw [enorm_mul, show ‖conj (χ (sA u.1))‖ₑ = 1 by
          rw [← ofReal_norm, RCLike.norm_conj, hχ.nrm]; simp, mul_one]
        refine le_trans ?_ (le_iSup (fun v : {v : G F n // SymplecticTransfer.UniT (jG v)} => ‖φ' (v.1 * g)‖ₑ) ⟨u.1.1, uni_V u⟩)
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (h _)
    _ = _ := by
        rw [setLIntegral_const, q.2.2.1, mul_one]
theorem tendsto_WK_tr [NeZero n] {χ : AddChar (AdeleRingProduct F) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) {φ' : G F n → ℂ} (hc : Continuous φ') (g : G F n) :
    Tendsto (fun k : ℕ => PartialWhittakerCoefficient χ 1 (tr k φ') g) atTop (𝓝 (PartialWhittakerCoefficient χ 1 φ' g)) := by
  have q := qV (F := F) (n := n) 1
  have := q.1
  obtain ⟨C, hC, hE⟩ := q.2.2.2
  have cu : Continuous fun u : AdelicColumnRadical n F 1 => u.1.1 * g := (continuous_subtype_val.comp continuous_subtype_val).mul continuous_const
  have cx : Continuous fun u : AdelicColumnRadical n F 1 => conj (χ (sA u.1)) :=
    Complex.continuous_conj.comp (hχ.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val))
  refine tendsto_integral_of_dominated_convergence (fun u => ‖φ' (u.1.1 * g)‖) (fun k => ?_) ?_ (fun k => .of_forall fun u => ?_) (.of_forall fun u => ?_)
  · exact (((tr_cont k hc).comp cu).mul cx).aestronglyMeasurable
  · exact ((hc.comp cu).norm.continuousOn.integrableOn_compact hC).mono_set hE
  · rw [norm_mul, RCLike.norm_conj, hχ.nrm, mul_one]; exact tr_norm k φ' _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tr_lim φ' (u.1.1 * g)] with k hk
    rw [hk]
theorem isUnfoldable_of_decay (hD : Decay) {n : ℕ} (m : ℕ) (b : Bool) {φ' : G F n → ℂ} {r : ℕ} {B : ℝ} (hn : 0 < n) (a' : Au φ') (hG : HasModerateGrowth₃ r B φ') :
    IsUnfoldable m b φ' := by
  intro l μ D DN hμ h1 hN φ hφ
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨DP, hP⟩ := L2.exists_FD (n - 1) μ
  obtain ⟨x₀, hx⟩ := unfoldingFirstStep_of_decay hD F n m l b μ D DP r hn hμ h1 hP
  obtain ⟨y₀, hy⟩ := chainK (F := F) hD l b hn r
  obtain ⟨σ₀, hσ⟩ := gauge (F := F) l b hn r
  refine ⟨max x₀ (max (y₀ / 2 + ((m : ℝ) - n) / 2) (σ₀ + ((m : ℝ) - n) / 2)), fun s hs => ?_⟩
  obtain ⟨-, -, u3⟩ := hx φ φ' B hφ a' hG
  obtain ⟨u3, u4⟩ := u3 s ((le_max_left _ _).trans_lt hs)
  set z := s - ((m : ℂ) - n) / 2 with hz
  have zre : z.re = s.re - ((m : ℝ) - n) / 2 := by rw [hz]; simp
  have z1 : y₀ ≤ 2 * z.re := by
    have := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hs
    rw [zre]; linarith
  have z2 : σ₀ ≤ z.re := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hs
    rw [zre]; linarith
  have ck := fun k => hy h1 hP hN hφ a' hG z z1 k
  have gg := hσ z.re z2 hN hφ a' hG
  have hχ := ps_b (F := F) b
  have hχ' := ps_b (F := F) !b
  set Wf : G F n → ℂ := fun g => PartialWhittakerCoefficient (χb F b) 1 φ (em l.le g) with eWf
  have mW : Continuous Wf := (W_cont hχ hφ.cont 1).comp (em_cont l.le)
  have cad : Continuous fun g : G F n => (ad g : ℂ) ^ z := 
    (Complex.continuous_ofReal.comp ad_cont).cpow continuous_const fun g => Complex.ofReal_mem_slitPlane.2 (ad_pos g)
  set Gf : G F n → ℝ≥0∞ := fun g => ‖Wf g‖ₑ * Lam φ' g * ENNReal.ofReal (ad g ^ z.re) with eG
  have mG : Measurable Gf := (mW.measurable.enorm.mul (Lam_meas a'.cont)).mul
    (ad_cont.measurable.pow_const _).ennreal_ofReal
  have bd : ∀ {Φ : G F n → ℂ}, (∀ g, ‖Φ g‖ ≤ ‖φ' g‖) → ∀ g, ‖Wf g * PartialWhittakerCoefficient (χb F !b) 1 Φ g * (ad g : ℂ) ^ z‖ₑ ≤ Gf g := fun h g => by
    rw [enorm_mul, enorm_mul]
    have e : ‖(ad g : ℂ) ^ z‖ₑ = ENNReal.ofReal (ad g ^ z.re) := by
      rw [← ofReal_norm, Complex.norm_cpow_eq_rpow_re_of_pos (ad_pos g)]
    rw [e]
    show _ ≤ ‖Wf g‖ₑ * Lam φ' g * ENNReal.ofReal (ad g ^ z.re)
    gcongr
    exact enorm_partialWhittakerCoefficient_le_majorant hχ' h g
  have I0 : IntegrableOn (fun g => Wf g * PartialWhittakerCoefficient (χb F !b) 1 φ' g * (ad g : ℂ) ^ z) DN μ :=
    ⟨((mW.mul (W_cont hχ' a'.cont 1)).mul cad).aestronglyMeasurable,
      ((lintegral_mono fun g => bd (fun g => le_rfl) g).trans_lt gg.lt_top)⟩
  refine ⟨I0, u4.trans ?_⟩
  have L1 : Tendsto (fun k : ℕ => ∫ g in DP, PartialWhittakerCoefficient (χb F b) n φ (em l.le g) * tr k φ' g * (ad g : ℂ) ^ z ∂μ) atTop
      (𝓝 (∫ g in DP, PartialWhittakerCoefficient (χb F b) n φ (em l.le g) * φ' g * (ad g : ℂ) ^ z ∂μ)) := by
    have hA := mirabolicAutomorphic_whittaker_blockEmbedding hχ (pa_of_au hφ.toAu) hn l
    refine tendsto_integral_of_dominated_convergence (fun g => ‖PartialWhittakerCoefficient (χb F b) n φ (em l.le g) * φ' g * (ad g : ℂ) ^ z‖)
      (fun k => ((hA.1.mul (tr_cont k a'.cont)).mul cad).aestronglyMeasurable) u3.norm (fun k => .of_forall fun g => ?_)
      (.of_forall fun g => ?_)
    · rw [norm_mul, norm_mul, norm_mul, norm_mul]
      have := tr_norm k φ' g
      gcongr
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tr_lim φ' g] with k hk
      rw [hk]
  have L2 : Tendsto (fun k : ℕ => ∫ g in DN, Wf g * PartialWhittakerCoefficient (χb F !b) 1 (tr k φ') g * (ad g : ℂ) ^ z ∂μ) atTop
      (𝓝 (∫ g in DN, Wf g * PartialWhittakerCoefficient (χb F !b) 1 φ' g * (ad g : ℂ) ^ z ∂μ)) := by
    have ae : ∀ᵐ g ∂(μ.restrict DN), Gf g < ⊤ := ae_lt_top mG gg
    refine tendsto_integral_of_dominated_convergence (fun g => (Gf g).toReal)
      (fun k => ((mW.mul (W_cont hχ' (tr_cont k a'.cont) 1)).mul cad).aestronglyMeasurable)
      (integrable_toReal_of_lintegral_ne_top mG.aemeasurable gg) (fun k => ?_) (.of_forall fun g => ?_)
    · filter_upwards [ae] with g hg
      have := bd (tr_norm k φ') g
      rw [← ofReal_norm] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hg.ne).1 this
    · exact ((tendsto_const_nhds.mul (tendsto_WK_tr hχ' a'.cont g)).mul tendsto_const_nhds)
  have E : (fun k : ℕ => ∫ g in DP, PartialWhittakerCoefficient (χb F b) n φ (em l.le g) * tr k φ' g * (ad g : ℂ) ^ z ∂μ) =
      fun k : ℕ => ∫ g in DN, Wf g * PartialWhittakerCoefficient (χb F !b) 1 (tr k φ') g * (ad g : ℂ) ^ z ∂μ := funext fun k => (ck k).2
  rw [E] at L1
  exact tendsto_nhds_unique L1 L2
theorem unfoldingModerateGrowth_holds : ArchimedeanWhittakerTheory.UnfoldingModerateGrowth := fun K _ _ n m b φ' r B hn a' hG => isUnfoldable_of_decay _root_.RankinSelbergTheory.A2.decay m b hn a' hG
end RankinSelbergTheory.UnfoldingMajorant
end
end
