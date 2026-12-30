import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.EntireIntegral
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.BochnerFactorisation
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA mem_adelicColumnRadical)
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem one_le_prod' {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (1 ≤ ·) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl h
theorem le_prod' {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) {i} (hi : i ∈ s) : f i ≤ ∏ j ∈ s, f j := by
  rw [← Finset.mul_prod_erase s f hi]
  exact le_mul_of_one_le_right (by linarith [h i hi]) (one_le_prod' _ _ fun j hj => h j (Finset.mem_of_mem_erase hj))
theorem one_le_max_inv {x : ℝ} (h : 0 < x) : 1 ≤ max x x⁻¹ := by
  rcases le_total 1 x with e | e
  · exact e.trans (le_max_left _ _)
  · exact ((one_le_inv₀ h).2 e).trans (le_max_right _ _)
def DiagonalHeight (τ : Fin n → IdeleGroup₃ F) : ℝ := ∏ i, max (abI (τ i)) (abI (τ i))⁻¹
theorem one_le_Yv (τ : Fin n → IdeleGroup₃ F) : 1 ≤ DiagonalHeight τ := one_le_prod' _ _ fun i _ => one_le_max_inv (ideleNorm_pos₂ _)
theorem max_abI_inv_le_Yv (τ : Fin n → IdeleGroup₃ F) (i) : max (abI (τ i)) (abI (τ i))⁻¹ ≤ DiagonalHeight τ :=
  le_prod' _ (fun i => max (abI (τ i)) (abI (τ i))⁻¹) (fun i _ => one_le_max_inv (ideleNorm_pos₂ _)) (Finset.mem_univ i)
theorem ideleNorm_prod {ι : Type} (s : Finset ι) (f : ι → IdeleGroup₃ F) : abI (∏ i ∈ s, f i) = ∏ i ∈ s, abI (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ideleNorm_one₂]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ideleNorm_mul₃, ih]
theorem absDet_ideleDiagonal (τ : Fin n → IdeleGroup₃ F) : ad (dA τ) = ∏ i, abI (τ i) := by
  have e : adelicDet (dA τ) = ∏ i, τ i := LocalHarmonicAnalysis.FlathNumberField.injective_vI (by
    rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, toAdelicGL_diagonal, map_prod]
    show (Matrix.diagonal fun i => ideleToAdele (τ i)).det = _
    rw [det_diagonal])
  rw [ad, e, ideleNorm_prod]
theorem ad_Y (τ : Fin n → IdeleGroup₃ F) : max (ad (dA τ)) (ad (dA τ))⁻¹ ≤ DiagonalHeight τ := by
  rw [absDet_ideleDiagonal]
  refine max_le ?_ ?_
  · exact Finset.prod_le_prod₀ (fun i _ => (ideleNorm_pos₂ _).le) fun i _ => le_max_left _ _
  · rw [← Finset.prod_inv_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => (inv_pos.2 (ideleNorm_pos₂ _)).le) fun i _ => le_max_right _ _
theorem inv_max_absDet_le_exp_neg [NeZero n] (g : G F n) : (max (ad g) (ad g)⁻¹)⁻¹ ≤ Real.exp (-AutomorphicRepresentationsGL.tG g) := by
  have p := one_le_archimedeanDimension (F := F) (Nat.pos_of_ne_zero (NeZero.ne n))
  have A := one_le_max_inv (ad_pos g)
  rcases le_total 0 (AutomorphicRepresentationsGL.tG g) with h | h
  · refine (inv_anti₀ (ad_pos g) (le_max_left _ _)).trans ?_
    rw [ad_eq, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by nlinarith)
  · exact (inv_le_one_of_one_le₀ A).trans (Real.one_le_exp (by linarith))
theorem MM_le_mul_Yv_pow (hn : 0 < n) {S : Set (G F n)} (hS : IsCompact S) : ∃ C > (0 : ℝ), ∀ (u : G F n) (τ : Fin n → IdeleGroup₃ F) (k : G F n),
    SymplecticTransfer.UniT (jG u) → k ∈ S → MM (u * dA τ * k) ≤ C * DiagonalHeight τ ^ (2 * n) := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨δ, δ0, hδ⟩ := minimalVector_iwasawa_lower_bound hS
  obtain ⟨C, C0, hC⟩ := trans (F := F) hn
  obtain ⟨c, hc⟩ := (hS.image (f := fun k : G F n => max (ad k) (ad k)⁻¹)
    ((ad_cont.max (ad_cont.inv₀ fun g => (ad_pos g).ne')))).bddAbove
  set c' := max c 1
  have c1 : 1 ≤ c' := le_max_right _ _
  set q := c' / δ
  have q0 : 0 < q := by positivity
  refine ⟨1 + q + C * q ^ (n - 1) + c', by positivity, fun u τ k hu hk => ?_⟩
  set g := u * dA τ * k with hg
  set Y := DiagonalHeight τ
  have Y1 : 1 ≤ Y := one_le_Yv τ
  have Y0 : 0 < Y := by linarith
  have A1 : max (ad g) (ad g)⁻¹ ≤ c' * Y := by
    have a0 := ad_pos (dA τ)
    have k0 := ad_pos k
    have e : ad g = ad (dA τ) * ad k := by
      rw [hg, ad_mul, ad_N u hu]
    have kk : max (ad k) (ad k)⁻¹ ≤ c' := (hc ⟨k, hk, rfl⟩).trans (le_max_left _ _)
    have dd1 := ad_Y τ
    refine max_le ?_ ?_
    · rw [e]
      calc _ ≤ Y * c' := mul_le_mul ((le_max_left _ _).trans dd1) ((le_max_left _ _).trans kk) k0.le Y0.le
        _ = _ := mul_comm _ _
    · rw [e, mul_inv]
      calc _ ≤ Y * c' := mul_le_mul ((le_max_right _ _).trans dd1) ((le_max_right _ _).trans kk) (by positivity) Y0.le
        _ = _ := mul_comm _ _
  have mv1 : δ * Y⁻¹ ≤ mv g := hδ u τ k _ hu hk (by positivity) (inv_le_one_of_one_le₀ Y1) fun i => by
    have := (le_max_right _ _).trans (max_abI_inv_le_Yv τ i)
    rw [inv_le_comm₀ (ideleNorm_pos₂ _) Y0] at this
    exact this
  have d0 := normalizedMinimalVector_pos g
  have d0' := dd'_pos g
  have dd1 : (dd g)⁻¹ ≤ q * Y ^ 2 := by
    have A0 := one_le_max_inv (ad_pos g)
    have low : δ * Y⁻¹ * (c' * Y)⁻¹ ≤ dd g := by
      rw [normalizedMinimalVector_eq, mul_comm (Real.exp _)]
      refine mul_le_mul mv1 ((inv_anti₀ (by linarith) A1).trans (inv_max_absDet_le_exp_neg g)) (by positivity) (mv_nonneg _)
    calc (dd g)⁻¹ ≤ (δ * Y⁻¹ * (c' * Y)⁻¹)⁻¹ := inv_anti₀ (by positivity) low
      _ = _ := by simp only [q]; field_simp
  have t := hC (iT g)
  rw [show dd' (iT g) = dd g by rw [dd', adelicInvTranspose_adelicInvTranspose], show dd (iT g) = dd' g from rfl] at t
  have dd2 : (dd' g)⁻¹ ≤ C * (q * Y ^ 2) ^ (n - 1) := by
    rw [inv_le_iff_one_le_mul₀ d0']
    have p := pow_le_pow_left₀ (inv_nonneg.2 d0.le) dd1 (n - 1)
    have e : (1 : ℝ) = (dd g)⁻¹ ^ (n - 1) * dd g ^ (n - 1) := by rw [← mul_pow, inv_mul_cancel₀ d0.ne', one_pow]
    calc (1 : ℝ) = (dd g)⁻¹ ^ (n - 1) * dd g ^ (n - 1) := e
      _ ≤ (q * Y ^ 2) ^ (n - 1) * (C * dd' g) := by gcongr
      _ = _ := by ring
  have Yp : ∀ j ≤ 2 * n, Y ^ j ≤ Y ^ (2 * n) := fun j hj => pow_le_pow_right₀ Y1 hj
  have Y1' : 1 ≤ Y ^ (2 * n) := one_le_pow₀ Y1
  have Y2 : Y ^ 2 ≤ Y ^ (2 * n) := Yp 2 (by omega)
  have Y3 : Y ≤ Y ^ (2 * n) := by simpa using Yp 1 (by omega)
  have Y4 : (Y ^ 2) ^ (n - 1) ≤ Y ^ (2 * n) := by rw [← pow_mul]; exact Yp _ (by omega)
  have t1 : 0 ≤ C * q ^ (n - 1) := by positivity
  set Z := Y ^ (2 * n)
  have Z0 : 0 < Z := by linarith
  have fin : ∀ x, x ≤ (1 + q + C * q ^ (n - 1) + c') * Z → x ≤ (1 + q + C * q ^ (n - 1) + c') * Z := fun x h => h
  refine max_le (max_le ?_ (max_le ?_ ?_)) ?_
  · nlinarith
  · refine dd1.trans ?_
    nlinarith
  · refine dd2.trans ?_
    rw [mul_pow, ← mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left Y4 t1]
  · refine A1.trans ?_
    nlinarith
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL RankinSelbergTheory.C2
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb emb_val upperLeftEmbedMatrix_apply)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA mem_adelicColumnRadical)
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}
def be (τ : Fin n → IdeleGroup₃ F) (i : Fin n) : IdeleGroup₃ F := if h : i.val + 1 < n then τ i * (τ ⟨i + 1, h⟩)⁻¹ else τ i
def ex (l : n ≤ m) (τ : Fin n → IdeleGroup₃ F) (j : Fin m) : IdeleGroup₃ F := if h : j.val < n then τ ⟨j, h⟩ else 1
theorem embedding_ideleDiagonal (l : n ≤ m) (τ : Fin n → IdeleGroup₃ F) : em l (dA τ) = dA (ex l τ) := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext (Matrix.ext fun a b => by
  rw [toAdelicGL_blockEmbedding, emb_val, upperLeftEmbedMatrix_apply, toAdelicGL_diagonal, toAdelicGL_diagonal]
  show _ = Matrix.diagonal _ a b
  split_ifs with h
  · show Matrix.diagonal _ _ _ = _
    by_cases e : a = b
    · subst e; simp [ex, h.1]
    · have : (⟨a, h.1⟩ : Fin n) ≠ ⟨b, h.2⟩ := fun c => e (Fin.ext (by simpa using congrArg Fin.val c))
      rw [diagonal_apply_ne _ this, diagonal_apply_ne _ e]
  · by_cases e : a = b
    · subst e
      have : ¬ a.val < n := fun c => h ⟨c, c⟩
      simp [ex, this]
    · rw [one_apply_ne e, diagonal_apply_ne _ e]))
theorem consecutiveRatio_extend_eq_simpleRoot (l : n < m) (τ : Fin n → IdeleGroup₃ F) (i : Fin n) (hl : i.val + 1 < m) : rt hl (ex l.le τ) = be τ i := by
  have h0 : i.val < n := i.2
  simp only [rt, ex, be, h0, dif_pos]
  by_cases h : i.val + 1 < n
  · simp [h]
  · simp [h]
def SimpleRootProduct₂ (τ : Fin n → IdeleGroup₃ F) : ℝ := ∏ i, (1 + ‖(ideleToAdele (be τ i)).1‖)
theorem one_le_simpleRootProduct (τ : Fin n → IdeleGroup₃ F) : 1 ≤ SimpleRootProduct₂ τ := one_le_prod' _ _ fun i _ => by linarith [norm_nonneg (ideleToAdele (be τ i)).1]
theorem pow_two_bd (x : ℝ) (x0 : 0 ≤ x) (j : ℕ) : (1 + x) ^ j ≤ 2 ^ j * (1 + x ^ j) := by
  rcases le_total x 1 with h | h
  · calc (1 + x) ^ j ≤ 2 ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by have := pow_nonneg x0 j; linarith)
  · calc (1 + x) ^ j ≤ (2 * x) ^ j := pow_le_pow_left₀ (by linarith) (by linarith) j
      _ = 2 ^ j * x ^ j := mul_pow _ _ _
      _ ≤ _ := by gcongr; linarith
theorem W_bd (hn : 0 < n) (l : n < m) (b : Bool) {φ : G F m → ℂ} (hφ : IsSmoothBoundedCuspidal φ) {S : Set (G F n)} (hS : IsCompact S) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (τ : Fin n → IdeleGroup₃ F) (c : G F n), c ∈ S → ‖PartialWhittakerCoefficient (χb F b) 1 φ (em l.le (dA τ * c))‖ * SimpleRootProduct₂ τ ^ N ≤ C := by
  set j := n * N
  obtain ⟨B, hB⟩ := hφ.bd j
  have hχ := ps_b (F := F) b
  have hW := (A1.sm_WK_and_sem_WK hχ hφ.cont hφ.sm hφ.bd 1).2 j B hB
  have B0 : 0 ≤ B := A1.RightDerivativesBounded.nn hW
  set C' : Set (ArchimedeanGL₃ F m) := (fun c : G F n => (em l.le c).1) '' S
  have cC : IsCompact C' := hS.image (continuous_fst.comp (em_cont l.le))
  have ex1 : ∀ i : Fin n, ∃ κ ≥ (0 : ℝ), ∀ (τ : Fin n → IdeleGroup₃ F) (c : G F n), c ∈ S →
      ‖PartialWhittakerCoefficient (χb F b) 1 φ (em l.le (dA τ * c))‖ * ‖(ideleToAdele (be τ i)).1‖ ^ j ≤ B * κ ^ j := fun i => by
    have hl : i.val + 1 < m := by have := i.2; omega
    obtain ⟨κ, k0, H⟩ := root_W cC hl b
    refine ⟨κ, k0, fun τ c hc => ?_⟩
    have := H φ hφ j B hB (ex l.le τ) (em l.le c) ⟨c, hc, rfl⟩
    rwa [consecutiveRatio_extend_eq_simpleRoot l, ← embedding_ideleDiagonal, ← map_mul] at this
  choose κ k0 hκ using ex1
  refine ⟨∑ i, 2 ^ j * (B + B * κ i ^ j), Finset.sum_nonneg fun i _ => by have := k0 i; positivity, fun τ c hc => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => 1 + ‖(ideleToAdele (be τ i)).1‖) Finset.univ_nonempty
  set w := ‖PartialWhittakerCoefficient (χb F b) 1 φ (em l.le (dA τ * c))‖
  have w0 : 0 ≤ w := norm_nonneg _
  have wB : w ≤ B := A1.RightDerivativesBounded.norm hW _
  set x := ‖(ideleToAdele (be τ i₀)).1‖
  have x0 : 0 ≤ x := norm_nonneg _
  have P1 : SimpleRootProduct₂ τ ≤ (1 + x) ^ n := by
    calc SimpleRootProduct₂ τ ≤ ∏ i : Fin n, (1 + x) := Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hi i (Finset.mem_univ i)
      _ = _ := by simp
  have P2 : SimpleRootProduct₂ τ ^ N ≤ (1 + x) ^ j := by
    calc SimpleRootProduct₂ τ ^ N ≤ ((1 + x) ^ n) ^ N := pow_le_pow_left₀ (by linarith [one_le_simpleRootProduct τ]) P1 N
      _ = _ := (pow_mul _ _ _).symm
  have q := hκ i₀ τ c hc
  calc w * SimpleRootProduct₂ τ ^ N ≤ w * (2 ^ j * (1 + x ^ j)) := by
        gcongr; exact P2.trans (pow_two_bd x x0 j)
    _ = 2 ^ j * (w + w * x ^ j) := by ring
    _ ≤ 2 ^ j * (B + B * κ i₀ ^ j) := by gcongr
    _ ≤ _ := Finset.single_le_sum (f := fun i => 2 ^ j * (B + B * κ i ^ j))
        (fun i _ => by have := k0 i; positivity) (Finset.mem_univ i₀)
theorem W_lev (l : n < m) (b : Bool) {φ : G F m → ℂ} (hφ : IsSmoothBoundedCuspidal φ) {S : Set (G F n)} (hS : IsCompact S) :
    ∃ L : ℕ, 0 < L ∧ ∀ (τ : Fin n → IdeleGroup₃ F) (c : G F n), c ∈ S → PartialWhittakerCoefficient (χb F b) 1 φ (em l.le (dA τ * c)) ≠ 0 →
      ∀ i, (L : FiniteAdeles₄ F) * (ideleToAdele (be τ i)).2 ∈ IntegralFiniteAdeles₃ F := by
  obtain ⟨U, hU, hf⟩ := hφ.lev
  set C' : Set (GF F m) := (fun c : G F n => (em l.le c).2) '' S
  have cC : IsCompact C' := hS.image (continuous_snd.comp (em_cont l.le))
  have ex1 : ∀ i : Fin n, ∃ L : ℕ, 0 < L ∧ ∀ (τ : Fin n → IdeleGroup₃ F) (c : G F n), c ∈ S → PartialWhittakerCoefficient (χb F b) 1 φ (em l.le (dA τ * c)) ≠ 0 →
      (L : FiniteAdeles₄ F) * (ideleToAdele (be τ i)).2 ∈ IntegralFiniteAdeles₃ F := fun i => by
    have hl : i.val + 1 < m := by have := i.2; omega
    obtain ⟨L, L0, H⟩ := root_L cC hl b hU
    refine ⟨L, L0, fun τ c hc h => ?_⟩
    have := H φ hφ.toAu hf (ex l.le τ) (em l.le c) ⟨c, hc, rfl⟩ (by rwa [← embedding_ideleDiagonal, ← map_mul])
    rwa [consecutiveRatio_extend_eq_simpleRoot l] at this
  choose L L0 hL using ex1
  refine ⟨∏ i, L i, Finset.prod_pos fun i _ => L0 i, fun τ c hc h i => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  push_cast
  rw [mul_comm (L i : FiniteAdeles₄ F), mul_assoc]
  exact mul_mem (by exact_mod_cast natCast_mem (IntegralFiniteAdeles₃ F) (∏ j ∈ Finset.univ.erase i, L j)) (hL i τ c hc h)
theorem W_norm {χ : AddChar (AdeleRingProduct F) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) {Φ : G F n → ℂ} (hΦ : IsMirabolicAutomorphic Φ) {u : G F n} (hu : SymplecticTransfer.UniT (jG u)) (z : G F n) :
    ‖PartialWhittakerCoefficient χ 1 Φ (u * z)‖ = ‖PartialWhittakerCoefficient χ 1 Φ z‖ := by
  have e := W_V hχ hΦ (Eu.φU.symm ⟨u, Eu.uniT_jG_iff_mem_UA.1 hu⟩).2 z
  have : ((Eu.φU.symm ⟨u, Eu.uniT_jG_iff_mem_UA.1 hu⟩).1).1 = u := rfl
  rw [this] at e
  rw [e, norm_mul, hχ.nrm, one_mul]
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem tsum_fin_prod (n : ℕ) (h : ℤ → ℝ≥0∞) : ∑' b : Fin n → ℤ, ∏ i, h (b i) = (∑' t, h t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).tsum_eq, ENNReal.tsum_prod', pow_succ', ← ih, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun t => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]
def hh (w x : ℝ) (e : ℕ) (t : ℤ) : ℝ := if -(e : ℤ) ≤ t then w * x ^ t else 0
theorem truncatedGeometric_nonneg {w x : ℝ} (w0 : 0 ≤ w) (x0 : 0 < x) (e t) : 0 ≤ hh w x e t := by
  unfold hh; split_ifs
  · positivity
  · exact le_rfl
theorem hasSum_truncatedGeometric {w x : ℝ} (x0 : 0 < x) (x1 : x < 1) (e : ℕ) : HasSum (hh w x e) (w * x ^ (-(e : ℤ)) * (1 - x)⁻¹) := by
  have inj : Function.Injective fun u : ℕ => (u : ℤ) - e := fun a b h => by simpa using h
  refine (inj.hasSum_iff fun t ht => ?_).1 ?_
  · have : ¬ -(e : ℤ) ≤ t := fun c => ht ⟨(t + e).toNat, by simp only; omega⟩
    simp [hh, this]
  · have g := (hasSum_geometric_of_lt_one x0.le x1).mul_left (w * x ^ (-(e : ℤ)))
    refine g.congr_fun fun u => ?_
    simp only [Function.comp, hh]
    rw [if_pos (by omega), sub_eq_add_neg, zpow_add₀ x0.ne', zpow_natCast]
    ring
def gl (w x : ℝ) (e : ℕ) (b : Fin n → ℤ) : ℝ := ∏ i, hh w x e (b i)
theorem gl_nonneg {w x : ℝ} (w0 : 0 ≤ w) (x0 : 0 < x) (e) (b : Fin n → ℤ) : 0 ≤ gl w x e b :=
  Finset.prod_nonneg fun i _ => truncatedGeometric_nonneg w0 x0 e _
theorem gl_sum {w x : ℝ} (w0 : 0 ≤ w) (x0 : 0 < x) (x1 : x < 1) (e : ℕ) :
    HasSum (gl (n := n) w x e) ((w * x ^ (-(e : ℤ)) * (1 - x)⁻¹) ^ n) := by
  have h := hasSum_truncatedGeometric (w := w) x0 x1 e
  have s0 : 0 ≤ w * x ^ (-(e : ℤ)) * (1 - x)⁻¹ := mul_nonneg (by positivity) (inv_nonneg.2 (by linarith))
  have e1 : ∑' b : Fin n → ℤ, ENNReal.ofReal (gl w x e b) = ENNReal.ofReal ((w * x ^ (-(e : ℤ)) * (1 - x)⁻¹) ^ n) := by
    have := tsum_fin_prod n fun t => ENNReal.ofReal (hh w x e t)
    rw [← ENNReal.ofReal_tsum_of_nonneg (truncatedGeometric_nonneg w0 x0 e) h.summable, h.tsum_eq, ← ENNReal.ofReal_pow s0] at this
    rw [← this]
    refine tsum_congr fun b => ?_
    rw [gl, ENNReal.ofReal_prod_of_nonneg fun i _ => truncatedGeometric_nonneg w0 x0 e _]
  have sm : Summable (gl (n := n) w x e) := (RankinSelbergTheory.IntegralFactorisation.summable_iff_tsum_ofReal_ne_top (gl_nonneg w0 x0 e)).2 (by rw [e1]; exact ENNReal.ofReal_ne_top)
  have e2 := ENNReal.ofReal_tsum_of_nonneg (gl_nonneg w0 x0 e) sm
  rw [e1] at e2
  have := (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg (gl_nonneg w0 x0 e)) (pow_nonneg s0 n)).1 e2
  rw [← this]; exact sm.hasSum
theorem bern (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) (n : ℕ) : (1 + 2 * x) ^ n ≤ 1 + 5 ^ n * x := by
  induction n with
  | zero => simp; exact x0
  | succ n ih =>
    have p : (1 : ℝ) ≤ 5 ^ n := one_le_pow₀ (by norm_num)
    calc (1 + 2 * x) ^ (n + 1) = (1 + 2 * x) ^ n * (1 + 2 * x) := pow_succ _ _
      _ ≤ (1 + 5 ^ n * x) * (1 + 2 * x) := by gcongr
      _ ≤ 1 + 5 ^ (n + 1) * x := by
          rw [pow_succ]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 5 ^ n) x0, mul_nonneg x0 x0,
            mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 5 ^ n) x0) (sub_nonneg.2 x1)]
theorem cells {w : Pl F → ℝ} {e : Pl F → ℕ} {s : ℝ} (hs : 2 ≤ s) (w0 : ∀ v, 0 ≤ w v) (T : Finset (Pl F)) (hT : ∀ v ∉ T, w v = 1 ∧ e v = 0) :
    Summable fun a : Eu.IwasawaCellIndex F n => ∏ᶠ v, gl (w v) (qv v ^ (-s)) (e v) (a v) := by
  have q2 : ∀ v : Pl F, (2 : ℝ) ≤ qv v := fun v => two_le_residueCard₃ v
  have x0 : ∀ v : Pl F, 0 < qv v ^ (-s) := fun v => Real.rpow_pos_of_pos (by linarith [q2 v]) _
  have x4 : ∀ v : Pl F, qv v ^ (-s) ≤ 1 / 2 := fun v => by
    calc qv v ^ (-s) ≤ qv v ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith [q2 v]) (by linarith)
      _ = (qv v)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (q2 v)
  have x1 : ∀ v : Pl F, qv v ^ (-s) < 1 := fun v => (x4 v).trans_lt (by norm_num)
  set B : Pl F → ℝ := fun v => (w v * (qv v ^ (-s)) ^ (-(e v : ℤ)) * (1 - qv v ^ (-s))⁻¹) ^ n
  have hB : ∀ v, HasSum (gl (n := n) (w v) (qv v ^ (-s)) (e v)) (B v) := fun v => gl_sum (w0 v) (x0 v) (x1 v) (e v)
  have B0 : ∀ v, 0 ≤ B v := fun v => (hB v).nonneg fun b => gl_nonneg (w0 v) (x0 v) _ _
  obtain ⟨C, hC⟩ := AbstractUnfolding.prod_bdd (B := B) (u := fun v => 5 ^ n * qv v ^ (-s)) B0
    ((summable_residueCard_rpow_neg₂ (F := F) (by linarith)).mul_left _) (by
      have : ∀ᶠ v in cofinite, v ∉ T := T.finite_toSet.compl_mem_cofinite
      filter_upwards [this] with v hv
      obtain ⟨a, b⟩ := hT v hv
      simp only [B, a, b]
      set x := qv v ^ (-s)
      have i2 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
        rw [inv_le_iff_one_le_mul₀ (by linarith [x4 v])]
        nlinarith [x4 v, x0 v]
      calc _ ≤ (1 + 2 * x) ^ n := by
            refine pow_le_pow_left₀ (by have := x1 v; simp; linarith [inv_nonneg.2 (sub_nonneg.2 (x1 v).le)]) ?_ n
            simpa using i2
        _ ≤ _ := bern x (x0 v).le (x1 v).le n)
  exact (AbstractUnfolding.finsupp_bd (A := fun v => gl (n := n) (w v) (qv v ^ (-s)) (e v)) (T := T) (fun v b => gl_nonneg (w0 v) (x0 v) _ _)
    (fun v => (hB v).summable) (fun v hv => by
      obtain ⟨a, b⟩ := hT v hv
      simp [gl, hh, a, b]) (fun v => (hB v).tsum_eq.le) hC).1
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem tA_apply_of_ne (a : Eu.IwasawaCellIndex F n) {i j : Fin n} (h : i ≠ j) : (Eu.tA a).val i j = 0 := ext_ev fun v => by
  have := congrArg (fun x : GL (Fin n) (Fv F v) => x.val i j) (Eu.cp_tA_eq_torus_element a v)
  simp only [tμ, diagonalGL_val, Matrix.diagonal_apply_ne _ h] at this
  rw [map_zero]; exact this
theorem ev_uniformizerTorus_diag (a : Eu.IwasawaCellIndex F n) (i : Fin n) (v : Pl F) : ev v ((Eu.tA a).val i i) = (unif v ^ (a v i)).val := by
  have := congrArg (fun x : GL (Fin n) (Fv F v) => x.val i i) (Eu.cp_tA_eq_torus_element a v)
  simp only [tμ, diagonalGL_val, Matrix.diagonal_apply_eq] at this
  exact this
theorem tA_diag_mul_tA_neg_diag (a : Eu.IwasawaCellIndex F n) (i : Fin n) : (Eu.tA a).val i i * (Eu.tA (-a)).val i i = 1 := by
  have e : Eu.tA a * Eu.tA (-a) = 1 := by rw [← Eu.iwasawaTorusElement_add, add_neg_cancel, Eu.iwasawaTorusElement_zero]
  have := congrArg (fun x : GL (Fin n) (FiniteAdeles₄ F) => x.val i i) e
  simp only [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply_eq] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [tA_apply_of_ne a hj.symm, zero_mul]) (by simp)] at this
  exact this
def tF (a : Eu.IwasawaCellIndex F n) (i : Fin n) : (FiniteAdeles₄ F)ˣ := ⟨(Eu.tA a).val i i, (Eu.tA (-a)).val i i, tA_diag_mul_tA_neg_diag a i, by rw [mul_comm, tA_diag_mul_tA_neg_diag]⟩
theorem norm_ev_uniformizerIdele (a : Eu.IwasawaCellIndex F n) (i : Fin n) (v : Pl F) : ‖ev v (tF a i).val‖ = qv v ^ (-(a v i)) := by
  show ‖ev v ((Eu.tA a).val i i)‖ = _
  rw [ev_uniformizerTorus_diag, norm_unif_zpow]
def bf (a : Eu.IwasawaCellIndex F n) (i : Fin n) : (FiniteAdeles₄ F)ˣ := if h : i.val + 1 < n then tF a i * (tF a ⟨i + 1, h⟩)⁻¹ else tF a i
theorem nrm_inv' (x : (FiniteAdeles₄ F)ˣ) (v : Pl F) : ‖ev v (x⁻¹).val‖ = ‖ev v x.val‖⁻¹ :=
  eq_inv_of_mul_eq_one_right (nrm_mul_inv x v)
def InLevelCone (l : ℕ) (b : Fin n → ℤ) : Prop := ∀ i : Fin n, (∀ h : i.val + 1 < n, b ⟨i + 1, h⟩ - l ≤ b i) ∧ (¬ i.val + 1 < n → -(l : ℤ) ≤ b i)
theorem neg_mul_le_of_Cn {l : ℕ} {b : Fin n → ℤ} (h : InLevelCone l b) (i : Fin n) : -((n * l : ℕ) : ℤ) ≤ b i := by
  have main : ∀ k (i : Fin n), i.val + k + 1 = n → -(((k + 1) * l : ℕ) : ℤ) ≤ b i := by
    intro k
    induction k with
    | zero =>
      intro i e
      have := (h i).2 (by omega)
      simpa using this
    | succ k ih =>
      intro i e
      have h1 : i.val + 1 < n := by omega
      have := ih ⟨i + 1, h1⟩ (by simp only; omega)
      have := (h i).1 h1
      push_cast at *
      nlinarith
  have hi := i.2
  have := main (n - 1 - i.val) i (by omega)
  have le : ((n - 1 - i.val + 1) * l : ℕ) ≤ n * l := Nat.mul_le_mul_right _ (by omega)
  have : ((((n - 1 - i.val + 1) * l : ℕ) : ℤ)) ≤ ((n * l : ℕ) : ℤ) := by exact_mod_cast le
  omega
theorem loc_le (v : Pl F) {l : ℕ} {b : Fin n → ℤ} (hb : InLevelCone l b) (R : ℕ) (σ : ℝ) :
    (δnh v b ^ 2)⁻¹ * (∏ i, (qv v ^ |b i|) ^ R) * ∏ i, (qv v ^ (-(b i))) ^ σ ≤
      gl (qv v ^ (2 * ((R : ℝ) + n) * (n * l : ℕ))) (qv v ^ (-(σ - R - n))) (n * l) b := by
  have q1 : 1 < qv v := one_lt_residueCard₇ v
  have q0 : 0 < qv v := by linarith
  set e := n * l
  set w := qv v ^ (2 * ((R : ℝ) + n) * (e : ℕ))
  set s := σ - R - n
  have z : ∀ k : ℤ, (qv v ^ k : ℝ) = qv v ^ (k : ℝ) := fun k => (Real.rpow_intCast _ k).symm
  have e1 : (δnh v b ^ 2)⁻¹ = ∏ i : Fin n, qv v ^ (2 * (((n : ℝ) - 1) / 2 - i) * (b i : ℝ)) := by
    rw [δnh, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_neg q0.le]
    congr 1; push_cast; ring
  rw [e1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, gl]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  have low := neg_mul_le_of_Cn hb i
  rw [hh, if_pos low]
  have ab : ((|b i| : ℤ) : ℝ) ≤ (b i : ℝ) + 2 * (e : ℝ) := by
    have : |b i| ≤ b i + 2 * (e : ℤ) := by
      rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have t1 : (2 * (((n : ℝ) - 1) / 2 - i)) * (b i : ℝ) ≤ n * ((|b i| : ℤ) : ℝ) := by
    have i0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have i1 : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have a1 : (b i : ℝ) ≤ ((|b i| : ℤ) : ℝ) := by exact_mod_cast le_abs_self (b i)
    have a2 : -(b i : ℝ) ≤ ((|b i| : ℤ) : ℝ) := by exact_mod_cast neg_le_abs (b i)
    have a0 : (0 : ℝ) ≤ ((|b i| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg (b i)
    nlinarith
  rw [z (|b i|), z (-(b i)), ← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_mul q0.le, ← Real.rpow_add q0,
    ← Real.rpow_add q0, ← Real.rpow_intCast, ← Real.rpow_mul q0.le, ← Real.rpow_add q0]
  refine Real.rpow_le_rpow_of_exponent_le q1.le ?_
  have R0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hs' : s = σ - R - n := rfl
  rw [hs']
  push_cast at ab t1 ⊢
  have p1 := mul_le_mul_of_nonneg_left ab R0
  have p2 := mul_le_mul_of_nonneg_left ab n0
  nlinarith [p1, p2, t1]
end RankinSelbergTheory.UnfoldingMajorant
end
end
section
open NumberField MeasureTheory Set Filter
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.UnfoldingMajorant
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def fI (a : Eu.IwasawaCellIndex F n) (i : Fin n) : ℝ := abF (tF a i)
def uL {L : ℕ} (hL : 0 < L) : (FiniteAdeles₄ F)ˣ := ⟨L, algebraMap F (FiniteAdeles₄ F) (L : F)⁻¹, by
    rw [← map_natCast (algebraMap F (FiniteAdeles₄ F)), ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hL.ne'), map_one], by
    rw [← map_natCast (algebraMap F (FiniteAdeles₄ F)), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hL.ne'), map_one]⟩
theorem norm_ev_uL_pos {L : ℕ} (hL : 0 < L) (v : Pl F) : 0 < ‖ev v (uL (F := F) hL).val‖ := by
  have h := nrm_mul_inv (uL (F := F) hL) v
  rcases (norm_nonneg (ev v (uL (F := F) hL).val)).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, zero_mul] at h; exact absurd h (by norm_num)
theorem eventually_cofinite_norm_ev_uL {L : ℕ} (hL : 0 < L) : ∀ᶠ v in cofinite, ‖ev v (uL (F := F) hL).val‖ = 1 :=
  ((AutomorphicRepresentationsGL.ev_int (uL (F := F) hL).val).and (AutomorphicRepresentationsGL.ev_int ((uL (F := F) hL)⁻¹).val)).mono fun v h => nrm_one h.1 h.2
def lL {L : ℕ} (hL : 0 < L) (v : Pl F) : ℕ := ⌈-Real.log ‖ev v (uL (F := F) hL).val‖ / Real.log (qv v)⌉₊
theorem qv_zpow_neg_lL_le {L : ℕ} (hL : 0 < L) (v : Pl F) : qv v ^ (-(lL hL v : ℤ)) ≤ ‖ev v (uL (F := F) hL).val‖ := by
  have q1 : 1 < qv v := one_lt_residueCard₇ v
  have q0 : 0 < qv v := by linarith
  have lq := Real.log_pos q1
  have c := Nat.le_ceil (-Real.log ‖ev v (uL (F := F) hL).val‖ / Real.log (qv v))
  rw [div_le_iff₀ lq] at c
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos q0]
  rw [← Real.log_le_log_iff (Real.exp_pos _) (norm_ev_uL_pos hL v), Real.log_exp]
  have e : ((lL hL v : ℕ) : ℝ) = ((⌈-Real.log ‖ev v (uL (F := F) hL).val‖ / Real.log (qv v)⌉₊ : ℕ) : ℝ) := rfl
  push_cast
  rw [e]
  nlinarith
theorem lL_zero_of_norm_ev_uL {L : ℕ} (hL : 0 < L) {v : Pl F} (h : ‖ev v (uL (F := F) hL).val‖ = 1) : lL hL v = 0 := by
  simp [lL, h]
theorem lev_data {L : ℕ} (hL : 0 < L) : ∃ (l : Pl F → ℕ) (T : Finset (Pl F)), (∀ v, qv v ^ (-(l v : ℤ)) ≤ ‖ev v (L : FiniteAdeles₄ F)‖) ∧ ∀ v ∉ T, l v = 0 := by
  have fin := Filter.eventually_cofinite.1 (eventually_cofinite_norm_ev_uL (F := F) hL)
  refine ⟨lL hL, fin.toFinset, qv_zpow_neg_lL_le hL, fun v hv => lL_zero_of_norm_ev_uL hL ?_⟩
  by_contra c
  exact hv (fin.mem_toFinset.2 c)
theorem inLevelCone_of_mem_integral {L : ℕ} {l : ℕ} {v : Pl F} (hl : qv v ^ (-(l : ℤ)) ≤ ‖ev v (L : FiniteAdeles₄ F)‖) {a : Eu.IwasawaCellIndex F n}
    (h : ∀ i, (L : FiniteAdeles₄ F) * (bf a i).val ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) : InLevelCone l (a v) := fun i => by
  have q1 : 1 < qv v := one_lt_residueCard₇ v
  have q0 : 0 < qv v := by linarith
  have m := h i v
  rw [map_mul, norm_mul] at m
  have key : ∀ k : ℤ, qv v ^ k ≤ ‖ev v (bf a i).val‖ → -(l : ℤ) + k ≤ 0 := fun k hk => by
    have : qv v ^ (-(l : ℤ) + k) ≤ qv v ^ (0 : ℤ) := by
      rw [zpow_add₀ q0.ne', zpow_zero]
      exact (mul_le_mul hl hk (by positivity) (norm_nonneg _)).trans m
    exact (zpow_le_zpow_iff_right₀ q1).1 this
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · have := key (-(a v i) + a v ⟨i + 1, h1⟩) (by
      rw [bf, dif_pos h1, Units.val_mul, map_mul, norm_mul, nrm_inv', norm_ev_uniformizerIdele, norm_ev_uniformizerIdele, zpow_add₀ q0.ne']
      simp [zpow_neg])
    omega
  · have := key (-(a v i)) (by rw [bf, dif_neg h1, norm_ev_uniformizerIdele])
    omega
theorem fin_sum {L : ℕ} (hL : 0 < L) (R : ℕ) {σ : ℝ} (hσ : (R : ℝ) + n + 2 ≤ σ) :
    ∃ Q : Eu.IwasawaCellIndex F n → ℝ≥0∞, ∑' a, Q a ≠ ⊤ ∧ ∀ a, (∀ i, (L : FiniteAdeles₄ F) * (bf a i).val ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) →
      Eu.dA a * ENNReal.ofReal ((∏ i, max (fI a i) (fI a i)⁻¹) ^ R * (∏ i, fI a i) ^ σ) ≤ Q a := by
  obtain ⟨l, T₀, hl, hT⟩ := lev_data (F := F) hL
  set s := σ - R - n with hs
  set w : Pl F → ℝ := fun v => qv v ^ (2 * ((R : ℝ) + n) * (n * l v : ℕ))
  set e : Pl F → ℕ := fun v => n * l v
  have q0 : ∀ v : Pl F, 0 < qv v := fun v => residueCard_pos₃ v
  have w0 : ∀ v, 0 ≤ w v := fun v => (Real.rpow_pos_of_pos (q0 v) _).le
  have x0 : ∀ v : Pl F, 0 < qv v ^ (-s) := fun v => Real.rpow_pos_of_pos (q0 v) _
  have sm := cells (F := F) (n := n) (w := w) (e := e) (s := s) (by rw [hs]; linarith) w0 T₀ fun v hv => by
    simp [w, e, hT v hv]
  have nn : ∀ a : Eu.IwasawaCellIndex F n, 0 ≤ ∏ᶠ v, gl (w v) (qv v ^ (-s)) (e v) (a v) := fun a =>
    finprod_nonneg fun v => gl_nonneg (w0 v) (x0 v) _ _
  refine ⟨fun a => ENNReal.ofReal (∏ᶠ v, gl (w v) (qv v ^ (-s)) (e v) (a v)), (RankinSelbergTheory.IntegralFactorisation.summable_iff_tsum_ofReal_ne_top nn).1 sm, fun a h => ?_⟩
  set T := a.support ∪ T₀ with hTd
  have z0 : ∀ v ∉ T, a v = 0 ∧ l v = 0 := fun v hv => by
    simp only [hTd, Finset.mem_union, not_or] at hv
    exact ⟨Finsupp.notMem_support_iff.1 hv.1, hT v hv.2⟩
  have hF : ∀ i, fI a i = ∏ v ∈ T, qv v ^ (-(a v i)) := fun i => by
    rw [fI, abF, finprod_congr fun v => norm_ev_uniformizerIdele a i v]
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    by_contra c
    exact hv (by simp [(z0 v c).1])
  have hG : ∏ᶠ v, gl (w v) (qv v ^ (-s)) (e v) (a v) = ∏ v ∈ T, gl (w v) (qv v ^ (-s)) (e v) (a v) := by
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
    by_contra c
    obtain ⟨c1, c2⟩ := z0 v c
    exact hv (by simp [gl, hh, w, e, c1, c2])
  have hW : (Eu.wt a)⁻¹ = ∏ v ∈ T, (δnh v (a v) ^ 2)⁻¹ := by
    rw [Eu.wt, ← Finset.prod_inv_distrib]
    refine Finset.prod_subset Finset.subset_union_left fun v _ hv => ?_
    rw [Finsupp.notMem_support_iff.1 hv]; simp [δnh]
  have p0 : ∀ (v : Pl F) (k : ℤ), 0 < qv v ^ k := fun v k => zpow_pos (q0 v) k
  have mx : ∀ i, max (fI a i) (fI a i)⁻¹ ≤ ∏ v ∈ T, qv v ^ |a v i| := fun i => by
    have q1 : ∀ v : Pl F, 1 ≤ qv v := fun v => (one_lt_residueCard₇ v).le
    rw [hF]
    refine max_le (Finset.prod_le_prod₀ (fun v _ => (p0 v _).le) fun v _ => zpow_le_zpow_right₀ (q1 v) (neg_le_abs _)) ?_
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod₀ (fun v _ => by have := p0 v (-(a v i)); positivity) fun v _ => ?_
    rw [← zpow_neg, neg_neg]
    exact zpow_le_zpow_right₀ (q1 v) (le_abs_self _)
  have Y : (∏ i, max (fI a i) (fI a i)⁻¹) ^ R ≤ ∏ v ∈ T, ∏ i, (qv v ^ |a v i|) ^ R := by
    rw [Finset.prod_comm]
    simp only [Finset.prod_pow]
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => (zero_le_one.trans (one_le_max_inv ?_))) ?_ R
    · simp only [fI]; exact finiteIdeleNorm_pos₂ _
    · exact Finset.prod_le_prod₀ (fun i _ => zero_le_one.trans (one_le_max_inv (finiteIdeleNorm_pos₂ _))) fun i _ => mx i
  have X : (∏ i, fI a i) ^ σ = ∏ v ∈ T, ∏ i, (qv v ^ (-(a v i))) ^ σ := by
    rw [Finset.prod_comm]
    simp only [hF]
    rw [← Real.finset_prod_rpow _ _ (fun i _ => Finset.prod_nonneg fun v _ => (p0 v _).le)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.finset_prod_rpow _ _ fun v _ => (p0 v _).le]
  have wp : 0 ≤ (Eu.wt a)⁻¹ := (inv_pos.2 (Eu.wt_pos a)).le
  rw [Eu.dA, ← ENNReal.ofReal_mul wp]
  beta_reduce
  rw [hG]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [X, hW]
  calc _ ≤ (∏ v ∈ T, (δnh v (a v) ^ 2)⁻¹) * ((∏ v ∈ T, ∏ i, (qv v ^ |a v i|) ^ R) * ∏ v ∈ T, ∏ i, (qv v ^ (-(a v i))) ^ σ) := by
        have h3 : 0 ≤ ∏ v ∈ T, ∏ i, (qv v ^ (-(a v i))) ^ σ := Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun i _ =>
          Real.rpow_nonneg (p0 v _).le _
        have h4 : 0 ≤ ∏ v ∈ T, (δnh v (a v) ^ 2)⁻¹ := Finset.prod_nonneg fun v _ => by positivity
        gcongr
    _ = ∏ v ∈ T, ((δnh v (a v) ^ 2)⁻¹ * (∏ i, (qv v ^ |a v i|) ^ R) * ∏ i, (qv v ^ (-(a v i))) ^ σ) := by
        simp only [Finset.prod_mul_distrib, mul_assoc]
    _ ≤ _ := Finset.prod_le_prod₀ (fun v _ => mul_nonneg (mul_nonneg (by positivity)
          (Finset.prod_nonneg fun i _ => by have := p0 v |a v i|; positivity))
          (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (p0 v _).le _)) fun v _ => by
        simpa [w, e, hs] using loc_le v (inLevelCone_of_mem_integral (hl v) h) R σ
end RankinSelbergTheory.UnfoldingMajorant
end
end
