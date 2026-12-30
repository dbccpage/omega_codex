import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.ArchimedeanMajorant
import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.FiniteMajorant
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.WhittakerInjectivity
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnfoldingMajorants
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open SymplecticTransfer (qv tμ UniT IntegralGLSubgroup)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (ArchimedeanGL₃ IsSec adI em archimedeanEmbedding)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
open LocalHarmonicAnalysis.FlathNumberField (jG)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb upperLeftEmbedMatrix_apply emb_val)
open UnitaryConverseTheorem.Cp (G rtF af)
open RankinSelbergTheory.ArchimedeanIwasawa (IsDiagonalElement₃ ArchimedeanMaximalCompact₂ ent)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
section gen
variable {𝕜 : Type} [NormedField 𝕜]
theorem norm_emb (l : n ≤ n + 1) (x : GL (Fin n) 𝕜) (j : Fin (n + 1)) :
    ‖(emb l x).val j j‖ = (Fin.snoc (fun a => ‖x.val a a‖) 1 : Fin (n + 1) → ℝ) j := by
  induction j using Fin.lastCases with
  | last => rw [emb_val, upperLeftEmbedMatrix_apply, dif_neg (by simp)]; simp
  | cast a => rw [emb_val, upperLeftEmbedMatrix_apply, dif_pos (by simp)]; simp
end gen
theorem emb_diag {A : Type} [CommRing A] (l : n ≤ n + 1) {x : GL (Fin n) A} (h : x.val.IsDiag) : (emb l x).val.IsDiag := by
  intro a c e
  show (emb l x).val a c = 0
  rw [emb_val, upperLeftEmbedMatrix_apply]
  split_ifs with k
  · exact h (fun z => e (Fin.ext (by simpa [Fin.ext_iff] using z)))
  · exact Matrix.one_apply_ne e
def dv (a : ArchimedeanGL₃ K n) : RealOrComplexPlace K → Fin n → ℝ
  | .inl w, i => ‖(a.1 w).val i i‖
  | .inr w, i => ‖(a.2 w).val i i‖
theorem tri_of {𝕜 : Type} [RCLike 𝕜] {u a : GL (Fin n) 𝕜} (hu : UniT u) (ha : a.val.IsDiag) (k : GL (Fin n) 𝕜)
    (hk : k ∈ LocalHarmonicAnalysis.Lr.MaximalCompactGL 𝕜 n) (i) : LocalHarmonicAnalysis.Lr.dI (u * a * k) i = ‖a.val i i‖ := by
  have b1 : u.val.BlockTriangular id := fun p q h => by
    have h' : q < p := h
    rw [hu p q h'.le, Matrix.one_apply_ne h'.ne']
  have b2 : a.val.BlockTriangular id := fun p q h => ha (ne_of_gt h)
  rw [LocalHarmonicAnalysis.Lr.B.dI_triangular_mul_compact (by simpa using b1.mul b2) hk, Units.val_mul, LocalHarmonicAnalysis.Lr.B.tri_diag b1 b2, hu i i le_rfl]
  simp
theorem isDiag_real_component {a : ArchimedeanGL₃ K n} (h : IsDiagonalElement₃ a) (w) : (a.1 w).val.IsDiag := fun i j e => congrArg (fun x : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K => x.1 w) (h i j e)
theorem isDiag_complex_component {a : ArchimedeanGL₃ K n} (h : IsDiagonalElement₃ a) (w) : (a.2 w).val.IsDiag := fun i j e => congrArg (fun x : LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K => x.2 w) (h i j e)
theorem dd_iwasawa_eq_dv {u a k : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) (ha : IsDiagonalElement₃ a) (hk : k ∈ ArchimedeanMaximalCompact₂ K n) : dd (u * a * k) = dv a := by
  funext w i
  rcases w with w | w
  · exact tri_of (hu.1 w) (isDiag_real_component ha w) _ (hk.1 w trivial) i
  · exact tri_of (hu.2 w) (isDiag_complex_component ha w) _ (hk.2 w trivial) i
def rtd (d : RealOrComplexPlace K → Fin n → ℝ) (w : RealOrComplexPlace K) (a : Fin n) : ℝ :=
  (Fin.snoc (d w) 1 : Fin (n + 1) → ℝ) a.castSucc / (Fin.snoc (d w) 1 : Fin (n + 1) → ℝ) a.succ
theorem iwasawaRoot_eq_diagonalRoot (g : ArchimedeanGL₃ K n) : rt g = rtd (dd g) := rfl
theorem em_fst (l : n ≤ n + 1) (a : ArchimedeanGL₃ K n) (f) : (em l ((a, f) : G K n)).1 = archimedeanEmbedding l a := by rw [ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.em_split]
theorem blockEmbedding_archimedean_isDiag (l : n ≤ n + 1) {a : ArchimedeanGL₃ K n} (ha : IsDiagonalElement₃ a) (f) : TotallyRealFunctoriality.IsDiagonalAtInfinity (em l ((a, f) : G K n)).1 := by
  rw [em_fst]
  exact ⟨fun w => by rw [RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_fst]; exact emb_diag l (isDiag_real_component ha w),
    fun w => by rw [RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_snd]; exact emb_diag l (isDiag_complex_component ha w)⟩
theorem gauge_blockEmbedding_eq_prod (l : n ≤ n + 1) (a : ArchimedeanGL₃ K n) (f) (A M : ℕ) :
    TotallyRealFunctoriality.gau A M (em l ((a, f) : G K n)).1 = ∏ w, ∏ i, rtd (dv a) w i ^ A * (1 + rtd (dv a) w i) ^ M := by
  rw [TotallyRealFunctoriality.gau, em_fst, Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun i _ => ?_
  · rw [RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_fst, norm_div, norm_emb, norm_emb]; rfl
  · rw [RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanEmbedding_snd, norm_div, norm_emb, norm_emb]; rfl
def sn (μ : Fin n → ℤ) : Fin (n + 1) → ℤ := Fin.snoc μ 0
def bv (μ : Fin n → ℤ) (i : Fin n) : ℤ := sn μ i.castSucc - sn μ i.succ
theorem snocExponent_neg (μ : Fin n → ℤ) (j) : sn (-μ) j = -sn μ j := by
  induction j using Fin.lastCases with
  | last => simp [sn]
  | cast a => simp [sn]
theorem norm_tμ (l : n ≤ n + 1) (v : Pl K) (μ : Fin n → ℤ) (j) : ‖(emb l (tμ n v μ)).val j j‖ = qv v ^ (-sn μ j) := by
  rw [norm_emb]
  induction j using Fin.lastCases with
  | last => simp [sn]
  | cast a =>
    simp only [sn, Fin.snoc_castSucc, tμ, SymplecticTransfer.diagonalGL_val, diagonal_apply_eq]
    exact SymplecticTransfer.norm_unif_zpow (F := K) v _
theorem norm_eval_finiteSimpleRoot_blockEmbedding (l : n ≤ n + 1) {T : G K n} {a : RankinSelbergTheory.Eu.IwasawaCellIndex K n} (hT : T.2 = RankinSelbergTheory.Eu.tA a) (v : Pl K) (i : Fin n) :
    ‖ev v (rtF (em l T).2 i)‖ = qv v ^ (-bv (a v) i) := by
  have e : cp v (em l T).2 = emb l (tμ n v (a v)) := by rw [RankinSelbergTheory.RootExchange₂.cp_em_eq_emb, hT, RankinSelbergTheory.Eu.cp_tA_eq_torus_element]
  have e1 : ∀ j, ‖ev v ((em l T).2.val j j)‖ = qv v ^ (-sn (a v) j) := fun j => by
    rw [← norm_tμ l v, ← e]; rfl
  have e2 : ∀ j, ‖ev v (((em l T).2)⁻¹.val j j)‖ = qv v ^ (sn (a v) j) := fun j => by
    have : cp v ((em l T).2)⁻¹ = emb l (tμ n v (-a v)) := by rw [map_inv, e, ← map_inv, SymplecticTransfer.tμ_neg]
    have k := norm_tμ l v (-a v) j
    rw [← this, snocExponent_neg, neg_neg] at k
    exact k
  rw [rtF, map_mul, norm_mul, e1, e2, bv, ← zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ v)]
  congr 1; ring
theorem neg_le_sn {μ : Fin n → ℤ} {c : ℤ} (c0 : 0 ≤ c) (h : ∀ i, -c ≤ μ i) (j) : -c ≤ sn μ j := by
  induction j using Fin.lastCases with
  | last => simpa [sn] using c0
  | cast a => simpa [sn] using h a
theorem place {A : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : A + n + 2 ≤ s) {v : Pl K} {μ : Fin n → ℤ} {c : ℕ} {y : ℝ}
    (hy : qv v ^ (-(c : ℤ)) ≤ y) (hi : ∀ i, y * qv v ^ (-bv μ i) ≤ 1) :
    qv v ^ (A * ∑ i, (bv μ i : ℝ) - s * ∑ i, (μ i : ℝ)) ≤
      Phi v (c + n * c) (qv v ^ (-2 : ℝ)) (qv v ^ (((c + n * c : ℕ) : ℝ) * (n * (s + n)))) μ := by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have hb : ∀ i, -(c : ℤ) ≤ bv μ i := fun i => by
    have h := (mul_le_mul_of_nonneg_right hy (zpow_pos q0 (-bv μ i)).le).trans (hi i)
    rw [← zpow_add₀ q0.ne'] at h
    have := (zpow_le_one_iff_right₀ q1).1 h
    omega
  have h1 : ∀ i, -((c + n * c : ℕ) : ℤ) ≤ μ i := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    intro i
    have k := SymplecticTransfer.dom_lower (m := m) (μ := μ) (c := (c : ℤ)) (L := c) (fun i j e => ?_) ?_ i
    · rw [abs_of_nonneg (Int.natCast_nonneg c)] at k
      push_cast at k ⊢
      exact k
    · have k := hb i
      have e2 : i.succ = j.castSucc := Fin.ext (by simp [e])
      rw [bv, e2] at k
      simp only [sn, Fin.snoc_castSucc] at k
      omega
    · have k := hb (Fin.last m)
      rw [bv, Fin.succ_last] at k
      simp only [sn, Fin.snoc_castSucc, Fin.snoc_last] at k
      omega
  refine loc_le hs _ h1 fun i => ?_
  have k := neg_le_sn (Int.natCast_nonneg _) h1 i.succ
  rw [bv]
  have e1 : sn μ i.castSucc = μ i := by simp [sn]
  omega
def cL (K : Type) [Field K] [NumberField K] (L : ℕ) (v : Pl K) : ℕ := ⌈Real.logb (qv v) (‖(L : Fv K v)‖⁻¹)⌉₊
theorem cL_le {L : ℕ} (hL : 0 < L) (v : Pl K) : qv v ^ (-(cL K L v : ℤ)) ≤ ‖(L : Fv K v)‖ := by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 := SymplecticTransfer.residueCard_pos₃ v
  have y0 : 0 < ‖(L : Fv K v)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hL.ne')
  have k := (Real.logb_le_iff_le_rpow q1 (inv_pos.2 y0)).1 (Nat.le_ceil (Real.logb (qv v) (‖(L : Fv K v)‖⁻¹)))
  rw [Real.rpow_natCast] at k
  rw [_root_.zpow_neg, zpow_natCast]
  exact inv_le_of_inv_le₀ y0 k
theorem cL_zero {L : ℕ} (hL : 0 < L) : ∀ᶠ v in cofinite, cL K L v = 0 := by
  let x : (FiniteAdeles₄ K)ˣ := Units.map (algebraMap K (FiniteAdeles₄ K)).toMonoidHom (Units.mk0 (L : K) (Nat.cast_ne_zero.2 hL.ne'))
  filter_upwards [(finite_mulSupport_norm_ev x).compl_mem_cofinite] with v hv
  have e : ‖ev v x.val‖ = 1 := by simpa using hv
  have e2 : ev v x.val = (L : Fv K v) := by
    show ev v (algebraMap K (FiniteAdeles₄ K) (L : K)) = _
    simp
  rw [e2] at e
  simp [cL, e]
end UnitaryConverseTheorem.UnfoldingMajorants
