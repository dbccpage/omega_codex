import Gln.ArtinConjecture.GaloisFields.RealGroups.PositiveHermitianCone.IwasawaHeight
set_option autoImplicit false
open NumberField Matrix
open scoped ComplexOrder
open ArithmeticGroupCohomology (GLq GLa rationalToAdelicGL₅ prodGL atC finiteLatticeHeight)
open UnitaryCusps.UnitarySymmetricSpace₂ (congruenceByInverse congruenceByInverse_mul normSq_det_mul_det_congruenceByInverse archimedeanHeight detF rationalToFiniteAdelic PosDefHermitianCell normalizedHeightGL actionNormalisingFactor)
open UnitaryCusps.UnitarySymmetricSpace₂.MajorantHeightValues (hermitianQuadraticValue₂ qv_congruenceByInverse qv_real_smul congruenceByInverse_smul congruenceByInverse_one_of_unitary congruenceByInverse_one_eq_diagonal posDef_diag qv_diagonal_single UTc det_eq_one_of_unitriangular inv_mulVec_single_zero_of_unitriangular det_congruenceByInverse_of_unitriangular)
open LocalHarmonicAnalysis.FlathNumberField
open ArtinGalois.RCt (HtAll CoreG nrmA_pos facG_pos facG_pow)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.t6_core
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
variable {n : ℕ}

theorem smul_posDefHermitianCell_apply {N : ℕ} (γ : GLq E N) (Q : PosDefHermitianCell E N) (w : AutomorphicRepresentationsGL.CP E) :
    (γ • Q).1 w = (actionNormalisingFactor γ : ℂ) • congruenceByInverse (atC w γ) (Q.1 w) := rfl

theorem exists_cholesky_of_posDef {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ} (hQ : Q.PosDef) :
    ∃ h : GL ι ℂ, congruenceByInverse h 1 = Q := by
  obtain ⟨C, hC⟩ := UnitaryCusps.ComplexMatrixInequalities.exists_fact hQ.posSemidef
  have hd : C.det ≠ 0 := by
    intro h0
    have := hQ.det_pos
    rw [hC, det_mul, h0, mul_zero] at this
    exact lt_irrefl _ this
  refine ⟨(GeneralLinearGroup.mkOfDetNeZero C hd)⁻¹, ?_⟩
  rw [congruenceByInverse, inv_inv, Matrix.mul_one, hC]
  rfl

theorem complexComponent_rational₂ (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ) (w : AutomorphicRepresentationsGL.CP E) (γ : GL (Fin n) E) :
    GeneralLinearGroup.map (eC w) ((adK χ).rat γ) = atC w γ := Units.ext rfl

theorem finitePart_rational₃ (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ) (γ : GL (Fin n) E) :
    pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((adK χ).rat γ) = rationalToAdelicGL₅ E n γ := Units.ext rfl

theorem finitePart_splitTorus₂ (t : Fin n → ℝ) : pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (aT t) = 1 := by
  refine Units.ext ?_
  ext i j
  by_cases h : i = j
  · subst h; simp [LocalHarmonicAnalysis.FlathNumberField.aT, LocalHarmonicAnalysis.Red.dU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA]
  · simp [LocalHarmonicAnalysis.FlathNumberField.aT, LocalHarmonicAnalysis.Red.dU, LocalHarmonicAnalysis.FlathNumberField.eU, LocalHarmonicAnalysis.FlathNumberField.eA, h, one_apply]

theorem complexComponent_unitary_of_mem_maximalCompact {k : GL (Fin n) (AdeleRingProduct E)} (hk : k ∈ AdelicMaximalCompact₂ E (Fin n)) (w : AutomorphicRepresentationsGL.CP E) :
    (GeneralLinearGroup.map (eC w) k).val * (GeneralLinearGroup.map (eC w) k).valᴴ = 1 :=
  (mem_adelicMaximalCompact_iff.1 hk).1.2 w

def GG (h : AutomorphicRepresentationsGL.CP E → GL (Fin n) ℂ) (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : GL (Fin n) (AdeleRingProduct E) := jG ((fun _ => 1, h), g)
theorem complexComponent_ofComponents (h : AutomorphicRepresentationsGL.CP E → GL (Fin n) ℂ) (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : AutomorphicRepresentationsGL.CP E) :
    GeneralLinearGroup.map (eC w) (GG h g) = h w := rfl
theorem finitePart_ofComponents (h : AutomorphicRepresentationsGL.CP E → GL (Fin n) ℂ) (g : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (GG h g) = g := rfl

theorem key (χ : ArchimedeanCompletionProduct E →ₐ[ℝ] ℂ) (x : PosDefHermitianCell E (n + 1)) (hh : AutomorphicRepresentationsGL.CP E → GL (Fin (n + 1)) ℂ)
    (hx : ∀ w, x.1 w = congruenceByInverse (hh w) 1) (g : GL (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (γ : GLq E (n + 1))
    (u : GL (Fin (n + 1)) (AdeleRingProduct E)) (t : Fin (n + 1) → ℝ) (d : Fin (n + 1) → (AdeleRingProduct E)ˣ) (k : GL (Fin (n + 1)) (AdeleRingProduct E))
    (hk : k ∈ AdelicMaximalCompact₂ E (Fin (n + 1))) (e : (adK χ).rat γ * GG hh g = u * aT t * (LocalHarmonicAnalysis.Red.dU d * k))
    (t' : Fin (n + 1) → ℝ) (m : ℝ) (ht : ∀ i, t' i = t i - m) : γ • x = Phi (u, d, t') := by
  have e' : (adK χ).rat γ * GG hh g = u * (aT t * LocalHarmonicAnalysis.Red.dU d) * k := by rw [e]; group
  refine phi_eq _ _ (actionNormalisingFactor γ * Real.exp (-m) ^ 2) (mul_pos (facG_pos γ) (pow_pos (Real.exp_pos _) 2)) fun w => ?_
  rw [smul_posDefHermitianCell_apply, hx w, ← congruenceByInverse_mul, ← complexComponent_rational₂ χ w γ, ← complexComponent_ofComponents hh g w, ← map_mul, e', map_mul, map_mul, congruenceByInverse_mul,
    congruenceByInverse_mul, congruenceByInverse_one_of_unitary (complexComponent_unitary_of_mem_maximalCompact hk w), congruenceByInverse_one_eq_diagonal _ _ (inv_torus_eq_diagonal d t w),
    show congruenceByInverse (GeneralLinearGroup.map (eC w) u) _ = UnnormalisedHermitianForm (u, d, t) w from rfl,
    unnormalisedHermitianForm_shift u d t' t (-m) (fun i => by rw [ht]; ring), smul_smul, Complex.ofReal_mul]

theorem continuous_finitePartGL : Continuous (pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (ι := Fin n)) :=
  glmap_cont (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) continuous_snd

theorem S_cpt {ω : Set (GL (Fin n) (AdeleRingProduct E))} {Es : Set (Fin n → (AdeleRingProduct E)ˣ)} (hω : IsCompact ω) (hE : IsCompact Es) :
    IsCompact ((fun p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
      pF p.1 * (pF (LocalHarmonicAnalysis.Red.dU p.2.1) * p.2.2)) '' (ω ×ˢ Es ×ˢ (AutomorphicRepresentationsGL.Loc.Kf E (Fin n) : Set _))) := by
  refine (hω.prod (hE.prod AutomorphicRepresentationsGL.Loc.Kf_compact)).image ?_
  have h1 : Continuous fun p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
      pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) p.1 := continuous_finitePartGL.comp continuous_fst
  have h2 : Continuous fun p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) =>
      pF (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (LocalHarmonicAnalysis.Red.dU p.2.1) :=
    continuous_finitePartGL.comp (LocalHarmonicAnalysis.Red.continuous_dU.comp (continuous_fst.comp continuous_snd))
  have h3 : Continuous fun p : GL (Fin n) (AdeleRingProduct E) × (Fin n → (AdeleRingProduct E)ˣ) × GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) => p.2.2 :=
    continuous_snd.comp continuous_snd
  exact h1.mul (h2.mul h3)

theorem archimedeanHeight_smul {ι : Type} [Fintype ι] [DecidableEq ι] (c : ℝ) (Q : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : ι → E) :
    archimedeanHeight (fun w => (c : ℂ) • Q w) v = c ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * archimedeanHeight Q v := by
  unfold archimedeanHeight
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

theorem normalizedHeightGL_inv (h : HtAll) {N : ℕ} (hN : 0 < N) (γ : GLq E N) (x : PosDefHermitianCell E N) (g : GLa E N) (v : Fin N → E) :
    normalizedHeightGL (γ • x) (rationalToAdelicGL₅ E N γ * g) (γ.val *ᵥ v) = normalizedHeightGL x g v := by
  obtain ⟨-, -, -, -, -, -, h7, h8, h9⟩ := h E (Fin N)
  have a : archimedeanHeight (γ • x).1 (γ.val *ᵥ v) = actionNormalisingFactor γ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * archimedeanHeight x.1 v := by
    rw [show (γ • x).1 = fun w => ((actionNormalisingFactor γ : ℝ) : ℂ) • congruenceByInverse (atC w γ) (x.1 w) from rfl, archimedeanHeight_smul, (h9 γ x.1 g v).1]
  have b : finiteLatticeHeight (rationalToAdelicGL₅ E N γ * g) (γ.val *ᵥ v) = finiteLatticeHeight g v := (h9 γ x.1 g v).2
  have c : detF (rationalToAdelicGL₅ E N γ * g) = detF (rationalToFiniteAdelic γ) * detF g := (h7 _ _).2
  have d1 : 0 < detF (rationalToFiniteAdelic γ) := (h7 _ 1).1
  have dg : 0 < detF g := (h7 _ 1).1
  have X : actionNormalisingFactor γ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * detF (rationalToFiniteAdelic γ) ^ (N : ℝ)⁻¹ = 1 := by
    have hX : 0 ≤ actionNormalisingFactor γ ^ Fintype.card (AutomorphicRepresentationsGL.CP E) * detF (rationalToFiniteAdelic γ) ^ (N : ℝ)⁻¹ :=
      mul_nonneg (pow_nonneg (facG_pos γ).le _) (Real.rpow_nonneg d1.le _)
    refine (pow_eq_one_iff_of_nonneg hX hN.ne').1 ?_
    rw [mul_pow, ← pow_mul, mul_comm (Fintype.card _) N, facG_pow, Real.rpow_inv_natCast_pow d1.le hN.ne', mul_comm]
    exact h8 γ
  unfold normalizedHeightGL
  rw [a, b, c, Real.mul_rpow d1.le dg.le]
  linear_combination (archimedeanHeight x.1 v * finiteLatticeHeight g v * detF g ^ (N : ℝ)⁻¹) * X

theorem s_le {ε s B Fm P F : ℝ} {N : ℕ} (hε : 0 < ε) (hN : 1 ≤ N) (hP : P ≤ B) (hB0 : 0 ≤ B) (hF0 : 0 ≤ F)
    (hF : F ≤ Fm) (h : ε ≤ Real.exp (-s) ^ N * P * F) : s ≤ max 0 (B * Fm / ε) := by
  rcases le_or_gt s 0 with hs | hs
  · exact hs.trans (le_max_left _ _)
  refine le_max_of_le_right ?_
  have X0 : 0 < Real.exp (-s) := Real.exp_pos _
  have X1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hXN : Real.exp (-s) ^ N ≤ Real.exp (-s) := pow_le_of_le_one X0.le X1 (by omega)
  have h' : ε ≤ Real.exp (-s) ^ N * (P * F) := by rw [← mul_assoc]; exact h
  have hPF : 0 ≤ P * F := by
    by_contra hc
    have hc : P * F < 0 := lt_of_not_ge hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (pow_pos X0 N).le hc.le]
  have h1 : ε ≤ Real.exp (-s) * (B * Fm) :=
    h'.trans (mul_le_mul hXN (mul_le_mul hP hF hF0 hB0) hPF X0.le)
  have h2 : Real.exp s * ε ≤ B * Fm := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have h3 := Real.add_one_le_exp s
  rw [le_div_iff₀ hε]
  nlinarith

theorem covby_succ {n k : ℕ} (hk : k + 1 < n + 1) :
    (⟨k, by omega⟩ : Fin (n + 1)) ⋖ ⟨k + 1, hk⟩ :=
  ⟨Fin.mk_lt_mk.2 (by omega), fun c h1 h2 => by rw [Fin.lt_def] at h1 h2; simp at h1 h2; omega⟩

theorem t_bounds {n : ℕ} (t : Fin (n + 1) → ℝ) (c T0 : ℝ) (hc : 0 ≤ c) (hT : 0 ≤ T0) (h0 : t 0 ≤ T0)
    (hs : ∀ k (hk : k + 1 < n + 1), t ⟨k + 1, hk⟩ ≤ t ⟨k, by omega⟩ + c) (hsum : ∑ i, t i = 0) (i : Fin (n + 1)) :
    t i ∈ Set.Icc (-((n + 1) * (T0 + n * c))) ((n + 1) * (T0 + n * c)) := by
  have up : ∀ k (hk : k < n + 1), t ⟨k, hk⟩ ≤ T0 + k * c := by
    intro k
    induction k with
    | zero => intro hk; simpa using h0
    | succ k ih =>
      intro hk
      have := hs k hk
      have := ih (by omega)
      push_cast
      linarith
  have hU : ∀ j : Fin (n + 1), t j ≤ T0 + n * c := fun j => by
    have := up j.val j.isLt
    have hj : (j.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    nlinarith
  have hU0 : 0 ≤ T0 + n * c := add_nonneg hT (mul_nonneg (Nat.cast_nonneg _) hc)
  have e := Finset.add_sum_erase Finset.univ t (Finset.mem_univ i)
  have s1 : ∑ j ∈ Finset.univ.erase i, t j ≤ (Finset.univ.erase i).card • (T0 + n * c) :=
    Finset.sum_le_card_nsmul _ _ _ fun j _ => hU j
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1
  push_cast at s1
  constructor <;> nlinarith [hU i]

end ArtinGaloisProofs.t6_core
