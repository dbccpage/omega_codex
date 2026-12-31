import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.SphericalFunctionalEquation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.SphericalLaurentFactors
open AdelicSymplecticBasics
open LocalZetaIntegrals
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
section
variable {v : Pf F S0} (ℒ) (𝒲 : Submodule ℂ (Sp n (Fv F v.1) → ℂ)) (𝔣 : Fam n v.1)
theorem liL : Laurent (qv v.1) fun z : 𝔣.Z => iL ℒ 𝒲 𝔣 fun i => z i + 1 / 2 :=
  LC.laurent_finset_prod₂ _ fun i _ => lpoly (lq (one_lt_residueCard₇ _) i (-1) (-(1 / 2)) fun z => by push_cast; ring) _
theorem lgD : Laurent (qv v.1) (gD ℒ 𝒲 𝔣) :=
  LC.laurent_finset_prod₂ _ fun i _ => lpoly (lq (one_lt_residueCard₇ _) i 1 (-(1 / 2)) fun z => by push_cast; ring) _
theorem laurent_epsilon_shift_half : Laurent (qv v.1) fun z : 𝔣.Z => eps ℒ 𝒲 𝔣 fun i => z i + 1 / 2 :=
  LC.laurent_finset_prod₂ _ fun i _ => (Laurent.const _).mul (lq (one_lt_residueCard₇ _) i (-(ℒ v 𝒲 𝔣.β i (𝔣.δ i)).k)
    (-((ℒ v 𝒲 𝔣.β i (𝔣.δ i)).k * (1 / 2))) fun z => by push_cast; ring)
theorem lgN : Laurent (qv v.1) (gN ℒ 𝒲 𝔣) := (laurent_epsilon_shift_half ℒ 𝒲 𝔣).mul (liL ℒ 𝒲 𝔣)
end
variable {σ : Submodule ℂ (GA F S0 n → ℂ)} {𝒲 : WMs S0 n}
theorem basic (hb : LBasic ψ m σ0 ℒ) (h1 : InT ψ m σ0 σ) (h2 : IsComp ψ m σ 𝒲) {v} (𝔣 : Fam n v.1) :
    (∀ z, eps ℒ (𝒲 v) 𝔣 z ≠ 0) ∧ NonzeroOnDiagonalLines (gN ℒ (𝒲 v) 𝔣) ∧ NonzeroOnDiagonalLines (gD ℒ (𝒲 v) 𝔣) := by
  have hq := one_lt_residueCard₇ v.1
  obtain ⟨θ, -, h⟩ := hb σ 𝒲 h1 h2 v
  have e : ∀ z, eps ℒ (𝒲 v) 𝔣 z ≠ 0 := fun z =>
    Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (h _ i _).1 (q_ne hq _)
  refine ⟨e, nonzeroOnDiagonalLines_mul hq (laurent_epsilon_shift_half ℒ _ 𝔣) (liL ℒ _ 𝔣) (fun _ => ⟨0, e _⟩) (nonzeroOnDiagonalLines_prod hq _
    (fun i => lpoly (lq hq i (-1) (-(1 / 2)) fun z => by push_cast; ring) _) fun i _ =>
      nonzeroOnDiagonalLines_polynomial_eval hq ((h _ i _).2.1 _ (Or.inl rfl)).1 fun z₀ w => ⟨-w - z₀ i - 1 / 2, by ring⟩), ?_⟩
  unfold gD iLd
  exact nonzeroOnDiagonalLines_prod hq _ (fun i => lpoly (lq hq i 1 (-(1 / 2)) fun z => by push_cast; ring) _) fun i _ =>
      nonzeroOnDiagonalLines_polynomial_eval hq ((h _ i _).2.1 _ (Or.inr rfl)).1 fun z₀ w => ⟨w - z₀ i + 1 / 2, by ring⟩
theorem ctx (I : InputsLoc ψ m σ0 ℒ M) (hl : LocAll ψ M) (h1 : InT ψ m σ0 σ) (h2 : IsComp ψ m σ 𝒲) {v}
    {𝔣 : Fam n v.1} {Λ} (hΛ : 𝔣.Jac (ψ.loc v) Λ) : ∃ θ, 0 ≤ θ ∧ JacquetExponentBoundSp (𝒲 v) θ ∧ Ctx (M v) (𝒲 v) Λ θ := by
  obtain ⟨θ, hθ, hE⟩ := I.2.2.2.1 σ 𝒲 h1 h2 v
  have hE' : JacquetExponentBoundSp (𝒲 v) (max θ 0) := fun i lam a b c => (hE i lam a b c).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ _).le
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))) (Real.rpow_nonneg (LC.δinv_pos _).le _))
  have J := (I.2.2.2.2.2 v).2 𝔣
  exact ⟨_, le_max_right _ _, hE', (hl v).1.1, ((hl v).1.2.2 𝔣).1, h2.1 v, hΛ, max_lt hθ (by norm_num),
    J.2.2.2.2.2.1, (((hl v).2.2.1 𝔣).2.2 _).1 _ (le_max_right _ _) (h2.1 v) hE' J.2.1 J.2.2.1 Λ hΛ⟩
theorem gam (I : InputsLoc ψ m σ0 ℒ M) (hl : LocAll ψ M) (h1 : InT ψ m σ0 σ) (h2 : IsComp ψ m σ 𝒲) {v}
    {𝔣 : Fam n v.1} {Λ} (hΛ : 𝔣.Jac (ψ.loc v) Λ) : ∃ a b, IsGamma (M v) 𝔣 (𝒲 v) Λ a b := by
  obtain ⟨θ, h0, hE, C⟩ := ctx I hl h1 h2 hΛ
  obtain ⟨-, a, b, c, -, d, e, f, g, -⟩ := (I.2.2.2.2.2 v).2 𝔣
  exact (hl v).2.2.2 𝔣 _ θ h0 C.lt C.wm hE a b c d e f g Λ hΛ
theorem ramifiedSectionDualSide_of_local (I : InputsLoc ψ m σ0 ℒ M) (hb : LBasic ψ m σ0 ℒ) (hl : LocAll ψ M) : RamifiedSectionDualSide ψ m σ0 ℒ M := by
  intro c v 𝔣 Λ cn cd hΛ ⟨ln, ld, _, nd, h31⟩ D
  have hq := one_lt_residueCard₇ v.1
  by_cases lD : Laurent (qv v.1) D
  swap
  · exact ⟨_, _, Laurent.const 1, Laurent.const 0, fun _ => ⟨0, one_ne_zero⟩,
      fun _ _ _ _ _ hM => absurd hM.1 lD⟩
  obtain ⟨a₀, b₀, la₀, lb₀, -, nb₀, hI⟩ := ((I.2.2.2.2.2 v).2 𝔣).2.2.2.2.2.2.1 Λ hΛ true
  refine ⟨_, _, ld.mul lb₀, (ln.mul la₀).mul lD, nonzeroOnDiagonalLines_mul hq ld lb₀ nd nb₀,
    fun f' k ρ f hf hM σ 𝒲 h1 h2 W hW Φ => ?_⟩
  obtain ⟨θ, h0, hE, C⟩ := ctx I hl h1 h2 hΛ
  obtain ⟨hc, a, b, ⟨la, lb, -, nb, η, hη, fe⟩, e⟩ := h31 σ 𝒲 h1 h2
  have rp := (((RC.sum hq Finset.univ fun l => (C.rcP (hM.2.2.1 l).2 hW Φ).mulL hq (hM.2.2.1 l).1).mulL hq
    (ld.mul lb₀)).mul (RC.of hq (liL ℒ (𝒲 v) 𝔣)))
  have rm := ((C.rcM hf hW Φ).mulL hq ((ln.mul la₀).mul lD)).mul (RC.of hq (lgD ℒ (𝒲 v) 𝔣))
  have lE := (Laurent.const (c 𝒲 v)).mul (laurent_epsilon_shift_half ℒ (𝒲 v) 𝔣)
  have sub' := strip_eq (σ := Fin 𝔣.β.r) θ ▸ strip_mono (σ := Fin 𝔣.β.r) (min_le_right η (1 / 2 - θ))
  refine glue hq C.lt hη rp rm lE (fun z => mul_ne_zero hc ((basic hb h1 h2 𝔣).1 _))
    (cancel hq lb (ne_zero_of_nonzeroOnDiagonalLines nb) (strip_open _) (rm.1.mono fun _ h => (sub' h).2)
      ((rp.mulL hq lE).1.mono fun _ h => (sub' h).1) fun z hz => ?_)
  have e1 := dualFE C la lb la₀ lb₀ fe hI hW Φ hf hM z hz
  have e2 := e z
  rw [gN] at e2
  linear_combination (b₀ z * ∑ l, ρ l z * VectorSectionZeta (M v) 𝔣 Λ false W Φ (f l) z) * e2 - cn z * gD ℒ (𝒲 v) 𝔣 z * e1
theorem sat_norm (I : InputsLoc ψ m σ0 ℒ M) (hl : LocAll ψ M) {v} {𝔣 : Fam n v.1} (hg : 𝔣.Good (ψ.loc v))
    {χ} (hχ : 𝔣.IsSat χ) : ∀ i, ‖χ i‖ = 1 := by
  obtain ⟨χ', h, h'⟩ := (((hl v).1.2.1 hg.1).2 𝔣 hg.2 ((I.2.2.2.2.2 v).2 𝔣).2.1).1
  rwa [LC.sat_unique hχ h]
theorem sph' (I : InputsLoc ψ m σ0 ℒ M) (hl : LocAll ψ M) {v} {𝔣 : Fam n v.1} {Λ : 𝔣.Lam} {θ} {𝒲}
    (C : Ctx (M v) 𝒲 Λ θ) (h0 : 0 ≤ θ) (hE : JacquetExponentBoundSp 𝒲 θ) (hg : 𝔣.Good (ψ.loc v)) {χ} (hχ : 𝔣.IsSat χ)
    {W' : 𝔣.Z → _} {f f' : 𝔣.Z → (M v).G → _} (hf : ∀ z, IsCasselmanShalika (ψ.loc v) (𝔣.y χ z) (W' z) ∧
      IsSph (M v) (W' z) (f z) ∧ IsSph (M v) (dualWhittaker₂ (W' z)) (f' z)) {W} (hW : W ∈ 𝒲) (Φ) :
    RC (qv v.1) (shiftedOrthantTubeDomain _ θ) (fun z => Zeta (M v) W Φ (f z)) ∧
    RC (qv v.1) (-shiftedOrthantTubeDomain _ θ) (fun z => Zeta (M v) W Φ (f' z)) ∧
    ∀ a b η, Laurent (qv v.1) a → Laurent (qv v.1) b → GammaFunctionalEquation (M v) 𝒲 Λ a b η →
      ∀ z ∈ strip _ (min η (1 / 2 - θ)), iSym (𝔣.y χ z) 1 * a z * Zeta (M v) W Φ (f z) =
        b z * iSym (𝔣.y χ z) (qv v.1 : ℂ)⁻¹ * Zeta (M v) W Φ (f' z) :=
  have J := (I.2.2.2.2.2 v).2 𝔣
  have Z := (hl v).2.2.1 𝔣
  sph C h0 hg hχ (hl v).1.2.1 J.2.1 J.2.2.2.2.1 (Z.2.1 J.2.1 J.2.2.2.2.2.2.2.2.2) Z.1 I.2.2.1
    (Z.2.2 _).2.1 I.2.1 hE hf hW Φ
theorem unramifiedSectionNormalisation_of_local (I : InputsLoc ψ m σ0 ℒ M) (hb : LBasic ψ m σ0 ℒ) (hl : LocAll ψ M) : UnramifiedSectionNormalisation ψ m σ0 ℒ M := by
  intro c v 𝔣 Λ χ hΛ hg hχ ⟨_, _, _, _, h31⟩ W' f f' hf σ 𝒲 h1 h2 W hW Φ
  have hq := one_lt_residueCard₇ v.1
  have hn := sat_norm I hl hg hχ
  obtain ⟨θ, h0, hE, C⟩ := ctx I hl h1 h2 hΛ
  obtain ⟨hc, a, b, ⟨la, lb, -, nb, η, hη, fe⟩, e⟩ := h31 σ 𝒲 h1 h2
  obtain ⟨r1, r2, r3⟩ := sph' I hl C h0 hE hg hχ hf hW Φ
  have n1 : ∀ z ∈ shiftedOrthantTubeDomain _ θ, _ := fun z hz => iSym_ne hn h0 (z := z) hz
  have n2 : ∀ z ∈ -shiftedOrthantTubeDomain _ θ, iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹ ≠ 0 := fun z hz => by
    rw [← familyParameter_inv_neg]; exact iSym_ne (by simp [hn]) h0 hz
  have rp := ((RC.inv hq (lS χ _) (ne_zero_of_nonzeroOnDiagonalLines (nS χ _)) n1).mul r1).mul (RC.of hq (liL ℒ (𝒲 v) 𝔣))
  have rm := ((RC.inv hq (lSd χ _) (ne_zero_of_nonzeroOnDiagonalLines (nSd χ _)) n2).mul r2).mul (RC.of hq (lgD ℒ (𝒲 v) 𝔣))
  have lE := (Laurent.const (c 𝒲 v)).mul (laurent_epsilon_shift_half ℒ (𝒲 v) 𝔣)
  have sub' := strip_eq (σ := Fin 𝔣.β.r) θ ▸ strip_mono (σ := Fin 𝔣.β.r) (min_le_right η (1 / 2 - θ))
  refine glue hq C.lt hη rp rm lE (fun z => mul_ne_zero hc ((basic hb h1 h2 𝔣).1 _))
    (cancel hq lb (ne_zero_of_nonzeroOnDiagonalLines nb) (strip_open _) (rm.1.mono fun _ h => (sub' h).2)
      ((rp.mulL hq lE).1.mono fun _ h => (sub' h).1) fun z hz => ?_)
  have e1 := r3 a b η la lb fe z hz
  have e2 := e z
  have m1 := n1 z (sub' hz).1
  have m2 := n2 z (sub' hz).2
  rw [gN] at e2
  beta_reduce at e2
  refine mul_left_cancel₀ (mul_ne_zero m1 m2) ?_
  have i1 := mul_inv_cancel₀ m1
  have i2 := mul_inv_cancel₀ m2
  linear_combination Zeta (M v) W Φ (f z) * e2 - gD ℒ (𝒲 v) 𝔣 z * e1 +
    iSym (𝔣.y χ z) (qv v.1 : ℂ)⁻¹ * b z * Zeta (M v) W Φ (f' z) * gD ℒ (𝒲 v) 𝔣 z * i2 -
    iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹ * b z * c 𝒲 v * (eps ℒ (𝒲 v) 𝔣 fun i => z i + 1 / 2) *
      Zeta (M v) W Φ (f z) * (iL ℒ (𝒲 v) 𝔣 fun i => z i + 1 / 2) * i1
theorem unr (I : InputsLoc ψ m σ0 ℒ M) (hb : LBasic ψ m σ0 ℒ) (hl : LocAll ψ M) (h1 : InT ψ m σ0 σ)
    (h2 : IsComp ψ m σ 𝒲) {v} {𝔣 : Fam n v.1} {Λ} (hΛ : 𝔣.Jac (ψ.loc v) Λ) (hg : 𝔣.Good (ψ.loc v)) {χ}
    (hχ : 𝔣.IsSat χ) {W} (hW : W ∈ 𝒲 v) (hs : IsNormalizedSphericalSp W) {a b} (hG : IsGamma (M v) 𝔣 (𝒲 v) Λ a b) (z) :
    iSym (𝔣.y χ z) 1 * a z * gD ℒ (𝒲 v) 𝔣 z =
      iSym (fun i => (𝔣.y χ z i)⁻¹) (qv v.1 : ℂ)⁻¹ * b z * gN ℒ (𝒲 v) 𝔣 z := by
  have hq := one_lt_residueCard₇ v.1
  have q0 : (qv v.1 : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v.1
  have hn := sat_norm I hl hg hχ
  have J := (I.2.2.2.2.2 v).2 𝔣
  have Z := (hl v).2.2.1 𝔣
  have S := (hl v).1.2.1 hg.1
  obtain ⟨θ, h0, hE, C⟩ := ctx I hl h1 h2 hΛ
  obtain ⟨la, lb, -, -, η, hη, fe⟩ := hG
  obtain ⟨-, ξ, hξ, hK, hξ0, -⟩ := S.2 𝔣 hg.2 J.2.1
  obtain ⟨_, _, -, h⟩ := (J.2.2.2.2.1 hg χ hχ Λ hΛ ξ hξ hK hξ0).1
  choose W' hW' _ using h
  have s1 := fun z => (Z.1 hg.1 I.2.2.1).1 _ _ (y_ne hn z) (hW' z)
  have s2 := fun z => (Z.1 hg.1 I.2.2.1).1 _ _ (fun i => inv_ne_zero (y_ne hn z i)) (s1 z).2
  choose f hf using fun z => (S.1 0 _ (s1 z).1.2).exists
  choose f' hf' using fun z => (S.1 0 _ (s2 z).1.2).exists
  have r3 := (sph' I hl C h0 hE hg hχ (fun z => ⟨hW' z, hf z, hf' z⟩) hW (integralIndicatorSchwartz n v.1)).2.2 a b η la lb fe
  obtain ⟨t, ht, hP⟩ := I.2.2.2.2.1 σ 𝒲 h1 h2 v hg.1 W hW hs
  obtain ⟨θ', hθ', hB⟩ := hb σ 𝒲 h1 h2 v
  have bij : Function.Bijective 𝔣.β.blk := ⟨hg.2.1, 𝔣.β.surj⟩
  have he : ∀ z, eps ℒ (𝒲 v) 𝔣 z = 1 := fun z => Finset.prod_eq_one fun i _ => by
    obtain ⟨x, hx⟩ := 𝔣.β.surj i
    obtain ⟨e1, e2⟩ := (hB 𝔣.β i (𝔣.δ i)).2.2 hg.1.2 hg.1.1 ⟨W, hW, hs⟩
      (Fintype.card_eq_one_iff.2 ⟨⟨x, hx⟩, fun y => Subtype.ext (bij.1 (y.2.trans hx.symm))⟩) (hg.2.2 i)
    simp [e1, e2]
  have t0 : ∀ a, soEig t a ≠ 0 := by rintro (_ | a | a) <;> simp [soEig]
  have hb' : ∀ a (i : Fin n) (y : ℂ) (x : ℝ), x < 1 / 2 - θ' → ‖y‖ = qv v.1 ^ x →
      ‖soEig t a * y‖ < qv v.1 ^ (1 / 2 : ℝ) := fun a i y x hx hy => by
    have c0 : χ (𝔣.β.blk i) ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
    have := ((hB 𝔣.β (𝔣.β.blk i) (𝔣.δ _)).2.1 _ (Or.inl rfl)).2.2 (soEig t a * χ (𝔣.β.blk i))⁻¹ (by
      rw [(hP 𝔣 χ hg.2 hχ _ _).1]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [mul_inv_cancel₀ (mul_ne_zero (t0 a) c0), sub_self]))
    rw [norm_inv, norm_mul, hn, mul_one, Real.rpow_neg (residueCard_pos₃ _).le,
      inv_le_inv₀ (Real.rpow_pos_of_pos (residueCard_pos₃ _) _) (norm_pos_iff.2 (t0 a))] at this
    rw [norm_mul, hy]
    refine (mul_le_mul_of_nonneg_right this (Real.rpow_nonneg (residueCard_pos₃ _).le _)).trans_lt ?_
    rw [← Real.rpow_add (residueCard_pos₃ _)]
    exact Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
  have lA := ((lS χ 1).mul la).mul (lgD ℒ (𝒲 v) 𝔣)
  have lB := ((lSd χ (qv v.1 : ℂ)⁻¹).mul lb).mul (lgN ℒ (𝒲 v) 𝔣)
  have lX := lS χ (qv v.1 : ℂ)⁻¹
  refine laurent_mul_left_cancel₂ hq lX (ne_zero_of_nonzeroOnDiagonalLines (nS χ _)) lA lB (laurent_eq_of_eqOn_open hq (lX.mul lA) (lX.mul lB)
    (strip_open (min (min η (1 / 2 - θ)) (1 / 2 - θ')))
    (strip_ne (lt_min (lt_min hη (by linarith [C.lt])) (by linarith))) fun z hz => ?_) z
  have hz2 := fun i => abs_lt.1 (strip_mono (min_le_right _ _) hz i)
  have e1 := r3 z (strip_mono (min_le_left _ _) hz)
  have e2 := (Z.2.2 _).2.2 hg.1 I.1 I.2.1 C.wm W hW hs t _ _ _ (integralIndicatorSchwartz n v.1) ht (hW' z) (y_ne hn z) (hf z) rfl
    fun a i => hb' a i _ _ (by linarith [(hz2 (𝔣.β.blk i)).1]) (norm_y hn z i)
  have e3 := (Z.2.2 _).2.2 hg.1 I.1 I.2.1 C.wm W hW hs t _ _ _ (integralIndicatorSchwartz n v.1) ht (s1 z).2
    (fun i => inv_ne_zero (y_ne hn z i)) (hf' z) rfl fun a i => hb' a i _ _ (hz2 (𝔣.β.blk i)).2 (by
      rw [norm_inv, norm_y hn, Real.rpow_neg (residueCard_pos₃ _).le, inv_inv])
  have p1 : ∏ a, ∏ i, (1 - soEig t a * 𝔣.y χ z i * (qv v.1 : ℂ) ^ (-1 / 2 : ℂ)) =
      iL ℒ (𝒲 v) 𝔣 fun i => z i + 1 / 2 := by
    rw [Finset.prod_comm]
    refine Fintype.prod_bijective _ bij _ _ fun i => ?_
    rw [(hP 𝔣 χ hg.2 hχ _ _).1]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [neg_add, Complex.cpow_add _ _ q0, Fam.y, neg_div]; ring
  have p2 : ∏ a, ∏ i, (1 - soEig t a * (𝔣.y χ z i)⁻¹ * (qv v.1 : ℂ) ^ (-1 / 2 : ℂ)) = gD ℒ (𝒲 v) 𝔣 z := by
    rw [Finset.prod_comm]
    refine Fintype.prod_bijective _ bij _ _ fun i => ?_
    rw [(hP 𝔣 χ hg.2 hχ _ _).2]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [neg_sub, sub_eq_add_neg (z _), Complex.cpow_add _ _ q0, Fam.y, neg_div, Complex.cpow_neg _ (z _),
      mul_inv, inv_inv]; ring
  rw [p1] at e2
  rw [p2] at e3
  rw [gN, he, ← e3]
  linear_combination (iL ℒ (𝒲 v) 𝔣 fun i => z i + 1 / 2) * gD ℒ (𝒲 v) 𝔣 z * e1 -
    iSym (𝔣.y χ z) 1 * a z * gD ℒ (𝒲 v) 𝔣 z * e2
theorem odd_ev (ψ : GlobalAddCharacter F S0) : ∀ᶠ v in cofinite, OddUnram v.1 (ψ.loc v) := by
  filter_upwards [ψ.unram, eventually_norm_finiteAdeleEval_unit_eq_one (Units.map (toFiniteAdelesAway F S0).toMonoidHom (Units.mk0 2 two_ne_zero))] with v h h'
  refine ⟨?_, h⟩
  change ‖finiteAdeleEval v (toFiniteAdelesAway F S0 2)‖ = 1 at h'
  rwa [map_ofNat, map_ofNat] at h'
theorem symmetricSquareGammaIdentity_holds (I : InputsLoc ψ m σ0 ℒ M) (hb : LBasic ψ m σ0 ℒ) (hl : LocAll ψ M) : SymmetricSquareGammaIdentity ψ m σ0 ℒ M := by
  classical
  intro h31
  have sat : ∀ v (𝔣 : Fam n v.1), 𝔣.Good (ψ.loc v) → ∃ χ, 𝔣.IsSat χ := fun v 𝔣 hg =>
    (((hl v).1.2.1 hg.1).2 𝔣 hg.2 ((I.2.2.2.2.2 v).2 𝔣).2.1).1.imp fun _ h => h.1
  by_cases hT : ∃ σ 𝒲, InT ψ m σ0 σ ∧ IsComp ψ m σ 𝒲
  swap
  · refine ⟨1, ∅, fun σ 𝒲 h1 h2 => (hT ⟨σ, 𝒲, h1, h2⟩).elim, fun v 𝔣 Λ _ => ?_⟩
    by_cases hg : 𝔣.Good (ψ.loc v)
    · obtain ⟨χ, hχ⟩ := sat v 𝔣 hg
      exact ⟨_, _, ⟨lS χ 1, lSd χ _, nS χ 1, nSd χ _, fun σ 𝒲 h1 h2 => (hT ⟨σ, 𝒲, h1, h2⟩).elim⟩,
        fun _ _ χ' h z => by rw [LC.sat_unique h hχ]; exact ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, ⟨Laurent.const 1, Laurent.const 1, fun _ => ⟨0, one_ne_zero⟩, fun _ => ⟨0, one_ne_zero⟩,
        fun σ 𝒲 h1 h2 => (hT ⟨σ, 𝒲, h1, h2⟩).elim⟩, fun _ h => absurd h hg⟩
  obtain ⟨σ', 𝒲', h1', h2'⟩ := hT
  choose! c c0 c1 c2 c3 using fun (𝒲 : WMs S0 n) (h : ∃ σ, InT ψ m σ0 σ ∧ IsComp ψ m σ 𝒲) =>
    h31 _ 𝒲 σ' 𝒲' h.choose_spec.1 h.choose_spec.2 h1' h2'
  refine ⟨c, (eventually_cofinite.1 h2'.2.1).toFinset, fun σ 𝒲 h1 h2 => ⟨?_, c2 𝒲 ⟨σ, h1, h2⟩⟩,
    fun v 𝔣 Λ hΛ => ?_⟩
  · filter_upwards [odd_ev ψ, h2.2.1, h2'.2.1] with v a b d using c1 𝒲 ⟨σ, h1, h2⟩ v a b d
  have hq := one_lt_residueCard₇ v.1
  obtain ⟨a', b', hG'⟩ := gam I hl h1' h2' hΛ
  obtain ⟨-, nN, nD⟩ := basic hb h1' h2' 𝔣
  have lN := hG'.2.1.mul (lgN ℒ (𝒲' v) 𝔣)
  have nN' := nonzeroOnDiagonalLines_mul hq hG'.2.1 (lgN ℒ (𝒲' v) 𝔣) hG'.2.2.2.1 nN
  by_cases hg : v ∉ (eventually_cofinite.1 h2'.2.1).toFinset ∧ 𝔣.Good (ψ.loc v)
  · obtain ⟨χ, hχ⟩ := sat v 𝔣 hg.2
    obtain ⟨W, hW, hs⟩ : ∃ W ∈ 𝒲' v, IsNormalizedSphericalSp W := by simpa using hg.1
    refine ⟨_, _, ⟨lS χ 1, lSd χ _, nS χ 1, nSd χ _, fun σ 𝒲 h1 h2 => ⟨c0 𝒲 ⟨σ, h1, h2⟩ v, ?_⟩⟩,
      fun _ _ χ' h z => by rw [LC.sat_unique h hχ]; exact ⟨rfl, rfl⟩⟩
    obtain ⟨a, b, hG⟩ := gam I hl h1 h2 hΛ
    refine ⟨a, b, hG, laurent_mul_left_cancel₂ hq lN (ne_zero_of_nonzeroOnDiagonalLines nN') (((lS χ 1).mul hG.1).mul (lgD ℒ _ 𝔣))
      ((Laurent.const _).mul (((lSd χ _).mul hG.2.1).mul (lgN ℒ _ 𝔣))) fun z => ?_⟩
    linear_combination iSym (𝔣.y χ z) 1 * c3 𝒲 ⟨σ, h1, h2⟩ v 𝔣 Λ a b a' b' hΛ hG hG' z +
      c 𝒲 v * b z * gN ℒ (𝒲 v) 𝔣 z * unr I hb hl h1' h2' hΛ hg.2 hχ hW hs hG' z
  · refine ⟨_, _, ⟨lN, hG'.1.mul (lgD ℒ (𝒲' v) 𝔣), nN', nonzeroOnDiagonalLines_mul hq hG'.1 (lgD ℒ _ 𝔣) hG'.2.2.1 nD,
      fun σ 𝒲 h1 h2 => ⟨c0 𝒲 ⟨σ, h1, h2⟩ v, ?_⟩⟩, fun a b => absurd ⟨a, b⟩ hg⟩
    obtain ⟨a, b, hG⟩ := gam I hl h1 h2 hΛ
    exact ⟨a, b, hG, fun z => by linear_combination c3 𝒲 ⟨σ, h1, h2⟩ v 𝔣 Λ a b a' b' hΛ hG hG' z⟩
end SymplecticTransfer.SphericalLaurentFactors
theorem SymplecticTransfer.t33 : SymplecticTransfer.SectionNormalisationObligation := fun _ _ _ _ _ _ _ _ _ _ _ _ _ I hb hl =>
  ⟨SymplecticTransfer.SphericalLaurentFactors.symmetricSquareGammaIdentity_holds I hb hl, SymplecticTransfer.SphericalLaurentFactors.unramifiedSectionNormalisation_of_local I hb hl, SymplecticTransfer.SphericalLaurentFactors.ramifiedSectionDualSide_of_local I hb hl⟩
