import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.TrilinearForm
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.TubeRationality
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.SphericalLaurentFactors
open AdelicSymplecticBasics
open LocalZetaIntegrals
section alg
variable {σ : Type} [Fintype σ] {q : ℝ}
theorem lq (hq : 1 < q) (i : σ) (k : ℤ) (c : ℂ) {g : (σ → ℂ) → ℂ} (h : ∀ z, g z = k * z i + c) :
    Laurent q fun z => (q : ℂ) ^ g z := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (one_pos.trans hq).ne'
  have := (LC.laurent_zpow (by simpa using Laurent.poly (q := q) (MvPolynomial.X i)) (Laurent.inv_var hq i) k).mul
    (Laurent.const ((q : ℂ) ^ c))
  convert this using 2 with z
  rw [h, Complex.cpow_add _ _ q0, powerPoint, Complex.cpow_int_mul]
theorem lpoly {G : (σ → ℂ) → ℂ} (h : Laurent q G) (P : Polynomial ℂ) : Laurent q fun z => P.eval (G z) := by
  induction P using Polynomial.induction_on' with
  | add p p' h h' => simpa using h.add h'
  | monomial k a => simpa using (Laurent.const a).mul (h.pow k)
theorem nonzeroOnDiagonalLines_polynomial_eval (hq : 1 < q) {P : Polynomial ℂ} (hP : P.eval 0 = 1) {g : (σ → ℂ) → ℂ}
    (h : ∀ (z₀ : σ → ℂ) w, ∃ s : ℂ, g (fun i => z₀ i + s) = w) : NonzeroOnDiagonalLines fun z => P.eval ((q : ℂ) ^ g z) := by
  intro z₀
  have : Polynomial.X * P ≠ 0 := mul_ne_zero Polynomial.X_ne_zero fun e => by simp [e] at hP
  obtain ⟨x, hx⟩ : ∃ x, (Polynomial.X * P).eval x ≠ 0 := by
    by_contra hc
    exact this (Polynomial.funext fun x => by simpa using not_not.1 (not_exists.1 hc x))
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_ne_zero_iff] at hx
  obtain ⟨w, hw⟩ := q_surj hq hx.1
  obtain ⟨s, hs⟩ := h z₀ w
  exact ⟨s, by beta_reduce; rw [hs, hw]; exact hx.2⟩
theorem nonzeroOnDiagonalLines_comp_neg {G : (σ → ℂ) → ℂ} (h : NonzeroOnDiagonalLines G) : NonzeroOnDiagonalLines fun z => G (-z) := fun z₀ => by
  obtain ⟨s, hs⟩ := h (-z₀)
  refine ⟨-s, ?_⟩
  convert hs using 2
  funext i; simp [add_comm]
theorem glue (hq : 1 < q) {θ η : ℝ} (hθ : θ < 1 / 2) (hη : 0 < η) {Fp Fm E : (σ → ℂ) → ℂ}
    (hp : RC q (shiftedOrthantTubeDomain σ θ) Fp) (hm : RC q (-shiftedOrthantTubeDomain σ θ) Fm) (hE : Laurent q E) (h0 : ∀ z, E z ≠ 0)
    (h : ∀ z ∈ strip σ (min η (1 / 2 - θ)), Fm z = E z * Fp z) : ∃ R, Laurent q R ∧ ∀ z : σ → ℂ,
      ((∀ i, 0 ≤ (z i).re) → Fp z = R z) ∧ ((∀ i, (z i).re ≤ 0) → Fm z = E z * R z) := by
  have hm' := (RC.inv hq hE (fun e => h0 0 (congrFun e 0)) fun z _ => h0 z).mul hm
  obtain ⟨R, lR, e1, e2⟩ := tubeRat σ q θ hq hθ _ _ hp.1 hm'.1 hp.2 hm'.2
    (RC.ext hq (hp.mono Set.inter_subset_left) (hm'.mono Set.inter_subset_right)
      (strip_eq (σ := σ) θ ▸ strip_open _) (strip_open _) (strip_ne (lt_min hη (by linarith)))
      (strip_eq (σ := σ) θ ▸ strip_mono (min_le_right _ _)) fun z hz => by
        rw [h z hz, inv_mul_cancel_left₀ (h0 z)])
  refine ⟨R, lR, fun z => ⟨fun hz => e1 z fun i => by linarith [hz i], fun hz => ?_⟩⟩
  rw [← e2 z fun i => by simp only [Pi.neg_apply, Complex.neg_re]; linarith [hz i], mul_inv_cancel_left₀ (h0 z)]
end alg
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {Λ : 𝔣.Lam} {θ : ℝ} {χ : 𝔣.Z}
theorem familyParameter_inv_neg (χ z : 𝔣.Z) : 𝔣.y (fun i => (χ i)⁻¹) (-z) = fun i => (𝔣.y χ z i)⁻¹ := by
  funext i; simp [Fam.y, Complex.cpow_neg, mul_comm]
theorem ly1 (χ : 𝔣.Z) (i) : Laurent (qv v) fun z => 𝔣.y χ z i :=
  (Laurent.const _).mul (lq (one_lt_residueCard₇ v) (𝔣.β.blk i) (-1) 0 fun z => by simp)
theorem ly2 (χ : 𝔣.Z) (i) : Laurent (qv v) fun z => (𝔣.y χ z i)⁻¹ := by
  simpa only [familyParameter_inv_neg] using LC.laurent_comp_neg₂ (one_lt_residueCard₇ v) (ly1 (fun i => (χ i)⁻¹) i)
theorem laurent_one_sub_mul_mul (χ : 𝔣.Z) (X : ℂ) (i j) : Laurent (qv v) fun z => 1 - 𝔣.y χ z i * 𝔣.y χ z j * X :=
  lsub (Laurent.const 1) (((ly1 χ i).mul (ly1 χ j)).mul (Laurent.const X))
theorem lS (χ : 𝔣.Z) (X : ℂ) : Laurent (qv v) fun z => iSym (𝔣.y χ z) X :=
  LC.laurent_finset_prod₂ _ fun i _ => LC.laurent_finset_prod₂ _ fun j _ => laurent_one_sub_mul_mul χ X i j
theorem nS (χ : 𝔣.Z) (X : ℂ) : NonzeroOnDiagonalLines fun z => iSym (𝔣.y χ z) X := by
  have hq := one_lt_residueCard₇ v
  have q0 : (qv v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ v
  refine nonzeroOnDiagonalLines_prod hq _ (fun i => LC.laurent_finset_prod₂ _ fun j _ => laurent_one_sub_mul_mul χ X i j) fun i _ =>
    nonzeroOnDiagonalLines_prod hq _ (laurent_one_sub_mul_mul χ X i) fun j _ => ?_
  convert nonzeroOnDiagonalLines_polynomial_eval hq (P := 1 - Polynomial.C (χ (𝔣.β.blk i) * χ (𝔣.β.blk j) * X) * Polynomial.X) (by simp)
    (g := fun z => -z (𝔣.β.blk i) + -z (𝔣.β.blk j))
    fun z₀ w => ⟨(-w - z₀ (𝔣.β.blk i) - z₀ (𝔣.β.blk j)) / 2, by ring⟩ using 2 with z
  rw [Complex.cpow_add _ _ q0]; simp [Fam.y]; ring
theorem lSd (χ : 𝔣.Z) (X : ℂ) : Laurent (qv v) fun z => iSym (fun i => (𝔣.y χ z i)⁻¹) X := by
  simpa only [familyParameter_inv_neg] using LC.laurent_comp_neg₂ (one_lt_residueCard₇ v) (lS (fun i => (χ i)⁻¹) X)
theorem nSd (χ : 𝔣.Z) (X : ℂ) : NonzeroOnDiagonalLines fun z => iSym (fun i => (𝔣.y χ z i)⁻¹) X := by
  simpa only [familyParameter_inv_neg] using nonzeroOnDiagonalLines_comp_neg (nS (fun i => (χ i)⁻¹) X)
theorem norm_y (h : ∀ i, ‖χ i‖ = 1) (z i) : ‖𝔣.y χ z i‖ = qv v ^ (-(z (𝔣.β.blk i)).re) := by
  rw [Fam.y, norm_mul, h, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v), Complex.neg_re]
theorem y_ne (h : ∀ i, ‖χ i‖ = 1) (z i) : 𝔣.y χ z i ≠ 0 := by
  rw [← norm_pos_iff, norm_y h]; exact Real.rpow_pos_of_pos (residueCard_pos₃ v) _
theorem one_sub_ne {x : ℂ} (h : ‖x‖ < 1) : 1 - x ≠ 0 := fun e => by
  rw [← sub_eq_zero.1 e] at h; simp at h
theorem iSym_ne (h : ∀ i, ‖χ i‖ = 1) (h0 : 0 ≤ θ) {z} (hz : z ∈ shiftedOrthantTubeDomain _ θ) :
    iSym (𝔣.y χ z) (qv v : ℂ)⁻¹ ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => one_sub_ne ?_
  rw [norm_mul, norm_mul, norm_y h, norm_y h, norm_inv, Complex.norm_real, Real.norm_of_nonneg (residueCard_pos₃ v).le,
    ← Real.rpow_neg_one, ← Real.rpow_add (residueCard_pos₃ v), ← Real.rpow_add (residueCard_pos₃ v)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_residueCard₇ v) (by linarith [hz (𝔣.β.blk i), hz (𝔣.β.blk j)])
theorem cs_uniq {y} {W W' : GL (Fin n) (Fv F v) → ℂ} (h : IsCasselmanShalika ψ y W) (h' : IsCasselmanShalika ψ y W') : W = W' := by
  funext g
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
  rw [h u μ k hk hu, h' u μ k hk hu]
theorem sph (C : Ctx M 𝒲 Λ θ) (h0 : 0 ≤ θ) (hg : 𝔣.Good ψ) (hχ : 𝔣.IsSat χ) (hS : StSph M) (hA : InAdm 𝔣)
    (hC : CasselmanShalikaGL 𝔣 ψ) (h23 : UnramifiedIntertwiningFormula M 𝔣) (hd : DualCasselmanShalikaLaurent 𝔣 ψ) (hd' : InSchurDual n) (hc : ZetaIntegralSphericalSection M 𝔣 𝒲)
    (hb : InSchurBd n) (hE : JacquetExponentBoundSp 𝒲 θ)
    {W' : 𝔣.Z → GL (Fin n) (Fv F v) → ℂ} {f f' : 𝔣.Z → M.G → GL (Fin n) (Fv F v) → ℂ}
    (hf : ∀ z, IsCasselmanShalika ψ (𝔣.y χ z) (W' z) ∧ IsSph M (W' z) (f z) ∧ IsSph M (dualWhittaker₂ (W' z)) (f' z))
    {W} (hW : W ∈ 𝒲) (Φ) :
    RC (qv v) (shiftedOrthantTubeDomain _ θ) (fun z => Zeta M W Φ (f z)) ∧ RC (qv v) (-shiftedOrthantTubeDomain _ θ) (fun z => Zeta M W Φ (f' z)) ∧
    ∀ a b η, Laurent (qv v) a → Laurent (qv v) b → GammaFunctionalEquation M 𝒲 Λ a b η → ∀ z ∈ strip _ (min η (1 / 2 - θ)),
      iSym (𝔣.y χ z) 1 * a z * Zeta M W Φ (f z) =
        b z * iSym (𝔣.y χ z) (qv v : ℂ)⁻¹ * Zeta M W Φ (f' z) := by
  have hq := one_lt_residueCard₇ v
  obtain ⟨⟨χ', hχ', h1⟩, ξ, hξ, hK, hξ0, -, hF⟩ := (hS hg.1).2 𝔣 hg.2 hA
  obtain rfl := LC.sat_unique hχ hχ'
  obtain ⟨c, e, hc0, hκ⟩ := (hC hg χ hχ Λ C.jac ξ hξ hK hξ0).1
  obtain ⟨κ, lκ, nκ, hκ⟩ : ∃ κ : 𝔣.Z → ℂ, Laurent (qv v) κ ∧ κ ≠ 0 ∧
      ∀ z a, Λ z (rt a (ξ z)) = κ z * W' z a := by
    refine ⟨_, ((Laurent.const c).mul (LC.laurent_finset_prod₂ Finset.univ fun i _ => lq hq i (e i) 0 fun z => (add_zero _).symm)).mul
      (LC.laurent_finset_prod₂ Finset.univ fun i _ => LC.laurent_finset_prod₂ (Finset.Ioi i) fun j _ => lsub (Laurent.const 1)
        (((ly1 χ i).mul (ly2 χ j)).mul (Laurent.const (qv v : ℂ)⁻¹))), fun h => ?_, fun z a => ?_⟩
    · refine mul_ne_zero (mul_ne_zero hc0 (Finset.prod_ne_zero_iff.2 fun i _ => q_ne hq _))
        (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => one_sub_ne ?_) (congrFun h 0)
      simpa [norm_y h1, abs_of_pos (residueCard_pos₃ v)] using inv_lt_one_of_one_lt₀ hq
    · obtain ⟨W, hW, e⟩ := hκ z
      rw [e a, cs_uniq hW (hf z).1]; simp only [div_eq_mul_inv]
  have s1 := fun z => (hd hg.1 hd').1 _ _ (y_ne h1 z) (hf z).1
  have s2 := fun z => (hd hg.1 hd').1 _ _ (fun i => inv_ne_zero (y_ne h1 z i)) (s1 z).2
  have un : ∀ du G z V g, FlatSec M 𝔣 du G → (G z 1 = ξ z ∧ ∀ x k, G z (x * M.s k) = G z x) → IsNormalizedSphericalGL V →
      IsSph M V g → (∀ a, V a = W' z (signedDualTwist du a)) → wh M 𝔣 Λ du z (G z) = κ z • g := fun du G z V g hG h hV hg' e =>
    ((hS hg.1).1 0 (κ z • V) fun k hk => by rw [rightTranslate_smul, hV.2 k hk]).unique
      ⟨((C.fl.2.2.2.2.2.2 Λ C.jac).1 du z _ (hG.1 z)).1, by funext a; simp [wh, h.1, hκ, e],
        fun x k => by funext a; simp only [wh, h.2]⟩
      ⟨hg'.1.smul _, by simp [hg'.2.1], fun x k => by simp [hg'.2.2]⟩
  obtain ⟨G, hG, eG⟩ := hF false
  obtain ⟨G', hG', eG'⟩ := hF true
  have w1 := fun z => un false G z _ _ hG (eG z) (s1 z).1 (hf z).2.1 fun _ => rfl
  have w2 := fun z => un true G' z _ _ hG' (eG' z) (s2 z).1 (hf z).2.2 fun _ => rfl
  have z1 : ∀ z, κ z * Zeta M W Φ (f z) = VectorSectionZeta M 𝔣 Λ false W Φ G z := fun z => by rw [VectorSectionZeta, w1, Zeta_smul]
  have z2 : ∀ z, κ z * Zeta M W Φ (f' z) = VectorSectionZeta M 𝔣 Λ true W Φ G' z := fun z => by rw [VectorSectionZeta, w2, Zeta_smul]
  have r1 := RC.div hq lκ nκ (hc θ h0 hg.1 hb C.wm hE χ h1 W' f (fun z => ⟨(hf z).1, (hf z).2.1⟩) W hW Φ).2
    (C.rcP hG hW Φ) fun z _ => z1 z
  have r2 : RC (qv v) (-shiftedOrthantTubeDomain _ θ) fun z => Zeta M W Φ (f' z) := RC.div hq lκ nκ (by
    have := (hc θ h0 hg.1 hb C.wm hE (fun i => (χ i)⁻¹) (by simp [h1]) (fun z => dualWhittaker₂ (W' (-z)))
      (fun z => f' (-z)) (fun z => ⟨by rw [← neg_neg z, familyParameter_inv_neg, neg_neg]; exact (s1 _).2, (hf _).2.2⟩) W hW Φ).2
    simpa [Function.comp_def] using this.comp (s := -shiftedOrthantTubeDomain _ θ) continuous_neg.continuousOn fun _ hz => hz)
    (C.rcM hG' hW Φ) fun z _ => z2 z
  refine ⟨r1, r2, fun a b η la lb fe => ?_⟩
  obtain ⟨D, hD⟩ := C.rat Λ C.jac false
  obtain ⟨m, ρ, g, hM⟩ := hD G hG
  obtain ⟨l, X, hX⟩ := C.isG hM
  obtain ⟨X', hX'⟩ := h23 hg χ hχ false
  have key : ∀ z, iSym (𝔣.y χ z) 1 • (fun x a => WhittakerLinearCombination Λ ρ g z x (signedDualTwist true a)) =
      (D z * iSym (𝔣.y χ z) (qv v : ℂ)⁻¹) • wh M 𝔣 Λ true z (G' z) := fun z => by
    funext x a
    refine laurent_eq_of_eqOn_open hq ((lS χ 1).mul (l x _)) ((hM.1.mul (lS χ _)).mul (C.laurent_whittaker_of_flatSection hG' x _)) (half_open false (max X X'))
      (half_ne _ _) (fun z hz => ?_) z
    have e1 := (hX z (half_max hz).1 x (signedDualTwist true a)).2
    have e2 := hX' z (half_max hz).2 _ _ _ (hf z).1 (hf z).2.1 (hf z).2.2 x a
    have e3 : ∀ y A, Λ z (rt A (G z y)) = κ z * f z y A := fun y A => congrFun (congrFun (w1 z) y) A
    have e4 : Λ z (rt (signedDualTwist true a) (G' z x)) = κ z * f' z x a := congrFun (congrFun (w2 z) x) a
    simp only [e3, integral_const_mul] at e1
    rw [e4, ← e1]
    change iSym (𝔣.y χ z) 1 * ∫ b, f z _ (signedDualTwist true a) ∂_ = iSym (𝔣.y χ z) _ * _ at e2
    linear_combination D z * κ z * e2
  have sub := strip_mono (σ := Fin 𝔣.β.r) (min_le_right η (1 / 2 - θ))
  have sub' := strip_eq (σ := Fin 𝔣.β.r) θ ▸ sub
  refine cancel hq (hM.1.mul lκ) (lne hq hM.1 lκ (ne_zero_of_nonzeroOnDiagonalLines hM.2.1) nκ) (strip_open _)
    ((r1.mulL hq ((lS χ 1).mul la)).1.mono fun _ h => (sub' h).1)
    ((r2.mulL hq (lb.mul (lS χ _))).1.mono fun _ h => (sub' h).2) fun z hz => ?_
  have e := congrArg (Zeta M W Φ) (key z)
  rw [Zeta_smul, Zeta_smul, whittakerLinearCombination_eq_sum, C.zeta_sum_smul_whittaker (du := true) (fun l => (hM.2.2.1 l).2) hW Φ (sub hz)] at e
  change _ = _ * VectorSectionZeta M 𝔣 Λ true W Φ G' z at e
  have e' := fe W hW Φ _ _ _ _ _ hG hM z (strip_mono (min_le_left _ _) hz)
  rw [← z1] at e'
  rw [← z2] at e
  linear_combination b z * e - iSym (𝔣.y χ z) 1 * e'
end SymplecticTransfer.SphericalLaurentFactors
