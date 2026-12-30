import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL LocalHarmonicAnalysis.WeilRepresentationPresentation
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding ext GG
open LocalHarmonicAnalysis.MirabolicRankinSelberg (ext)
open SymplecticTransfer.E2 (nd normDetPow_mul normDetPow_add normDetPow_of_mem_integralGL)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F] {n m j : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)} {W : GLv (Fin n) v → ℂ} {W' : GLv (Fin m) v → ℂ}
  {χ : AddChar (Fv F v) Circle}
open Polynomial
def IsIrreducibleGeneric₂ (ρ : Rp (GLv (Fin n) v)) (ψ : AddChar (Fv F v) Circle) : Prop := ∃ Λ, WhittakerFunctionalData ρ.π ψ Λ
theorem isIrreducibleGeneric_of_generic (g : ρ.Good) (hc : Continuous ψ) (h1 : ψ ≠ 1) (w : Generic ρ ψ) : IsIrreducibleGeneric₂ ρ ψ := exists_whittakerFunctionalData_of_generic hc h1 g w
theorem IsIrreducibleGeneric₂.inv : IsIrreducibleGeneric₂ ρ ψ → IsIrreducibleGeneric₂ ρ ψ⁻¹ := fun ⟨_, S⟩ => ⟨_, S.flip⟩
def tR (ρ : Rp (GLv (Fin n) v)) : Rp (GLv (Fin n) v) := ⟨ρ.Y, tρ ρ.π⟩
theorem IsIrreducibleGeneric₂.contragredient_inv : IsIrreducibleGeneric₂ ρ ψ → IsIrreducibleGeneric₂ (tR ρ) ψ⁻¹ := fun ⟨_, S⟩ => ⟨_, S.tilde_whittakerData⟩
theorem rightTranslate_mem_whittakerModel (h : W ∈ Wh ρ ψ) (g) : rt g W ∈ Wh ρ ψ :=
  let ⟨Λ, a, y, e⟩ := h; ⟨Λ, a, ρ.π g y, e ▸ rt_Wf_eq_Wf_apply y g⟩
theorem smul_mem_whittakerModel (h : W ∈ Wh ρ ψ) (c : ℂ) : c • W ∈ Wh ρ ψ :=
  let ⟨Λ, a, y, e⟩ := h; ⟨Λ, a, c • y, by ext g; simp [e]⟩
theorem IsIrreducibleGeneric₂.add (S : IsIrreducibleGeneric₂ ρ ψ) {W₁ W₂} (h : W₁ ∈ Wh ρ ψ) (h' : W₂ ∈ Wh ρ ψ) : W₁ + W₂ ∈ Wh ρ ψ := by
  obtain ⟨Λ, S⟩ := S
  obtain ⟨y, rfl⟩ := S.wh.1 h
  obtain ⟨y', rfl⟩ := S.wh.1 h'
  exact S.wh.2 ⟨y + y', by ext g; simp [Wf]⟩
theorem IsIrreducibleGeneric₂.tilde (S : IsIrreducibleGeneric₂ ρ ψ) {W₁} : W₁ ∈ Wh (tR ρ) ψ⁻¹ ↔ ∃ W ∈ Wh ρ ψ, tilde W = W₁ := by
  obtain ⟨Λ, S⟩ := S
  rw [WhittakerFunctionalData.wh (ρ := tR ρ) S.tilde_whittakerData]
  exact ⟨fun ⟨y, e⟩ => ⟨_, S.wh.2 ⟨y, rfl⟩, (tilde_Wf y).trans e.symm⟩,
    fun ⟨_, a, e⟩ => let ⟨y, b⟩ := S.wh.1 a; ⟨y, by rw [← e, b, tilde_Wf]; rfl⟩⟩
theorem IsIrreducibleGeneric₂.dual (S : IsIrreducibleGeneric₂ ρ ψ) (w) {W₁} (h : W₁ ∈ Wh (tR ρ) ψ⁻¹) : ∃ W ∈ Wh ρ ψ, rt w (AutomorphicRepresentationsGL.tilde W) = W₁ :=
  let ⟨W, a, e⟩ := S.tilde.1 (rightTranslate_mem_whittakerModel h w⁻¹); ⟨W, a, by rw [e]; ext g; simp [rt]⟩
theorem IsIrreducibleGeneric₂.one (S : IsIrreducibleGeneric₂ ρ ψ) : ∃ W ∈ Wh ρ ψ, W 1 = 1 := by
  obtain ⟨Λ, S⟩ := S
  obtain ⟨y, e⟩ := S.one
  exact ⟨_, S.wh.2 ⟨y, rfl⟩, by simpa [Wf] using e⟩
theorem IsIrreducibleGeneric₂.cont (S : IsIrreducibleGeneric₂ ρ ψ) (h : W ∈ Wh ρ ψ) : Continuous W := by
  obtain ⟨Λ, S⟩ := S
  obtain ⟨y, rfl⟩ := S.wh.1 h
  exact S.cont y
theorem whittaker_unipotent_mul₅ (h : W ∈ Wh ρ ψ) {u} (hu : UniT u) (g) : W (u * g) = ψ (supA u.val) * W g := by
  obtain ⟨Λ, a, y, rfl⟩ := h
  simp [a u hu]
def xI (j : ℕ) (W : GLv (Fin n) v → ℂ) (h : GLv (Fin m) v) : ℂ :=
  ∫ x : Fin j → Fin m → Fv F v, W (blk n h x) ∂normalizedAddHaar _ {x | ∀ a b, ‖x a b‖ ≤ 1}
def fJ (χ : AddChar (Fv F v) Circle) (j : ℕ) (W : GLv (Fin n) v → ℂ) (W' : GLv (Fin m) v → ℂ) (h : GLv (Fin m) v) : ℂ :=
  (selfDualVolume₂ χ ^ (j * m) : ℝ) * xI j W h * W' h
theorem psiJ_eq_zeta_integrand : PsiJ χ j W W' = QuotientZetaIntegral (((n : ℂ) - m) / 2) (fJ χ j W W') := rfl
theorem xI_eq {Λ} (hm : m ≤ n) (y) (g : GLv (Fin m) v) : xI j (Wf ρ.π Λ y) g = LowerUnipotentIntegral j ρ.π Λ hm y g := by
  simp only [xI, blk_eq hm]; rfl
theorem xI_zero (hm : m ≤ n) (h : W ∈ Wh ρ ψ) (g : GLv (Fin m) v) : xI 0 W g = W (emb hm g) := by
  obtain ⟨Λ, -, y, rfl⟩ := h
  exact (xI_eq hm y g).trans (IJ_zero_eq_Wf hm y g)
theorem IsIrreducibleGeneric₂.x_supp (S : IsIrreducibleGeneric₂ ρ ψ) (hj : m + j < n) (h : W ∈ Wh ρ ψ) : ∃ R : ℤ, ∀ (g : GLv (Fin m) v)
    (x : Fin j → Fin m → Fv F v), W (blk n g x) ≠ 0 → x ∈ MatrixNormBall v j m R := by
  obtain ⟨Λ, S⟩ := S
  obtain ⟨y, rfl⟩ := S.wh.1 h
  obtain ⟨R, e⟩ := (MirabolicRankinSelberg.x_supp S (by omega) hj j y).exists
  exact ⟨R, fun g x z => e g x (fun a l => absurd a.2 (by omega)) (by rwa [blk_eq (by omega)] at z)⟩
theorem IsIrreducibleGeneric₂.red (S : IsIrreducibleGeneric₂ ρ ψ) (hj : m + j < n) (h : W ∈ Wh ρ ψ) :
    ∃ W₁ ∈ Wh ρ ψ, ∀ g : GLv (Fin m) v, xI j W g = W₁ (emb (by omega) g) := by
  obtain ⟨Λ, S⟩ := S
  obtain ⟨y, rfl⟩ := S.wh.1 h
  obtain ⟨z, e⟩ := (lowerUnipotentIntegral_eq_whittakerFunction S (by omega) hj y).1
  exact ⟨_, S.wh.2 ⟨z, rfl⟩, fun g => (xI_eq _ y g).trans (e g)⟩
theorem IsIrreducibleGeneric₂.conv (S : IsIrreducibleGeneric₂ ρ ψ) (hj : m + j < n) (h : W ∈ Wh ρ ψ) :
    ∃ W₁ ∈ Wh ρ ψ, ∀ g : GLv (Fin m) v, xI j W₁ g = W (emb (by omega) g) := by
  obtain ⟨Λ, S⟩ := S
  obtain ⟨y, rfl⟩ := S.wh.1 h
  obtain ⟨z, e⟩ := Ja.exists_IJ_eq_Wf_emb S (by omega) hj y
  exact ⟨_, S.wh.2 ⟨z, rfl⟩, fun g => (xI_eq _ z g).trans (e g)⟩
theorem IsIrreducibleGeneric₂.exists_whittaker_integrand_reduction (S : IsIrreducibleGeneric₂ ρ ψ) (hj : m + j < n) (h : W ∈ Wh ρ ψ) : ∃ W₁ ∈ Wh ρ ψ, ∀ W' : GLv (Fin m) v → ℂ,
    fJ χ j W W' = (fun g => W₁ (emb (by omega) g) * W' g) ∧ fJ χ j W W' = fJ χ 0 W₁ W' := by
  obtain ⟨W₁, a, e⟩ := S.red hj h
  have b := smul_mem_whittakerModel a (selfDualVolume₂ χ ^ (j * m) : ℝ)
  exact ⟨_, b, fun W' => ⟨funext fun g => by simp [fJ, e], funext fun g => by
    simp only [fJ, e, xI_zero (m := m) (by omega) b]; simp⟩⟩
theorem cvJ (S : IsIrreducibleGeneric₂ ρ ψ) (S' : IsIrreducibleGeneric₂ ρ' ψ⁻¹) (hj : m + j < n) (h : W ∈ Wh ρ ψ) (h' : W' ∈ Wh ρ' ψ⁻¹) :
    Cv (fJ χ j W W') := by
  obtain ⟨W₁, a, e⟩ := S.exists_whittaker_integrand_reduction (χ := χ) hj h
  obtain ⟨Λ, S⟩ := S
  obtain ⟨Λ', S'⟩ := S'
  obtain ⟨y, rfl⟩ := S.wh.1 a
  obtain ⟨y', rfl⟩ := S'.wh.1 h'
  rw [(e _).1]; exact convergent_f0 S S' (by omega) (y, y')
theorem cvE {ρ' : Rp (GLv (Fin n) v)} {W'} (hn : 0 < n) (S : IsIrreducibleGeneric₂ ρ ψ) (S' : IsIrreducibleGeneric₂ ρ' ψ⁻¹) (h : W ∈ Wh ρ ψ)
    (h' : W' ∈ Wh ρ' ψ⁻¹) {Φ} (hΦ : Φ ∈ SchwartzBruhatSpace n v) : Cv fun g => W g * W' g * Φ (eA n _ ᵥ* g.val) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Λ, S⟩ := S
  obtain ⟨Λ', S'⟩ := S'
  obtain ⟨y, rfl⟩ := S.wh.1 h
  obtain ⟨y', rfl⟩ := S'.wh.1 h'
  exact convergent_fE S S' (y, y', ⟨Φ, hΦ⟩)
theorem psiE_eq_zeta {W' Φ} : PsiE W W' Φ = QuotientZetaIntegral 0 fun g => W g * W' g * Φ (eA n _ ᵥ* g.val) :=
  funext fun s => by simp only [QuotientZetaIntegral, sub_zero]; rfl
theorem intN_const_mul₃ (c : ℂ) (f : GLv (Fin n) v → ℂ) : intN (fun g => c * f g) = c * intN f := by
  simp only [intN, integral_const_mul, ← tsum_mul_left, mul_left_comm c]
theorem zeta_const_mul₂ (c d : ℂ) (f : GLv (Fin n) v → ℂ) (s) : QuotientZetaIntegral d (fun g => c * f g) s = c * QuotientZetaIntegral d f s := by
  simp only [QuotientZetaIntegral, mul_assoc, intN_const_mul₃]
def One (f : GLv (Fin n) v → ℂ) : Prop := (∀ g, f g ≠ 0 → ‖g.val.det‖ = 1) ∧ Integrable f (mN n v) ∧ intN f = 1
theorem mul_normDetPow_eq_of_support {f : GLv (Fin n) v → ℂ} (h : ∀ g, f g ≠ 0 → ‖g.val.det‖ = 1) (z) : (fun g => f g * nd z g) = f :=
  funext fun g => by by_cases e : f g = 0 <;> simp [e, nd, h g]
theorem One.zt {f : GLv (Fin n) v → ℂ} (h : One f) (c s) :
    Integrable (fun g => f g * nd (s - c) g) (mN n v) ∧ QuotientZetaIntegral c f s = 1 := by
  rw [QuotientZetaIntegral, mul_normDetPow_eq_of_support h.1]; exact h.2
theorem one_of {f : GLv (Fin n) v → ℂ} (h : Cv f) (G : Gd f) : ∃ a : ℂ, One fun g => a * f g := by
  have s : ∀ g, f g ≠ 0 → ‖g.val.det‖ = 1 := fun g z => ((G.2 g).resolve_left z).2
  obtain ⟨a, a0, e⟩ := exists_Zt_eventually_const h G 0
  obtain ⟨t, b, c⟩ := (e.and (h.int 0)).exists
  rw [QuotientZetaIntegral, mul_normDetPow_eq_of_support s] at b
  rw [mul_normDetPow_eq_of_support s] at c
  exact ⟨a⁻¹, fun g z => s g (right_ne_zero_of_mul z), c.const_mul _, by rw [intN_const_mul₃, b, inv_mul_cancel₀ a0]⟩
theorem exists_whittaker_integral_one_of_lt (S : IsIrreducibleGeneric₂ ρ ψ) (S' : IsIrreducibleGeneric₂ ρ' ψ⁻¹) (hj : m + j < n) (hc : Continuous χ) (h1 : χ ≠ 1) (h' : W' ∈ Wh ρ' ψ⁻¹)
    (e' : W' 1 = 1) : ∃ W ∈ Wh ρ ψ, One (fJ χ j W W') := by
  obtain ⟨Λ, T⟩ := id S
  obtain ⟨Λ', T'⟩ := id S'
  obtain ⟨y', rfl⟩ := T'.wh.1 h'
  obtain ⟨c0, h⟩ := exists_conductor ψ T.c T.c1
  obtain ⟨y1, e⟩ := T.one
  have hm : m < n := by omega
  obtain ⟨y0, -, -, G, -⟩ := res_all h T.c T.c1 T.s T.i T'.s T'.i T.w T'.w e (y1' := y') (by simpa [Wf] using e') m hm le_rfl
  simp only [emb_self] at G
  obtain ⟨a, o⟩ := one_of (convergent_f0 T T' hm (y0, y')) G
  obtain ⟨W, b, c⟩ := S.conv hj (smul_mem_whittakerModel (T.wh.2 ⟨y0, rfl⟩) (a * ((selfDualVolume₂ χ ^ (j * m) : ℝ) : ℂ)⁻¹))
  refine ⟨W, b, ?_⟩
  convert o using 2 with g
  have := Ja.selfDualVolume_pow_ne_zero hc h1 (j * m)
  simp only [fJ, c, f0, Pi.smul_apply, smul_eq_mul]; field_simp
theorem exists_whittaker_integral_one_of_eq {ρ' : Rp (GLv (Fin n) v)} {W'} (hn : 0 < n) (S : IsIrreducibleGeneric₂ ρ ψ) (S' : IsIrreducibleGeneric₂ ρ' ψ⁻¹) (h' : W' ∈ Wh ρ' ψ⁻¹)
    (e' : W' 1 = 1) : ∃ W ∈ Wh ρ ψ, ∃ Φ ∈ SchwartzBruhatSpace n v, One fun g => W g * W' g * Φ (eA n _ ᵥ* g.val) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Λ, T⟩ := S
  obtain ⟨Λ', T'⟩ := S'
  obtain ⟨y', rfl⟩ := T'.wh.1 h'
  obtain ⟨c0, h⟩ := exists_conductor ψ T.c T.c1
  obtain ⟨y1, e⟩ := T.one
  obtain ⟨y0, φ0, -, -, G, -⟩ := res_top T.s T.i T'.s T'.i T.w T'.w
    (res_all h T.c T.c1 T.s T.i T'.s T'.i T.w T'.w e (y1' := y') (by simpa [Wf] using e') n _ _)
  obtain ⟨a, o⟩ := one_of (convergent_fE T T' (y0, y', φ0)) G
  refine ⟨_, smul_mem_whittakerModel (T.wh.2 ⟨y0, rfl⟩) a, _, φ0.2, ?_⟩
  convert o using 2 with g
  simp only [MirabolicRankinSelberg.fE, Pi.smul_apply, smul_eq_mul, mul_assoc]
theorem exists_whittaker_dual_integral_one (S : IsIrreducibleGeneric₂ ρ ψ) (S' : IsIrreducibleGeneric₂ ρ' ψ⁻¹) (hj : m + j < n) (hc : Continuous χ) (h1 : χ ≠ 1) (w) :
    ∃ W ∈ Wh ρ ψ, ∃ W' ∈ Wh ρ' ψ⁻¹, One (fJ χ j (rt w (tilde W)) (tilde W')) := by
  obtain ⟨W', a, b⟩ := S'.contragredient_inv.one
  obtain ⟨W, c, d⟩ := exists_whittaker_integral_one_of_lt S.contragredient_inv S'.contragredient_inv hj hc h1 a b
  obtain ⟨W, c', rfl⟩ := S.dual w c
  obtain ⟨W', a', rfl⟩ := S'.tilde.1 a
  exact ⟨W, c', W', a', d⟩
theorem converges_dual_zetaIntegrand (S : IsIrreducibleGeneric₂ ρ ψ) (S' : IsIrreducibleGeneric₂ ρ' ψ⁻¹) (hj : m + j < n) (h : W ∈ Wh ρ ψ) (h' : W' ∈ Wh ρ' ψ⁻¹) (w) :
    Cv (fJ χ j (rt w (tilde W)) (tilde W')) :=
  cvJ S.contragredient_inv S'.contragredient_inv hj (rightTranslate_mem_whittakerModel (S.tilde.2 ⟨_, h, rfl⟩) w) (S'.tilde.2 ⟨_, h', rfl⟩)
theorem feJ {P Pd ε} (S : IsIrreducibleGeneric₂ ρ ψ) (hm : m < n) (L : LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) (h : W ∈ Wh ρ ψ) (h' : W' ∈ Wh ρ' ψ⁻¹) :
    ∃ e e', Quot v P (PsiJ ψ 0 W W') e ∧ Quot v Pd (PsiJ ψ (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde W)) (tilde W')) e' ∧
      ∀ s, e' (1 - s) = centralCharacterNegOne ρ' ^ (n - 1) * ε s * e s := by
  obtain ⟨e, a⟩ := L.1.2.1 _ ⟨W, h, W', h', rfl⟩
  obtain ⟨W₁, b, c⟩ := S.contragredient_inv.exists_whittaker_integrand_reduction (χ := ψ) (m := m) (j := n - m - 1) (by omega) (rightTranslate_mem_whittakerModel (S.tilde.2 ⟨_, h, rfl⟩) (partialLongWeylElement₂ n m v))
  obtain ⟨W₁, b', rfl⟩ := S.tilde.1 b
  obtain ⟨e', a'⟩ := L.2.1.2.1 _ ⟨W₁, b', W', h', rfl⟩
  rw [psiJ_eq_zeta_integrand, ← (c _).2, ← psiJ_eq_zeta_integrand] at a'
  exact ⟨e, e', a, a', L.2.2 W h W' h' e e' a a'⟩
theorem fourier_mem_schwartzBruhat (hc : Continuous ψ) (h1 : ψ ≠ 1) {Φ} (h : Φ ∈ SchwartzBruhatSpace n v) : hat ψ Φ ∈ SchwartzBruhatSpace n v := by
  obtain ⟨c, a⟩ := exists_conductor ψ hc h1
  exact ((((selfDualVolume₂ ψ ^ n : ℝ) : ℂ) • Cond.W (n := n) a) ⟨Φ, h⟩).2
theorem functional_equation_equal_rank {ρ' : Rp (GLv (Fin n) v)} {W' P Pd ε Φ} (hc : Continuous ψ) (h1 : ψ ≠ 1) (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε)
    (h : W ∈ Wh ρ ψ) (h' : W' ∈ Wh ρ' ψ⁻¹) (hΦ : Φ ∈ SchwartzBruhatSpace n v) :
    ∃ e e', Quot v P (PsiE W W' Φ) e ∧ Quot v Pd (PsiE (tilde W) (tilde W') (hat ψ Φ)) e' ∧
      ∀ s, e' (1 - s) = centralCharacterNegOne ρ' ^ (n - 1) * ε s * e s := by
  obtain ⟨e, a⟩ := L.1.2.1 _ ⟨W, h, W', h', Φ, hΦ, rfl⟩
  obtain ⟨e', a'⟩ := L.2.1.2.1 _ ⟨W, h, W', h', _, fourier_mem_schwartzBruhat hc h1 hΦ, rfl⟩
  exact ⟨e, e', a, a', L.2.2 W h W' h' Φ hΦ e e' a a'⟩
theorem span_fam {X : Type} {ok : X → Prop} {Ψ Ψd : X → ℂ → ℂ} {𝓘 P Pd} {η : ℂ → ℂ} (G : GeneratesLFactorIdeal v 𝓘 P)
    (sc : ∀ x, ok x → ∀ c : ℂ, ∃ x', ok x' ∧ Ψ x' = c • Ψ x ∧ Ψd x' = c • Ψd x) (h : ∀ f ∈ 𝓘, ∃ x, ok x ∧ f = Ψ x)
    (fe : ∀ x, ok x → ∃ e e', Quot v P (Ψ x) e ∧ Quot v Pd (Ψd x) e' ∧ ∀ s, e' (1 - s) = η s * e s) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → X), (∀ i, ok (x i)) ∧ ∀ᶠ s in lR,
      (∑ i, Ψ (x i) s) * P.eval (Xs v s) = 1 ∧ (∑ i, Ψd (x i) s) * Pd.eval (Xs v s) = η (1 - s) := by
  let T : Submodule ℂ (ℂ → ℂ) :=
    { carrier := {e | ∃ (ι : Type) (_ : Fintype ι) (x : ι → X), (∀ i, ok (x i)) ∧ ∀ᶠ s in lR,
        (∑ i, Ψ (x i) s) * P.eval (Xs v s) = e s ∧ (∑ i, Ψd (x i) s) * Pd.eval (Xs v s) = η (1 - s) * e (1 - s)}
      zero_mem' := ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, by simp⟩
      add_mem' := by
        rintro e e' ⟨ι, _, x, a, b⟩ ⟨κ, _, y, c, d⟩
        exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, fun i => by cases i <;> simp [a, c], (b.and d).mono fun s z => by
          simp [add_mul, mul_add, z.1.1, z.1.2, z.2.1, z.2.2]⟩
      smul_mem' := by
        rintro c e ⟨ι, _, x, a, b⟩
        choose y p q r using fun i => sc _ (a i) c
        exact ⟨ι, inferInstance, y, p, b.mono fun s z => by
          simp [q, r, ← mul_sum, mul_assoc, z.1, z.2, mul_left_comm]⟩ }
  obtain ⟨ι, _, x, a, b⟩ : 1 ∈ T := Ja.span_quot G T fun f hf e q => by
    obtain ⟨x, o, rfl⟩ := h f hf
    obtain ⟨e1, e', p, p', r⟩ := fe x o
    obtain rfl := quot_uniq p q
    exact ⟨Unit, inferInstance, fun _ => x, fun _ => o, ((quot_iff.1 p).2.and (quot_iff.1 p').2).mono fun s z => by
      simp [← z.1, ← z.2, ← r]⟩
  exact ⟨ι, inferInstance, x, a, by simpa using b⟩
theorem zetaIntegralUnequalRank_smul_right (c : ℂ) : PsiJ χ j W (c • W') = c • PsiJ χ j W W' := funext fun s => by
  rw [psiJ_eq_zeta_integrand, psiJ_eq_zeta_integrand, Pi.smul_apply, smul_eq_mul, ← zeta_const_mul₂]; congr 1; funext g; simp [fJ, mul_left_comm]
theorem zetaIntegralEqualRank_smul_right {W' Φ} (c : ℂ) : PsiE W (c • W') Φ = c • PsiE W W' Φ := funext fun s => by
  rw [psiE_eq_zeta, psiE_eq_zeta, Pi.smul_apply, smul_eq_mul, ← zeta_const_mul₂]; congr 1; funext g; simp [mul_left_comm, mul_assoc]
theorem sum_zetaIntegral_lFactor_of_lt {P Pd ε} (S : IsIrreducibleGeneric₂ ρ ψ) (hm : m < n) (L : LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) : ∃ (ι : Type) (_ : Fintype ι)
    (W : ι → GLv (Fin n) v → ℂ) (W' : ι → GLv (Fin m) v → ℂ), (∀ i, W i ∈ Wh ρ ψ ∧ W' i ∈ Wh ρ' ψ⁻¹) ∧ ∀ᶠ s in lR,
      (∑ i, PsiJ ψ 0 (W i) (W' i) s) * P.eval (Xs v s) = 1 ∧
      (∑ i, PsiJ ψ (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde (W i))) (tilde (W' i)) s) * Pd.eval (Xs v s) =
        centralCharacterNegOne ρ' ^ (n - 1) * ε (1 - s) := by
  obtain ⟨ι, _, x, a, b⟩ := span_fam (ok := fun x : _ × _ => x.1 ∈ Wh ρ ψ ∧ x.2 ∈ Wh ρ' ψ⁻¹)
    (Ψ := fun x => PsiJ ψ 0 x.1 x.2) (Ψd := fun x => PsiJ ψ (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde x.1)) (tilde x.2))
    (η := fun s => centralCharacterNegOne ρ' ^ (n - 1) * ε s) L.1
    (fun x o c => ⟨(x.1, c • x.2), ⟨o.1, smul_mem_whittakerModel o.2 c⟩, zetaIntegralUnequalRank_smul_right c, zetaIntegralUnequalRank_smul_right c⟩)
    (by rintro _ ⟨W, a, W', b, rfl⟩; exact ⟨(W, W'), ⟨a, b⟩, rfl⟩) fun x o => feJ S hm L o.1 o.2
  exact ⟨ι, inferInstance, fun i => (x i).1, fun i => (x i).2, a, b⟩
theorem sum_zetaIntegral_lFactor_of_eq {ρ' : Rp (GLv (Fin n) v)} {P Pd ε} (hc : Continuous ψ) (h1 : ψ ≠ 1) (L : LEpsilonFactorsOfEq ρ ρ' ψ P Pd ε) :
    ∃ (ι : Type) (_ : Fintype ι) (W W' : ι → GLv (Fin n) v → ℂ) (Φ : ι → (Fin n → Fv F v) → ℂ),
      (∀ i, W i ∈ Wh ρ ψ ∧ W' i ∈ Wh ρ' ψ⁻¹ ∧ Φ i ∈ SchwartzBruhatSpace n v) ∧ ∀ᶠ s in lR,
      (∑ i, PsiE (W i) (W' i) (Φ i) s) * P.eval (Xs v s) = 1 ∧
      (∑ i, PsiE (tilde (W i)) (tilde (W' i)) (hat ψ (Φ i)) s) * Pd.eval (Xs v s) = centralCharacterNegOne ρ' ^ (n - 1) * ε (1 - s) := by
  obtain ⟨ι, _, x, a, b⟩ := span_fam (ok := fun x : _ × _ × _ => x.1 ∈ Wh ρ ψ ∧ x.2.1 ∈ Wh ρ' ψ⁻¹ ∧ x.2.2 ∈ SchwartzBruhatSpace n v)
    (Ψ := fun x => PsiE x.1 x.2.1 x.2.2) (Ψd := fun x => PsiE (tilde x.1) (tilde x.2.1) (hat ψ x.2.2))
    (η := fun s => centralCharacterNegOne ρ' ^ (n - 1) * ε s) L.1
    (fun x o c => ⟨(x.1, c • x.2.1, x.2.2), ⟨o.1, smul_mem_whittakerModel o.2.1 c, o.2.2⟩, zetaIntegralEqualRank_smul_right c, zetaIntegralEqualRank_smul_right c⟩)
    (by rintro _ ⟨W, a, W', b, Φ, c, rfl⟩; exact ⟨(W, W', Φ), ⟨a, b, c⟩, rfl⟩) fun x o => functional_equation_equal_rank hc h1 L o.1 o.2.1 o.2.2
  exact ⟨ι, inferInstance, fun i => (x i).1, fun i => (x i).2.1, fun i => (x i).2.2, a, b⟩
theorem laurentPolynomial_entire_bounded_in_strips {e : ℂ → ℂ} (h : La v e) :
    Differentiable ℂ e ∧ ∀ a b : ℝ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖e s‖ ≤ C := by
  obtain ⟨p, N, h⟩ := h
  have e1 : e = fun s => p.eval (Xs v s) / Xs v s ^ N := funext fun s => eq_div_of_mul_eq (pow_ne_zero _ (residueCardNegPow_ne_zero s)) (h s)
  have d : Differentiable ℂ (Xs v) := differentiable_neg.const_cpow (.inl qc0)
  refine ⟨e1 ▸ (p.differentiable.comp d).div (d.pow N) fun s => pow_ne_zero _ (residueCardNegPow_ne_zero s), fun a b => ?_⟩
  have c : IsCompact (Metric.closedBall (0 : ℂ) (qv v ^ (-a)) \ Metric.ball 0 (qv v ^ (-b))) :=
    (isCompact_closedBall _ _).diff Metric.isOpen_ball
  obtain ⟨C, hC⟩ := c.exists_bound_of_continuousOn (f := fun z => p.eval z / z ^ N)
    (p.continuous.continuousOn.div (by fun_prop) fun z hz => pow_ne_zero _ (by
      rintro rfl; exact hz.2 (Metric.mem_ball_self (Real.rpow_pos_of_pos (residueCard_pos₃ v) _))))
  refine ⟨C, fun s l r => e1 ▸ hC _ ⟨?_, ?_⟩⟩
  · rw [mem_closedBall_zero_iff, norm_residueCard_cpow_neg₂]; exact Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le (by linarith)
  · rw [mem_ball_zero_iff, norm_residueCard_cpow_neg₂, not_lt]; exact Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le (by linarith)
theorem quot_ent {P Ψ e} (h : Quot v P Ψ e) : Differentiable ℂ e ∧ Poly e :=
  ⟨(laurentPolynomial_entire_bounded_in_strips (quot_iff.1 h).1).1, fun a b => let ⟨C, c⟩ := (laurentPolynomial_entire_bounded_in_strips (quot_iff.1 h).1).2 a b; ⟨C, 0, by simpa using c⟩⟩
end RankinSelbergTheory
