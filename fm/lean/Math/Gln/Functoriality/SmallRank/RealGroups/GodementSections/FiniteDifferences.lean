import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.LocalDecay
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.FourierInjectivity
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac

theorem fd1 (N : ℕ) : ∀ (f : ℝ → ℂ) (a B : ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
    (∀ τ ∈ Icc a (a + N), ‖iteratedDeriv N f τ‖ ≤ B) → ‖(fwdDiff 1)^[N] f a‖ ≤ B := by
  induction N with
  | zero => intro f a B _ h; simpa using h a (by simp)
  | succ N ih =>
    intro f a B hf h
    rw [Function.iterate_succ_apply]
    have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun τ => f (τ + 1) := hf.comp (contDiff_id.add contDiff_const)
    refine ih _ a B (hs.sub hf) fun τ hτ => ?_
    have e : iteratedDeriv N (fwdDiff 1 f) τ = iteratedDeriv N f (τ + 1) - iteratedDeriv N f τ := by
      have : fwdDiff 1 f = (fun τ => f (τ + 1)) - f := rfl
      rw [this, iteratedDeriv_sub (hs.contDiffAt.of_le (by exact_mod_cast le_top)) (hf.contDiffAt.of_le (by exact_mod_cast le_top)),
        iteratedDeriv_comp_add_const]
    rw [e]
    have hd : Differentiable ℝ (iteratedDeriv N f) := hf.differentiable_iteratedDeriv N (by exact_mod_cast WithTop.coe_lt_top _)
    have := (convex_Icc τ (τ + 1)).norm_image_sub_le_of_norm_deriv_le (f := iteratedDeriv N f) (C := B) (x := τ) (y := τ + 1)
      (fun x _ => hd x) (fun x hx => by
        rw [← iteratedDeriv_succ]
        refine h x ⟨hτ.1.trans hx.1, ?_⟩
        have := hτ.2; have := hx.2; push_cast; linarith) (by simp) (by simp)
    simpa using this
section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def ph0 (M : ℕ) (x : V) : ℝ := ((1 + ‖x‖) ^ M)⁻¹
theorem decayWeight_pos (M : ℕ) (x : V) : 0 < ph0 M x := by unfold ph0; positivity
theorem continuous_decayWeight (M : ℕ) : Continuous (ph0 M : V → ℝ) :=
  ((continuous_const.add continuous_norm).pow M).inv₀ fun x => (pow_pos (add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)) M).ne'
def dl (L : V →ₗ[ℝ] V) (Ψ : V → ℂ) : V → ℂ := fun x => Ψ (x + L x) - Ψ x
theorem iterate_dl_eq_iterate_fwdDiff (L : V →ₗ[ℝ] V) (hL : ∀ y, L (L y) = 0) (N : ℕ) : ∀ (Ψ : V → ℂ) (x : V) (a : ℝ),
    (dl L)^[N] Ψ (x + a • L x) = (fwdDiff 1)^[N] (fun τ : ℝ => Ψ (x + τ • L x)) a := by
  induction N with
  | zero => intro Ψ x a; rfl
  | succ N ih =>
    intro Ψ x a
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    refine congrFun (congrArg _ (funext fun τ => ?_)) a
    simp only [dl, fwdDiff, map_add, map_smul, hL, smul_zero, add_zero, add_smul, one_smul, add_assoc]
theorem schwartz_one_add_norm_pow_mul_iteratedFDeriv_le (Ψ : SchwartzMap V ℂ) (k N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ N Ψ y‖ ≤ C :=
  ⟨_, by positivity, fun y => SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, N)) le_rfl le_rfl Ψ y⟩
theorem line_bd (Ψ : SchwartzMap V ℂ) (N : ℕ) (x v : V) (τ : ℝ) :
    ‖iteratedDeriv N (fun τ : ℝ => Ψ (x + τ • v)) τ‖ ≤ ‖iteratedFDeriv ℝ N Ψ (x + τ • v)‖ * ‖v‖ ^ N := by
  let l : ℝ →L[ℝ] V := ContinuousLinearMap.toSpanSingleton ℝ v
  have hc : ContDiff ℝ N fun y => Ψ (x + y) := (Ψ.smooth N).comp (contDiff_const.add contDiff_id)
  have e : (fun τ : ℝ => Ψ (x + τ • v)) = (fun y => Ψ (x + y)) ∘ l := rfl
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, e, l.iteratedFDeriv_comp_right hc τ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left]
  simp [l]
theorem norm_iterate_difference_le (Ψ : SchwartzMap V ℂ) (N M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : V →ₗ[ℝ] V) (ρ : ℝ), (∀ y, L (L y) = 0) →
    0 ≤ ρ → ρ ≤ 1 → (∀ y, ‖L y‖ ≤ ρ * ‖y‖) → ∀ x, ‖(dl L)^[N] Ψ x‖ ≤ C * ρ ^ N * ph0 M x := by
  obtain ⟨C, C0, hC⟩ := schwartz_one_add_norm_pow_mul_iteratedFDeriv_le Ψ (M + N) N
  refine ⟨(1 + N) ^ (M + N) * C, by positivity, fun L ρ hL ρ0 ρ1 hb x => ?_⟩
  have e := iterate_dl_eq_iterate_fwdDiff L hL N Ψ x 0
  rw [zero_smul, add_zero] at e
  rw [e]
  refine fd1 N _ 0 _ ((Ψ.smooth ⊤).comp (contDiff_const.add (contDiff_id.smul contDiff_const))) fun τ hτ => ?_
  refine (line_bd Ψ N x _ τ).trans ?_
  set y := x + τ • L x with hy
  have t0 := hτ.1
  have t1 : τ ≤ N := by simpa using hτ.2
  have e1 : x = y - τ • L y := by simp [hy, hL]
  have n1 : ‖x‖ ≤ (1 + N) * ‖y‖ := by
    have h1 : ‖L y‖ ≤ ‖y‖ := (hb y).trans (by nlinarith [norm_nonneg y])
    calc ‖x‖ = ‖y - τ • L y‖ := by rw [← e1]
      _ ≤ ‖y‖ + τ * ‖L y‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg t0]
      _ ≤ ‖y‖ + N * ‖y‖ := by gcongr
      _ = _ := by ring
  have n2 : 1 + ‖x‖ ≤ (1 + N) * (1 + ‖y‖) := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith
  have n3 : ‖L x‖ ≤ ρ * (1 + ‖x‖) := (hb x).trans (by gcongr; linarith)
  have n4 : (1 + ‖x‖) ^ (M + N) * ‖iteratedFDeriv ℝ N Ψ y‖ ≤ (1 + N) ^ (M + N) * C := by
    calc _ ≤ ((1 + N) * (1 + ‖y‖)) ^ (M + N) * ‖iteratedFDeriv ℝ N Ψ y‖ := by gcongr
      _ = (1 + N) ^ (M + N) * ((1 + ‖y‖) ^ (M + N) * ‖iteratedFDeriv ℝ N Ψ y‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; exact hC y
  have p : 0 < (1 + ‖x‖) ^ M := by positivity
  calc _ ≤ ‖iteratedFDeriv ℝ N Ψ y‖ * (ρ * (1 + ‖x‖)) ^ N := by gcongr
    _ = ((1 + ‖x‖) ^ (M + N) * ‖iteratedFDeriv ℝ N Ψ y‖) * ρ ^ N * ph0 M x := by
      unfold ph0; rw [mul_pow, pow_add]; field_simp
    _ ≤ _ := by have := (decayWeight_pos M x).le; gcongr
def IsContinuousRapidlyDecreasing (Ψ : V → ℂ) : Prop := Continuous Ψ ∧ ∀ M, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖Ψ x‖ ≤ C * ph0 M x
theorem isContinuousRapidlyDecreasing_iterate_difference [FiniteDimensional ℝ V] (Ψ : SchwartzMap V ℂ) (L : V →ₗ[ℝ] V) (hL : ∀ y, L (L y) = 0) (hb : ∀ y, ‖L y‖ ≤ 1 * ‖y‖)
    (N : ℕ) : IsContinuousRapidlyDecreasing ((dl L)^[N] Ψ) := by
  refine ⟨?_, fun M => ?_⟩
  · induction N with
    | zero => exact Ψ.continuous
    | succ N ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.comp (continuous_id.add L.continuous_of_finiteDimensional)).sub ih
  · obtain ⟨C, C0, h⟩ := norm_iterate_difference_le Ψ N M
    exact ⟨C, C0, fun x => by simpa using h L 1 hL zero_le_one le_rfl hb x⟩
theorem isContinuousRapidlyDecreasing_schwartz [FiniteDimensional ℝ V] (Ψ : SchwartzMap V ℂ) : IsContinuousRapidlyDecreasing Ψ := isContinuousRapidlyDecreasing_iterate_difference Ψ 0 (by simp) (by simp) 0
theorem fn_bd [FiniteDimensional ℝ V] (Ψ : SchwartzMap V ℂ) (N M : ℕ) (r : ℝ) (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Λ : (V → ℂ) → ℂ) (D ℓ : ℝ), 0 ≤ D → 0 ≤ ℓ → (∀ f B, IsContinuousRapidlyDecreasing f → 0 ≤ B → (∀ x, ‖f x‖ ≤ B * ph0 M x) → ‖Λ f‖ ≤ B * D) →
    (r < ℓ → ∃ L : V →ₗ[ℝ] V, (∀ y, L (L y) = 0) ∧ (∀ y, ‖L y‖ ≤ r / ℓ * ‖y‖) ∧ ∀ f, IsContinuousRapidlyDecreasing f → Λ (dl L f) = -2 * Λ f) →
    ‖Λ Ψ‖ ≤ C * ((1 + ℓ) ^ N)⁻¹ * D := by
  obtain ⟨C, C0, hC⟩ := norm_iterate_difference_le Ψ N M
  obtain ⟨C', C0', hC'⟩ := (isContinuousRapidlyDecreasing_schwartz Ψ).2 M
  refine ⟨(C + C') * (1 + r) ^ N, by positivity, fun Λ D ℓ D0 l0 h1 h2 => ?_⟩
  have p : 0 < (1 + ℓ) ^ N := by positivity
  rcases lt_or_ge r ℓ with h | h
  · obtain ⟨L, a1, a2, a3⟩ := h2 h
    have lp : 0 < ℓ := hr.trans h
    have ρ1 : r / ℓ ≤ 1 := (div_le_one lp).2 h.le
    have dc := isContinuousRapidlyDecreasing_iterate_difference Ψ L a1 fun y => (a2 y).trans (by gcongr)
    have e : ∀ k, ‖Λ Ψ‖ ≤ ‖Λ ((dl L)^[k] Ψ)‖ := fun k => by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', a3 _ (dc k), norm_mul]
        simp only [norm_neg, Complex.norm_ofNat]
        linarith [norm_nonneg (Λ ((dl L)^[k] Ψ))]
    refine (e N).trans ((h1 _ _ (dc N) (by positivity) (hC L _ a1 (by positivity) ρ1 a2)).trans ?_)
    have q : r / ℓ ≤ (1 + r) / (1 + ℓ) := by rw [div_le_div_iff₀ lp (by positivity)]; nlinarith
    calc _ ≤ (C + C') * ((1 + r) / (1 + ℓ)) ^ N * D := by gcongr; linarith
      _ = _ := by rw [div_pow, div_eq_mul_inv]; ring
  · refine (h1 _ _ (isContinuousRapidlyDecreasing_schwartz Ψ) C0' hC').trans ?_
    have q : 1 ≤ (1 + r) ^ N * ((1 + ℓ) ^ N)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div p]; gcongr
    calc C' * D ≤ (C + C') * ((1 + r) ^ N * ((1 + ℓ) ^ N)⁻¹) * D := by gcongr; nlinarith
      _ = _ := by ring
end
end ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem tr_mul (x y : G 𝕜 n) : tr (x * y) = tr x * tr y :=
  Units.ext (by
    show ((x * y)⁻¹).valᵀ = (x⁻¹).valᵀ * (y⁻¹).valᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul])
theorem tr_one : tr (1 : G 𝕜 n) = 1 := Units.ext (by
  show ((1 : G 𝕜 n)⁻¹).valᵀ = 1
  simp)
theorem tr_inv (x : G 𝕜 n) : tr x⁻¹ = (tr x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← tr_mul, inv_mul_cancel, tr_one])
theorem tr_val (x : G 𝕜 n) (a c) : (tr x).val a c = (x⁻¹).val c a := rfl
theorem mul_J (x : G 𝕜 n) (r c) : (x * Jn n 𝕜).val r c = x.val r c.rev := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single c.rev]
  · rw [Jn_val]; simp
  · intro d _ h
    rw [Jn_val]
    have : c ≠ d.rev := fun e => h (by rw [e, Fin.rev_rev])
    simp [this]
  · simp
theorem J_conj (x : G 𝕜 n) (r c) : (Jn n 𝕜 * x * Jn n 𝕜).val r c = x.val r.rev c.rev := by
  rw [mul_J, ArchimedeanWhittakerTheory.Jac.J_mul _ (fun r c => Jn_val r c)]
theorem tr_K {k : G 𝕜 n} (hk : k ∈ MaximalCompactGL 𝕜 n) : tr k ∈ MaximalCompactGL 𝕜 n := by
  refine Subgroup.closure_induction (p := fun k _ => tr k ∈ MaximalCompactGL 𝕜 n) ?_ ?_ ?_ ?_ hk
  · intro k hk
    apply Subgroup.subset_closure
    have hk' : k.valᴴ * k.val = 1 := hk
    have hi : (k⁻¹).val = k.valᴴ := Units.inv_eq_of_mul_eq_one_left hk'
    show ((k⁻¹).valᵀ)ᴴ * (k⁻¹).valᵀ = 1
    have e : ((k.valᴴ)ᵀ)ᴴ = k.valᵀ := by ext i j; simp
    rw [hi, e, ← transpose_mul, hk', transpose_one]
  · rw [tr_one]; exact one_mem _
  · intro x y _ _ hx hy
    rw [tr_mul]; exact mul_mem hx hy
  · intro x _ hx
    rw [tr_inv]; exact inv_mem hx
theorem J_K : Jn n 𝕜 ∈ MaximalCompactGL 𝕜 n := by
  apply Subgroup.subset_closure
  show (Jn n 𝕜).valᴴ * (Jn n 𝕜).val = 1
  have e : (Jn n 𝕜).valᴴ = (Jn n 𝕜).val := by
    ext i j
    rw [conjTranspose_apply, ← transpose_apply (Jn n 𝕜).val, Jn_transpose_eq_self, Jn_val]
    split_ifs <;> simp
  rw [e, ← Units.val_mul, Jn_mul_self_eq_one, Units.val_one]
theorem J_tr_mul (x y : G 𝕜 n) : Jn n 𝕜 * tr (x * y) = (Jn n 𝕜 * tr x * Jn n 𝕜) * (Jn n 𝕜 * tr y) := by
  calc Jn n 𝕜 * tr (x * y) = Jn n 𝕜 * tr x * (Jn n 𝕜 * Jn n 𝕜) * tr y := by
        rw [Jn_mul_self_eq_one, tr_mul]; simp only [mul_one, mul_assoc]
    _ = _ := by simp only [mul_assoc]
theorem dI_Jn_mul_tr (g : G 𝕜 n) (a) : dI (Jn n 𝕜 * tr g) a = (dI g a.rev)⁻¹ := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  have hb' : (Jn n 𝕜 * tr b * Jn n 𝕜).val.BlockTriangular id := fun i j h => by
    rw [J_conj, tr_val]
    exact (tri_inv hb).1 (Fin.rev_lt_rev.2 h)
  rw [J_tr_mul, B.dI_triangular_mul_compact hb' (mul_mem J_K (tr_K hk)), B.dI_triangular_mul_compact hb hk, J_conj, tr_val, (tri_inv hb).2, norm_inv]
theorem rho_rev (a : Fin n) : rhoB n a.rev = - rhoB n a := by
  have h : ((a.rev : ℕ) : ℂ) = n - 1 - a := by
    have h1 : (a.rev : ℕ) + a + 1 = n := by rw [Fin.val_rev]; omega
    have h2 : (n : ℂ) = (a.rev : ℕ) + (a : ℕ) + 1 := by exact_mod_cast h1.symm
    linear_combination (-1 : ℂ) * h2
  simp only [rhoB, h]; ring
def swp (p : NP n) : NP n := ⟨(p.1.2.rev, p.1.1.rev), Fin.rev_lt_rev.2 p.2⟩
theorem indexSwap_involutive : Function.Involutive (swp (n := n)) := fun p => Subtype.ext (Prod.ext (by simp [swp]) (by simp [swp]))
theorem gg_Jn_mul_tr (β : ℝ) (N : ℕ) (g : G 𝕜 n) : gg β N (Jn n 𝕜 * tr g) = gg β N g := by
  unfold gg
  simp only [dI_Jn_mul_tr]
  congr 1
  · refine Eq.trans ?_ (Equiv.prod_comp Fin.revPerm
      (fun a => dI g a ^ (dk 𝕜 * (rhoB n a).re) * max (dI g a) (dI g a)⁻¹ ^ (dk 𝕜 * β)))
    refine Finset.prod_congr rfl fun a _ => ?_
    have p := B.iwasawaDiag_pos g a.rev
    simp only [Fin.revPerm_apply, rho_rev, Complex.neg_re, inv_inv]
    rw [Real.inv_rpow p.le, ← Real.rpow_neg p.le, mul_neg, max_comm]
  · refine Eq.trans ?_ (Equiv.prod_comp (Function.Involutive.toPerm swp indexSwap_involutive)
      (fun p : NP n => ((1 + dI g p.1.1 / dI g p.1.2) ^ N)⁻¹))
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [Function.Involutive.coe_toPerm, swp]
    rw [inv_div_inv]
end ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem inv_le' {d d' T : ℝ} (p : 0 < d) (p' : 0 < d') (h2 : d ≤ T * d') : d'⁻¹ ≤ T * d⁻¹ := by
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ p' p]; linarith
theorem rpow_le_rpow_abs_mul_rpow {d d' T : ℝ} (t : ℝ) (p : 0 < d) (p' : 0 < d') (h1 : d' ≤ T * d) (h2 : d ≤ T * d') (T1 : 1 ≤ T) :
    d' ^ t ≤ T ^ |t| * d ^ t := by
  have T0 : 0 < T := by linarith
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, ← Real.mul_rpow T0.le p.le]
    exact Real.rpow_le_rpow p'.le h1 h
  · rw [abs_of_nonpos h]
    have e1 : d' ^ t = d'⁻¹ ^ (-t) := by rw [Real.inv_rpow p'.le, Real.rpow_neg p'.le, inv_inv]
    have e2 : d ^ t = d⁻¹ ^ (-t) := by rw [Real.inv_rpow p.le, Real.rpow_neg p.le, inv_inv]
    rw [e1, e2, ← Real.mul_rpow T0.le (inv_pos.2 p).le]
    exact Real.rpow_le_rpow (inv_pos.2 p').le (inv_le' p p' h2) (by linarith)
theorem max_inv_rpow_le_of_comparable {d d' T : ℝ} (c : ℝ) (hc : 0 ≤ c) (p : 0 < d) (p' : 0 < d') (h1 : d' ≤ T * d) (h2 : d ≤ T * d') (T1 : 1 ≤ T) :
    max d' d'⁻¹ ^ c ≤ T ^ c * max d d⁻¹ ^ c := by
  have T0 : 0 < T := by linarith
  rw [← Real.mul_rpow T0.le (le_max_of_le_left p.le)]
  refine Real.rpow_le_rpow (le_max_of_le_left p'.le) (max_le ?_ ?_) hc
  · exact h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) T0.le)
  · exact (inv_le' p p' h2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) T0.le)
theorem inv_one_add_div_pow_le_of_comparable {a a' c c' T : ℝ} (N : ℕ) (pa : 0 < a) (pa' : 0 < a') (pc : 0 < c) (pc' : 0 < c') (h1 : a ≤ T * a')
    (h2 : c' ≤ T * c) (T1 : 1 ≤ T) : ((1 + a' / c') ^ N)⁻¹ ≤ (T ^ 2) ^ N * ((1 + a / c) ^ N)⁻¹ := by
  have T0 : 0 < T := by linarith
  have hq : 0 < a' / c' := div_pos pa' pc'
  have e : a' = a' / c' * c' := by field_simp
  have k1 : a / c ≤ T ^ 2 * (a' / c') := by
    rw [div_le_iff₀ pc]
    calc a ≤ T * a' := h1
      _ = T * (a' / c' * c') := by rw [← e]
      _ ≤ T * (a' / c' * (T * c)) := by gcongr
      _ = T ^ 2 * (a' / c') * c := by ring
  have k2 : 1 ≤ T ^ 2 := one_le_pow₀ T1
  have key : 1 + a / c ≤ T ^ 2 * (1 + a' / c') := by rw [mul_add, mul_one]; linarith
  have p1 : 0 < 1 + a / c := by have := div_pos pa pc; linarith
  have p2 : 0 < 1 + a' / c' := by linarith
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos p2 N) (pow_pos p1 N), one_mul, ← mul_pow]
  exact pow_le_pow_left₀ p1.le key N
theorem gauge_nonneg_gl₃ (β : ℝ) (N : ℕ) (g : G 𝕜 n) : 0 ≤ gg β N g := by
  have p := B.iwasawaDiag_pos g
  refine mul_nonneg (Finset.prod_nonneg fun a _ => mul_nonneg (Real.rpow_nonneg (p a).le _)
    (Real.rpow_nonneg (le_max_of_le_left (p a).le) _)) (Finset.prod_nonneg fun q _ => ?_)
  have := div_pos (p q.1.1) (p q.1.2)
  positivity
theorem gauge_le_of_iwasawaDiagonal_comparable {g g' : G 𝕜 n} {T β : ℝ} (N : ℕ) (T1 : 1 ≤ T) (hβ : 0 ≤ β) (h1 : ∀ a, dI g' a ≤ T * dI g a)
    (h2 : ∀ a, dI g a ≤ T * dI g' a) :
    gg β N g' ≤ ((∏ a : Fin n, T ^ |dk 𝕜 * (rhoB n a).re| * T ^ (dk 𝕜 * β)) * ∏ p : NP n, (T ^ 2) ^ N) * gg β N g := by
  have T0 : 0 < T := by linarith
  have p := B.iwasawaDiag_pos g
  have p' := B.iwasawaDiag_pos g'
  unfold gg
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine mul_le_mul (Finset.prod_le_prod₀ ?_ ?_) (Finset.prod_le_prod₀ ?_ ?_) ?_ ?_
  · exact fun a _ => mul_nonneg (Real.rpow_nonneg (p' a).le _) (Real.rpow_nonneg (le_max_of_le_left (p' a).le) _)
  · intro a _
    calc _ ≤ (T ^ |dk 𝕜 * (rhoB n a).re| * dI g a ^ (dk 𝕜 * (rhoB n a).re)) * (T ^ (dk 𝕜 * β) * max (dI g a) (dI g a)⁻¹ ^ (dk 𝕜 * β)) :=
          mul_le_mul (rpow_le_rpow_abs_mul_rpow _ (p a) (p' a) (h1 a) (h2 a) T1)
            (max_inv_rpow_le_of_comparable _ (by positivity) (p a) (p' a) (h1 a) (h2 a) T1)
            (Real.rpow_nonneg (le_max_of_le_left (p' a).le) _)
            (mul_nonneg (Real.rpow_nonneg T0.le _) (Real.rpow_nonneg (p a).le _))
      _ = _ := by ring
  · intro q _
    have := div_pos (p' q.1.1) (p' q.1.2)
    positivity
  · exact fun q _ => inv_one_add_div_pow_le_of_comparable N (p _) (p' _) (p _) (p' _) (h2 _) (h1 _) T1
  · refine Finset.prod_nonneg fun q _ => ?_
    have := div_pos (p' q.1.1) (p' q.1.2)
    positivity
  · refine Finset.prod_nonneg fun a _ => mul_nonneg (mul_nonneg (Real.rpow_nonneg T0.le _) (Real.rpow_nonneg T0.le _))
      (mul_nonneg (Real.rpow_nonneg (p a).le _) (Real.rpow_nonneg (le_max_of_le_left (p a).le) _))
theorem dI_mul_le_Bd_sq_mul (g x : G 𝕜 n) (a) : dI (g * x) a ≤ ArchimedeanWhittakerTheory.Jac.Bd x ^ 2 * dI g a := by
  have e1 := B.rowExteriorNorm_eq_mul_succ a (g * x)
  have e2 := B.rowExteriorNorm_eq_mul_succ a g
  have b0 : 0 ≤ ArchimedeanWhittakerTheory.Jac.Bd x := zero_le_one.trans (ArchimedeanWhittakerTheory.Jac.Bd_ge x)
  refine le_of_mul_le_mul_right ?_ (B.zero_lt_rowExteriorNorm (a + 1) (g * x))
  calc _ = RowExteriorNorm a (g * x) := e1.symm
    _ ≤ RowExteriorNorm a g * ArchimedeanWhittakerTheory.Jac.Bd x := ArchimedeanWhittakerTheory.Jac.Dl_mul_le_Dl_mul_Bd g x a
    _ = dI g a * RowExteriorNorm (a + 1) g * ArchimedeanWhittakerTheory.Jac.Bd x := by rw [e2]
    _ ≤ dI g a * (RowExteriorNorm (a + 1) (g * x) * ArchimedeanWhittakerTheory.Jac.Bd x) * ArchimedeanWhittakerTheory.Jac.Bd x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ArchimedeanWhittakerTheory.Jac.Dl_le_Dl_mul_mul_Bd g x _) (B.iwasawaDiag_pos g a).le) b0
    _ = _ := by ring
theorem dI_le_Bd_sq_mul_dI_mul (g x : G 𝕜 n) (a) : dI g a ≤ ArchimedeanWhittakerTheory.Jac.Bd x ^ 2 * dI (g * x) a := by
  have := dI_mul_le_Bd_sq_mul (g * x) x⁻¹ a
  rwa [mul_inv_cancel_right, ArchimedeanWhittakerTheory.Jac.Bd_inv] at this
theorem Bd_cont : Continuous (ArchimedeanWhittakerTheory.Jac.Bd : G 𝕜 n → ℝ) := by
  have c1 : Continuous fun y : G 𝕜 n => ‖y.val‖ := continuous_norm.comp Units.continuous_val
  have c2 : Continuous fun y : G 𝕜 n => ‖(y⁻¹).val‖ := continuous_norm.comp (Units.continuous_val.comp continuous_inv)
  show Continuous fun y : G 𝕜 n => ((1 + (n : ℝ)) * (1 + ‖y.val‖ + ‖(y⁻¹).val‖)) ^ n
  exact (continuous_const.mul ((continuous_const.add c1).add c2)).pow n
theorem gauge_mul_compact_le (β : ℝ) (N : ℕ) (hβ : 0 ≤ β) (S : Set (G 𝕜 n)) (hS : IsCompact S) :
    ∃ C : ℝ, ∀ x ∈ S, ∀ g, gg β N (g * x) ≤ C * gg β N g := by
  obtain ⟨B', hB⟩ := hS.bddAbove_image (Bd_cont (𝕜 := 𝕜) (n := n)).continuousOn
  have T1 : 1 ≤ (max B' 1) ^ 2 := one_le_pow₀ (le_max_right _ _)
  have hT : ∀ x ∈ S, ArchimedeanWhittakerTheory.Jac.Bd x ^ 2 ≤ (max B' 1) ^ 2 := fun x hx =>
    pow_le_pow_left₀ (zero_le_one.trans (ArchimedeanWhittakerTheory.Jac.Bd_ge x)) (le_max_of_le_left (hB (mem_image_of_mem _ hx))) 2
  refine ⟨_, fun x hx g => gauge_le_of_iwasawaDiagonal_comparable N T1 hβ (fun a => ?_) (fun a => ?_)⟩
  · exact (dI_mul_le_Bd_sq_mul g x a).trans (mul_le_mul_of_nonneg_right (hT x hx) (B.iwasawaDiag_pos _ _).le)
  · exact (dI_le_Bd_sq_mul_dI_mul g x a).trans (mul_le_mul_of_nonneg_right (hT x hx) (B.iwasawaDiag_pos _ _).le)
theorem continuous_gauge_gl₂ (β : ℝ) (N : ℕ) : Continuous (gg β N : G 𝕜 n → ℝ) := by
  have c : ∀ a, Continuous fun g : G 𝕜 n => dI g a := fun a => L.continuous_dI ext a
  have p := fun (g : G 𝕜 n) a => B.iwasawaDiag_pos g a
  show Continuous fun g : G 𝕜 n => (∏ a, dI g a ^ (dk 𝕜 * (rhoB n a).re) * max (dI g a) (dI g a)⁻¹ ^ (dk 𝕜 * β)) *
    ∏ p : NP n, ((1 + dI g p.1.1 / dI g p.1.2) ^ N)⁻¹
  refine Continuous.mul (continuous_finsetProd _ fun a _ => ?_) (continuous_finsetProd _ fun q _ => ?_)
  · refine Continuous.mul ((c a).rpow_const fun g => Or.inl (p g a).ne') ?_
    refine Continuous.rpow_const ((c a).max ((c a).inv₀ fun g => (p g a).ne')) fun g => Or.inl ?_
    exact (lt_of_lt_of_le (p g a) (le_max_left _ _)).ne'
  · refine Continuous.inv₀ ?_ fun g => ?_
    · exact (continuous_const.add ((c _).div (c _) fun g => (p g _).ne')).pow N
    · have := div_pos (p g q.1.1) (p g q.1.2)
      positivity
theorem iwasawaDiagonal_unipotent_mul {u : G 𝕜 n} (hu : UniT u) (g : G 𝕜 n) (a) : dI (u * g) a = dI g a := by
  have hb : u.val.BlockTriangular id := fun i j h => by
    rw [hu i j (le_of_lt h)]; exact Matrix.one_apply_ne (ne_of_gt h)
  rw [L.dI_blockTriangular_mul ext hb, hu a a le_rfl]; simp
theorem gauge_unipotent_mul (β : ℝ) (N : ℕ) {u : G 𝕜 n} (hu : UniT u) (g : G 𝕜 n) : gg β N (u * g) = gg β N g := by
  simp only [gg, iwasawaDiagonal_unipotent_mul hu]
end ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem uni_tri {u : G 𝕜 n} (hu : UniT u) : u.val.BlockTriangular id := fun i j h => by
  rw [hu i j (le_of_lt h)]; exact Matrix.one_apply_ne (ne_of_gt h)
theorem uni_inv {u : G 𝕜 n} (hu : UniT u) : UniT u⁻¹ := by
  intro i j h
  rcases h.lt_or_eq with h | rfl
  · rw [Matrix.one_apply_ne (ne_of_gt h)]
    exact (tri_inv (uni_tri hu)).1 h
  · rw [(tri_inv (uni_tri hu)).2, hu j j le_rfl]; simp
theorem uni_conj {u : G 𝕜 n} (hu : UniT u) : UniT (Jn n 𝕜 * tr u * Jn n 𝕜) := by
  intro i j h
  rw [J_conj, tr_val, uni_inv hu _ _ (Fin.rev_le_rev.2 h)]
  simp [Matrix.one_apply, Fin.rev_inj, eq_comm]
theorem inv_cov {u : G 𝕜 n} (hu : UniT u) {i j : Fin n} (h : i ⋖ j) : (u⁻¹).val i j = - u.val i j := by
  have e := congrFun (congrFun (u.mul_inv) i) j
  have hv := uni_inv hu
  have s : ∑ c, u.val i c * (u⁻¹).val c j = u.val i i * (u⁻¹).val i j + u.val i j * (u⁻¹).val j j := by
    refine Fintype.sum_eq_add i j h.lt.ne fun c hc => ?_
    rcases lt_or_ge c i with h1 | h1
    · rw [hu i c h1.le, Matrix.one_apply_ne h1.ne', zero_mul]
    · have h2 : i < c := lt_of_le_of_ne h1 (Ne.symm hc.1)
      rcases lt_or_ge c j with h3 | h3
      · exact absurd h3 (h.2 h2)
      · have h4 : j < c := lt_of_le_of_ne h3 (Ne.symm hc.2)
        rw [hv c j h3, Matrix.one_apply_ne h4.ne', mul_zero]
  rw [Matrix.mul_apply, s, Matrix.one_apply_ne h.lt.ne, hu i i le_rfl, hv j j le_rfl] at e
  simp only [Matrix.one_apply_eq, one_mul, mul_one] at e
  exact eq_neg_of_add_eq_zero_left e
theorem rev_cov {i j : Fin n} (h : i ⋖ j) : j.rev ⋖ i.rev :=
  ⟨Fin.rev_lt_rev.2 h.1, fun c h1 h2 => h.2 (c := c.rev) (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact h2)
    (by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact h1)⟩
theorem sup_conj {u : G 𝕜 n} (hu : UniT u) : supA (Jn n 𝕜 * tr u * Jn n 𝕜).val = - supA u.val := by
  unfold supA
  set F : Fin n → Fin n → 𝕜 := fun i j => if i ⋖ j then u.val i j else 0 with hF
  have e1 : ∀ i j : Fin n, (if i ⋖ j then (Jn n 𝕜 * tr u * Jn n 𝕜).val i j else 0) = - F j.rev i.rev := by
    intro i j
    by_cases h : i ⋖ j
    · rw [if_pos h, J_conj, tr_val, inv_cov hu (rev_cov h), hF]
      simp only [if_pos (rev_cov h)]
    · have h' : ¬ j.rev ⋖ i.rev := fun k => h (by simpa using rev_cov k)
      rw [if_neg h, hF]
      simp only [if_neg h', neg_zero]
  simp only [e1, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact congrArg Neg.neg ((Equiv.sum_comp Fin.revPerm (fun a => ∑ i : Fin n, F a i.rev)).trans
    (Finset.sum_congr rfl fun a _ => Equiv.sum_comp Fin.revPerm (F a)))
theorem ps_neg (b : Bool) (x : 𝕜) : ps b (-x) = ps (!b) x := by
  cases b <;> simp [ps]
theorem tr_cont : Continuous (tr : G 𝕜 n → G 𝕜 n) :=
  Units.continuous_iff.2 ⟨(Units.continuous_val.comp continuous_inv).matrix_transpose,
    Units.continuous_val.matrix_transpose⟩
theorem whittaker_contragredient {b : Bool} {α : ℝ} {W : G 𝕜 n → ℂ} (h : WhittakerWithSharpGauge b α W) : WhittakerWithSharpGauge (!b) α (contragredientWhittaker W) where
  cont := h.cont.comp (continuous_const.mul tr_cont)
  ne := fun u hu g => by
    show W (Jn n 𝕜 * tr (u * g)) = _ * W (Jn n 𝕜 * tr g)
    rw [J_tr_mul, h.ne _ (uni_conj hu), sup_conj hu, ps_neg]
  bd := fun ε hε N => by
    obtain ⟨C, hC⟩ := h.bd ε hε N
    exact ⟨C, fun g => by have := hC (Jn n 𝕜 * tr g); rwa [gg_Jn_mul_tr] at this⟩
theorem whittaker_rightTranslate {b : Bool} {α : ℝ} {W : G 𝕜 n → ℂ} (hα : 0 ≤ α) (h : WhittakerWithSharpGauge b α W) (x : G 𝕜 n) : WhittakerWithSharpGauge b α (SymplecticTransfer.rt x W) where
  cont := h.cont.comp (continuous_id.mul continuous_const)
  ne := fun u hu g => by
    show W (u * g * x) = _ * W (g * x)
    rw [mul_assoc, h.ne u hu]
  bd := fun ε hε N => by
    obtain ⟨C, hC⟩ := h.bd ε hε N
    obtain ⟨D, hD⟩ := gauge_mul_compact_le (𝕜 := 𝕜) (n := n) (α + ε) N (by linarith) {x} isCompact_singleton
    refine ⟨|C| * D, fun g => ?_⟩
    calc ‖W (g * x)‖ ≤ C * gg (α + ε) N (g * x) := hC _
      _ ≤ |C| * gg (α + ε) N (g * x) := mul_le_mul_of_nonneg_right (le_abs_self C) (gauge_nonneg_gl₃ _ _ _)
      _ ≤ |C| * (D * gg (α + ε) N g) := mul_le_mul_of_nonneg_left (hD x rfl g) (abs_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
end ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
namespace ArchimedeanWhittakerTheory.GodementSections
theorem whB : WhB := fun 𝕜 _ n => ⟨ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gg_Jn_mul_tr, fun β N hβ S hS => ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_mul_compact_le β N hβ S hS,
  fun β N => ⟨ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.continuous_gauge_gl₂ β N, fun u hu g => ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_unipotent_mul β N hu g⟩,
  fun b α W hα h => ⟨ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.whittaker_contragredient h, fun x => ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.whittaker_rightTranslate hα h x⟩⟩
end ArchimedeanWhittakerTheory.GodementSections
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem ab_mul (x y : 𝕜) (s : ℂ) : ab (x * y) s = ab x s * ab y s := by
  simp only [ab, norm_mul]
  push_cast
  exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) _
theorem ab_one (s : ℂ) : ab (1 : 𝕜) s = 1 := by simp [ab]
theorem ab_neg (x : 𝕜) (s : ℂ) : ab (-x) s = ab x s := by simp [ab]
theorem ab_add {x : 𝕜} (hx : x ≠ 0) (s t : ℂ) : ab x (s + t) = ab x s * ab x t := by
  have : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  simp only [ab, mul_add]
  exact Complex.cpow_add _ _ this
theorem glDet_ne_zero₃ (g : G 𝕜 n) : dt g ≠ 0 := g.det_ne_zero
theorem determinant_mul_eq_mul (g h : G 𝕜 n) : dt (g * h) = dt g * dt h := by simp [dt, Units.val_mul, det_mul]
theorem glDet_neg (g : G 𝕜 n) : dt (-g) = (-1) ^ n * dt g := by simp [dt, Units.val_neg, det_neg]
theorem characterFamily_add (C : CF 𝕜) (i : C.I) (u c : ℂ) {x : 𝕜} (hx : x ≠ 0) : C.ch i (u + c) x = C.ch i u x * ab x c := by
  rw [C.sh i (u + c) x hx, C.sh i u x hx, ab_add hx, mul_assoc]
theorem ch_neg_one_eq_ch_zero (C : CF 𝕜) (i : C.I) (u : ℂ) : C.ch i u (-1) = C.ch i 0 (-1) := by
  rw [C.sh i u (-1) (by simp), ab_neg, ab_one, mul_one]
theorem characterFamily_neg_one_pow_mul (C : CF 𝕜) (i : C.I) (u : ℂ) (n : ℕ) :
    C.ch i u ((-1) ^ (n + 1)) * C.ch i u ((-1) ^ n) = C.ch i 0 (-1) := by
  rw [← (C.qc i u).mul _ _ (by simp) (by simp), ← pow_add, ← ch_neg_one_eq_ch_zero C i u]
  congr 1
  rw [show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul]
  simp
def rM (x : G 𝕜 (n + 1)) : (Fin n → Fin (n + 1) → 𝕜) ≃L[ℝ] (Fin n → Fin (n + 1) → 𝕜) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ => (of ξ * x.val : Matrix (Fin n) (Fin (n + 1)) 𝕜)
      map_add' := fun a b => Matrix.add_mul (of a) (of b) x.val
      map_smul' := fun r a => Matrix.smul_mul r (of a) x.val
      invFun := fun ξ => (of ξ * (x⁻¹).val : Matrix (Fin n) (Fin (n + 1)) 𝕜)
      left_inv := fun a => by
        show (of a * x.val) * (x⁻¹).val = of a
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      right_inv := fun a => by
        show (of a * (x⁻¹).val) * x.val = of a
        rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] }
theorem rightMatrixMul_apply (x : G 𝕜 (n + 1)) (ξ) : rM x ξ = (of ξ * x.val : Matrix (Fin n) (Fin (n + 1)) 𝕜) := rfl
theorem augmentedRows_mul_right (h : G 𝕜 n) (y) (g x : G 𝕜 (n + 1)) : hy h y (g * x) = rM x (hy h y g) := by
  rw [rightMatrixMul_apply]
  unfold hy
  rw [Units.val_mul]
  exact (Matrix.mul_assoc _ _ _).symm
theorem hy_neg_neg (h : G 𝕜 n) (y) (g : G 𝕜 (n + 1)) : hy (-h) y (-g) = hy h (-y) g := by
  have e : (of fun r => (Fin.snoc ((-h).val r) (y r) : Fin (n + 1) → 𝕜)) =
      -(of fun r => (Fin.snoc (h.val r) ((-y) r) : Fin (n + 1) → 𝕜)) := by
    ext r c
    refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [Units.val_neg]
  unfold hy
  rw [e, Units.val_neg]
  exact (Matrix.neg_mul _ _).trans ((congrArg Neg.neg (Matrix.mul_neg _ _)).trans (neg_neg _))
theorem lr_neg (h : G 𝕜 n) : lr (-h) = - lr h := by simp [lr, Units.val_neg, Matrix.vecMul_neg]
theorem μG_left : (μG 𝕜 n).IsMulLeftInvariant := by unfold μG; infer_instance
theorem vol_neg : (volume : Measure (Fin n → 𝕜)).IsNegInvariant := Measure.pi.isNegInvariant _
theorem absPow_det_neg {m : ℕ} (h : G 𝕜 m) (s : ℂ) : ab (dt (-h)) s = ab (dt h) s := by
  rw [glDet_neg, ab_mul]
  rcases neg_one_pow_eq_or 𝕜 m with e | e <;> simp [e, ab_one, ab_neg]
theorem exists_rt_God_eq_God (C : CF 𝕜) (b : Bool) (i : C.I) (u : ℂ) (W : G 𝕜 n → ℂ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (x : G 𝕜 (n + 1)) :
    ∃ Φ' : SchwartzMatrixSpace 𝕜 n (n + 1), SymplecticTransfer.rt x (God b (C.ch i u) W Φ) = God b (C.ch i u) W Φ' := by
  set c : ℂ := C.ch i u (dt x) * ab (dt x) (n / 2) with hc
  refine ⟨c • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (rM x) Φ, funext fun g => ?_⟩
  have inner : ∀ (h : G 𝕜 n), (∫ y, (c • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (rM x) Φ) (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) =
      c * ∫ y, Φ (hy h y (g * x)) * ps (!b) (lr h⁻¹ ⬝ᵥ y) := fun h => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [augmentedRows_mul_right, _root_.smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp, smul_eq_mul, mul_assoc]
  show God b (C.ch i u) W Φ (g * x) = _
  simp only [God, inner, mul_assoc, integral_const_mul]
  rw [determinant_mul_eq_mul, (C.qc i u).mul _ _ (glDet_ne_zero₃ g) (glDet_ne_zero₃ x), ab_mul, hc]
  ring
theorem godementSection_detTwist (C : CF 𝕜) (b : Bool) (i : C.I) (u c : ℂ) (W : G 𝕜 n → ℂ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) :
    God b (C.ch i (u + c)) (fun h => W h * ab (dt h) c) Φ = fun g => God b (C.ch i u) W Φ g * ab (dt g) c := by
  funext g
  have e : ∀ h : G 𝕜 n, ab (dt h⁻¹) c * ab (dt h) c = 1 := fun h => by
    rw [← ab_mul, ← determinant_mul_eq_mul, inv_mul_cancel]
    simp [dt, ab_one]
  have k : ∀ (h : G 𝕜 n) (A : ℂ), A * (W h⁻¹ * ab (dt h⁻¹) c) * (C.ch i (u + c) (dt h) * ab (dt h) ((n - 1) / 2)) =
      A * W h⁻¹ * (C.ch i u (dt h) * ab (dt h) ((n - 1) / 2)) := fun h A => by
    rw [characterFamily_add C i u c (glDet_ne_zero₃ h)]
    linear_combination (A * W h⁻¹ * C.ch i u (dt h) * ab (dt h) ((n - 1) / 2)) * e h
  simp only [God, k]
  rw [characterFamily_add C i u c (glDet_ne_zero₃ g)]
  ring
theorem sg_God_of_sg (C : CF 𝕜) (b : Bool) (i : C.I) (u σ : ℂ) (W : G 𝕜 n → ℂ) (Φ : SchwartzMatrixSpace 𝕜 n (n + 1)) (hW : Sg σ W) :
    Sg (σ * C.ch i 0 (-1)) (God b (C.ch i u) W Φ) := by
  intro g
  haveI := μG_left (𝕜 := 𝕜) (n := n)
  haveI := vol_neg (𝕜 := 𝕜) (n := n)
  have inner : ∀ h : G 𝕜 n, (∫ y, Φ (hy (-h) y (-g)) * ps (!b) (lr (-h)⁻¹ ⬝ᵥ y)) = ∫ y, Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y) := fun h => by
    rw [← integral_neg_eq_self (fun y => Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) volume]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hy_neg_neg, _root_.inv_neg, lr_neg, neg_dotProduct, dotProduct_neg]
  have k : ∀ h : G 𝕜 n, C.ch i u (dt (-h)) = C.ch i u ((-1) ^ n) * C.ch i u (dt h) := fun h => by
    rw [glDet_neg, (C.qc i u).mul _ _ (by simp) (glDet_ne_zero₃ h)]
  have t : ∀ h : G 𝕜 n, (∫ y, Φ (hy ((-1) * h) y (-g)) * ps (!b) (lr ((-1) * h)⁻¹ ⬝ᵥ y)) * W ((-1) * h)⁻¹ *
      (C.ch i u (dt ((-1) * h)) * ab (dt ((-1) * h)) ((n - 1) / 2)) =
      (σ * C.ch i u ((-1) ^ n)) * ((∫ y, Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * W h⁻¹ *
        (C.ch i u (dt h) * ab (dt h) ((n - 1) / 2))) := fun h => by
    rw [neg_one_mul, inner, _root_.inv_neg, hW, k, absPow_det_neg]
    ring
  simp only [God]
  rw [← integral_mul_left_eq_self (fun h => (∫ y, Φ (hy h y (-g)) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * W h⁻¹ *
    (C.ch i u (dt h) * ab (dt h) ((n - 1) / 2))) (-1 : G 𝕜 n)]
  simp only [t, integral_const_mul]
  rw [absPow_det_neg, glDet_neg g, (C.qc i u).mul _ _ (by simp) (glDet_ne_zero₃ g), ← characterFamily_neg_one_pow_mul C i u n]
  ring
end ArchimedeanWhittakerTheory.SchwartzFiniteDifferences
namespace ArchimedeanWhittakerTheory.GodementSections
theorem godementTranslationProperty_holds : GodementTranslationProperty := fun 𝕜 _ C n b i u W Φ =>
  ⟨fun x => ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.exists_rt_God_eq_God C b i u W Φ x, fun c => ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.godementSection_detTwist C b i u c W Φ, fun σ h => ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.sg_God_of_sg C b i u σ W Φ h⟩
end ArchimedeanWhittakerTheory.GodementSections
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GaugeTorusIntegral
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem unipotentOfCoordinates_eq (Y : NP n → 𝕜) : uN Y = uG Y := by
  refine Units.ext ((toGL_val ?_).trans ?_)
  rotate_left
  · ext a c
    simp only [unitriangularOf_val, of_apply, Matrix.add_apply, sU, one_apply]
    by_cases h : a < c
    · simp [h, h.ne]
    · simp [h]
  · convert (uG Y).isUnit using 1
    ext a c
    simp only [unitriangularOf_val, of_apply, Matrix.add_apply, sU, one_apply]
    by_cases h : a < c
    · simp [h, h.ne]
    · simp [h]
theorem uniT_uN (Y : NP n → 𝕜) : UniT (uN Y) := by rw [unipotentOfCoordinates_eq]; exact unitriangularOf_unipotent Y
theorem continuous_unipotentOfCoordinates₂ : Continuous (uN : (NP n → 𝕜) → G 𝕜 n) := by
  rw [show (uN : (NP n → 𝕜) → G 𝕜 n) = uG from funext unipotentOfCoordinates_eq]; exact continuous_unitriangularOf
theorem haar_map {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [MeasurableSpace V'] [BorelSpace V']
    (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure V') [ν.IsAddHaarMeasure] (e : V ≃ₗ[ℝ] V') :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ.map e = c • ν := by
  have : (μ.map e).IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map _ e.toAddEquiv e.toContinuousLinearEquiv.continuous
    e.toContinuousLinearEquiv.symm.continuous
  refine ⟨_, fun h0 => ?_, Measure.isAddLeftInvariant_eq_smul (μ.map e) ν⟩
  have e3 := Measure.isAddLeftInvariant_eq_smul (μ.map e) ν
  rw [h0, zero_smul] at e3
  have := isOpen_univ.measure_pos (μ.map e) (univ_nonempty (α := V'))
  simp [e3] at this
def swE : (NP n → 𝕜) ≃ₗ[ℝ] (NP n → 𝕜) := LinearEquiv.funCongrLeft ℝ 𝕜 (SchwartzFiniteDifferences.indexSwap_involutive (n := n)).toPerm
theorem antidiagonal_conj_invTranspose_unipotent_inv (Y : NP n → 𝕜) : (Jn n 𝕜 * tr (uN Y) * Jn n 𝕜)⁻¹ = uN (swE Y) := by
  have e : (Jn n 𝕜 * tr (uN Y) * Jn n 𝕜)⁻¹ = Jn n 𝕜 * tr (uN Y)⁻¹ * Jn n 𝕜 := by
    have j : (Jn n 𝕜)⁻¹ = Jn n 𝕜 := inv_eq_of_mul_eq_one_left Jn_mul_self_eq_one
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, j, SchwartzFiniteDifferences.tr_inv, mul_assoc]
  rw [e]
  ext a c
  rw [SchwartzFiniteDifferences.J_conj, SchwartzFiniteDifferences.tr_val, inv_inv, unipotentOfCoordinates_eq, unipotentOfCoordinates_eq]
  simp only [unitriangularOf_val, Matrix.add_apply, sU, one_apply, Fin.rev_lt_rev, Fin.rev_inj]
  by_cases h : a < c
  · simp [h, h.ne, h.ne', swE, SchwartzFiniteDifferences.swp]
  · simp [h, eq_comm]
theorem lint_left {u : G 𝕜 n} (hu : UniT u) {f : G 𝕜 n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ Y : NP n → 𝕜, f (u * uN Y) = ∫⁻ Y : NP n → 𝕜, f (uN Y) := by
  simp only [unipotentOfCoordinates_eq, mul_uG_eq_uG_lT_add_cU hu]
  exact (measurePreserving_unipotent_left_translation volume hu).lintegral_comp (f := fun Y => f (uG Y)) (hf.comp continuous_unitriangularOf.measurable)
theorem exists_lintegral_eq_mul_lintegral_uN (hI : IwasawaMeasureFormula) (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ f : G 𝕜 n → ℝ≥0∞, Measurable f →
    ∫⁻ g, f g ∂μG 𝕜 n = c * ∫⁻ x, ∫⁻ Y : NP n → 𝕜, f (x⁻¹ * uN Y) ∂volume ∂νS 𝕜 n := by
  obtain ⟨sf, ⟨c, c0, c1, h⟩, -, hr, hi, ht, hN, -⟩ := hI 𝕜 n
  obtain ⟨d, d0, hd⟩ := haar_map (volume : Measure (NP n → 𝕜)) volume swE
  have hl : (μG 𝕜 n).IsMulLeftInvariant := by unfold μG; infer_instance
  refine ⟨c * d, by simp [c0, d0], by simp [ENNReal.mul_eq_top, c1], fun f hf => ?_⟩
  have trm : Measurable (tr : G 𝕜 n → G 𝕜 n) := SchwartzFiniteDifferences.tr_cont.measurable
  set Φ : G 𝕜 n → ℝ≥0∞ := fun x => ∫⁻ Y : NP n → 𝕜, f (x⁻¹ * uN Y) with hΦ
  have Φm : Measurable Φ := Measurable.lintegral_prod_right' (f := fun p : G 𝕜 n × (NP n → 𝕜) => f (p.1⁻¹ * uN p.2))
    (hf.comp ((continuous_fst.inv.mul (continuous_unipotentOfCoordinates₂.comp continuous_snd)).measurable))
  have ΦN : IsMeasurableUnipotentInvariant Φ := ⟨Φm, fun u hu g => by
    simp only [hΦ, _root_.mul_inv_rev, mul_assoc]
    exact lint_left (SchwartzFiniteDifferences.uni_inv hu) (f := fun z => f (g⁻¹ * z)) (hf.comp (measurable_const_mul _))⟩
  have ΦN' : IsMeasurableUnipotentInvariant fun g => Φ (g * Jn n 𝕜) := ⟨Φm.comp (measurable_mul_const _), fun u hu g => by
    simp only [mul_assoc]; exact ΦN.2 u hu _⟩
  have m1 : Measurable fun g : G 𝕜 n => f (Jn n 𝕜 * g * Jn n 𝕜)⁻¹ :=
    hf.comp ((continuous_const.mul continuous_id).mul continuous_const).inv.measurable
  have e1 : ∫⁻ g, f g ∂μG 𝕜 n = ∫⁻ g, f (Jn n 𝕜 * tr g * Jn n 𝕜)⁻¹ ∂μG 𝕜 n := by
    rw [← lintegral_map m1 trm, ht, lintegral_mul_left_eq_self (fun g => f (g * Jn n 𝕜)⁻¹),
      lintegral_mul_right_eq_self (fun g => f g⁻¹), lintegral_inv_eq_self]
  rw [e1, h (fun g => f (Jn n 𝕜 * tr g * Jn n 𝕜)⁻¹) (m1.comp trm), mul_assoc, ← (hN Φ ΦN).1 (Jn n 𝕜), ← (hN _ ΦN').2, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  congr 1
  refine lintegral_congr fun x => ?_
  have m2 : Measurable fun Y : NP n → 𝕜 => f ((Jn n 𝕜 * tr x * Jn n 𝕜)⁻¹ * uN Y) :=
    hf.comp (continuous_const.mul continuous_unipotentOfCoordinates₂).measurable
  have := lintegral_map (μ := volume) m2 (swE (𝕜 := 𝕜) (n := n)).toContinuousLinearEquiv.continuous.measurable
  simp only [LinearEquiv.coe_toContinuousLinearEquiv'] at this
  rw [hd, lintegral_smul_measure] at this
  refine Eq.trans (lintegral_congr fun Y => ?_) this.symm
  rw [← antidiagonal_conj_invTranspose_unipotent_inv, ← _root_.mul_inv_rev, SchwartzFiniteDifferences.J_tr_mul, mul_assoc (Jn n 𝕜 * tr (uN Y) * Jn n 𝕜)]
theorem integral_eq_integral_inv_mul_unipotent (hI : IwasawaMeasureFormula) (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : G 𝕜 n → ℂ, Integrable f (μG 𝕜 n) →
    Integrable (fun p : G 𝕜 n × (NP n → 𝕜) => f (p.1⁻¹ * uN p.2)) ((νS 𝕜 n).prod volume) ∧
    ∫ g, f g ∂μG 𝕜 n = c * ∫ x, ∫ Y : NP n → 𝕜, f (x⁻¹ * uN Y) ∂volume ∂νS 𝕜 n := by
  obtain ⟨c, c0, c1, h⟩ := exists_lintegral_eq_mul_lintegral_uN hI 𝕜 n
  have sf := (hI 𝕜 n).1
  lift c to ℝ≥0 using c1
  have mm : Measurable fun p : G 𝕜 n × (NP n → 𝕜) => p.1⁻¹ * uN p.2 :=
    (continuous_fst.inv.mul (continuous_unipotentOfCoordinates₂.comp continuous_snd)).measurable
  have e : μG 𝕜 n = c • ((νS 𝕜 n).prod volume).map fun p : G 𝕜 n × (NP n → 𝕜) => p.1⁻¹ * uN p.2 := by
    ext s hs
    rw [← lintegral_indicator_one hs, h _ (measurable_one.indicator hs), Measure.smul_apply, ← lintegral_indicator_one hs,
      lintegral_map (measurable_one.indicator hs) mm, lintegral_prod (fun p : G 𝕜 n × (NP n → 𝕜) => s.indicator 1 (p.1⁻¹ * uN p.2)) ((measurable_one.indicator hs).comp mm).aemeasurable]
    rfl
  have c0' : c ≠ 0 := by simpa using c0
  refine ⟨c, c0', fun f hf => ?_⟩
  rw [e, ENNReal.smul_def, integrable_smul_measure c0 ENNReal.coe_ne_top] at hf
  have i := (integrable_map_measure hf.1 mm.aemeasurable).1 hf
  refine ⟨i, ?_⟩
  rw [e, integral_smul_nnreal_measure, integral_map mm.aemeasurable hf.1, integral_prod (fun p : G 𝕜 n × (NP n → 𝕜) => f (p.1⁻¹ * uN p.2)) i]
  simp [NNReal.smul_def]
end ArchimedeanWhittakerTheory.GaugeTorusIntegral
end
end
section
open Matrix MeasureTheory Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementGaugeCalculus
open ArchimedeanWhittakerTheory.GodementSections LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma ps_add' (b : Bool) (x y : 𝕜) : ps b (x + y) = ps b x * ps b y := by
  unfold ps
  rw [← Complex.exp_add, map_add]; congr 1; push_cast; ring

lemma ps_neg' (b : Bool) (x : 𝕜) : ps b (-x) = ps (!b) x := by
  unfold ps
  cases b <;> simp

lemma lastBasisVector_vecMul_unipotent {u : G 𝕜 n} (hu : SymplecticTransfer.UniT u) : SymplecticTransfer.eA n 𝕜 ᵥ* u.val = SymplecticTransfer.eA n 𝕜 := funext fun j => by
  have hn : n - 1 < n := by have := j.2; omega
  rw [vecMul, dotProduct, Finset.sum_eq_single ⟨n - 1, hn⟩]
  · rw [hu _ _ (by show j.val ≤ n - 1; omega)]
    have : n - 1 + 1 = n := by omega
    simp only [SymplecticTransfer.eA, this, if_true, one_mul, one_apply, Fin.ext_iff]
    congr 1; ext; omega
  · intro b _ hb
    have : ¬ (b.val + 1 = n) := fun h => hb (Fin.ext (by show b.val = n - 1; omega))
    simp [SymplecticTransfer.eA, this]
  · simp

lemma lr_uni' {u : G 𝕜 n} (hu : SymplecticTransfer.UniT u) (g : G 𝕜 n) : lr (u * g) = lr g := by
  rw [lr, Units.val_mul, ← vecMul_vecMul, lastBasisVector_vecMul_unipotent hu, lr]

lemma dt_mul_left_of_uniT {u : G 𝕜 n} (hu : SymplecticTransfer.UniT u) (g : G 𝕜 n) : dt (u * g) = dt g := by
  rw [dt, dt, Units.val_mul, det_mul, hu.det, one_mul]

lemma dt_mul_right_of_uniT {u : G 𝕜 n} (hu : SymplecticTransfer.UniT u) (g : G 𝕜 n) : dt (g * u) = dt g := by
  rw [dt, dt, Units.val_mul, det_mul, hu.det, mul_one]

lemma dec {u : G 𝕜 (n + 1)} (hu : SymplecticTransfer.UniT u) : ∃ (y' : AboveDiagonalIndex₃ n → 𝕜) (z : Fin n → 𝕜),
    u = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_succ n) (uG y') * uG (cat 0 z) := by
  refine ⟨ct1 (cU u), ((uG (ct1 (cU u)))⁻¹).val *ᵥ ct2 (cU u), ?_⟩
  rw [embed_unitriangularOf_mul_column, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec, appendColumn_topBlock_lastColumn, uG_cU_of_uniT hu]

lemma sup_cat (z : Fin n → 𝕜) : SymplecticTransfer.supA (uG (cat 0 z)).val = z ⬝ᵥ SymplecticTransfer.eA n 𝕜 := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.superdiagonalSum_eq_sum, Fin.sum_univ_castSucc, dif_neg (by simp), add_zero, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (i.castSucc).val + 1 < n + 1 := by simp
  rw [dif_pos h]
  by_cases hi : i.val + 1 = n
  · have e : (⟨(i.castSucc).val + 1, h⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simpa using hi)
    rw [e, e12]
    simp [SymplecticTransfer.eA, hi]
  · have hl : i.val + 1 < n := by have := i.2; omega
    have e : (⟨(i.castSucc).val + 1, h⟩ : Fin (n + 1)) = (⟨i.val + 1, hl⟩ : Fin n).castSucc := Fin.ext (by simp)
    rw [e, e11, uG0, Matrix.one_apply_ne (fun c => by have := congrArg Fin.val c; simp at this)]
    simp [SymplecticTransfer.eA, hi]

lemma snoc_mul (H : G 𝕜 n) (y : Fin n → 𝕜) (y' : AboveDiagonalIndex₃ n → 𝕜) (w : Fin n → 𝕜) :
    (of (fun r => (Fin.snoc (H.val r) (y r) : Fin (n + 1) → 𝕜)) * (uG (cat y' w)).val : Matrix (Fin n) (Fin (n + 1)) 𝕜) =
      of fun r => (Fin.snoc ((H * uG y').val r) ((y + H.val *ᵥ w) r) : Fin (n + 1) → 𝕜) := by
  ext r j
  refine Fin.lastCases ?_ (fun q => ?_) j
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [of_apply, Fin.snoc_castSucc, Fin.snoc_last, e12, e22, mul_one, Pi.add_apply, mulVec, dotProduct]
    rw [add_comm]
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [of_apply, Fin.snoc_castSucc, Fin.snoc_last, e11, e21, mul_zero, add_zero, Units.val_mul, Matrix.mul_apply]

lemma augmentedRows_unipotent_mul (H : G 𝕜 n) (y : Fin n → 𝕜) (y' : AboveDiagonalIndex₃ n → 𝕜) (w : Fin n → 𝕜) (g : G 𝕜 (n + 1)) :
    hy H y (uG (cat y' w) * g) = hy (H * uG y') (y + H.val *ᵥ w) g := by
  unfold hy
  rw [Units.val_mul, ← Matrix.mul_assoc, snoc_mul]

theorem godementUnipotentEquivariance_of_Iw (hI : IwasawaMeasureFormula) : ArchimedeanWhittakerTheory.GaugeTorusIntegral.GodementUnipotentEquivariance := by
  intro 𝕜 _ n b χ W Φ hW u hu g
  obtain ⟨-, -, -, hr, -⟩ := hI 𝕜 n
  obtain ⟨y', z, rfl⟩ := dec hu
  set v := uG y' with hv
  have huv : SymplecticTransfer.UniT v := unitriangularOf_unipotent y'
  have hsup : SymplecticTransfer.supA (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_succ n) v * uG (cat 0 z)).val = SymplecticTransfer.supA v.val + z ⬝ᵥ SymplecticTransfer.eA n 𝕜 := by
    rw [SymplecticTransfer.superdiagonalSum_mul (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ huv) (unitriangularOf_unipotent _), LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup, sup_cat]
  have hmul : LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_succ n) v * uG (cat 0 z) = uG (cat y' (v.val *ᵥ z)) := embed_unitriangularOf_mul_column _ y' z
  set w := v.val *ᵥ z with hw
  have hin : ∀ h : G 𝕜 n, ∫ y, Φ (hy h y (uG (cat y' w) * g)) * ps (!b) (lr h⁻¹ ⬝ᵥ y) =
      ps b (z ⬝ᵥ SymplecticTransfer.eA n 𝕜) * ∫ y, Φ (hy (h * v) y g) * ps (!b) (lr (h * v)⁻¹ ⬝ᵥ y) := fun h => by
    set c := h.val *ᵥ w with hc
    have hL : lr (h * v)⁻¹ = lr h⁻¹ := by
      rw [_root_.mul_inv_rev, lr_uni' huv.inv]
    have hdot : lr h⁻¹ ⬝ᵥ c = z ⬝ᵥ SymplecticTransfer.eA n 𝕜 := by
      rw [hc, hw, lr, dotProduct_mulVec, vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        vecMul_one, dotProduct_mulVec, lastBasisVector_vecMul_unipotent huv, dotProduct_comm]
    rw [hL]
    have e := integral_add_right_eq_self (μ := (volume : Measure (Fin n → 𝕜)))
      (fun y => Φ (hy (h * v) y g) * ps (!b) (lr h⁻¹ ⬝ᵥ (y + -c))) c
    have e2 : ∀ y, Φ (hy h y (uG (cat y' w) * g)) * ps (!b) (lr h⁻¹ ⬝ᵥ y) =
        Φ (hy (h * v) (y + c) g) * ps (!b) (lr h⁻¹ ⬝ᵥ (y + c + -c)) := fun y => by
      rw [augmentedRows_unipotent_mul, add_neg_cancel_right]
    simp only [e2]
    rw [e, ← integral_const_mul]
    congr 1
    funext y
    rw [dotProduct_add, dotProduct_neg, hdot, ps_add', ps_neg', Bool.not_not]
    ring
  obtain ⟨Hf, hHf⟩ : ∃ Hf : G 𝕜 n → ℂ, Hf = fun h => (∫ y, Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * W h⁻¹ *
      (χ (dt h) * ab (dt h) ((n - 1) / 2)) := ⟨_, rfl⟩
  have hout : ∀ h : G 𝕜 n, (∫ y, Φ (hy h y (uG (cat y' w) * g)) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * W h⁻¹ *
      (χ (dt h) * ab (dt h) ((n - 1) / 2)) =
      ps b (SymplecticTransfer.supA v.val + z ⬝ᵥ SymplecticTransfer.eA n 𝕜) * Hf (h * v) := fun h => by
    have e1 : W h⁻¹ = ps b (SymplecticTransfer.supA v.val) * W (h * v)⁻¹ := by
      rw [← hW v huv]
      congr 1
      group
    rw [hHf]
    simp only []
    rw [hin, e1, dt_mul_right_of_uniT huv, ps_add']
    ring
  have hint : ∫ h, (∫ y, Φ (hy h y (uG (cat y' w) * g)) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * W h⁻¹ *
      (χ (dt h) * ab (dt h) ((n - 1) / 2)) ∂μG 𝕜 n =
      ps b (SymplecticTransfer.supA v.val + z ⬝ᵥ SymplecticTransfer.eA n 𝕜) * ∫ h, Hf h ∂μG 𝕜 n := by
    simp only [hout]
    rw [integral_const_mul, integral_mul_right_eq_self]
  rw [hsup, hmul]
  unfold God
  rw [dt_mul_left_of_uniT (unitriangularOf_unipotent _) g, hint, hHf]
  ring

end ArchimedeanWhittakerTheory.GodementGaugeCalculus
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr SymplecticTransfer ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
abbrev SquareArraySpace (𝕜 : Type) (m : ℕ) := Fin m → Fin m → 𝕜
def el (i k : Fin m) (c : 𝕜) : SquareArraySpace 𝕜 m →ₗ[ℝ] SquareArraySpace 𝕜 m where
  toFun X := fun a b => if a = i then c * X k b else 0
  map_add' X Y := by funext a b; by_cases h : a = i <;> simp [h, mul_add]
  map_smul' r X := by funext a b; by_cases h : a = i <;> simp [h]
theorem el_apply₂ (i k : Fin m) (c : 𝕜) (X : SquareArraySpace 𝕜 m) (a b) : el i k c X a b = if a = i then c * X k b else 0 := rfl
theorem el_el_eq_zero {i k : Fin m} (h : i ≠ k) (c : 𝕜) (X : SquareArraySpace 𝕜 m) : el i k c (el i k c X) = 0 := by
  funext a b; simp [el_apply₂, h.symm]
theorem norm_el_le (i k : Fin m) (c : 𝕜) (X : SquareArraySpace 𝕜 m) : ‖el i k c X‖ ≤ ‖c‖ * ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  rw [el_apply₂]; split_ifs
  · rw [norm_mul]; gcongr; exact (norm_le_pi_norm (X k) b).trans (norm_le_pi_norm X k)
  · rw [norm_zero]; positivity
variable (𝕜) in
def r0 : ℝ := 1 / (2 * dk 𝕜)
theorem realDegree_pos₂ : (0 : ℝ) < dk 𝕜 := by exact_mod_cast Module.finrank_pos
theorem r0_pos : 0 < r0 𝕜 := by have := realDegree_pos₂ (𝕜 := 𝕜); unfold r0; positivity
theorem ps_r0 (b : Bool) : ps b ((r0 𝕜 : ℝ) : 𝕜) = -1 := by
  have h : (dk 𝕜 * RCLike.re ((r0 𝕜 : ℝ) : 𝕜) : ℝ) = 1 / 2 := by
    have := realDegree_pos₂ (𝕜 := 𝕜); rw [RCLike.ofReal_re, r0]; field_simp
  unfold ps; rw [h]
  have e : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I := by push_cast; ring
  rw [e]; cases b
  · simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  · simp
theorem ps_add (b : Bool) (x y : 𝕜) : ps b (x + y) = ps b x * ps b y := by
  unfold ps; rw [← Complex.exp_add]; congr 1; cases b <;> simp <;> ring
theorem norm_additiveCharacter (b : Bool) (x : 𝕜) : ‖ps b x‖ = 1 := by
  unfold ps; rw [Complex.norm_exp]; cases b <;> simp
theorem ps_c (b : Bool) : Continuous (ps b : 𝕜 → ℂ) := by unfold ps; fun_prop
theorem pick (v : Fin n → 𝕜) (h : r0 𝕜 < ‖v‖) : ∃ (j : Fin n) (c : 𝕜), ‖c‖ ≤ r0 𝕜 / ‖v‖ ∧ v ⬝ᵥ Pi.single j c = (r0 𝕜 : ℝ) := by
  have p := r0_pos (𝕜 := 𝕜)
  have : ∃ j, ‖v‖ ≤ ‖v j‖ := by
    by_contra hc; push Not at hc
    exact lt_irrefl _ ((pi_norm_lt_iff (p.trans h)).2 hc)
  obtain ⟨j, hj⟩ := this
  have v0 : v j ≠ 0 := norm_pos_iff.1 ((p.trans h).trans_le hj)
  refine ⟨j, (r0 𝕜 : ℝ) / v j, ?_, ?_⟩
  · rw [norm_div, RCLike.norm_ofReal, abs_of_pos p]; gcongr; exact p.trans h
  · rw [dotProduct_single]; field_simp
def xu (z : Fin n → 𝕜) : G 𝕜 (n + 1) := LocalHarmonicAnalysis.MirabolicRankinSelberg.xk (Nat.lt_succ_self n) z
theorem xu_eq_uG_cat (z : Fin n → 𝕜) : xu z = uG (cat 0 z) := by
  apply Units.ext
  apply matrix_ext_castSucc_last <;> intros <;> simp [xu, LocalHarmonicAnalysis.MirabolicRankinSelberg.xk_val_eq_xM, LocalHarmonicAnalysis.MirabolicRankinSelberg.xM_apply_eq_dite, e11, e12, e21, e22, uG0, Matrix.one_apply, Fin.ext_iff]
  all_goals omega
theorem uniT_xu (z : Fin n → 𝕜) : UniT (xu z) := LocalHarmonicAnalysis.MirabolicRankinSelberg.uniT_xk _ z
theorem blockEmbed_mul_columnUnipotent (t : G 𝕜 n) (z : Fin n → 𝕜) : em t * xu z = xu (t.val *ᵥ z) * em t := by
  rw [xu_eq_uG_cat, xu_eq_uG_cat]; exact emb_conj _ t z
theorem superdiagonalSum_columnUnipotent (t : G 𝕜 n) (z : Fin n → 𝕜) : supA (xu (t.val *ᵥ z)).val = lr t ⬝ᵥ z := by
  rw [xu, LocalHarmonicAnalysis.MirabolicRankinSelberg.supA_xk_eq_dotProduct, dotProduct_comm, dotProduct_mulVec, lr]
theorem equivariant_blockEmbed_mul_columnUnipotent {b : Bool} {W : G 𝕜 (n + 1) → ℂ} (h : GodementSections.IsUnipotentEquivariant b W) (t : G 𝕜 n) (z : Fin n → 𝕜) (x) :
    W (em t * xu z * x) = ps b (lr t ⬝ᵥ z) * W (em t * x) := by
  rw [blockEmbed_mul_columnUnipotent, mul_assoc, h _ (uniT_xu _), superdiagonalSum_columnUnipotent]
theorem mv_xu_single_mul (j : Fin n) (c : 𝕜) (x : G 𝕜 (n + 1)) :
    EuclideanFourierIntegrals.mv (xu (Pi.single j c) * x) = EuclideanFourierIntegrals.mv x + el j.castSucc (Fin.last n) c (EuclideanFourierIntegrals.mv x) := by
  funext a b
  simp only [EuclideanFourierIntegrals.mv, Units.val_mul, mul_apply, Fin.sum_univ_castSucc, xu_eq_uG_cat, Pi.add_apply, el_apply₂]
  refine Fin.lastCases ?_ (fun a => ?_) a
  · simp [e21, e22, (Fin.castSucc_lt_last j).ne']
  · simp [e11, e12, uG0, one_apply, Pi.single_apply]
theorem mv_tr_xu_single_mul (j : Fin n) (c : 𝕜) (x : G 𝕜 (n + 1)) :
    EuclideanFourierIntegrals.mv (tr (xu (Pi.single j c)) * x) = EuclideanFourierIntegrals.mv x + el (Fin.last n) j.castSucc (-c) (EuclideanFourierIntegrals.mv x) := by
  funext a b
  have e : (xu (Pi.single j c))⁻¹ = xu (-Pi.single j c) := LocalHarmonicAnalysis.MirabolicRankinSelberg.columnUnipotent_inv _ _
  simp only [EuclideanFourierIntegrals.mv, Units.val_mul, mul_apply, Fin.sum_univ_castSucc, SchwartzFiniteDifferences.tr_val, e, Pi.add_apply, el_apply₂]
  simp only [xu_eq_uG_cat]
  refine Fin.lastCases ?_ (fun a => ?_) a
  · simp [e12, e22, Pi.single_apply, add_comm]
  · simp [e11, e21, uG0, one_apply, (Fin.castSucc_lt_last a).ne]
theorem dt_xu_eq_one (z : Fin n → 𝕜) : dt (xu z) = 1 := by simpa [dt] using EuclideanFourierIntegrals.glDet_unipotent_mul (uniT_xu z) 1
theorem glDet_invTranspose₃ (x : G 𝕜 n) : dt (tr x) = (dt x)⁻¹ := by
  rw [← EuclideanFourierIntegrals.glDet_inv]; exact det_transpose _
theorem tr_tr (x : G 𝕜 n) : tr (tr x) = x := Units.ext (transpose_transpose _)
def TwistedMatrixConvolution (Ψ : SquareArraySpace 𝕜 m → ℂ) (W : G 𝕜 m → ℂ) (lam : 𝕜 → ℂ) (g : G 𝕜 m) : ℂ :=
  ∫ x, Ψ (EuclideanFourierIntegrals.mv x) * W (g * x) * lam (dt x) ∂μG 𝕜 m
def IsMultiplierOfExponent (m : ℕ) (σ : ℝ) (lam : 𝕜 → ℂ) : Prop := Measurable lam ∧ ∀ d, d ≠ 0 → ‖lam d‖ ≤ ‖d‖ ^ (dk 𝕜 * (σ + (m - 1) / 2))
def mj (M : ℕ) (β σ : ℝ) (g x : G 𝕜 m) : ℝ := ph0 M (EuclideanFourierIntegrals.mv x) * gg β 0 (g * x) * ‖dt x‖ ^ (dk 𝕜 * (σ + (m - 1) / 2))
theorem mj_nonneg₂ (M : ℕ) (β σ : ℝ) (g x : G 𝕜 m) : 0 ≤ mj M β σ g x := by
  have := decayWeight_pos M (EuclideanFourierIntegrals.mv x); have := EuclideanFourierIntegrals.gauge_nonneg_gl β 0 (g * x); unfold mj; positivity
theorem exists_integrable_mj_integral_le (hI : GaugeIntegrability₂) {β σ : ℝ} (h0 : 0 ≤ β) (h : β < σ) : ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g : G 𝕜 m,
    Integrable (mj M β σ g) (μG 𝕜 m) ∧ ∫ x, mj M β σ g x ∂μG 𝕜 m ≤ C * gg β 0 g := by
  obtain ⟨M, C, h⟩ := (hI 𝕜 m β 0 σ h0 le_rfl).2 h
  exact ⟨M, |C|, abs_nonneg _, fun g => ⟨(h g).1, (h g).2.trans (by have := EuclideanFourierIntegrals.gauge_nonneg_gl β 0 g; gcongr; exact le_abs_self _)⟩⟩
theorem pt_bd {W : G 𝕜 m → ℂ} {lam} {f : SquareArraySpace 𝕜 m → ℂ} {M β σ A B} (hl : IsMultiplierOfExponent m σ lam) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (hW : ∀ g, ‖W g‖ ≤ A * gg β 0 g) (hf : ∀ x, ‖f x‖ ≤ B * ph0 M x) (g x : G 𝕜 m) :
    ‖f (EuclideanFourierIntegrals.mv x) * W (g * x) * lam (dt x)‖ ≤ B * A * mj M β σ g x := by
  have := decayWeight_pos M (EuclideanFourierIntegrals.mv x); have := EuclideanFourierIntegrals.gauge_nonneg_gl β 0 (g * x)
  rw [norm_mul, norm_mul]
  calc _ ≤ (B * ph0 M (EuclideanFourierIntegrals.mv x)) * (A * gg β 0 (g * x)) * ‖dt x‖ ^ (dk 𝕜 * (σ + (m - 1) / 2)) := by
        gcongr
        · exact hf _
        · exact hW _
        · exact hl.2 _ (EuclideanFourierIntegrals.glDet_ne_zero x)
    _ = _ := by unfold mj; ring
theorem whittaker_norm_le_gauge {b α} {W : G 𝕜 m → ℂ} (h : WhittakerWithSharpGauge b α W) {β} (hβ : α < β) (N : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ g, ‖W g‖ ≤ A * gg β N g := by
  obtain ⟨C, hC⟩ := h.bd (β - α) (by linarith) N
  rw [add_sub_cancel] at hC
  exact ⟨|C|, abs_nonneg _, fun g => (hC g).trans (by have := EuclideanFourierIntegrals.gauge_nonneg_gl β N g; gcongr; exact le_abs_self _)⟩
theorem measurable_twistedConvolution_integrand {W : G 𝕜 m → ℂ} {lam : 𝕜 → ℂ} {f : SquareArraySpace 𝕜 m → ℂ} (hW : Continuous W) (hl : Measurable lam) (hf : Continuous f) (g : G 𝕜 m) :
    Measurable fun x : G 𝕜 m => f (EuclideanFourierIntegrals.mv x) * W (g * x) * lam (dt x) :=
  ((hf.comp EuclideanFourierIntegrals.mv_c).measurable.mul (hW.comp (continuous_const.mul continuous_id)).measurable).mul (hl.comp EuclideanFourierIntegrals.continuous_glDet.measurable)
theorem Wp_int (hI : GaugeIntegrability₂) {b α σ} {W : G 𝕜 m → ℂ} (h0 : 0 ≤ α) (h : WhittakerWithSharpGauge b α W) (hσ : α < σ) {lam} (hl : IsMultiplierOfExponent m σ lam)
    {f : SquareArraySpace 𝕜 m → ℂ} (hf : IsContinuousRapidlyDecreasing f) (g : G 𝕜 m) : Integrable (fun x => f (EuclideanFourierIntegrals.mv x) * W (g * x) * lam (dt x)) (μG 𝕜 m) := by
  obtain ⟨M, C, -, hM⟩ := exists_integrable_mj_integral_le (𝕜 := 𝕜) (m := m) hI (β := (α + σ) / 2) (σ := σ) (by linarith) (by linarith)
  obtain ⟨A, A0, hA⟩ := whittaker_norm_le_gauge h (β := (α + σ) / 2) (by linarith) 0
  obtain ⟨B, B0, hB⟩ := hf.2 M
  exact ((hM g).1.const_mul (B * A)).mono' (measurable_twistedConvolution_integrand h.cont hl.1 hf.1 g).aestronglyMeasurable (.of_forall (pt_bd hl A0 B0 hA hB g))
theorem Wp_bd (hI : GaugeIntegrability₂) {b α β σ} {W : G 𝕜 m → ℂ} (h0 : 0 ≤ α) (h : WhittakerWithSharpGauge b α W) (hβ : α < β) (hσ : β < σ)
    (Ψ : SchwartzMatrixSpace 𝕜 m m) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ lam, IsMultiplierOfExponent m σ lam → ∀ (g : G 𝕜 m) (ℓ : ℝ), 0 ≤ ℓ →
    (r0 𝕜 < ℓ → ∃ (a : G 𝕜 m) (i k : Fin m) (c : 𝕜), i ≠ k ∧ ‖c‖ ≤ r0 𝕜 / ℓ ∧ dt a = 1 ∧
      (∀ x, EuclideanFourierIntegrals.mv (a * x) = EuclideanFourierIntegrals.mv x + el i k c (EuclideanFourierIntegrals.mv x)) ∧ ∀ x, W (g * a * x) = - W (g * x)) →
    ‖TwistedMatrixConvolution Ψ W lam g‖ ≤ C * ((1 + ℓ) ^ N)⁻¹ * gg β 0 g := by
  obtain ⟨M, C, C0, hM⟩ := exists_integrable_mj_integral_le (𝕜 := 𝕜) (m := m) hI (β := β) (σ := σ) (by linarith) hσ
  obtain ⟨A, A0, hA⟩ := whittaker_norm_le_gauge h hβ 0
  obtain ⟨K, K0, hK⟩ := fn_bd Ψ N M (r0 𝕜) r0_pos
  refine ⟨K * (A * C), by positivity, fun lam hl g ℓ l0 ha => ?_⟩
  have g0 := EuclideanFourierIntegrals.gauge_nonneg_gl β 0 g
  have := hK (fun f => TwistedMatrixConvolution f W lam g) (A * C * gg β 0 g) ℓ (by positivity) l0 (fun f B hf B0 hB => ?_) fun hr => ?_
  · exact this.trans (le_of_eq (by ring))
  · refine (norm_integral_le_of_norm_le ((hM g).1.const_mul (B * A)) (.of_forall (pt_bd hl A0 B0 hA hB g))).trans ?_
    rw [integral_const_mul]
    calc _ ≤ B * A * (C * gg β 0 g) := by gcongr; exact (hM g).2
      _ = _ := by ring
  · obtain ⟨a, i, k, c, ik, hc, da, ea, wa⟩ := ha hr
    refine ⟨el i k c, el_el_eq_zero ik c, fun y => (norm_el_le i k c y).trans (by gcongr), fun f hf => ?_⟩
    have := SchwartzFiniteDifferences.μG_left (𝕜 := 𝕜) (n := m)
    have i1 := Wp_int hI h0 h (hβ.trans hσ) hl hf g
    have e : ∀ x : G 𝕜 m, dl (el i k c) f (EuclideanFourierIntegrals.mv x) * W (g * x) * lam (dt x) =
        - (f (EuclideanFourierIntegrals.mv (a * x)) * W (g * (a * x)) * lam (dt (a * x))) - f (EuclideanFourierIntegrals.mv x) * W (g * x) * lam (dt x) := fun x => by
      rw [EuclideanFourierIntegrals.determinant_map_mul, da, one_mul, ← mul_assoc g a x, wa, ea, dl]; ring
    simp only [TwistedMatrixConvolution, e]
    rw [integral_sub (by exact (i1.comp_mul_left a).neg) i1, integral_neg,
      integral_mul_left_eq_self (fun x => f (EuclideanFourierIntegrals.mv x) * W (g * x) * lam (dt x)) a]
    ring
theorem Wp_em (hI : GaugeIntegrability₂) {b α β σ} {W : G 𝕜 (n + 1) → ℂ} (h0 : 0 ≤ α) (h : WhittakerWithSharpGauge b α W) (hβ : α < β) (hσ : β < σ)
    (Ψ : SchwartzMatrixSpace 𝕜 (n + 1) (n + 1)) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ lam, IsMultiplierOfExponent (n + 1) σ lam → ∀ t : G 𝕜 n,
    ‖TwistedMatrixConvolution Ψ W lam (em t)‖ ≤ C * ((1 + ‖lr t‖) ^ N)⁻¹ * gg β 0 (em t) ∧
    ‖contragredientWhittaker (TwistedMatrixConvolution Ψ W lam) (em t)‖ ≤ C * ((1 + ‖lr t‖) ^ N)⁻¹ * gg β 0 (em t) := by
  obtain ⟨C, C0, hC⟩ := Wp_bd hI h0 h hβ hσ Ψ N
  refine ⟨C, C0, fun lam hl t => ⟨hC lam hl _ _ (norm_nonneg _) fun hr => ?_, ?_⟩⟩
  · obtain ⟨j, c, h1, h2⟩ := pick _ hr
    exact ⟨_, _, _, c, (Fin.castSucc_lt_last j).ne, h1, dt_xu_eq_one _, mv_xu_single_mul j c, fun x => by rw [equivariant_blockEmbed_mul_columnUnipotent h.ne, h2, ps_r0]; ring⟩
  · rw [← SchwartzFiniteDifferences.gg_Jn_mul_tr]
    refine hC lam hl _ _ (norm_nonneg _) fun hr => ?_
    obtain ⟨j, c, h1, h2⟩ := pick _ hr
    refine ⟨_, _, _, -c, (Fin.castSucc_lt_last j).ne', by rwa [norm_neg], by rw [glDet_invTranspose₃, dt_xu_eq_one, inv_one], mv_tr_xu_single_mul j c, fun x => ?_⟩
    have := equivariant_blockEmbed_mul_columnUnipotent (SchwartzFiniteDifferences.whittaker_contragredient h).ne t (Pi.single j c) (tr x)
    simp only [contragredientWhittaker, SchwartzFiniteDifferences.tr_mul, tr_tr, h2, ps_r0, ← mul_assoc] at this
    rw [this]; ring
end ArchimedeanWhittakerTheory.SchwartzFiniteDifferences₂
end
end
section
open Matrix MeasureTheory Set
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementGaugeCalculus
open ArchimedeanWhittakerTheory.GodementSections LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem scale_int {ι : Type} [Fintype ι] (c : ι → ℝ) (hc : ∀ p, 0 < c p) (f : (ι → 𝕜) → ℂ) :
    ∫ Y : ι → 𝕜, f Y = (((∏ p, c p) ^ dk 𝕜 : ℝ) : ℂ) * ∫ Z : ι → 𝕜, f (fun p => (c p : 𝕜) * Z p) := by
  classical
  set A : (ι → 𝕜) →ₗ[𝕜] (ι → 𝕜) := Matrix.toLin' (diagonal fun p => (c p : 𝕜)) with hAd
  have hA : ∀ Z, A Z = fun p => (c p : 𝕜) * Z p := fun Z => by
    funext p
    simp [hAd, Matrix.toLin'_apply, mulVec_diagonal]
  have hdet : A.det = ((∏ p, c p : ℝ) : 𝕜) := by
    rw [hAd, LinearMap.det_toLin', det_diagonal]; push_cast; rfl
  have hpos : 0 < ∏ p, c p := Finset.prod_pos fun p _ => hc p
  have h0 : A.det ≠ 0 := by rw [hdet]; exact_mod_cast hpos.ne'
  set e := (LinearMap.equivOfDetNeZero A h0).toContinuousLinearEquiv
  have he : ∀ Z, e Z = A Z := fun Z => rfl
  set D : ℝ≥0 := (‖A.det‖₊ ^ Module.finrank ℝ 𝕜)⁻¹
  have hmap : (volume : Measure (ι → 𝕜)).map e = D • volume := by
    ext s hs
    rw [Measure.map_apply e.continuous.measurable hs]
    have := LocalHarmonicAnalysis.Lr.A.pre_lin (volume : Measure (ι → 𝕜)) A h0 s
    simp only [Measure.smul_apply]
    rw [show (e : (ι → 𝕜) → (ι → 𝕜)) = A from funext he, this]
    rfl
  have h1 : ∫ Z : ι → 𝕜, f (e Z) = (D : ℝ) • ∫ Y : ι → 𝕜, f Y := by
    have := e.toHomeomorph.measurableEmbedding.integral_map (μ := volume) f
    rw [← NNReal.smul_def, ← integral_smul_nnreal_measure, ← hmap]
    exact this.symm
  have hD : (D : ℝ) = (((∏ p, c p) ^ dk 𝕜)⁻¹ : ℝ) := by
    simp only [D, NNReal.coe_inv, NNReal.coe_pow, coe_nnnorm, hdet, RCLike.norm_ofReal, abs_of_pos hpos]
  have hfe : ∀ Z, f (fun p => (c p : 𝕜) * Z p) = f (e Z) := fun Z => by rw [he, hA]
  simp only [hfe]
  rw [h1, hD, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (pow_ne_zero _ hpos.ne'), Complex.ofReal_one, one_mul]

lemma norm_mul_mul_apply_le {m : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} {B : Matrix (Fin m) (Fin m) 𝕜} (hA : ∀ i j, ‖A i j‖ ≤ 1)
    (hB : ∀ i j, ‖B i j‖ ≤ 1) (M : Matrix (Fin n) (Fin m) 𝕜) (w : ℝ) (hw : 0 ≤ w) (hM : ∀ i j, ‖M i j‖ ≤ w) (i j) :
    ‖(A * M * B) i j‖ ≤ (n * m) * w := by
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ q : Fin m, ‖(A * M) i q * B q j‖ := norm_sum_le _ _
    _ ≤ ∑ q : Fin m, (n * w) := Finset.sum_le_sum fun q _ => by
      rw [norm_mul, Matrix.mul_apply]
      have h1 : ‖∑ p, A i p * M p q‖ ≤ n * w := by
        calc _ ≤ ∑ p : Fin n, ‖A i p * M p q‖ := norm_sum_le _ _
          _ ≤ ∑ p : Fin n, w := Finset.sum_le_sum fun p _ => by
            rw [norm_mul]
            calc _ ≤ 1 * w := mul_le_mul (hA _ _) (hM _ _) (norm_nonneg _) zero_le_one
              _ = w := one_mul w
          _ = _ := by simp
      calc _ ≤ (n * w) * 1 := mul_le_mul h1 (hB _ _) (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    _ = _ := by simp; ring

lemma K_entry {m : ℕ} {k : G 𝕜 m} (hk : k ∈ MaximalCompactGL 𝕜 m) (i j) : ‖k.val i j‖ ≤ 1 := by
  have h1 : k.val ∈ Matrix.unitaryGroup (Fin m) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff']
    exact AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 hk
  exact entry_norm_bound_of_unitary h1 i j

end ArchimedeanWhittakerTheory.GodementGaugeCalculus
end
end
section
open Matrix MeasureTheory Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementGaugeCalculus
open ArchimedeanWhittakerTheory.GodementSections LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ri (p : NP (n + 1)) : Fin n := ⟨p.1.1.val, by have := Fin.lt_def.1 p.2; have := p.1.2.2; omega⟩
lemma castSucc_ri (p : NP (n + 1)) : (ri p).castSucc = p.1.1 := Fin.ext rfl
def sc (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) (p : NP (n + 1)) : ℝ := Real.exp (t (ri p) - s p.1.2)
lemma sc_pos (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) (p : NP (n + 1)) : 0 < sc t s p := Real.exp_pos _
def scZ (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) (Z : NP (n + 1) → 𝕜) : NP (n + 1) → 𝕜 :=
  fun p => (sc t s p : 𝕜) * Z p
def DiagonalRatioMatrix (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) : Matrix (Fin n) (Fin (n + 1)) 𝕜 :=
  fun i j => if i.castSucc = j then ((Real.exp (s j - t i) : ℝ) : 𝕜) else 0
def AboveDiagonalPart (Z : NP (n + 1) → 𝕜) : Matrix (Fin n) (Fin (n + 1)) 𝕜 :=
  fun i j => if h : i.castSucc < j then Z ⟨(i.castSucc, j), h⟩ else 0
def TruncatedIdentityMatrix (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) 𝕜 := fun i j => if i.castSucc = j then 1 else 0

lemma snoc_eq (h : Matrix (Fin n) (Fin n) 𝕜) :
    of (fun r => (Fin.snoc (h r) ((0 : Fin n → 𝕜) r) : Fin (n + 1) → 𝕜)) = h * TruncatedIdentityMatrix 𝕜 n := by
  ext r j
  refine Fin.lastCases ?_ (fun q => ?_) j
  · simp [Matrix.mul_apply, TruncatedIdentityMatrix, (Fin.castSucc_lt_last _).ne]
  · simp [Matrix.mul_apply, TruncatedIdentityMatrix]

lemma truncatedIdentityMatrix_mul_apply (U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) (i : Fin n) (j) : (TruncatedIdentityMatrix 𝕜 n * U) i j = U i.castSucc j := by
  simp [Matrix.mul_apply, TruncatedIdentityMatrix]

lemma val_uN_apply (Y : NP (n + 1) → 𝕜) (a c) : (uN Y).val a c =
    if h : a < c then Y ⟨(a, c), h⟩ else if a = c then 1 else 0 := by
  rw [ArchimedeanWhittakerTheory.GaugeTorusIntegral.unipotentOfCoordinates_eq, ArchimedeanWhittakerTheory.Jac.unitriangularOf_val, Matrix.add_apply, Matrix.one_apply]
  by_cases h : a < c
  · simp [ArchimedeanWhittakerTheory.Jac.sU, h, h.ne]
  · simp [ArchimedeanWhittakerTheory.Jac.sU, h]

lemma expDiagonal_inv_val (t : Fin n → ℝ) : ((dg (𝕜 := 𝕜) t)⁻¹).val = diagonal fun i => ((Real.exp (-t i) : ℝ) : 𝕜) := by
  have h : dg (𝕜 := 𝕜) t * dg (-t) = 1 := by
    apply Units.ext
    rw [Units.val_mul, ArchimedeanWhittakerTheory.GaugeIntegrability₃.expDiagonal_val, ArchimedeanWhittakerTheory.GaugeIntegrability₃.expDiagonal_val, Units.val_one]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rw [← RCLike.ofReal_mul, Pi.neg_apply, ← Real.exp_add]
    simp
  rw [inv_eq_of_mul_eq_one_right h, ArchimedeanWhittakerTheory.GaugeIntegrability₃.expDiagonal_val]
  rfl

lemma mid (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) (Z : NP (n + 1) → 𝕜) :
    ((diagonal fun i => ((Real.exp (-t i) : ℝ) : 𝕜)) * (TruncatedIdentityMatrix 𝕜 n * (uN (scZ t s Z)).val)) *
      (diagonal fun j => ((Real.exp (s j) : ℝ) : 𝕜)) = DiagonalRatioMatrix t s + AboveDiagonalPart Z := by
  ext i j
  rw [mul_diagonal, diagonal_mul, truncatedIdentityMatrix_mul_apply, val_uN_apply, Matrix.add_apply]
  by_cases h : i.castSucc < j
  · have e : sc t s ⟨(i.castSucc, j), h⟩ = Real.exp (t i - s j) := rfl
    simp only [dif_pos h, DiagonalRatioMatrix, AboveDiagonalPart, if_neg h.ne, zero_add, scZ, e]
    rw [mul_comm, ← mul_assoc, ← mul_assoc]
    have : ((Real.exp (s j) : ℝ) : 𝕜) * ((Real.exp (-t i) : ℝ) : 𝕜) * ((Real.exp (t i - s j) : ℝ) : 𝕜) = 1 := by
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
      simp
      ring
    rw [this, one_mul]
  · by_cases h' : i.castSucc = j
    · simp only [dif_neg h, if_pos h', DiagonalRatioMatrix, AboveDiagonalPart, add_zero, mul_one]
      rw [← RCLike.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    · simp [h, h', DiagonalRatioMatrix, AboveDiagonalPart]

theorem hy_eq (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) (k : G 𝕜 n) (k' : G 𝕜 (n + 1)) (Z : NP (n + 1) → 𝕜) :
    hy (dg t * k)⁻¹ 0 (uN (scZ t s Z) * (dg s * k')) =
      (((k⁻¹).val * (DiagonalRatioMatrix t s + AboveDiagonalPart Z) * k'.val : Matrix (Fin n) (Fin (n + 1)) 𝕜) : Fin n → Fin (n + 1) → 𝕜) := by
  unfold hy
  rw [snoc_eq, ← mid t s Z, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, Units.val_mul, expDiagonal_inv_val, ArchimedeanWhittakerTheory.GaugeIntegrability₃.expDiagonal_val]
  simp only [Matrix.mul_assoc]
  rfl

def pp (i : Fin n) : NP (n + 1) := ⟨(i.castSucc, i.succ), Fin.castSucc_lt_succ⟩

theorem superdiagonalSum_unipotent_scaled (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) (Z : NP (n + 1) → 𝕜) :
    SymplecticTransfer.supA (uN (scZ t s Z)).val = ∑ i : Fin n, ((Real.exp (t i - s i.succ) : ℝ) : 𝕜) * Z (pp i) := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.superdiagonalSum_eq_sum, Fin.sum_univ_castSucc, dif_neg (by simp), add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (i.castSucc).val + 1 < n + 1 := by simp
  rw [dif_pos h, val_uN_apply, dif_pos (Fin.lt_def.2 (by simp))]
  rfl

end ArchimedeanWhittakerTheory.GodementGaugeCalculus
end
end
section
open Matrix MeasureTheory Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementGaugeCalculus
open ArchimedeanWhittakerTheory.GodementSections LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma Em_add (Z Z' : NP (n + 1) → 𝕜) : AboveDiagonalPart (Z + Z') = AboveDiagonalPart Z + AboveDiagonalPart Z' := by
  ext i j
  simp only [AboveDiagonalPart, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> simp
lemma Em_smul (r : ℝ) (Z : NP (n + 1) → 𝕜) : AboveDiagonalPart (r • Z) = r • AboveDiagonalPart Z := by
  ext i j
  simp only [AboveDiagonalPart, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

def TranslatedAboveDiagonalMap (k : G 𝕜 n) (k' : G 𝕜 (n + 1)) : (NP (n + 1) → 𝕜) →ₗ[ℝ] (Fin n → Fin (n + 1) → 𝕜) where
  toFun Z := ((k⁻¹).val * AboveDiagonalPart Z * k'.val : Matrix (Fin n) (Fin (n + 1)) 𝕜)
  map_add' Z Z' := by
    rw [Em_add, Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' r Z := by
    rw [Em_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
def ContinuousTranslatedAboveDiagonal (k : G 𝕜 n) (k' : G 𝕜 (n + 1)) : (NP (n + 1) → 𝕜) →L[ℝ] (Fin n → Fin (n + 1) → 𝕜) :=
  LinearMap.toContinuousLinearMap (TranslatedAboveDiagonalMap k k')
lemma Bc_eq_inv_mul_Em_mul (k : G 𝕜 n) (k' : G 𝕜 (n + 1)) (Z) :
    ContinuousTranslatedAboveDiagonal k k' Z = ((k⁻¹).val * AboveDiagonalPart Z * k'.val : Matrix (Fin n) (Fin (n + 1)) 𝕜) := rfl

def sg (b : Bool) : ℝ := if b then 1 else -1
def lc (b : Bool) (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) : (NP (n + 1) → 𝕜) →L[ℝ] ℝ :=
  ∑ i : Fin n, (sg b * dk 𝕜 * Real.exp (t i - s i.succ)) •
    ((RCLike.reCLM : 𝕜 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => 𝕜) (pp i)))
lemma lc_apply (b : Bool) (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) (Z : NP (n + 1) → 𝕜) :
    lc b t s Z = sg b * dk 𝕜 * ∑ i : Fin n, Real.exp (t i - s i.succ) * RCLike.re (Z (pp i)) := by
  simp only [lc, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, RCLike.reCLM_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma superdiagonalIndex_injective : Function.Injective (pp (n := n)) := fun i j h => by
  have := congrArg (fun p : NP (n + 1) => p.1.1) h
  simpa [pp] using this

lemma ps_eq (b : Bool) (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) (Z : NP (n + 1) → 𝕜) :
    ps (!b) (SymplecticTransfer.supA (uN (scZ t s Z)).val) =
      Complex.exp (2 * Real.pi * Complex.I * ((lc (!b) t s Z : ℝ) : ℂ)) := by
  rw [superdiagonalSum_unipotent_scaled, lc_apply, ps]
  congr 1
  have e : RCLike.re (∑ i : Fin n, ((Real.exp (t i - s i.succ) : ℝ) : 𝕜) * Z (pp i)) =
      ∑ i : Fin n, Real.exp (t i - s i.succ) * RCLike.re (Z (pp i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [RCLike.re_ofReal_mul]
  rw [e]
  cases b <;> simp [sg] <;> ring

lemma le_lc (b : Bool) (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) (i : Fin n) :
    Real.exp (t i - s i.succ) ≤ ‖lc (𝕜 := 𝕜) b t s‖ := by
  classical
  set Z : NP (n + 1) → 𝕜 := Pi.single (pp i) 1
  have hZ : ‖Z‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_
    by_cases h : p = pp i
    · subst h; simp [Z]
    · simp [Z, Pi.single_eq_of_ne h]
  have e : lc b t s Z = sg b * dk 𝕜 * Real.exp (t i - s i.succ) := by
    rw [lc_apply, Finset.sum_eq_single i]
    · simp [Z]
    · intro j _ hj
      have : pp j ≠ pp i := fun h => hj (superdiagonalIndex_injective h)
      simp [Z, Pi.single_eq_of_ne this]
    · simp
  have h1 := (lc (𝕜 := 𝕜) b t s).le_opNorm Z
  have hd : (1 : ℝ) ≤ dk 𝕜 := by
    have : 0 < dk 𝕜 := Module.finrank_pos
    exact_mod_cast this
  have hs : |sg b| = 1 := by cases b <;> simp [sg]
  rw [e, Real.norm_eq_abs, abs_mul, abs_mul, hs, one_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith : (0 : ℝ) < dk 𝕜)] at h1
  have h2 := norm_nonneg (lc (𝕜 := 𝕜) b t s)
  have h3 := Real.exp_pos (t i - s i.succ)
  nlinarith

end ArchimedeanWhittakerTheory.GodementGaugeCalculus
end
end
section
open Matrix MeasureTheory Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.GodementGaugeCalculus
open ArchimedeanWhittakerTheory.GodementSections LocalHarmonicAnalysis.Lr
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def asF (M : Matrix (Fin n) (Fin (n + 1)) 𝕜) : Fin n → Fin (n + 1) → 𝕜 := M

lemma sum_aboveDiagonal_eq_sum_ite [Fintype (NP (n + 1))] (f : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ p : NP (n + 1), f p.1.1 p.1.2 = ∑ a, ∑ c, if a < c then f a c else 0 := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter fun q : Fin (n + 1) × Fin (n + 1) => q.1 < q.2) (by simp)
    (fun q => f q.1 q.2), Finset.sum_filter, Fintype.sum_prod_type]

lemma sum_gt (a : Fin (n + 1)) (x : ℝ) : (∑ c : Fin (n + 1), if a < c then x else 0) = ((n : ℝ) - a) * x := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  have := a.2
  congr 1
  rw [show n + 1 - 1 - a.val = n - a.val by omega, Nat.cast_sub (by omega)]

lemma sum_lt (c : Fin (n + 1)) (x : ℝ) : (∑ a : Fin (n + 1), if a < c then x else 0) = (c : ℝ) * x := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_gt_eq_Iio, Fin.card_Iio]

lemma jac [Fintype (NP (n + 1))] (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) : (∏ p : NP (n + 1), sc t s p) ^ dk 𝕜 =
    Real.exp (dk 𝕜 * (∑ i : Fin n, ((n : ℝ) - i) * t i - ∑ j : Fin (n + 1), (j : ℝ) * s j)) := by
  unfold sc
  rw [← Real.exp_sum, ← Real.exp_nat_mul]
  congr 2
  set tt : Fin (n + 1) → ℝ := fun a => if h : a.val < n then t ⟨a, h⟩ else 0 with htt
  have e1 : ∀ p : NP (n + 1), t (ri p) = tt p.1.1 := fun p => by
    have h : p.1.1.val < n := (ri p).2
    simp only [htt, dif_pos h]; rfl
  simp only [e1]
  rw [sum_aboveDiagonal_eq_sum_ite (fun a c => tt a - s c)]
  have e2 : ∀ a c : Fin (n + 1), (if a < c then tt a - s c else 0) =
      (if a < c then tt a else 0) - (if a < c then s c else 0) := fun a c => by
    split_ifs <;> simp
  simp only [e2, Finset.sum_sub_distrib, sum_gt]
  rw [Finset.sum_comm (f := fun a c => if a < c then s c else 0)]
  simp only [sum_lt]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, sub_self, zero_mul, add_zero, Fin.val_castSucc]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [htt]

lemma prod_bd (r : ℝ) (hr : 0 ≤ r) (u : Fin n → ℝ) (hu0 : ∀ i, 0 ≤ u i) (hu : ∀ i, u i ≤ r) (M : ℕ) :
    ((1 + r) ^ (n * M))⁻¹ ≤ ∏ i, ((1 + u i) ^ M)⁻¹ := by
  have h : ∏ _i : Fin n, ((1 + r) ^ M)⁻¹ ≤ ∏ i, ((1 + u i) ^ M)⁻¹ := by
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    have := hu0 i
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith [hu i]) M
  simpa [pow_mul', inv_pow] using h

lemma Em_le (Z : NP (n + 1) → 𝕜) (i j) : ‖AboveDiagonalPart Z i j‖ ≤ ‖Z‖ := by
  unfold AboveDiagonalPart
  split_ifs with h
  · exact norm_le_pi_norm Z _
  · simp

lemma norm_diagonalRatioMatrix_le (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) (Z : NP (n + 1) → 𝕜) (i j) :
    ‖DiagonalRatioMatrix (𝕜 := 𝕜) t s i j‖ ≤ ‖(DiagonalRatioMatrix t s + AboveDiagonalPart Z : Matrix (Fin n) (Fin (n + 1)) 𝕜) i j‖ := by
  by_cases h : i.castSucc = j
  · have : ¬ i.castSucc < j := by rw [h]; exact lt_irrefl _
    simp [AboveDiagonalPart, this]
  · simp [DiagonalRatioMatrix, h]

lemma Z_le (t : Fin n → ℝ) (s : Fin (n + 1) → ℝ) (Z : NP (n + 1) → 𝕜) (p : NP (n + 1)) :
    ‖Z p‖ = ‖(DiagonalRatioMatrix t s + AboveDiagonalPart Z : Matrix (Fin n) (Fin (n + 1)) 𝕜) (ri p) p.1.2‖ := by
  have h : (ri p).castSucc < p.1.2 := by rw [castSucc_ri]; exact p.2
  simp only [Matrix.add_apply, DiagonalRatioMatrix, AboveDiagonalPart, if_neg h.ne, dif_pos h, zero_add]
  rw [show (⟨((ri p).castSucc, p.1.2), h⟩ : NP (n + 1)) = p from Subtype.ext (Prod.ext (castSucc_ri p) rfl)]

theorem kBd : ArchimedeanWhittakerTheory.GaugeTorusIntegral.KBd := by
  intro 𝕜 _ n b Φ M
  set R0 : ℝ := (n : ℝ) * ((n + 1 : ℕ) : ℝ) with hR0d
  have hR0 : 0 ≤ R0 := by positivity
  obtain ⟨C, hC⟩ := ud (Fin n → Fin (n + 1) → 𝕜) (NP (n + 1) → 𝕜) volume Φ (2 * R0) (n * M)
  refine ⟨max C 0, fun t s k hk k' hk' => ?_⟩
  have hki : ∀ i j, ‖(k⁻¹).val i j‖ ≤ 1 := K_entry (inv_mem hk)
  have hk1 : ∀ i j, ‖k.val i j‖ ≤ 1 := K_entry hk
  have hk'1 : ∀ i j, ‖k'.val i j‖ ≤ 1 := K_entry hk'
  have hk'i : ∀ i j, ‖(k'⁻¹).val i j‖ ≤ 1 := K_entry (inv_mem hk')
  set x : Fin n → Fin (n + 1) → 𝕜 := asF ((k⁻¹).val * DiagonalRatioMatrix (𝕜 := 𝕜) t s * k'.val) with hx
  set r : ℝ := ‖asF (DiagonalRatioMatrix (𝕜 := 𝕜) t s)‖ with hr
  have hB : ‖ContinuousTranslatedAboveDiagonal k k'‖ ≤ 2 * R0 := by
    refine (ContinuousTranslatedAboveDiagonal k k').opNorm_le_bound (by positivity) fun Z => ?_
    have h1 : ‖ContinuousTranslatedAboveDiagonal k k' Z‖ ≤ R0 * ‖Z‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      exact norm_mul_mul_apply_le hki hk'1 (AboveDiagonalPart Z) ‖Z‖ (norm_nonneg _) (Em_le Z) i j
    have := mul_nonneg hR0 (norm_nonneg Z)
    linarith
  have hxy : ∀ Z, x + ContinuousTranslatedAboveDiagonal k k' Z = asF ((k⁻¹).val * (DiagonalRatioMatrix (𝕜 := 𝕜) t s + AboveDiagonalPart Z) * k'.val) := fun Z => by
    rw [Matrix.mul_add, Matrix.add_mul]; rfl
  have hyb : ∀ Z, r + ‖Z‖ ≤ 2 * R0 * ‖x + ContinuousTranslatedAboveDiagonal k k' Z‖ := fun Z => by
    set w := ‖x + ContinuousTranslatedAboveDiagonal k k' Z‖
    have hw : 0 ≤ w := norm_nonneg _
    have hA : ∀ i j, ‖(DiagonalRatioMatrix (𝕜 := 𝕜) t s + AboveDiagonalPart Z : Matrix (Fin n) (Fin (n + 1)) 𝕜) i j‖ ≤ R0 * w := fun i j => by
      set Ym : Matrix (Fin n) (Fin (n + 1)) 𝕜 := (k⁻¹).val * (DiagonalRatioMatrix (𝕜 := 𝕜) t s + AboveDiagonalPart Z) * k'.val with hYm
      have e : (DiagonalRatioMatrix (𝕜 := 𝕜) t s + AboveDiagonalPart Z : Matrix (Fin n) (Fin (n + 1)) 𝕜) = k.val * Ym * (k'⁻¹).val := by
        have a1 : k.val * (k⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        have a2 : k'.val * (k'⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [hYm, Matrix.mul_assoc, Matrix.mul_assoc, a2, Matrix.mul_one, ← Matrix.mul_assoc, a1, Matrix.one_mul]
      rw [e]
      refine norm_mul_mul_apply_le hk1 hk'i Ym w hw (fun i j => ?_) i j
      have : Ym i j = (x + ContinuousTranslatedAboveDiagonal k k' Z) i j := by rw [hxy Z]; rfl
      rw [this]
      exact (norm_le_pi_norm _ j).trans (norm_le_pi_norm (x + ContinuousTranslatedAboveDiagonal k k' Z) i)
    have h1 : r ≤ R0 * w := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      exact (norm_diagonalRatioMatrix_le t s Z i j).trans (hA i j)
    have h2 : ‖Z‖ ≤ R0 * w := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
      rw [Z_le t s Z p]
      exact hA _ _
    linarith
  have hmain := hC (ContinuousTranslatedAboveDiagonal k k') x r (lc (!b) t s) (norm_nonneg _) hB hyb
  have hK : ArchimedeanWhittakerTheory.GaugeTorusIntegral.K b Φ (dg t * k) (dg s * k') = (((∏ p, sc t s p) ^ dk 𝕜 : ℝ) : ℂ) *
      ∫ Z : NP (n + 1) → 𝕜, Φ (x + ContinuousTranslatedAboveDiagonal k k' Z) * Complex.exp (2 * Real.pi * Complex.I * ((lc (!b) t s Z : ℝ) : ℂ)) := by
    unfold ArchimedeanWhittakerTheory.GaugeTorusIntegral.K
    rw [scale_int (sc t s) (sc_pos t s)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    show Φ (hy (dg t * k)⁻¹ 0 (uN (scZ t s Z) * (dg s * k'))) * ps (!b) (SymplecticTransfer.supA (uN (scZ t s Z)).val) = _
    rw [hy_eq, ps_eq]
    show Φ (asF _) * _ = Φ (x + ContinuousTranslatedAboveDiagonal k k' Z) * _
    rw [hxy]
  rw [hK, norm_mul, Complex.norm_real, jac]
  set J := Real.exp (dk 𝕜 * (∑ i : Fin n, ((n : ℝ) - i) * t i - ∑ j : Fin (n + 1), (j : ℝ) * s j))
  have hJ : 0 < J := Real.exp_pos _
  rw [Real.norm_of_nonneg hJ.le]
  have hr0 : 0 ≤ r := norm_nonneg _
  have hl0 : 0 ≤ ‖lc (𝕜 := 𝕜) (!b) t s‖ := norm_nonneg _
  have ha := prod_bd r hr0 (fun i => Real.exp (s i.castSucc - t i)) (fun i => (Real.exp_pos _).le) (fun i => by
    have h1 : ‖DiagonalRatioMatrix (𝕜 := 𝕜) t s i i.castSucc‖ = Real.exp (s i.castSucc - t i) := by
      simp [DiagonalRatioMatrix, abs_of_pos (Real.exp_pos _)]
    rw [← h1]
    exact (norm_le_pi_norm (asF (DiagonalRatioMatrix (𝕜 := 𝕜) t s) i) i.castSucc).trans (norm_le_pi_norm (asF (DiagonalRatioMatrix (𝕜 := 𝕜) t s)) i)) M
  have hl := prod_bd _ hl0 (fun i => Real.exp (t i - s i.succ)) (fun i => (Real.exp_pos _).le)
    (fun i => le_lc (!b) t s i) M
  have hprod : ((1 + r) ^ (n * M))⁻¹ * ((1 + ‖lc (𝕜 := 𝕜) (!b) t s‖) ^ (n * M))⁻¹ ≤
      ∏ i : Fin n, ((1 + Real.exp (s i.castSucc - t i)) ^ M)⁻¹ * ((1 + Real.exp (t i - s i.succ)) ^ M)⁻¹ := by
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul ha hl (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have hm0 : 0 ≤ max C 0 := le_max_right _ _
  have h0 : 0 ≤ ((1 + r) ^ (n * M))⁻¹ * ((1 + ‖lc (𝕜 := 𝕜) (!b) t s‖) ^ (n * M))⁻¹ := by positivity
  calc _ ≤ J * (C * (((1 + r) ^ (n * M))⁻¹ * ((1 + ‖lc (𝕜 := 𝕜) (!b) t s‖) ^ (n * M))⁻¹)) :=
        mul_le_mul_of_nonneg_left hmain hJ.le
    _ ≤ J * (max C 0 * (((1 + r) ^ (n * M))⁻¹ * ((1 + ‖lc (𝕜 := 𝕜) (!b) t s‖) ^ (n * M))⁻¹)) := by
        gcongr
        exact le_max_left _ _
    _ ≤ J * (max C 0 * ∏ i : Fin n, ((1 + Real.exp (s i.castSucc - t i)) ^ M)⁻¹ * ((1 + Real.exp (t i - s i.succ)) ^ M)⁻¹) := by
        gcongr
    _ = _ := by ring

end ArchimedeanWhittakerTheory.GodementGaugeCalculus
end
end
