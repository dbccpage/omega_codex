import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.PeriodFamilyDefs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.PeriodRings.PolarPart
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.PolarParts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FrobeniusPeriodPassage
open PadicHodge.G ArtinSoluble ArtinSoluble.L ArtinSoluble.P.DeRhamPeriods₂ ArtinSoluble.L.CharacterCase.PeriodRingComparison
open PadicHodge hiding io
open PadicHodge.W (dD dD_injective sD_d zB)
open PadicHodge.Z (ιp ιp_σ)
open ArtinSoluble.L.Blk (Weil weil deg gal)
open ArtinSoluble.P (toPadicComplex₂)
open BreuilKisin (aB iB fB gB)
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime]

theorem toDeRham_injective₃ : Function.Injective (dr (p := p)) := dD_injective.comp PadicHodge.Z.ιp_inj

theorem eval_padicInt_eq_algebraMap (a : ℤ_[p]) : ev (zB p ℤ_[p] a) = algebraMap ℂ_[p] _ (toPadicComplex₂ (algebraMap ℤ_[p] (Qp p) a)) :=
  (eval_ainfMap _).trans (res_inf_algebraMap _)

theorem dr_galois_equivariant (g : Γ p) (Z : BmaxPlusWithCoefficients p ℤ_[p]) : dr (gB ℤ_[p] g Z) = σD g (dr Z) := by
  rw [dr_apply_eq_dD, ιp_σ, ← sD_d, ← dr_apply_eq_dD]

theorem fon_ev_galois_equivariant (g : Γ p) (Z : BmaxPlusWithCoefficients p ℤ_[p]) : fontaineMapCircle (ev (gB ℤ_[p] g Z)) = σC g (fontaineMapCircle (ev Z)) := by
  have h := (ld_dr_fontaineMap_ev Z).σ g
  rw [← dr_galois_equivariant, zpow_zero, map_one, one_mul] at h
  exact (ld_dr_fontaineMap_ev _).unique h

theorem indep_zero {E' : PadicHodge.PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] {n : ℕ} (g : Fin n → E')
    (li : LinearIndependent ℚ_[p] g) (a : Fin n → ℂ_[p])
    (h : ∀ σ : E' →ₐ[ℚ_[p]] Qp p, ∑ m, toPadicComplex₂ (σ (g m)) * a m = 0) : a = 0 := by
  funext m
  obtain ⟨L, hL⟩ := (Fintype.linearCombination ℚ_[p] g).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 li.fintypeLinearCombination_injective)
  let φ : E' →ₗ[ℚ_[p]] Qp p := (Algebra.linearMap ℚ_[p] (Qp p)).comp ((LinearMap.proj m).comp L)
  have top : Submodule.span (Qp p) (Set.range fun σ : E' →ₐ[ℚ_[p]] Qp p => σ.toLinearMap) = ⊤ :=
    (linearIndependent_toLinearMap ℚ_[p] E' (Qp p)).span_eq_top_of_card_eq_finrank' (by
      rw [AlgHom.card, Module.finrank_linearMap_self])
  have key : ∀ ψ : E' →ₗ[ℚ_[p]] Qp p, ∑ k, toPadicComplex₂ (ψ (g k)) * a k = 0 := fun ψ => by
    have hψ : ψ ∈ Submodule.span (Qp p) (Set.range fun σ : E' →ₐ[ℚ_[p]] Qp p => σ.toLinearMap) := top ▸ Submodule.mem_top
    induction hψ using Submodule.span_induction with
    | mem x hx => obtain ⟨σ, rfl⟩ := hx; exact h σ
    | zero => simp
    | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
    | smul c x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
  have hg : ∀ k, L (g k) = Pi.single k 1 := fun k => by
    simpa using LinearMap.congr_fun hL (Pi.single k 1)
  have := key φ
  simpa [φ, hg, Pi.single_apply] using this

theorem theta_zero {E' : PadicHodge.PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] {n : ℕ} (g : Fin n → E') (li : LinearIndependent ℚ_[p] g)
    (Z : Fin n → BmaxPlusWithCoefficients p ℤ_[p]) (hz : ∀ w : Weil p, ∑ m, toPadicComplex₂ (g m : Qp p) • ev (gB ℤ_[p] (gal w) (Z m)) = 0) (m : Fin n) :
    HasLeadingTerm₂ 0 (dr (Z m)) 0 := by
  have : (fun m => fontaineMapCircle (ev (Z m))) = 0 := indep_zero g li _ fun σ => by
    obtain ⟨w, hw⟩ := Blk.exists_weil_emb (K := E') σ
    have e := congrArg (fun y => σC (gal w) (fontaineMapCircle y)) (hz w⁻¹)
    simpa [fon_ev_galois_equivariant, hw, ← σC_mul, σC_one, P.galois_toCp_comm] using e
  simpa only [congrFun this m, Pi.zero_apply] using ld_dr_fontaineMap_ev (Z m)

theorem vanish {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Blk.Frame K) (p2 : p ≠ 2) {E' : PadicHodge.PadicCoeffField p}
    [FiniteDimensional ℚ_[p] E'] {n : ℕ} (g : Fin n → E') (li : LinearIndependent ℚ_[p] g) :
    ∀ (k : ℕ) (Z : Fin n → BmaxPlusWithCoefficients p ℤ_[p]), (∀ m, fB ℤ_[p] (Z m) = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ k * Z m) →
      (∀ w : Weil p, ∑ m, toPadicComplex₂ (g m : Qp p) • ev (gB ℤ_[p] (gal w) (Z m)) = 0) → Z = 0 := by
  intro k
  induction k with
  | zero =>
    intro Z φZ hz
    funext m
    have f : dr (Z m) ∈ Fil p (0 + 1) := by
      refine fil_succ.2 ?_
      exact theta_zero g li Z hz m
    have b := mem_Be_of_frobenius_eq_pow_mul (φZ m)
    simp only [Nat.cast_zero, neg_zero, ← dr_apply_eq_dD] at b
    rw [show tt p 0 = 1 by simpa using (dr_tB_pow (p := p) (k := 0)).symm.trans (by simp), one_mul] at b
    obtain ⟨q, hq⟩ := exists_qq_eq_of_mem_Be_inter_Fil_zero b (fil_le f (by omega))
    have l : HasLeadingTerm₂ 0 (qq q) 0 := fil_succ.1 (hq ▸ f)
    have q0 : algebraMap ℚ_[p] (Qp p) q = 0 := (map_eq_zero_iff _ toPadicComplex₂.injective).1 ((leadingTerm_zero_al _).unique (qq_eq_al_algebraMap q ▸ l))
    exact toDeRham_injective₃ (by rw [← hq, qq_eq_al_algebraMap, q0, map_zero, Pi.zero_apply, map_zero])
  | succ k ih =>
    intro Z φZ hz
    have f : ∀ m, dr (Z m) ∈ Fil p (0 + 1) := fun m => by
      refine fil_succ.2 ?_
      exact theta_zero g li Z hz m
    choose X hX e using fun m => exists_frobenius_eigen_dr_eq_tt_mul (k := k) (mem_Be_of_frobenius_eq_pow_mul (φZ m))
      (fil_le (fil_mul (leadingTerm_tt_one _).mem (f m)) (by push_cast; omega))
    have hZ : ∀ m, Z m = tB p _ * X m := fun m => toDeRham_injective₃ (by
      rw [map_mul, e, ← mul_assoc, ← dr_tB_pow, ← map_mul, ← pow_succ', dr_tB_pow, ← mul_assoc, mul_comm (tt p _), tt_neg, one_mul,
        dr_apply_eq_dD])
    have X0 : X = 0 := ih X hX fun w => by
      have := hz w
      simp only [hZ, map_mul, PadicHodge.W.σ_t, eval_padicInt_eq_algebraMap, mul_assoc, ← Algebra.smul_def, smul_comm (toPadicComplex₂ (g _ : Qp p)) (toPadicComplex₂ _)] at this
      rw [← Finset.smul_sum, smul_eq_zero_iff_right ((map_ne_zero toPadicComplex₂).2 (by simpa using PadicHodge.W.chi_ne (gal w)))] at this
      refine (Crys.CrystallineLifts.isT.reg F p2).left ?_
      dsimp only
      rw [mul_zero, Crys.CrystallineLifts.isT.1, ← this, Finset.mul_sum]
      simp
    funext m
    simp [hZ, X0]

end ArtinAllFieldsProofs.FrobeniusPeriodPassage
