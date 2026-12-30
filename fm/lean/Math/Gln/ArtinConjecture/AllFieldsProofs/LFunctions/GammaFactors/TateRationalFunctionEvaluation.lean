import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTateReduction
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology Matrix
open LocalCorrespondence LocalCorrespondence.LF
open scoped Classical
open ArtinAllFieldsLemmas.TateLocalFunctionalEquation (ev X Avoid ev_add ev_mul ev_C)

namespace ArtinAllFieldsLemmas.DeligneTateGammaFactor
variable {x : LocalCorrespondence.LF}

theorem det_diagonal_rank_one (z : x.Kˣ) : GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal 1 z : x.G 1) = z :=
  Units.ext (by simp [RamanujanSelberg.blockScalarDiagonal])

theorem dia_det_eq_self (g : x.G 1) : (RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det g) : x.G 1) = g :=
  Units.ext (Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [RamanujanSelberg.blockScalarDiagonal])

theorem det_lc {c : x.Kˣ →* ℂˣ} (hc : Continuous c) :
    IsLocallyConstant fun g : x.G 1 => c (GeneralLinearGroup.det g) := by
  let f : x.G 1 →* ℂˣ := c.comp GeneralLinearGroup.det
  have h := AutomorphicRepresentationsGL.Loc.char_open (v := x.v) f (hc.comp GeneralLinearGroup.continuous_det)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g₀ => ?_
  have t : Tendsto (fun g : x.G 1 => g * g₀⁻¹) (𝓝 g₀) (𝓝 1) :=
    (continuous_mul_const g₀⁻¹).tendsto' _ _ (mul_inv_cancel g₀)
  filter_upwards [t.eventually h] with g hg
  have e : f (g * g₀⁻¹) = 1 := Units.ext hg
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  exact e

theorem char_lc {c : x.Kˣ →* ℂˣ} (hc : Continuous c) : IsLocallyConstant c := by
  have s : ∀ z : x.Kˣ, (RamanujanSelberg.blockScalarDiagonal 1 z : x.G 1) = GeneralLinearGroup.scalar (Fin 1) z := fun z =>
    Units.ext (Matrix.ext fun a b => by simp [RamanujanSelberg.blockScalarDiagonal, GeneralLinearGroup.scalar, diagonal_apply])
  have d : Continuous (RamanujanSelberg.blockScalarDiagonal 1 : x.Kˣ → x.G 1) :=
    (funext s : (RamanujanSelberg.blockScalarDiagonal 1 : x.Kˣ → x.G 1) = _) ▸ Continuous.units_map _ (continuous_matrix fun i j => by
      by_cases e : i = j
      · simpa [e] using continuous_id'
      · simpa [e] using continuous_const)
  have e : (fun g : x.G 1 => c (GeneralLinearGroup.det g)) ∘ RamanujanSelberg.blockScalarDiagonal 1 = c := funext fun z => congrArg c (det_diagonal_rank_one z)
  exact e ▸ (det_lc hc).comp_continuous d

theorem exists_irr (c : x.Kˣ →* ℂˣ) (hc : Continuous c) : ∃ σ : Irr x 1, σ.IsCentralCharacter c := by
  let π : Representation ℂ (x.G 1) ℂ :=
    { toFun := fun g => (c (GeneralLinearGroup.det g) : ℂ) • (1 : Module.End ℂ ℂ)
      map_one' := by simp
      map_mul' := fun g h => by simp [smul_smul, mul_comm] }
  have sm : ∀ a, IsOpen {g | π g a = a} := fun a =>
    ((det_lc hc).comp fun z : ℂˣ => ((z : ℂ) • (1 : Module.End ℂ ℂ)) a) {a}
  have ir : π.IsIrreducible := by
    refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
    · exact bot_ne_top (congrArg Subrepresentation.toSubmodule e : (⊥ : Submodule ℂ ℂ) = ⊤)
    · rcases eq_bot_or_eq_top W.toSubmodule with e | e
      · exact .inl (Subrepresentation.toSubmodule_injective e)
      · exact .inr (Subrepresentation.toSubmodule_injective e)
  refine ⟨⟨ℂ, π, sm, ir⟩, fun z a => ?_⟩
  show ((c (GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal 1 z : x.G 1)) : ℂ) • (1 : Module.End ℂ ℂ)) a = _
  rw [det_diagonal_rank_one]
  rfl

theorem exists_smul_char_det_mem_whittaker {c : x.Kˣ →* ℂˣ} {σ : Irr x 1} (h : σ.IsCentralCharacter c) (ψ : AddChar x.K Circle) :
    ∃ C : ℂ, C ≠ 0 ∧ (fun g : x.G 1 => C * (c (GeneralLinearGroup.det g) : ℂ)) ∈ σ.Wh ψ := by
  have := σ.irr
  have nt : Nontrivial σ.V := by
    by_contra q
    rw [not_nontrivial_iff_subsingleton] at q
    obtain ⟨a, b, e⟩ := σ.irr.toNontrivial.exists_pair_ne
    exact e (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨y, y0⟩ := exists_ne (0 : σ.V)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : σ.V →ₗ[ℂ] ℂ, Λ y ≠ 0 := by
    by_contra q
    exact y0 ((Module.forall_dual_apply_eq_zero_iff ℂ y).1 fun f => by_contra fun e => q ⟨f, e⟩)
  refine ⟨Λ y, hΛ, Λ, y, fun u _ q b => ?_, funext fun g => ?_⟩
  · have u1 : u = 1 := Units.ext (Matrix.ext fun i j => by
      rw [Subsingleton.elim j i, q i]; simp)
    subst u1
    simp
  · conv_rhs => rw [← dia_det_eq_self g, h]
    rw [map_smul, smul_eq_mul, mul_comm]

theorem tilde_one (W : x.G 1 → ℂ) (g : x.G 1) : LocalCorrespondence.tilde W g = W g⁻¹ := by
  have e : ((g⁻¹).valᵀ.submatrix Fin.rev id) = (g⁻¹).val := Matrix.ext fun i j => by
    show (g⁻¹).val j (Fin.rev i) = (g⁻¹).val i j
    rw [Subsingleton.elim (Fin.rev i) j, Subsingleton.elim i j]
  rw [LocalCorrespondence.tilde, e, LocalCorrespondence.ev, dif_pos]
  · congr 1; exact Units.ext rfl
  · exact ((Matrix.isUnit_iff_isUnit_det _).1 (g⁻¹).isUnit).ne_zero

theorem n_eq_zero (V : WD x 1) : V.N = 0 := by
  obtain ⟨k, hk⟩ := V.nil
  have e : ∀ m, (V.N ^ m) 0 0 = V.N 0 0 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]
  refine Matrix.ext fun i j => ?_
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  exact eq_zero_of_pow_eq_zero (((e k).symm.trans (by rw [hk]; rfl)))

theorem eps_eq (V : WD x 1) (ε : EpsilonFactorFunction) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    V.eps ε Φ ψ s = ε x ψ (V.tr * nrm s) := by
  have i : V.inertiaInvariantsKerMonodromy = V.inv := by simp [WD.inertiaInvariantsKerMonodromy, n_eq_zero V]
  have st : ∀ a ∈ V.inv, (-(x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin a ∈ V.inv := fun a ha => by
    simp only [Matrix.mulVecLin_apply, smul_mulVec]
    exact V.inv.smul_mem _ (i ▸ ArtinSoluble.Z.Form.FC.stable Φ (i.symm ▸ ha))
  rw [WD.eps, i]
  have ne : detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inv ≠ 0 := by
    rw [detOn, dif_pos st]
    refine IsUnit.ne_zero (IsUnit.map _ ((LinearMap.isUnit_iff_ker_eq_bot _).2 ?_))
    refine LinearMap.ker_eq_bot'.2 fun a ha => Subtype.ext ?_
    have h := congrArg Subtype.val ha
    simp only [LinearMap.coe_restrict_apply, Matrix.mulVecLin_apply, smul_mulVec, ZeroMemClass.coe_zero, smul_eq_zero,
      neg_eq_zero, Complex.cpow_eq_zero_iff, ArtinSoluble.Z.Form.FC.q_ne, false_and, false_or] at h
    have := congrArg (V.ρ Φ⁻¹ *ᵥ ·) h
    simpa [mulVec_mulVec, ← map_mul] using this
  rw [div_self ne, mul_one]

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} {l : Filter ℂ}

theorem ev_pow (hl : Avoid w l) (A : RatFunc ℂ) (n : ℕ) : ∀ᶠ s in l, ev w (A ^ n) s = ev w A s ^ n := by
  induction n with
  | zero => exact Eventually.of_forall fun s => by simp [ArtinAllFieldsLemmas.TateLocalFunctionalEquation.ev_one]
  | succ n ih => filter_upwards [ih, ev_mul hl (A ^ n) A] with s a b; rw [pow_succ, b, a, pow_succ]

theorem ev_aeval (hl : Avoid w l) (A : RatFunc ℂ) (P : Polynomial ℂ) :
    ∀ᶠ s in l, ev w (Polynomial.aeval A P) s = P.eval (ev w A s) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    filter_upwards [hP, hQ, ev_add hl (Polynomial.aeval A P) (Polynomial.aeval A Q)] with s a b c
    rw [map_add, c, a, b, Polynomial.eval_add]
  | monomial n a =>
    filter_upwards [ev_pow hl A n, ev_mul hl (RatFunc.C a) (A ^ n)] with s h h'
    rw [Polynomial.aeval_monomial, RatFunc.algebraMap_eq_C, h', ev_C, h, Polynomial.eval_monomial]

end ArtinAllFieldsLemmas.DeligneTateGammaFactor
