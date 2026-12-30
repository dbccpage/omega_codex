import Gln.GaussianModel.FiniteCovers.CuspForms.DerivativesAtInfinity
import Gln.GaussianModel.RankTwo.Automorphic.Vectors.Existence
import Mathlib.Analysis.LocallyConvex.Barrelled

noncomputable section
namespace FiniteCoverTheory.Forms
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement Automorphic Automorphic.Vectors ComplexConjugate
open Statement (HasExponents)
open scoped ContDiff Matrix.Norms.Operator Classical

variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {s t : (F →+* ℂ) → ℂ}

set_option backward.isDefEq.respectTransparency false in
theorem exists_bounded {D} (m : D ∈ operators F) (S : Fn F →L[ℂ] Fn F) (sm : ∀ φ, Smooth (S φ)) :
    ∃ T : Fn F →L[ℂ] Fn F, (∀ φ, Smooth (T φ)) ∧ ∀ φ, D (S φ) = T φ := by
  induction m using Algebra.adjoin_induction generalizing S with
  | mem _ m =>
    obtain ⟨X, rfl⟩ := m
    let R (A : Mat F) := rightBy (archGL (Function.invFun Units.val A)) ∘L S
    refine ⟨continuousLinearMapOfTendsto (l := 𝓝[≠] (0 : ℝ)) (f := fun φ => der X (S φ)) (fun t => t⁻¹ • (R (1 + t • X) - R 1))
      (tendsto_pi_nhds.2 fun φ => ?_), fun _ => smooth_der _ _, fun _ => rfl⟩
    rw [(sm φ).der_eq]
    exact (((sm φ).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt X).tendsto_slope_zero
  | algebraMap c => exact ⟨c • S, fun φ => (smooth F).smul_mem c (sm φ), fun _ => rfl⟩
  | add _ _ _ _ h k =>
    obtain ⟨T, a, e⟩ := h S sm; obtain ⟨T', b, e'⟩ := k S sm
    exact ⟨T + T', fun φ => (smooth F).add_mem (a φ) (b φ), by simp [e, e']⟩
  | mul _ _ _ _ h k =>
    obtain ⟨T, a, e⟩ := k S sm
    simpa [e] using h T a

def eigenvalue (s t : (F →+* ℂ) → ℂ) : (F →+* ℂ) ⊕ (F →+* ℂ) → ℂ := Sum.elim (fun σ => (s σ - t σ) ^ 2 - 1) (s + t)

variable (h : ∀ σ, HasExponents f.φ σ (s σ) (t σ))
include h

theorem exists_smooth : ∃ ψ : Fn F, Smooth ψ ∧ Eigen f f.level ψ ∧ (∀ i, core i ψ = eigenvalue s t i • ψ) ∧ ∃ g, ψ g ≠ 0 := by
  obtain ⟨φ, eq, e⟩ : ∃ φ : Fn F, ⇑φ = f.φ ∧ Eigen f f.level φ :=
    ⟨.ofNormedAddCommGroup f.φ f.continuous _ f.bounded.choose_spec, rfl, f.left, f.central, Tate.constant_term f, f.invariant, f.hecke⟩
  obtain ⟨g, n⟩ := Function.ne_iff.1 f.ne_zero
  rw [← eq] at h n
  obtain ⟨K, (_ : CompactSpace K), _, (_ : BorelSpace K), μ, _, (κ : Mat F → C(K, ℂ)), d, ne, move⟩ :=
    Spectral.exists_kernel (A := Mat F) (φ.continuous.comp' (continuous_archGL.const_mul g)).star (by simpa using n)
  let y : C(K, (Mat F)ˣ) := ⟨_, continuous_subtype_val⟩
  have sm : Smooth (smear μ y (κ 1) φ) := by
    refine (steady_of_contDiffAt (S := fun A => smear μ y (κ A) ∘L .id ℂ _) ?_ (move.mono fun y e φ => ?_)).2 φ
    · exact ((contDiff_comp_const (B := Fn F) (C := C(K, ℂ)) (smear μ y) (.id ℂ _)).restrict_scalars ℝ).comp_contDiffAt 1 d
    · ext1 g
      simpa only [rightBy_apply, ContinuousLinearMap.comp_apply, smear_apply, map_mul, mul_assoc] using! (e fun x => φ (g * archGL x)).symm
  have k (σ) := (h σ).convolve y.continuous (κ 1) sm (smear_apply μ y (κ 1))
  refine ⟨_, sm, e.smear .., Sum.rec (k · |>.2) (k · |>.1), g, fun z => ne ?_⟩
  simpa [smear_apply, ← integral_conj] using! congrArg conj z

open Module.End in
theorem exists_admissible : ∃ M : Submodule ℂ (Fn F), (∀ 𝔫 ≠ ⊥, FiniteDimensional ℂ ↥(M ⊓ eigen f 𝔫)) ∧
    (∀ v k, ∀ φ ∈ M, rightBy (localGL v k) φ ∈ M) ∧ ∃ φ ∈ M, φ ≠ 0 ∧ Smooth φ ∧ Eigen f f.level φ ∧ ∀ i, core i φ = eigenvalue s t i • φ := by
  obtain ⟨ψ, smψ, e, val, g, n⟩ := exists_smooth h
  obtain ⟨S, c, ⟨steady, sm⟩, ne, symm⟩ := e.exists_smoothing n
  have compact {𝔫} (n : 𝔫 ≠ ⊥) := steady.isCompactOperator f n c.eigen
  obtain ⟨V, closed, iff⟩ : ∃ V : Submodule ℂ (Fn F), IsClosed (V : Set (Fn F)) ∧
      ∀ φ, φ ∈ V ↔ Eigen f f.level φ ∧ ∀ i, core i (S φ) = eigenvalue s t i • S φ := by
    choose T _ e using fun i => exists_bounded (D := core (F := F) i) (i.casesOn casimir_mem_operators (lie_mem_operators · 1)) S sm
    refine ⟨eigen f f.level ⊓ ⨅ i, (T i - eigenvalue s t i • S).ker, isClosed_eigen.inter ?_, fun φ => by simp [e, sub_eq_zero]⟩
    rw [Submodule.coe_iInf]; exact isClosed_iInter fun i => ContinuousLinearMap.isClosed_ker _
  have le (φ : V) := ((iff φ).1 φ.2).1
  have stable (φ) (m : φ ∈ V) : S φ ∈ V :=
    (iff _).2 ⟨c.eigen φ (le ⟨φ, m⟩), fun i => by rw [← (c.smooth (sm φ)).2, ((iff φ).1 m).2, map_smul]⟩
  have : CompleteSpace V := closed.completeSpace_coe
  obtain ⟨μ, n, v⟩ := Spectral.exists_eigenvalue (B := V) (S := S.restrict stable)
    (((compact f.level_ne_bot).comp_clm (V.subtypeL.codRestrict _ le)).codRestrict (fun φ => stable φ.1 φ.2) closed)
    (BoundedContinuousFunction.toLp 2 (glLaw F) ℂ ∘L V.subtypeL)
    (fun x y => (BoundedContinuousFunction.inner_toLp ..).trans ((symm y x (le y) (le x)).trans (BoundedContinuousFunction.inner_toLp ..).symm))
    (x := ⟨ψ, (iff _).2 ⟨e, fun i => by rw [← (c.smooth smψ).2, val, map_smul]⟩⟩) ((BoundedContinuousFunction.inner_toLp ..).trans_ne ne)
  obtain ⟨φ, v⟩ := v.exists_hasEigenvector
  obtain ⟨M, mem⟩ : ∃ M : Submodule ℂ (Fn F), ∀ φ, φ ∈ M ↔ μ⁻¹ • S φ = φ :=
    ⟨eigenspace S.1 μ, fun _ => mem_eigenspace_iff.trans (inv_smul_eq_iff₀ n).symm⟩
  have fix : μ⁻¹ • S φ = φ := (inv_smul_eq_iff₀ n).2 (congrArg Subtype.val v.apply_eq_smul)
  refine ⟨M, fun 𝔫 n => .of_isCompactOperator_id ?_, fun v k φ m => by rw [mem, c.finite, ← map_smul, (mem φ).1 m], φ, (mem _).2 fix,
    by simpa using v.2, fix ▸ (smooth F).smul_mem _ (sm φ), le φ, fun i => by rw [← fix, map_smul, ((iff φ).1 φ.2).2, smul_comm]⟩
  have : IsCompactOperator (Subtype.val : ↥(M ⊓ eigen f 𝔫) → _) := by
    convert ((compact n).comp_clm ((M ⊓ eigen f 𝔫).subtypeL.codRestrict _ (·.2.2))).smul μ⁻¹ using 1
    exact funext fun φ => ((mem _).1 φ.2.1).symm
  exact this.codRestrict (V := M ⊓ eigen f 𝔫) (·.2)
    (.inter ((Set.ext mem : (M : Set (Fn F)) = {φ | _}) ▸ isClosed_eq (by fun_prop) continuous_id) isClosed_eigen)

theorem exists_space : ∃ (R : Space f) (φ : Fn F), R.Has ∅ φ ∧ Eigen f f.level φ ∧ R.centre = s + t ∧
    (∀ σ, R.casimir σ = (s σ - t σ) ^ 2 - 1) ∧ ∃ y, W φ (diagonalGL y 1) ≠ 0 := by
  obtain ⟨M, finite, stable, φ, m, n, sm, e, common⟩ := exists_admissible h
  have level (v : Place F) : v.asIdeal * f.level ≠ ⊥ := mul_ne_zero v.ne_bot f.level_ne_bot
  choose P nz recur using fun v => have := finite _ (level v); exists_recurrence (f := f) (level v) (dvd_mul_right ..) M (stable v)
  let R : Space f := ⟨fun σ => (s σ - t σ) ^ 2 - 1, s + t, P, nz⟩
  have has : R.Has ∅ φ := ⟨⟨sm, _, f.level_ne_bot, fun _ _ => id, e⟩, (common <| .inl ·), (common <| .inr ·),
    fun v => recur v φ m (e.mono (dvd_mul_left ..) (level v)), fun _ => e.units⟩
  obtain ⟨g, n⟩ : ∃ g, W φ g ≠ 0 := not_forall.1 fun z => n (DFunLike.ext _ _ fun g => (has.hasSum g).unique (by simp [z]))
  obtain ⟨x, a, d, k, i, -, rfl⟩ := exists_iwasawa g
  refine ⟨R, rightBy k φ, has.right fun v _ _ => (mem_maxCompact.1 i).2 v, e.translate (mem_maxCompact.1 i).2, rfl, fun _ => rfl, a / d,
    fun z => n ?_⟩
  rw [W_rightBy, rightBy_apply] at z
  rw [mul_assoc, has.W_upper, show diagonalGL a d = diagonalGL d d * diagonalGL (a / d) 1 by rw [diagonalGL_mul, mul_div_cancel, mul_one],
    mul_assoc, has.W_central, z, mul_zero, mul_zero]

end FiniteCoverTheory.Forms
