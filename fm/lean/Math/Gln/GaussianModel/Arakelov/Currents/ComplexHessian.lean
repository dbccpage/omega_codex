import Gln.GaussianModel.Arakelov.Statement.Heights
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
namespace Arakelov.Current
open Finset Matrix Complex Filter Topology ComplexConjugate Statement
variable {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] {u w : (σ → ℂ) → ℝ} {x : σ → ℂ}

def levi (u : (σ → ℂ) → ℝ) (x a b : σ → ℂ) : ℂ :=
  letI B := fderiv ℝ (fderiv ℝ u) x; ⟨B a b + B (I • a) (I • b), B a (I • b) - B (I • a) b⟩

def hess (u : (σ → ℂ) → ℝ) (x : σ → ℂ) : Matrix σ σ ℂ := .of fun j l => levi u x (Pi.single j 1) (Pi.single l 1)

theorem map_eq_sum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (l : (σ → ℂ) →L[ℝ] F) (a) :
    l a = ∑ j, ((a j).re • l (Pi.single j 1) + (a j).im • l (I • Pi.single j 1)) := by
  simp only [← map_smul, ← map_add, ← map_sum]; congr; ext; simp [sum_add_distrib, Pi.single_apply]

theorem map_eq_sum₂ (B : (σ → ℂ) →L[ℝ] (σ → ℂ) →L[ℝ] ℝ) (a b) : B a b = ∑ j, ∑ l,
    ((a j).re * ((b l).re * B (Pi.single j 1) (Pi.single l 1) + (b l).im * B (Pi.single j 1) (I • Pi.single l 1)) +
      (a j).im * ((b l).re * B (I • Pi.single j 1) (Pi.single l 1) + (b l).im * B (I • Pi.single j 1) (I • Pi.single l 1))) := by
  rw [map_eq_sum B, _root_.sum_apply]; congr! with j
  simp only [_root_.add_apply, _root_.smul_apply, map_eq_sum _ b, smul_eq_mul, mul_sum, ← sum_add_distrib]; congr! 1; ring

theorem levi_eq (a b) : levi u x a b = ∑ j, ∑ l, a j * hess u x j l * conj (b l) := by
  rw [levi, map_eq_sum₂ _ a b, map_eq_sum₂ _ a, map_eq_sum₂ _ (I • a) b, map_eq_sum₂ _ (I • a)]
  apply Complex.ext <;> simp only [re_sum, im_sum, ← sum_add_distrib, ← sum_sub_distrib] <;> congr! 2 <;> simp [hess, levi] <;> ring

theorem hess_congr (h : u =ᶠ[𝓝 x] w) : hess u x = hess w x := by simp only [hess, levi, h.fderiv.fderiv_eq]

theorem hess_sum {ν : Type} [Fintype ν] {u : ν → (σ → ℂ) → ℝ} (d : ∀ k, ContDiffAt ℝ 2 (u k) x) (c : ν → ℝ) :
    hess (fun z => ∑ k, c k * u k z) x = ∑ k, (c k : ℂ) • hess (u k) x := by
  have e : fderiv ℝ (fun z => ∑ k, c k * u k z) =ᶠ[𝓝 x] fun z => ∑ k, c k • fderiv ℝ (u k) z := (eventually_all.2 fun k => (d k).eventually (by simp)).mono fun z d =>
    (HasFDerivAt.fun_sum fun k _ => ((d k).differentiableAt (by simp)).hasFDerivAt.const_mul _).fderiv
  have e := e.fderiv_eq.trans (HasFDerivAt.fun_sum fun k _ => ((d k).fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt.fun_const_smul (c k)).fderiv
  ext; simp [hess, levi, e, Matrix.sum_apply, Complex.ext_iff, mul_add, mul_sub, sum_add_distrib]

theorem isHermitian_hess (d : ContDiffAt ℝ 2 u x) : (hess u x).IsHermitian := by
  have s := d.isSymmSndFDerivAt (by simp)
  ext j l; simp [hess, levi, Complex.ext_iff, s (Pi.single l 1), s (I • Pi.single l 1)]

theorem hess_linear (d : ContDiffAt ℝ 2 u x) (B : Matrix κ σ ℂ) : hess (fun z => u (x + z ᵥ* B)) 0 = B * hess u x * Bᴴ := by
  let L := B.vecMulLinear.toContinuousLinearMap.restrictScalars ℝ
  have l z : HasFDerivAt (fun z => x + z ᵥ* B) L z := L.hasFDerivAt.const_add x
  replace d : ContDiffAt ℝ 2 u (x + 0 ᵥ* B) := by simpa
  have e : fderiv ℝ (fun z => u (x + z ᵥ* B)) =ᶠ[𝓝 0] fun z => (fderiv ℝ u (x + z ᵥ* B)).comp L :=
    ((l 0).continuousAt.eventually (d.eventually (by simp))).mono fun z d => ((d.differentiableAt (by simp)).hasFDerivAt.comp z (l z)).fderiv
  have e := e.fderiv_eq.trans (((d.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt.comp 0 (l 0)).clm_comp (hasFDerivAt_const L _)).fderiv
  ext j k
  refine Eq.trans (by simp [hess, levi, e, L, smul_vecMul]; exact ⟨rfl, rfl⟩) ((levi_eq (u := u) (x := x) (B j) (B k)).trans ?_)
  rw [sum_comm]; simp [mul_apply, sum_mul]

theorem wirtinger_eq {n} {u : (Fin n → ℂ) → ℝ} {x} (d : ContDiffAt ℝ 2 u x) : Matrix.of (fun j l => wirtinger (-I) j (wirtinger I l (u ·)) x) = hess u x := by
  ext j l
  have e : wirtinger I l (u ·) =ᶠ[𝓝 x] fun z => fderiv ℝ u z (Pi.single l 1) + I * fderiv ℝ u z (Pi.single l I) := (d.eventually (by simp)).mono fun z d => by
    simp [wirtinger, show fderiv ℝ (u · : _ → ℂ) z = _ from (ofRealCLM.hasFDerivAt.comp z (d.differentiableAt (by simp)).hasFDerivAt).fderiv]
  have h b := ofRealCLM.hasFDerivAt.comp x ((d.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt.clm_apply (hasFDerivAt_const b _))
  rw [of_apply, wirtinger, e.fderiv_eq.trans ((h _).add ((h _).const_mul I)).fderiv]
  simp [hess, levi, Complex.ext_iff, ← Pi.single_smul, sub_eq_add_neg]

def quadratic (H : Matrix σ σ ℂ) (z : σ → ℂ) : ℝ := (∑ j, ∑ l, z j * H j l * conj (z l)).re

@[fun_prop] theorem contDiff_quadratic (H : Matrix σ σ ℂ) : ContDiff ℝ 2 (quadratic H) :=
  reCLM.contDiff.comp (.sum fun _ _ => .sum fun _ _ => .mul (by fun_prop) (conjCLE.contDiff.comp (contDiff_apply ..)))

theorem exists_taylor (d : ContDiffAt ℝ 2 u x) : ∃ (q : MvPolynomial σ ℂ) (ψ : (σ → ℂ) → ℝ), ContDiffAt ℝ 2 ψ 0 ∧ fderiv ℝ ψ =o[𝓝 0] id ∧
    ∀ z, u z = (MvPolynomial.eval z q).re + ψ (z - x) + quadratic (hess u x) (z - x) / 4 := by
  set l := fderiv ℝ u x
  set B := fderiv ℝ (fderiv ℝ u) x with hB
  let y (j : σ) : MvPolynomial σ ℂ := .X j - .C (x j)
  let e (j : σ) : σ → ℂ := Pi.single j 1
  have d' : ContDiffAt ℝ 2 (fun z => u (x + z)) 0 := .comp (g := u) _ (by simpa) (by fun_prop)
  refine ⟨.C (u x : ℂ) + ∑ j, .C ⟨l (e j), -l (I • e j)⟩ * y j +
    ∑ j, ∑ k, .C ⟨(B (e j) (e k) - B (I • e j) (I • e k)) / 4, -(B (e j) (I • e k) + B (I • e j) (e k)) / 4⟩ * y j * y k,
    fun z => u (x + z) - u x - l z - 2⁻¹ * B z z, ((d'.sub contDiffAt_const).sub l.contDiff.contDiffAt).sub (contDiff_const.mul (B.contDiff.clm_apply contDiff_id)).contDiffAt, ?_, fun z => ?_⟩
  · refine (hasFDerivAt_iff_isLittleO_nhds_zero.1 (d.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).congr' ((d'.eventually (by simp)).mono fun z k => ?_) .rfl
    refine .trans ?_ ((((k.differentiableAt (by simp)).hasFDerivAt.sub_const _).sub l.hasFDerivAt).sub ((B.hasFDerivAt.clm_apply (hasFDerivAt_id z)).const_mul 2⁻¹)).fderiv.symm
    ext1 a; simp [fderiv_comp_add_left, B, l, d.isSymmSndFDerivAt (by simp) a z]; ring
  have a : l (z - x) = (∑ j, ⟨l (e j), -l (I • e j)⟩ * (z - x) j).re := by rw [map_eq_sum l, re_sum]; congr! 1; simp [e]; ring
  have b : 2⁻¹ * B (z - x) (z - x) = (∑ j, ∑ k, ⟨(B (e j) (e k) - B (I • e j) (I • e k)) / 4, -(B (e j) (I • e k) + B (I • e j) (e k)) / 4⟩ * (z - x) j * (z - x) k).re +
      quadratic (hess u x) (z - x) / 4 := by
    generalize z - x = z
    simp only [map_eq_sum₂ B z, quadratic, re_sum, mul_sum, sum_div, ← sum_add_distrib]; congr! 2; simp [hess, levi, ← hB, e]; ring
  simp only [a, b]; simp [-re_sum, y]; ring

end Arakelov.Current
