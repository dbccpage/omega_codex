import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.Weierstrass.EvaluationHom
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem eval_charpoly_eq_zero_of_determinant_trick {K : Type} [CommRing K] {N : ℕ} (x : K) (e c : Fin N → K) (μ : Matrix (Fin N) (Fin N) K)
    (h1 : ∑ s, c s * e s = 1) (hm : ∀ s, x * e s = ∑ s', μ s s' * e s') :
    Polynomial.eval x μ.charpoly = 0 := by
  set Bm : Matrix (Fin N) (Fin N) K := Matrix.diagonal (fun _ => x) - μ with hBm
  have hBe : Bm.mulVec e = 0 := by
    funext s
    rw [hBm, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.zero_apply, hm s]
    simp [Matrix.mulVec, dotProduct]
  have hde : ∀ s, Bm.det * e s = 0 := by
    have h2 : (Bm.adjugate * Bm).mulVec e = 0 := by rw [← Matrix.mulVec_mulVec, hBe, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    intro s
    have := congrFun h2 s
    simpa using this
  have hdet : Bm.det = 0 := by
    calc Bm.det = Bm.det * 1 := (mul_one _).symm
      _ = ∑ s, c s * (Bm.det * e s) := by rw [← h1, Finset.mul_sum]; exact Finset.sum_congr rfl (fun s _ => by ring)
      _ = 0 := by simp [hde]
  have hev : Polynomial.eval x μ.charpoly = Bm.det := by
    rw [Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix_apply, hBm]
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hev, hdet]

theorem tateCharpolyWeierstrassRelation_of (hL1 : L1) (hFm : FiniteOverTateAlgebra) : TateCharpolyWeierstrassRelation := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X k' x hc hA
  obtain ⟨k'', N, e, c, μ, htA, hck, hc0, hμk, hμ0, hsum1, hmul⟩ := hFm l Ω κ F b M k r D K τ C X k' x hc hA
  haveI : IsUltrametricDist K := (hL1 r ℂ_[l] K C.toLr).1.1
  haveI : CompleteSpace K := (hL1 r ℂ_[l] K C.toLr).1.2.1
  have ht1 : ‖X.ex M.t‖ ≤ 1 := norm_ex_parameter_le_one X
  set Φ := TateAlgebraEvalHom₂ C k'' ht1 with hΦ
  have hΦA : ∀ f, Φ f ∈ C.A := fun f => powerSeriesEvalAt_mem_A C ht1 htA f.2.2
  let μR : Matrix (Fin N) (Fin N) (TateAlgebraSubring k'') := fun s s' =>
    ⟨PowerSeries.mk (μ s s'), fun n => by rw [PowerSeries.coeff_mk]; exact hμk s s' n, by simpa using hμ0 s s'⟩
  let cR : Fin N → TateAlgebraSubring k'' := fun s =>
    ⟨PowerSeries.mk (c s), fun n => by rw [PowerSeries.coeff_mk]; exact hck s n, by simpa using hc0 s⟩
  have hΦμ : ∀ s s', Φ (μR s s') = ∑' n, C.c (μ s s' n) * X.ex M.t ^ n := fun s s' => by
    rw [hΦ, tateAlgebraEvalHom_apply]; unfold PowerSeriesEvalAt; simp only [μR, PowerSeries.coeff_mk]
  have hΦc : ∀ s, Φ (cR s) = ∑' n, C.c (c s n) * X.ex M.t ^ n := fun s => by
    rw [hΦ, tateAlgebraEvalHom_apply]; unfold PowerSeriesEvalAt; simp only [cR, PowerSeries.coeff_mk]
  have hCH : Polynomial.eval x (μR.charpoly.map Φ) = 0 := by
    rw [← Matrix.charpoly_map]
    refine eval_charpoly_eq_zero_of_determinant_trick x e (fun s => Φ (cR s)) (μR.map Φ) ?_ ?_
    · rw [← hsum1]; exact Finset.sum_congr rfl (fun s _ => by rw [hΦc])
    · intro s; rw [hmul s]; exact Finset.sum_congr rfl (fun s' _ => by rw [Matrix.map_apply, hΦμ])
  set χ := μR.charpoly with hχ
  have hχ0 : χ ≠ 0 := (Matrix.charpoly_monic μR).ne_zero
  obtain ⟨ψ, hψ, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ hχ0 0
  simp only [map_zero, sub_zero] at hψ hnd
  set m := Polynomial.rootMultiplicity 0 χ with hm
  have hψ0 : ψ.coeff 0 ≠ 0 := fun h => hnd (Polynomial.X_dvd_iff.2 h)
  set ψ0 := ψ.coeff 0 with hψ0d
  obtain ⟨z, W, hzk, hz0, hWk, hW0, hzW⟩ := weierstrass_preparation_weak k'' ψ0.1 ψ0.2.1 ψ0.2.2 (fun h => hψ0 (Subtype.ext h))
  let zR : TateAlgebraSubring k'' := ⟨z, hzk, hz0⟩
  have hWR : (W : PowerSeries ℂ_[l]) ∈ TateAlgebraSubring k'' := ⟨fun n => by rw [Polynomial.coeff_coe]; exact hWk n,
    (tendsto_const_nhds (x := (0 : ℂ_[l]))).congr' (by
      filter_upwards [eventually_gt_atTop W.natDegree] with n hn
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn])⟩
  let WR : TateAlgebraSubring k'' := ⟨W, hWR⟩
  have hzW' : ψ0 * zR = WR := Subtype.ext hzW
  have halg : ∀ n, ∃ ω : Ω, b.j ω = W.coeff n := by
    intro n
    haveI : FiniteDimensional ℚ_[l] k''.1 := k''.2
    have h1 : IsAlgebraic ℚ_[l] (⟨W.coeff n, hWk n⟩ : k''.1) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic ℚ_[l] (W.coeff n) := IntermediateField.isAlgebraic_iff.1 h1
    exact RingHom.mem_range.1 ((b.ok.2.2.2 _).2 h2)
  choose ω hω using halg
  set Dg := W.natDegree with hDg
  set w : F := ∑ n ∈ Finset.range (Dg + 1), algebraMap Ω F (ω n) * M.t ^ n with hw
  have hexw : X.ex w = Φ WR := by
    rw [hΦ, tateAlgebraEvalHom_apply, powerSeriesEvalAt_coe_polynomial, hw, map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [map_mul, map_pow, X.xp.1, hω]
  have hw0 : w ≠ 0 := by
    intro h0
    set p : Polynomial Ω := ∑ n ∈ Finset.range (Dg + 1), Polynomial.C (ω n) * Polynomial.X ^ n with hp
    have hpw : Polynomial.aeval M.t p = w := by
      rw [hp, hw, map_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    have hpD : p.coeff Dg = ω Dg := by
      rw [hp, Polynomial.finset_sum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq (Finset.range (Dg + 1)) Dg (fun x => ω x)]
      simp
    have hωD : ω Dg ≠ 0 := by
      intro h
      apply hW0
      have := hω Dg
      rw [h, map_zero] at this
      exact Polynomial.leadingCoeff_eq_zero.1 this.symm
    have hp0 : p ≠ 0 := fun h => hωD (by rw [← hpD, h, Polynomial.coeff_zero])
    exact M.ff.2.1 ⟨p, hp0, by rw [hpw, h0]⟩
  set g : Polynomial K := Polynomial.C (Φ zR) * (ψ.divX.map Φ) with hg
  refine ⟨w, g, m, hw0, by rw [hexw]; exact hΦA WR, fun i => ?_, ?_⟩
  · rw [hg, Polynomial.coeff_C_mul, Polynomial.coeff_map]; exact C.A.mul_mem (hΦA _) (hΦA _)
  · have hχmap : χ.map Φ = Polynomial.X ^ m * ψ.map Φ := by
      rw [hψ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    have hψe : Polynomial.eval x (ψ.map Φ) = Polynomial.eval x (ψ.divX.map Φ) * x + Φ ψ0 := by
      conv_lhs => rw [← Polynomial.divX_mul_X_add ψ]
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    rw [hχmap, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hCH
    rw [hexw, ← hzW', map_mul, hg, Polynomial.eval_mul, Polynomial.eval_C]
    calc x ^ m * (Φ ψ0 * Φ zR + x * (Φ zR * Polynomial.eval x (ψ.divX.map Φ))) =
        Φ zR * (x ^ m * Polynomial.eval x (ψ.map Φ)) := by rw [hψe]; ring
      _ = 0 := by rw [hCH, mul_zero]
end PadicSections.G.LocalCurveModels
