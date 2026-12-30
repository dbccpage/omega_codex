import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Summability.Weights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SecondSeriesSummability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem alg {Γ : Type} [Group Γ] (w U ζ Y A O : Γ) (hw : w * w = 1) (hζ : ∀ x, ζ * x = x * ζ) :
    w * U * (ζ * (Y * A) * O) = ζ * ((w * (U * Y * U⁻¹) * w) * ((w * (U * A)) * O)) := by
  calc w * U * (ζ * (Y * A) * O) = ((w * U) * ζ) * (Y * A * O) := by group
    _ = (ζ * (w * U)) * (Y * A * O) := by rw [hζ]
    _ = ζ * (w * (U * Y * U⁻¹) * (w * w) * (U * A) * O) := by rw [hw]; group
    _ = _ := by group

theorem scalar_mul_comm_generalLinearGroup {R : Type} [CommRing R] (t : Rˣ) (g : GL (Fin n) R) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  show ((diagonal fun a : Fin n => if a.val < n then (t : R) else 1) * g.val) a b = (g.val * diagonal fun a : Fin n => if a.val < n then (t : R) else 1) a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, if_pos a.2, if_pos b.2, mul_comm]

theorem transposeInv_scalar {R : Type} [CommRing R] (t : Rˣ) : transposeInverse₃ (blockScalarDiagonal n t : GL (Fin n) R) = blockScalarDiagonal n t⁻¹ := Units.ext (diagonal_transpose _)

theorem key (hwl : ConverseTheoremPreliminaries.InverseTransposeLongWeylRules) {R : Type} [CommRing R] (r a : GL (Fin m) R) (g y o : GL (Fin (m + 1)) R) (z : Rˣ)
    (e : transposeInverse₃ g = blockScalarDiagonal (m + 1) z * (y * up m.le_succ a) * o) :
    wl (m + 1) * transposeInverse₃ (up m.le_succ r) * g = blockScalarDiagonal (m + 1) z⁻¹ * ((wl (m + 1) * transposeInverse₃ (up m.le_succ r * y * (up m.le_succ r)⁻¹) * wl (m + 1)) *
      ((wl (m + 1) * transposeInverse₃ (up m.le_succ (r * a))) * transposeInverse₃ o)) := by
  obtain ⟨t1, _, t3, _⟩ := hwl R (m + 1)
  let T : GL (Fin (m + 1)) R →* GL (Fin (m + 1)) R := MonoidHom.mk' transposeInverse₃ fun g h => (t1 g h).1
  have hT : ∀ x, transposeInverse₃ x = T x := fun _ => rfl
  have hg : g = T (blockScalarDiagonal (m + 1) z * (y * up m.le_succ a) * o) := by rw [← e, ← hT, (t1 g g).2.1]
  have hz : T (blockScalarDiagonal (m + 1) z) = blockScalarDiagonal (m + 1) z⁻¹ := transposeInv_scalar z
  rw [hg]
  simp only [hT, map_mul, map_inv, hz]
  exact alg _ _ _ _ _ _ t3 (scalar_mul_comm_generalLinearGroup _)

theorem main : ConverseTheoremPreliminaries.St_base → ReductionTheory.St_iw → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.GaugeTorusIntegralConverges → ConverseTheoremPreliminaries.UnfoldingNonnegative → ConverseTheoremPreliminaries.St_L1 → St_blk → WhittakerRestrictionGauge₂ → SphericalWhittakerInvariance → WhittakerSeriesTranslates := by
  intro hb hiw hwl _ hU hL _ hggF hshK k _ _ _ _ m S a sh w b₁ hun hs hw hb₁ hwx g
  obtain ⟨C, hC⟩ := dec (k := k) (m := m) hb.mat hiw
  obtain ⟨z, y, a', o, hy, ho, e⟩ := hC (transposeInverse₃ g)
  have Cm := hb.cmp k (m + 1)
  have hκ : ∀ v, gv v (transposeInverse₃ o) ∈ KO v (m + 1) := by
    intro v
    have h1 : gv v (transposeInverse₃ o) = transposeInverse₃ (gv v o) := ((hwl (Ad k) (m + 1)).2.2.2.2.2 _ (pv v)).2 o
    have h2 := (Cm.ko v _).1 ((hb.om k (m + 1)).ko C o ho v)
    rw [h1]
    exact (Cm.ko v _).2 fun a b => ⟨(h2 b a).2, (h2 b a).1⟩
  have hw' : ∀ τ, IsWhittakerModerateUnderCentre 1 (fun g => w τ (g * gr τ (transposeInverse₃ o))) := fun τ => hwx (fun τ => gr τ (transposeInverse₃ o)) τ
  have hb' := GeneralLinearForms.Proofs₂.WhittakerSeriesGluing.wt_tr hb hwl hb₁ a'⁻¹
  obtain ⟨_, _, g3, g4⟩ := hggF k m S a sh (fun τ g => w τ (g * gr τ (transposeInverse₃ o))) (fun _ => 0) _ hun hs hw' (wt_zero S 1) hb'
  have hsum := sumAll hb hL hU (-1) _ g3 g4 a'
  obtain ⟨Cz, hCz⟩ := norm_whittakerProduct_scalar_mul_le hshK hun hs hw z⁻¹
  refine Summable.of_norm_bounded (hsum.norm.mul_left Cz) fun γ => ?_
  have hk := key hwl (rat γ.out : G k m) a' g y o z e
  have hu := ((hwl (Ad k) (m + 1)).2.2.2.1 _ (cjU hb.mat (rat γ.out : G k m) hy)).1
  show ‖ArchimedeanConverse.WhittakerProduct₂ w sh (wl (m + 1) * transposeInverse₃ (up m.le_succ (rat γ.out)) * g) * b₁ (rat γ.out)‖ ≤ _
  rw [hk, norm_mul]
  have h3 := hCz ((wl (m + 1) * transposeInverse₃ (up m.le_succ (rat γ.out : G k m) * y * (up m.le_succ (rat γ.out : G k m))⁻¹) * wl (m + 1)) *
      ((wl (m + 1) * transposeInverse₃ (up m.le_succ ((rat γ.out : G k m) * a'))) * transposeInverse₃ o))
  rw [norm_whittakerProduct_unipotent_mul hb hs hw _ hu, rightK hshK hun hs w _ hκ] at h3
  have h4 : rs (du (ArchimedeanConverse.WhittakerProduct₂ (fun τ g => w τ (g * gr τ (transposeInverse₃ o))) sh)) (fun h => b₁ (h * a'⁻¹)) (rat γ.out * a')
      = ArchimedeanConverse.WhittakerProduct₂ (fun τ g => w τ (g * gr τ (transposeInverse₃ o))) sh (wl (m + 1) * transposeInverse₃ (up m.le_succ ((rat γ.out : G k m) * a'))) * b₁ (rat γ.out) := by
    simp only [rs, du, mul_inv_cancel_right]
  rw [h4, norm_mul, ← mul_assoc Cz]
  exact mul_le_mul_of_nonneg_right h3 (norm_nonneg (b₁ (rat γ.out)))

end GeneralLinearForms.Proofs₂.SecondSeriesSummability
