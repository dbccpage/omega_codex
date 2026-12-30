import Gln.AutomorphicForms.GeneralLinear.AdditiveExponents.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.EulerProductExponential
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part02
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.GlobalFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TotalAdditiveExponents
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation GeneralLinearForms.AdditiveExponents
open GeneralLinearForms.Proofs₂.EulerProductExponential (T T_summable locSum locExp small_lt hasProd_cexp E_eq)
open GeneralLinearForms.Proofs₂.ParameterGodementJacquet (id_right id_left)

theorem ex_euler {k : Type} [Field k] [NumberField k] (hq : ∀ v : Pl k, 2 ≤ q v) {S : Finset (Pl k)} {n : ℕ} {γ : Sys k} (hγ : Small S n γ) : ∃ L, IsEuler S (fun v => eulerFactorPolynomial (γ v)) L := by
  have hsum := GeneralLinearForms.Proofs₂.PlaceNormsSecond.main k
  refine ⟨fun s => Complex.exp (∑' p : PlaceExponentPair k, T S γ p s), fun s hs => ?_⟩
  let g : Pl k → ℂ := fun v => if v ∈ S then 0 else -((γ v).map fun z => Complex.log (1 - z * qs v s)).sum
  have exists_place_above₆ : ∀ v, HasSum (fun j : ℕ+ => T S γ (v, j) s) (g v) := by
    intro v
    by_cases hv : v ∈ S
    · simp only [g, T, hv, if_true]; exact hasSum_zero
    · simp only [g, hv, if_false]
      convert locSum (γ v) (qs v s) (small_lt hq hγ hv hs) using 1
      funext j; simp only [T, hv, if_false, ps, one_mul, E_eq hq]
  have hG := (T_summable hq hsum hγ hs).hasSum.prod_fiberwise exists_place_above₆
  have hP := hasProd_cexp hG
  have hP2 := (Function.Injective.hasProd_iff (f := fun v => Complex.exp (g v))
    (g := (Subtype.val : {v // v ∉ S} → Pl k)) Subtype.val_injective ?_).2 hP
  · convert hP2 using 1
    funext v
    simp only [Function.comp, g, if_neg v.2]
    exact (locExp _ _ (small_lt hq hγ v.2 hs)).symm
  · intro x hx
    have hxS : x ∈ S := by
      by_contra h; exact hx ⟨⟨x, h⟩, rfl⟩
    simp [g, hxS]

theorem core (hdv : GammaFactorIdentityDeterminesExponents) (heb : ArchimedeanWhittakerIntegrals.GammaFactorsEntireGaussianDecay) (R T : Multiset CharacterEntry) (Λ z P P' : ℂ → ℂ) (C B : ℂ) (σ : ℝ) (dΛ : Differentiable ℂ Λ) (dP : Differentiable ℂ P)
    (hz : IsFiniteExponentialSum z) (hC : C ≠ 0) (fe : ∀ s, P s * GaussianGammaProductRight ℝ R s = C * exp (B * s) * P' (1 - s) * GaussianGammaProductLeft ℝ R s)
    (h : ∀ s : ℂ, σ < s.re → Λ s = P s ∧ Λ (1 - s) * GaussianGammaProductRight ℝ T (1 - s) = GaussianGammaProductLeft ℝ T (1 - s) * z s * P' s ∧ P' s ≠ 0) :
    R.map Prod.snd = T.map Prod.snd := by
  have e : Λ = P := id_right dΛ dP σ fun s hs => (h s hs).1
  obtain ⟨N, c, d, hzz⟩ := hz
  have dz : Differentiable ℂ z := by
    have : z = fun s => ∑ j, c j * exp (d j * s) := funext hzz
    rw [this]; fun_prop
  have r1 := (heb ℝ R).1
  have r2 := (heb ℝ R).2.1
  have t1 := (heb ℝ T).1
  have t2 := (heb ℝ T).2.1
  have key : (fun w => GaussianGammaProductRight ℝ R w * GaussianGammaProductLeft ℝ T w * z (1 - w)) = fun w => C * exp (B * w) * (GaussianGammaProductLeft ℝ R w * GaussianGammaProductRight ℝ T w) := by
    refine id_left ((r2.mul t1).mul (dz.comp (by fun_prop))) ?_ (1 - σ) fun w hw => ?_
    · have x1 : Differentiable ℂ fun s : ℂ => C * exp (B * s) := by fun_prop
      exact x1.mul (r1.mul t2)
    · obtain ⟨-, h2, h3⟩ := h (1 - w) (by simp only [sub_re, one_re]; linarith)
      rw [sub_sub_cancel, e] at h2
      have f := fe w
      apply mul_left_cancel₀ h3
      linear_combination (-(GaussianGammaProductRight ℝ R w)) * h2 + GaussianGammaProductRight ℝ T w * f
  refine hdv R T (fun s => z s / C) B ⟨N, fun j => c j / C, d, fun s => ?_⟩ fun s => ?_
  · show z s / C = _
    rw [hzz, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  · have := congrFun key s
    have this : GaussianGammaProductRight ℝ R s * GaussianGammaProductLeft ℝ T s * z (1 - s) = C * exp (B * s) * (GaussianGammaProductLeft ℝ R s * GaussianGammaProductRight ℝ T s) := this
    show GaussianGammaProductRight ℝ R s * GaussianGammaProductLeft ℝ T s * (z (1 - s) / C) = _
    calc GaussianGammaProductRight ℝ R s * GaussianGammaProductLeft ℝ T s * (z (1 - s) / C) = (GaussianGammaProductRight ℝ R s * GaussianGammaProductLeft ℝ T s * z (1 - s)) / C := by ring
      _ = _ := by rw [this]; field_simp

theorem map_snd_tenE_eq_bind (X Y : Multiset CharacterEntry) : (ArchimedeanWhittaker.entrySums X Y).map Prod.snd = (X.map Prod.snd).bind fun z => (Y.map Prod.snd).map (z + ·) := by
  induction X using Multiset.induction_on with
  | empty => simp [ArchimedeanWhittaker.entrySums]
  | cons x X ih =>
    simp only [ArchimedeanWhittaker.entrySums] at ih ⊢
    rw [Multiset.cons_product, Multiset.map_add, Multiset.map_add, ih, Multiset.map_cons, Multiset.cons_bind]
    simp [Multiset.map_map, Function.comp]

theorem tensor_add_left₂ (a a' b : Multiset ℂ) : ten (a + a') b = ten a b + ten a' b := Multiset.add_bind _ _ _
theorem tensor_replicate_one (p : ℕ) (b : Multiset ℂ) : ten (Multiset.replicate p 1) b = p • b := by
  induction p with
  | zero => simp [ten]
  | succ p ih => simp only [ten] at ih ⊢; rw [Multiset.replicate_succ, Multiset.cons_bind, ih, succ_nsmul']; simp
theorem tensor_map_mul_right (a b : Multiset ℂ) (d : ℂ) : ten a (b.map (· * d)) = (ten a b).map (· * d) := by
  simp [ten, Multiset.map_bind, Multiset.map_map, Function.comp, mul_assoc]
theorem bind_rep (p : ℕ) (A B : Multiset ℂ) : (A + Multiset.replicate p 0).bind (fun z => B.map (z + ·)) = (A.bind fun z => B.map (z + ·)) + p • B := by
  rw [Multiset.add_bind]; congr 1
  induction p with
  | zero => simp
  | succ p ih => rw [Multiset.replicate_succ, Multiset.cons_bind, ih, succ_nsmul']; simp

end GeneralLinearForms.Proofs₂.TotalAdditiveExponents
