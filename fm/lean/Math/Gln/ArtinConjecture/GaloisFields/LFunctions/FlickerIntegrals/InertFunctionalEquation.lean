import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.QuadraticDescent
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.InertObjects
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.SmallerGroupIntegrals
open NumberField IsDedekindDomain Matrix Filter Topology Polynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.a5_l5
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.MirabolicRankinSelberg ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem fm (Q : QL G) : MatrixMapProperties (eF Q) :=
  ⟨fun _ μ => kap_t Q μ, fun _ g hg => kap_K Q hg, fun _ u hu => kap_uni Q hu, fun _ u => by rw [kap_val, superdiagonalSum_map₃]⟩

theorem clear {v : Pl F} {P : ℂ[X]} {Ψ e : ℂ → ℂ} (P0 : P ≠ 0) (h : AutomorphicRepresentationsGL.Quot v P Ψ e) :
    ∃ (p : ℂ[X]) (N : ℕ), P * X ^ N ≠ 0 ∧ (∀ s, e s * Xs v s ^ N = p.eval (Xs v s)) ∧
      ∀ᶠ s in lR, Ψ s * (P * X ^ N).eval (Xs v s) = p.eval (Xs v s) := by
  obtain ⟨⟨p, N, hp⟩, he⟩ := quot_iff.1 h
  refine ⟨p, N, mul_ne_zero P0 (pow_ne_zero _ X_ne_zero), hp, he.mono fun s e => ?_⟩
  rw [← hp s, e, eval_mul, eval_pow, eval_X, mul_assoc]

theorem gam_holds (Q : QL G) {r' : ℕ} (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (hg : σ'.Generic) :
    ∃ pa pb, GamFlat G Q σ' pa pb := by
  obtain ⟨δ, hδ⟩ := exists_dec Q
  let ψ : AddChar (Fv k Q.w) Circle := Q.Dx.ψ⁻¹
  let ρ : Representation ℂ (GG (r' + 1) Q.w) σ'.V := σ'.π
  have hc : Continuous ψ := cont_inv Q.Dx.cont
  have h1 : ψ ≠ 1 := inv_ne_one.2 Q.Dx.ne
  obtain ⟨_, ⟨Λ, a0, hΛ, rfl⟩, hne⟩ := hg ψ hc h1
  have wl : ∀ l : σ'.V →ₗ[ℂ] ℂ, (∀ u : Q.x.G (r' + 1), u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
      l (σ'.π u b) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * l b) → IsWhittakerFunctionalGL ρ ψ l := by
    intro l hl u hu y
    have := hl u ((unitriangular_iff_blockTriangular_diag_one u).1 hu).1 ((unitriangular_iff_blockTriangular_diag_one u).1 hu).2 y
    rw [superdiagonalSum_eq_sum₂]
    exact this
  have S : WhittakerFunctionalData ρ ψ Λ := ⟨hc, h1, ArtinGaloisProofs.JacquetAdmissibility.smooth' σ', ArtinGaloisProofs.JacquetAdmissibility.irred' σ', wl Λ hΛ, fun e => hne (by
    funext g; simp [e])⟩
  have H : IsQuadraticPairData (eF Q) δ ψ := ⟨Q.e.cont, hδ, fun a => by
    show (Q.Dx.ψ⁻¹) (Q.e.f a) = 1
    rw [AddChar.inv_apply, ← map_neg]
    exact Q.triv _⟩
  have H' : IsQuadraticPairData (eF Q) δ ψ⁻¹ := ⟨Q.e.cont, hδ, fun a => by
    show (Q.Dx.ψ⁻¹)⁻¹ (Q.e.f a) = 1
    rw [inv_inv]
    exact Q.triv _⟩
  obtain ⟨c, hy⟩ := exists_conductor (F := F) (v := Q.v) Q.Dy.ψ Q.Dy.cont Q.Dy.ne
  obtain ⟨P, Pd, GP, GPd, x0, a, an, ha, ε, hε⟩ := feQ hy H H' (fm Q) S
  have Pn : P ≠ 0 := fun e => by simpa [e] using GP.1
  have Pdn : Pd ≠ 0 := fun e => by simpa [e] using GPd.1
  obtain ⟨C1, hC1⟩ := exists_integral_eq_const_mul_integral Q (m := r' + 1) Q.Dy
  obtain ⟨C2, hC2⟩ := hat_const Q (m := r' + 1) Q.Dy hy
  obtain ⟨e0, q0⟩ := GP.2.1 _ ⟨x0, rfl⟩
  obtain ⟨e0', q0'⟩ := GPd.2.1 _ ⟨(x0.1, Cond.W hy x0.2), rfl⟩
  have he0 : e0 = fun s => a * P.eval (Xs Q.v s) :=
    La.ext (quot_iff.1 q0).1 ((isLaurentPolynomialIn_const a).mul (isLaurentPolynomialIn_eval P))
      (((quot_iff.1 q0).2.and ha).mono fun s h => by rw [h.1]; beta_reduce; rw [h.2])
  obtain ⟨p0, K, hp0⟩ := La.refl (quot_iff.1 q0').1
  obtain ⟨p1, L, hp1⟩ := La.refl (v := Q.v) (isLaurentPolynomialIn_eval (x := Xs Q.v) Pd)
  have p1n : p1 ≠ 0 := fun e => by
    obtain ⟨s, hs⟩ := (poly_ev (v := Q.v) Pdn).exists
    have := hp1 (1 - s)
    simp only [e, eval_zero, sub_sub_cancel, mul_eq_zero, hs, false_or] at this
    exact pow_ne_zero _ (residueCardNegPow_ne_zero _) this
  refine ⟨C C2 * p0 * X ^ L, C a * p1 * X ^ K,
    mul_ne_zero (mul_ne_zero (C_ne_zero.2 an) p1n) (pow_ne_zero _ X_ne_zero), fun W' hW' Fs hl hs => ?_⟩
  obtain ⟨l, b, hl', rfl⟩ := hW'
  obtain ⟨d, hd⟩ := whittaker_functional_unique S.c S.c1 S.s S.i S.w (wl l hl') S.ne
  let φ : SchwartzBruhatSpace (r' + 1) Q.v := ⟨Fs, hl, hs⟩
  let x : σ'.V × SchwartzBruhatSpace (r' + 1) Q.v := (d • b, φ)
  have hW : (fun g => l (σ'.π g b)) = Wf ρ Λ (d • b) := funext fun g => by simp [hd, Wf, ρ]
  rw [hW]
  have I1 : ∀ z, Q.flickerIntegral (Wf ρ Λ (d • b)) Fs z = C1 * QuotientZetaIntegral 0 (fQ (eF Q) ρ Λ x) z := fun z => by
    rw [QL.flickerIntegral, hC1]
    refine congrArg (C1 * AutomorphicRepresentationsGL.intN ·) (funext fun h => ?_)
    beta_reduce
    rw [show Q.up h.val = (kap (eF Q) h).val from rfl, LocalCorrespondence.LocalFunctionalEquation.ev_val, sub_zero, ← norm_det_cpow_half_eq Q h z,
      LocalCorrespondence.LocalFunctionalEquation.last_row_eq_vecMul]
    rfl
  have I2 : ∀ z, Q.dualFlickerIntegral (Wf ρ Λ (d • b)) Fs z =
      C1 * (C2 * QuotientZetaIntegral 0 (fQ (eF Q) (tρ ρ) (tΛ ρ Λ) (x.1, Cond.W hy x.2)) z) := fun z => by
    rw [QL.dualFlickerIntegral, QL.flickerIntegral, hC1]
    refine congrArg (C1 * ·) ?_
    rw [QuotientZetaIntegral, AutomorphicRepresentationsGL.intN, AutomorphicRepresentationsGL.intN, ← tsum_mul_left]
    refine tsum_congr fun μ => ?_
    rw [← mul_left_comm, ← MeasureTheory.integral_const_mul C2]
    refine congrArg _ (MeasureTheory.integral_congr_ae (.of_forall fun κ => ?_))
    beta_reduce
    rw [show LocalCorrespondence.hat Q.Dy Fs = _ from hC2 φ, LocalCorrespondence.LocalFunctionalEquation.tilde_eq, tilde_Wf]
    generalize tμ (r' + 1) Q.v μ * κ.1 = h
    rw [show Q.up h.val = (kap (eF Q) h).val from rfl, LocalCorrespondence.LocalFunctionalEquation.ev_val, sub_zero, ← norm_det_cpow_half_eq Q h z]
    simp only [fQ, x]
    rw [show h.val (Fin.last r') = eA (r' + 1) (Fv F Q.v) ᵥ* h.val from LocalCorrespondence.LocalFunctionalEquation.last_row_eq_vecMul (x := Q.y) h]
    exact (by intro A B D; ring : ∀ A B D : ℂ, A * (C2 * B) * D = C2 * (A * B * D)) _ _ _
  obtain ⟨e, q⟩ := GP.2.1 _ ⟨x, rfl⟩
  obtain ⟨e', q'⟩ := GPd.2.1 _ ⟨(x.1, Cond.W hy x.2), rfl⟩
  obtain ⟨p, N, n1, hp, hpe⟩ := clear Pn q
  obtain ⟨p', M, n2, hp', hpe'⟩ := clear Pdn q'
  have qq : (Q.y.q : ℂ) = ((qv Q.v : ℝ) : ℂ) := by simp [qv, LocalCorrespondence.LF.q]
  have X' : ∀ z : ℂ, (Q.y.q : ℂ) ^ (-z) = Xs Q.v z := fun z => by rw [qq]; rfl
  refine ⟨C C1 * p, P * X ^ N, C (C1 * C2) * p', Pd * X ^ M, n1, n2, ?_, ?_, fun z => ?_⟩
  · obtain ⟨c0, hc0⟩ := ev_lR.1 hpe
    exact ⟨c0, fun z hz => by rw [X', I1, mul_assoc, hc0 z hz, eval_mul, eval_C]⟩
  · obtain ⟨c0, hc0⟩ := ev_lR.1 hpe'
    exact ⟨c0, fun z hz => by rw [X', I2, mul_assoc, mul_assoc, hc0 z hz, eval_mul, eval_C]; ring⟩
  have cr : e' (1 - z) * e0 z = e0' (1 - z) * e z := by
    rw [hε x e e' q q' z, hε x0 e0 e0' q0 q0' z]; ring
  rw [he0] at cr
  beta_reduce at cr
  simp only [X', eval_mul, eval_C, eval_pow, eval_X, ← hp z, ← hp' (1 - z), ← hp0 z, ← hp1 z]
  linear_combination (C1 * C2 * Xs Q.v (1 - z) ^ M * Xs Q.v z ^ N * Pd.eval (Xs Q.v (1 - z)) *
    Xs Q.v z ^ L * Xs Q.v z ^ K) * cr

end ArtinGaloisProofs.a5_l5

namespace ArtinGalois.EllipticWhittakerLocal

theorem inertFunctionalEquation_holds {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] :
    L5 (F := F) (k := k) := fun _ G Q r' σ' hg => ArtinGaloisProofs.a5_l5.gam_holds Q σ' hg

end ArtinGalois.EllipticWhittakerLocal
