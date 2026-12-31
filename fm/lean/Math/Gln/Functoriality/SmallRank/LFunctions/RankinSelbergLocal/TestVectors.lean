import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.SphericalWhittaker
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Gln.Functoriality.SmallRank.Statements.LocalCoefficients.Defs
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.UnramifiedPrincipalSeries
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalTestVectors
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL LocalHarmonicAnalysis.WeilRepresentationPresentation
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding ext GG WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open Polynomial
variable {F : Type} [Field F] [NumberField F] {n m j : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)} {W : GLv (Fin n) v → ℂ} {W' : GLv (Fin m) v → ℂ}
  {χ : AddChar (Fv F v) Circle}
theorem exists_testVector_lowerRank_of_whittakerType (S : IsIrreducibleGeneric₂ ρ ψ) (S' : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ' ψ⁻¹) (hj : m + j < n) (hc : Continuous χ) (h1 : χ ≠ 1) (h' : W' ∈ Wh ρ' ψ⁻¹)
    (e' : W' 1 = 1) : ∃ W ∈ Wh ρ ψ, One (fJ χ j W W') := by
  obtain ⟨Λ, T0⟩ := id S
  have T := WhittakerTypeLFactors.whittakerTypeFunctional_of_mirabolic T0
  obtain ⟨Λ', T'⟩ := id S'
  obtain ⟨y', rfl⟩ := T'.wh.1 h'
  have hm : m < n := by omega
  obtain ⟨R, -, hR, -⟩ := WhittakerTypeLFactors.ex_R T T'
  obtain ⟨y0, G, -⟩ := WhittakerTypeLFactors.res_all T T' (y1' := y') (by simpa [Wf] using e') (k := m) (fun j _ _ => hR j) hm le_rfl
  simp only [emb_self] at G
  obtain ⟨a, o⟩ := one_of (WhittakerTypeLFactors.convergent_f0 T T' hm (y0, y')) G
  obtain ⟨W, b, c⟩ := S.conv hj (smul_mem_whittakerModel (T0.wh.2 ⟨y0, rfl⟩) (a * ((selfDualVolume₂ χ ^ (j * m) : ℝ) : ℂ)⁻¹))
  refine ⟨W, b, ?_⟩
  convert o using 2 with g
  have := Ja.selfDualVolume_pow_ne_zero hc h1 (j * m)
  simp only [fJ, c, f0, Pi.smul_apply, smul_eq_mul]; field_simp
theorem exists_testVector_equalRank_of_whittakerType {ρ' : Rp (GLv (Fin n) v)} {W'} (hn : 0 < n) (S : IsIrreducibleGeneric₂ ρ ψ) (S' : WhittakerTypeLFactors.HasWhittakerTypeFunctional ρ' ψ⁻¹) (h' : W' ∈ Wh ρ' ψ⁻¹)
    (e' : W' 1 = 1) : ∃ W ∈ Wh ρ ψ, ∃ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v, One fun g => W g * W' g * Φ (eA n _ ᵥ* g.val) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Λ, T0⟩ := S
  have T := WhittakerTypeLFactors.whittakerTypeFunctional_of_mirabolic T0
  obtain ⟨Λ', T'⟩ := S'
  obtain ⟨y', rfl⟩ := T'.wh.1 h'
  obtain ⟨R, -, hR, -⟩ := WhittakerTypeLFactors.ex_R T T'
  have R0 := WhittakerTypeLFactors.res_all T T' (y1' := y') (by simpa [Wf] using e') (k := n) (fun j _ _ => hR j) (Nat.lt_succ_self n) (Nat.le_succ n)
  obtain ⟨y0, φ0, G, -⟩ := WhittakerTypeLFactors.res_top T.s T'.s T.w T'.w (hR _) R0
  obtain ⟨a, o⟩ := one_of (WhittakerTypeLFactors.convergent_fE T T' (y0, y', φ0)) G
  refine ⟨_, smul_mem_whittakerModel (T0.wh.2 ⟨y0, rfl⟩) a, _, φ0.2, ?_⟩
  convert o using 2 with g
  simp only [MirabolicRankinSelberg.fE, Pi.smul_apply, smul_eq_mul, mul_assoc]
section tw
open Ld
theorem sgn_tw {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)) (a : ℂ) : centralCharacterNegOne (ρ.tw a) = centralCharacterNegOne ρ := by
  have e : (ρ.tw a).π (Matrix.GeneralLinearGroup.scalar ι (-1)) = ρ.π (Matrix.GeneralLinearGroup.scalar ι (-1)) := by
    show (‖(Matrix.GeneralLinearGroup.scalar ι (-1 : (Fv F v)ˣ)).val.det‖ : ℂ) ^ a • ρ.π _ = _
    have : ‖(Matrix.GeneralLinearGroup.scalar ι (-1 : (Fv F v)ˣ)).val.det‖ = 1 := by
      simp [Matrix.GeneralLinearGroup.scalar, det_neg]
    rw [this]; simp
  simp only [centralCharacterNegOne, e]
  rfl
theorem tilde_detTwist (a : ℂ) (W : GLv (Fin m) v → ℂ) : tilde (tf a W) = tf (-a) (tilde W) := funext fun g => by
  rw [tilde_eq, tf, tf, tilde_eq]
  exact congrArg (· * W _) (RankinSelbergGammaFactors.X.nd_Jn_mul_invT a g)
theorem localZetaIntegral_detTwist (j : ℕ) (b) (W : GLv (Fin n) v → ℂ) (W' : GLv (Fin m) v → ℂ) :
    PsiJ χ j W (tf b W') = fun s => PsiJ χ j W W' (s + b) := funext fun s =>
  congrArg intN (funext fun h => by
    simp only [tf]
    rw [show s + b - ((n : ℂ) - m) / 2 = b + (s - ((n : ℂ) - m) / 2) by ring, Complex.cpow_add _ _ (SymplecticTransfer.E2.norm_det_ne_zero_complex h)]; ring)
theorem sh_sh (c d : ℂ) (P : ℂ[X]) : sh v c (sh v d P) = sh v (c + d) P := by
  have q := q0 (v := v)
  simp only [sh, Polynomial.comp_assoc]
  congr 1
  simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]
  rw [neg_add, Complex.cpow_add _ _ q, mul_comm ((qv v : ℂ) ^ (-c))]
theorem sh_zero (P : ℂ[X]) : sh v 0 P = P := by simp [sh]
theorem sh_cancel (a : ℂ) (P : ℂ[X]) : sh v (-a) (sh v a P) = P := by rw [sh_sh, neg_add_cancel, sh_zero]
theorem le_tw (hm : m < n) (a : ℂ) {P Pd ε} (L : LEpsilonFactorsOfLt ρ ρ' ψ P Pd ε) :
    LEpsilonFactorsOfLt ρ (ρ'.tw a) ψ (sh v a P) (sh v (-a) Pd) (fun s => ε (s + a)) := by
  refine ⟨lFactorGenerator_shift a (Set.ext fun Ψ => ?_) L.1, lFactorGenerator_shift (-a) (Set.ext fun Ψ => ?_) L.2.1, fun W hW W'' hW'' e e' q q' s => ?_⟩
  · constructor
    · rintro ⟨W, hW, _, h', rfl⟩
      rw [whittakerModel_twist] at h'
      obtain ⟨W', h', rfl⟩ := h'
      exact ⟨_, ⟨W, hW, W', h', rfl⟩, (localZetaIntegral_detTwist 0 a W W').symm⟩
    · rintro ⟨_, ⟨W, hW, W', h', rfl⟩, rfl⟩
      exact ⟨W, hW, _, by rw [whittakerModel_twist]; exact ⟨W', h', rfl⟩, (localZetaIntegral_detTwist 0 a W W').symm⟩
  · constructor
    · rintro ⟨W, hW, _, h', rfl⟩
      rw [whittakerModel_twist] at h'
      obtain ⟨W', h', rfl⟩ := h'
      exact ⟨_, ⟨W, hW, W', h', rfl⟩, by rw [tilde_detTwist, localZetaIntegral_detTwist]⟩
    · rintro ⟨_, ⟨W, hW, W', h', rfl⟩, rfl⟩
      exact ⟨W, hW, _, by rw [whittakerModel_twist]; exact ⟨W', h', rfl⟩, by rw [tilde_detTwist, localZetaIntegral_detTwist]⟩
  · rw [whittakerModel_twist] at hW''
    obtain ⟨W', h', rfl⟩ := hW''
    have q1 : Quot v P (PsiJ ψ 0 W W') (fun s => e (s + -a)) := by
      have := quot_sh (-a) q
      rw [sh_cancel] at this
      simpa only [localZetaIntegral_detTwist, neg_add_cancel_right] using this
    have q2 : Quot v Pd (PsiJ ψ (n - m - 1) (rt (partialLongWeylElement₂ n m v) (tilde W)) (tilde W')) (fun s => e' (s + -(-a))) := by
      have := quot_sh a q'
      have t : sh v a (sh v (-a) Pd) = Pd := by rw [sh_sh, add_neg_cancel, sh_zero]
      rw [t] at this
      simpa only [tilde_detTwist, localZetaIntegral_detTwist, add_neg_cancel_right, neg_neg] using this
    have := L.2.2 W hW W' h' _ _ q1 q2 (s + a)
    simp only [add_neg_cancel_right, neg_neg] at this
    rw [show 1 - (s + a) + a = 1 - s by ring] at this
    rw [sgn_tw, this]
end tw
section fin
open LocalCoefficientsStatement.LocalCoefficientFormulas Ld
variable {P : ℂ[X]}
theorem l1_eval {q : ℝ} {g : ℂ → ℂ} (h : LocalFactorsTheory.IsLaurentPolynomialInPower q g) (P : ℂ[X]) : LocalFactorsTheory.IsLaurentPolynomialInPower q fun s => P.eval (g s) := by
  simp only [Polynomial.eval_eq_sum_range]
  exact l1_sum _ fun i => l1_mul (l1_const _) (l1_pow h i)
theorem q1 : 1 < (qv v : ℝ) := by exact_mod_cast (SymplecticTransfer.one_lt_residueCard₇ v)
theorem l1_X : LocalFactorsTheory.IsLaurentPolynomialInPower (qv v) (fun s : ℂ => (qv v : ℂ) ^ (-s)) := by
  have := l1_mono (q := qv v) q1 (-1)
  simpa using this
theorem l1_X' : LocalFactorsTheory.IsLaurentPolynomialInPower (qv v) (fun s : ℂ => (qv v : ℂ) ^ (-(1 - s))) := by
  have : (fun s : ℂ => (qv v : ℂ) ^ (-(1 - s))) = fun s : ℂ => (qv v : ℂ) ^ (-1 : ℂ) * (qv v : ℂ) ^ s := funext fun s => by
    rw [← Complex.cpow_add _ _ q0]; congr 1; ring
  rw [this]
  exact l1_mul (l1_const _) laurent_ofReal_cpow
theorem exists_halfPlane_eval_ne_zero {Pd : ℂ[X]} (h : Pd.eval 0 = 1) : ∃ x₁ : ℝ, ∀ s : ℂ, x₁ < s.re → evq v Pd s ≠ 0 := by
  have c : ContinuousAt (fun X => Pd.eval X) 0 := Pd.continuous.continuousAt
  have e : ∀ᶠ X in 𝓝 (0 : ℂ), Pd.eval X ≠ 0 := c.eventually_ne (by rw [h]; exact one_ne_zero)
  obtain ⟨δ, hδ, k⟩ := Metric.eventually_nhds_iff.1 e
  have qp : 0 < qv v := SymplecticTransfer.residueCard_pos₃ v
  refine ⟨-Real.logb (qv v) δ, fun s hs => k ?_⟩
  rw [dist_zero_right, Complex.norm_cpow_eq_rpow_re_of_pos qp, ← Real.rpow_logb qp q1.ne' hδ]
  simp only [Complex.neg_re]
  exact Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith)
theorem mono_l1 {η : ℂ → ℂ} (h : Ja.Mono v η) : LocalFactorsTheory.IsLaurentPolynomialInPower (qv v) fun s => η (1 - s) := by
  obtain ⟨c, f, -, e⟩ := h
  have : (fun s : ℂ => η (1 - s)) = fun s : ℂ => (c * (qv v : ℂ) ^ (-(f * 1 : ℂ))) * (qv v : ℂ) ^ ((f : ℂ) * s) := funext fun s => by
    rw [e, mul_assoc, ← Complex.cpow_add _ _ q0]; congr 2; ring
  rw [this]
  exact l1_mul (l1_const _) (l1_mono q1 f)
theorem core {P Pd Q1 Q2 D1 D2 : ℂ[X]} {ε η1 η2 Ψ e' : ℂ → ℂ} (hPd : Pd.eval 0 = 1)
    (G : ∀ s, ε s * evq v P s * (evq v D1 (1 - s) * evq v D2 (1 - s)) =
      ((η1 s * evq v Q1 s) * (η2 s * evq v Q2 s)) * evq v Pd (1 - s))
    (hq : Quot v Pd Ψ e') (he : ∀ s, e' (1 - s) = ε s * evq v P s) (m1 : Ja.Mono v η1) (m2 : Ja.Mono v η2) :
    ∃ e'', Quot v (D1 * D2) Ψ e'' ∧ ∀ s, e'' (1 - s) = (η1 s * η2 s) * (Q1 * Q2).eval (MirabolicRankinSelberg.Xs v s) := by
  refine ⟨fun s => (η1 (1 - s) * η2 (1 - s)) * (Q1 * Q2).eval ((qv v : ℂ) ^ (-(1 - s))), ⟨l1_mul (l1_mul (mono_l1 m1) (mono_l1 m2)) (l1_eval l1_X' _), ?_⟩,
    fun s => by simp [MirabolicRankinSelberg.Xs]⟩
  obtain ⟨x₀, k⟩ := hq.2
  obtain ⟨x₁, k'⟩ := exists_halfPlane_eval_ne_zero (v := v) hPd
  refine ⟨max x₀ x₁, fun s hs => ?_⟩
  have a := G (1 - s)
  have b := he (1 - s)
  simp only [sub_sub_cancel] at a b
  have c := k s (lt_of_le_of_lt (le_max_left _ _) hs)
  refine mul_right_cancel₀ (k' s (lt_of_le_of_lt (le_max_right _ _) hs)) ?_
  rw [c] at b
  simp only [evq, eval_mul] at a b ⊢
  linear_combination (-1 : ℂ) * a + (-(D1.eval ((qv v : ℂ) ^ (-s)) * D2.eval ((qv v : ℂ) ^ (-s)))) * b
theorem quot_one {e : ℂ → ℂ} (h : Quot v P (fun _ => 1) e) (s) : e s = evq v P s := by
  obtain ⟨a, x, k⟩ := h
  exact l1_ext q1 a (l1_eval l1_X _) (x := x) (fun s hs => by simpa [evq] using k s hs) s
end fin
end RankinSelbergTheory.LocalTestVectors
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalTestVectors
open SymplecticTransfer AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open Polynomial Ld
section gen
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : Pl K} {w : Pl L} {c : Fv K v ≃+* Fv L w}
  {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem eqv_of_rIso {χ : AddChar (Fv K v) Circle} {ρ ρ' : Rp (GLv (Fin n) v)} (h : IsIsomorphicRep ρ ρ') : Eqv χ ρ ρ' := by
  refine ⟨(whittakerModel_subset_of_iso₂ (Lc.RIso.symm h)).antisymm (whittakerModel_subset_of_iso₂ h), (whittakerModel_subset_of_iso₂ (Lc.RIso.symm h)).antisymm (whittakerModel_subset_of_iso₂ h), ?_⟩
  obtain ⟨e, he⟩ := h
  have : ∀ z : ℂ, ρ.π (GeneralLinearGroup.scalar _ (-1)) = z • 1 ↔ ρ'.π (GeneralLinearGroup.scalar _ (-1)) = z • 1 := fun z =>
    ⟨fun k => LinearMap.ext fun y => by
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [← he, k]; simp,
     fun k => LinearMap.ext fun y => e.injective (by rw [he, k]; simp)⟩
  simp only [centralCharacterNegOne, this]
theorem pull_ind (t : IsNormPreservingLocalIso c) (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) w)) :
    IsIsomorphicRep (pull c (parabolicProduct β π)) (parabolicProduct β fun i => pull c (π i)) := by
  have k : ∀ f ∈ ParabolicInducedSpace β (fun i => pull c (π i)) 0, f ∘ gm c.symm ∈ ParabolicInducedSpace β π 0 := fun f hf => by
    have := Lc.mem_I.1 (t.symm.ind hf)
    refine Lc.mem_I.2 ⟨this.1, fun l p g e => (this.2 l p g e).trans ?_⟩
    refine congrArg (fun A => (_ • PiTensorProduct.map A) _) (funext fun i => congrArg (π i).π (gm_gm _))
  refine ⟨{ toFun := fun f => ⟨f.1 ∘ gm c, t.ind f.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            invFun := fun f => ⟨f.1 ∘ gm c.symm, k f.1 f.2⟩
            left_inv := fun f => Subtype.ext (funext fun g => congrArg f.1 (gm_gm g))
            right_inv := fun f => Subtype.ext (funext fun g => congrArg f.1 (gm_gm (c := c.symm) g)) },
    fun g f => Subtype.ext (funext fun u => ?_)⟩
  show f.1 (gm c u * gm c g) = f.1 (gm c (u * g))
  rw [map_mul]
theorem fin_pull (ρ : Rp (GLv ι w)) : IsIsomorphicRep (reindexToFin (pull c ρ)) (pull c (reindexToFin ρ)) :=
  ⟨.refl _ _, fun g y => by
    show ρ.π _ y = ρ.π _ y
    congr 2⟩
end gen
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n m : ℕ} {ψ : AddChar (Fv F v) Circle}
theorem gamma_factor_multiplicative {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {ρ : Rp (GLv (Fin m) v)} {P Pd ε Q Qd η}
    (hn : 0 < n) (hm : 0 < m) (hc : Continuous ψ) (h1 : ψ ≠ 1) (hπ : ∀ i, (π i).Good ∧ Generic (reindexToFin (π i)) ψ)
    (g : ρ.Good) (w : Generic ρ ψ) (L : HasPairLAndEpsilonFactors ρ (parabolicProduct β π) ψ P Pd ε) (L' : ∀ i, HasPairLAndEpsilonFactors ρ (reindexToFin (π i)) ψ (Q i) (Qd i) (η i)) :
    GamMul v P Pd ε Q Qd η := by
  obtain ⟨x, c, t⟩ := ex_pt v
  have G : WeilDeligneTheory.GoodPsi x (pψ c ψ) := psi_pull t hc h1
  have A := (LocalHarmonicAnalysis.j31 x n m β (fun i => pull c (π i)) (pull c ρ) (pψ c ψ) P Pd ε Q Qd η hn hm G
    (fun i => ⟨t.good (hπ i).1, (gen_iso (Lc.RIso.symm (fin_pull (π i))) (gen_pull (hπ i).2))⟩) (t.good g) (gen_pull w)).2
    ((Eqv.le Eqv.rfl (eqv_of_rIso (Lc.RIso.symm (pull_ind t β π)))).1 (t.le L))
    (fun i => (Eqv.le Eqv.rfl (eqv_of_rIso (fin_pull (π i)))).1 (t.le (L' i)))
  simpa only [GamMul, evq, t.q] using A
end RankinSelbergTheory.LocalTestVectors
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalTestVectors
open SymplecticTransfer AutomorphicRepresentationsGL RankinSelbergTheory.GlobalIntegralRelations
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne)
open Polynomial Ld
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ} {ψ : AddChar (Fv K v) Circle}
theorem sgn_ind {β : Blocks n} {σ : ∀ i, Rp (GLv (β.B i) v)} (g : ∀ i, (σ i).Good) {c : Fin β.r → ℂ}
    (hc : ∀ i, (σ i).π (GeneralLinearGroup.scalar _ (-1)) = c i • 1) : centralCharacterNegOne (parabolicProduct β σ) = ∏ i, c i := by
  have : Nontrivial (parabolicProduct β σ).Y := Submodule.nontrivial_iff_ne_bot.2 (Lc.ind_ne g)
  refine sgn_eq (LinearMap.ext fun f => Subtype.ext (funext fun x => ?_))
  have := (Lc.mem_I.1 f.2).2 (fun i => GeneralLinearGroup.scalar _ (-1)) (GeneralLinearGroup.scalar _ (-1)) x
    ⟨fun a b h => by simp [show a ≠ b by rintro rfl; exact lt_irrefl _ h],
      fun i a b => by simp [diagonal_apply, Subtype.ext_iff]⟩
  show f.1 (x * _) = (∏ i, c i) • f.1 x
  rw [← GeneralLinearGroup.scalar_commute, this, Lc.act, show (fun i => (σ i).π (GeneralLinearGroup.scalar _ (-1))) =
    fun i => c i • (1 : Module.End ℂ (σ i).Y) from funext hc, Lc.map_smul', PiTensorProduct.map_one]
  simp
theorem sig_sc (χ : Cusp K (Fin 1)) (u : Fin 2 → ℂ) (v : Pl K) (i) :
    (sig χ u v i).π (GeneralLinearGroup.scalar _ (-1)) = (χ.loc v).π (GeneralLinearGroup.scalar _ (-1)) := by
  have e : Lc.rx (v := v) (Fintype.equivFinOfCardEq (Lc.card_borel i)) (GeneralLinearGroup.scalar _ (-1)) =
      GeneralLinearGroup.scalar _ (-1) := Units.ext (Matrix.ext fun a b => by
    simp [Lc.reindexGL_val₅, diagonal_apply])
  show ((χ.loc v).tw (u i)).π (Lc.rx _ _) = _
  rw [e]
  show (‖(GeneralLinearGroup.scalar (Fin 1) (-1 : (Fv K v)ˣ)).val.det‖ : ℂ) ^ (u i) • (χ.loc v).π _ = _
  simp
theorem le_fin {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : Rp (GLv (Fin n) v)} (h : Fintype.card ι = 1) (e : ι ≃ Fin 1)
    (σ : Rp (GLv (Fin 1) v)) {P Pd ε} (L : HasPairLAndEpsilonFactors ρ σ ψ P Pd ε) : HasPairLAndEpsilonFactors ρ (reindexToFin (reidx e σ)) ψ P Pd ε := by
  have key : ∀ (d : ℕ) (hd : d = 1) (f : Fin d ≃ ι), HasPairLAndEpsilonFactors ρ (reidx f (reidx e σ)) ψ P Pd ε := by
    rintro d rfl f
    have b : Eqv ψ (reidx f (reidx e σ)) σ := eqv_of_rIso ⟨LinearEquiv.refl ℂ σ.Y, fun g y => by
      show σ.π _ y = σ.π g y
      congr 2
      exact Units.ext (Matrix.ext fun a b => by
        show g.val (f.symm (e.symm a)) (f.symm (e.symm b)) = g.val a b
        rw [Subsingleton.elim (f.symm (e.symm a)) a, Subsingleton.elim (f.symm (e.symm b)) b])⟩
    exact (Eqv.le Eqv.rfl b).1 L
  exact key _ h _
theorem setup (F : FacEx) {N : ℕ} (hN : 1 < N) (ρ : Cusp K (Fin N)) (χ : Cusp K (Fin 1)) (u₁ u₂ : ℂ) (v : Pl K)
    {P₁ Pd₁ : ℂ[X]} {ε₁ : ℂ → ℂ} (uρ : ρ.Unitary) (uχ : χ.Unitary) (L₁ : HasPairLAndEpsilonFactors (ρ.loc v) (χ.loc v) (psi v) P₁ Pd₁ ε₁) :
    IsIrreducibleGeneric₂ (ρ.loc v) (psi v) ∧ LocalHarmonicAnalysis.WhittakerTypeLFactors.HasWhittakerTypeFunctional (Ich χ u₁ u₂ v) (psi v)⁻¹ ∧ centralCharacterNegOne (Ich χ u₁ u₂ v) = 1 ∧
    LocalHarmonicAnalysis.Ja.Mono v (fun s => ε₁ (s + u₁)) ∧ LocalHarmonicAnalysis.Ja.Mono v (fun s => ε₁ (s + u₂)) ∧
    ∃ P Pd ε, HasPairLAndEpsilonFactors (ρ.loc v) (Ich χ u₁ u₂ v) (psi v) P Pd ε ∧ Pd.eval 0 = 1 ∧
      ∀ s, ε s * evq v P s * (evq v (sh v (-u₁) Pd₁) (1 - s) * evq v (sh v (-u₂) Pd₁) (1 - s)) =
        ((ε₁ (s + u₁) * evq v (sh v u₁ P₁) s) * (ε₁ (s + u₂) * evq v (sh v u₂ P₁) s)) * evq v Pd (1 - s) := by
  have hc := psi_cont v
  have h1 := psi_ne v
  have e1 : ψb true v = psi v := by simp [ψb]
  obtain ⟨g, -, w⟩ := (F K N ρ true (by omega) uρ).1 v
  obtain ⟨g2, -, w2⟩ := (F K 1 χ true one_pos uχ).1 v
  rw [e1] at w w2
  let U : Fin 2 → ℂ := ![u₁, u₂]
  have gp : ∀ i, (sig χ U v i).Good := fun i => Lc.good_reidx _ (BaseChangeAndInduction.S1.good_tw' g2 _)
  have wp : ∀ i, Generic (reindexToFin (sig χ U v i)) (psi v) := fun i => by
    have : Unique ((borel 2).B i) := (Fintype.equivFinOfCardEq (Lc.card_borel i)).unique
    exact BaseChangeAndInduction.S1.gen_one (gp i) hc h1
  have wt : LocalHarmonicAnalysis.WhittakerTypeLFactors.HasWhittakerTypeFunctional (parabolicProduct (borel 2) (sig χ U v)) (psi v) := LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_ind hc h1 gp wp
  have W0 := LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good hc h1 g w
  have L₂ : LEpsilonFactorsOfLt (ρ.loc v) (χ.loc v) (psi v) P₁ Pd₁ ε₁ := by
    rcases L₁ with ⟨_, L⟩ | ⟨l, _⟩ | ⟨h, _⟩
    · exact L
    · omega
    · omega
  have lp : ∀ i : Fin (borel 2).r, HasPairLAndEpsilonFactors (ρ.loc v) (reindexToFin (sig χ U v i)) (psi v) (sh v (U i) P₁) (sh v (-U i) Pd₁) (fun s => ε₁ (s + U i)) :=
    fun i => le_fin (Lc.card_borel i) _ _ (.inl ⟨hN, le_tw hN (U i) L₂⟩)
  have mo : ∀ i : Fin (borel 2).r, LocalHarmonicAnalysis.Ja.Mono v (fun s => ε₁ (s + U i)) := fun i =>
    LocalHarmonicAnalysis.Ja.mono_LE g (Lc.good_reidx _ (gp i)) hc h1 w (wp i) (lp i)
  obtain ⟨c₀, hc₀⟩ := ex_cc g2 (-1)
  have sq : c₀ * c₀ = 1 := by
    have := g2.2.1
    have k : (χ.loc v).π (GeneralLinearGroup.scalar _ (-1)) * (χ.loc v).π (GeneralLinearGroup.scalar _ (-1)) = 1 := by
      rw [← map_mul, ← map_mul]; simp
    rw [hc₀] at k
    refine smul_left_injective ℂ (one_ne_zero (α := Module.End ℂ (χ.loc v).Y)) ?_
    simpa [smul_smul] using k
  obtain ⟨P, Pd, ε, L⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.exists_LE (by omega) two_pos W0 wt
  have M := gamma_factor_multiplicative two_pos (by omega) hc h1 (fun i => ⟨gp i, wp i⟩) g w L lp
  refine ⟨isIrreducibleGeneric_of_generic g hc h1 w, wt.flip, ?_, mo (show Fin 2 from 0), mo (show Fin 2 from 1), P, Pd, ε, L, (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one L).2, fun s => ?_⟩
  · refine (sgn_ind gp (c := fun _ => c₀) fun i => (sig_sc χ U v i).trans hc₀).trans ?_
    show (∏ i : Fin 2, c₀) = 1
    rw [Fin.prod_univ_two]; exact sq
  · have := M s
    change ε s * evq v P s * ∏ i : Fin 2, evq v (sh v (-U i) Pd₁) (1 - s) =
      (∏ i : Fin 2, (ε₁ (s + U i)) * evq v (sh v (U i) P₁) s) * evq v Pd (1 - s) at this
    rw [Fin.prod_univ_two, Fin.prod_univ_two] at this
    exact this
theorem locP (F : FacEx) : InducedLocalFunctionalEquation := fun K _ _ N ρ χ u₁ u₂ v P₁ Pd₁ ε₁ W' hN uρ uχ hu L₁ hW' e1 => by
  obtain ⟨S, S', sg, m1, m2, P, Pd, ε, L, hPd, G⟩ := setup F (by omega) ρ χ u₁ u₂ v uρ uχ L₁
  have L₂ : LEpsilonFactorsOfLt (ρ.loc v) (Ich χ u₁ u₂ v) (psi v) P Pd ε := by
    rcases L with ⟨_, L⟩ | ⟨l, _⟩ | ⟨h, _⟩
    · exact L
    · omega
    · omega
  obtain ⟨W, hW, o⟩ := exists_testVector_lowerRank_of_whittakerType (j := 0) S S' (by omega) (psi_cont v) (psi_ne v) hW' e1
  have one : ∀ s, PsiJ (psi v) 0 W W' s = 1 := fun s => (congrFun psiJ_eq_zeta_integrand s).trans (o.zt _ s).2
  refine ⟨W, hW, one, ?_⟩
  obtain ⟨e, e', q, q', fe⟩ := feJ S (by omega) L₂ hW hW'
  rw [funext one] at q
  refine core hPd G q' (fun s => ?_) m1 m2
  rw [fe, sg, one_pow, one_mul, quot_one q]
theorem localTestVectorGLTwoGLTwo_of_facEx (F : FacEx) : LocalTestVectorGLTwoGLTwo := fun K _ _ ρ χ u₁ u₂ v P₁ Pd₁ ε₁ W' uρ uχ hu L₁ hW' e1 => by
  obtain ⟨S, S', sg, m1, m2, P, Pd, ε, L, hPd, G⟩ := setup F one_lt_two ρ χ u₁ u₂ v uρ uχ L₁
  have L₂ : LEpsilonFactorsOfEq (ρ.loc v) (Ich χ u₁ u₂ v) (psi v) P Pd ε := by
    rcases L with ⟨l, _⟩ | ⟨l, _⟩ | ⟨h, L⟩
    · omega
    · omega
    · exact L
  obtain ⟨W, hW, Φ, hΦ, o⟩ := exists_testVector_equalRank_of_whittakerType two_pos S S' hW' e1
  have one : ∀ s, PsiE W W' Φ s = 1 := fun s => (congrFun psiE_eq_zeta s).trans (o.zt _ s).2
  refine ⟨W, hW, Φ, hΦ, one, ?_⟩
  obtain ⟨e, e', q, q', fe⟩ := functional_equation_equal_rank (psi_cont v) (psi_ne v) L₂ hW hW' hΦ
  rw [funext one] at q
  refine core hPd G q' (fun s => ?_) m1 m2
  rw [fe, sg, one_pow, one_mul, quot_one q]
end RankinSelbergTheory.LocalTestVectors
end
end
