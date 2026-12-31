import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.HermitianDual
import Gln.Functoriality.Statements.RealGroups.StandardModules.SmallExponents
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.LanglandsLimit
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Duality
import Gln.Functoriality.Statements.RealGroups.StandardModules.BlockSwaps
import Gln.Functoriality.Statements.RealGroups.StandardModules.StripReordering
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
import Gln.Functoriality.Statements.RealGroups.StandardModules.InductionInStages
import Gln.Functoriality.Statements.HarmonicAnalysis.CompactAveraging.PolynomialDensity
import Gln.Functoriality.Statements.RealGroups.StandardModuleMaps.Main
import Gln.Functoriality.Statements.RealGroups.StandardModules.WeilGroupParameters
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.CompactPictureHermitianDual
open SymplecticTransfer LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.F InducedModule.CoefficientsDeterminedByJets₂
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ χ' χ'' : Fin n → 𝕜 → ℂ}
theorem shares_coefficients_of_map_dual (q : ∀ a, IsQuasiCharacter₂ (χ a) ∧ IsQuasiCharacter₂ (χ' a)) {P P' N : Submodule ℂ (G 𝕜 n → ℂ)} (le : P ≤ PrincipalSeriesSubmodule₂ χ) (le' : P' ≤ PrincipalSeriesSubmodule₂ χ')
    (gk : IsGK P) (gk' : IsGK P') (gN : IsGK N) {T : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜} {f₁} (h₁ : f₁ ∈ P')
    (hT : ∀ f ∈ P', T f ∈ P ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), T (rt k f) - rt (MonoidHom.id _ k) (T f) ∈ N) ∧
      ∀ X, T (lieDerivativeAlong (.id _) X f) - lieDerivativeAlong (.id _) X (T f) ∈ N) {f₀} (m₀ : f₀ ∈ P) (o₀ : ∀ f ∈ N, pr f₀ f 1 = 0)
    (n₀ : pr f₀ (T f₁) 1 ≠ 0) : ∃ f₀' ∈ P', f₀' ≠ 0 ∧ ∀ f' ∈ P', ∃ f ∈ P, pr f₀' f' = pr f₀ f := by
  have h := gdP χ
  let u : PrincipalSubmoduleCarrier h := ⟨f₀, le m₀⟩
  let T₀ : P' →ₗ[ℂ] PrincipalSubmoduleCarrier h := LinearMap.codRestrict (PrincipalSeriesSubmodule₂ χ) (T ∘ₗ P'.subtype) fun f => le (hT _ f.2).1
  obtain ⟨l, hl⟩ := (innerₛₗ ℂ u ∘ₗ T₀).exists_extend
  have l1 : ∀ f : P', l f = ⟪u, T₀ f⟫_ℂ := fun f => DFunLike.congr_fun hl f
  have oN : ∀ a b : PrincipalSubmoduleCarrier h, vl h a - vl h b ∈ N → ⟪u, a⟫_ℂ = ⟪u, b⟫_ℂ := fun a b e =>
    sub_eq_zero.1 ((inner_sub_right _ _ _).symm.trans ((inner_eq_pr_vl h u (a - b)).trans (o₀ _ e)))
  obtain ⟨m, a, b, e⟩ := inner_sum' (rK h) (rK_u h) u (rK_fin h u)
  have : FiniteDimensional ℂ (Submodule.span ℂ (range fun i (f : P') => ⟪b i, T₀ f⟫_ℂ)) :=
    FiniteDimensional.span_of_finite ℂ (finite_range _)
  obtain ⟨f₀', m₀', l2⟩ := (InducedModule.sepa_holds 𝕜 n χ' P' le' fun k hk f hf => (gk' f hf).2.2.1 k hk).2 l
    (Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (range fun i (f : P') => ⟪b i, T₀ f⟫_ℂ))
      (Submodule.span_le.2 (by
        rintro _ ⟨k, hk, rfl⟩
        have : (fun f : P' => l (rt k f.1)) = ∑ i, a ⟨k, hk⟩ i • fun f : P' => ⟪b i, T₀ f⟫_ℂ := funext fun f => by
          refine (l1 ⟨_, (gk' _ f.2).2.2.1 k hk⟩).trans ((oN _ (rK h ⟨k, hk⟩ (T₀ f)) ((hT _ f.2).2.1 k hk)).trans ?_)
          rw [e]; simp
        rw [this]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))))
  let Γ : Submodule ℂ (GLFunction n 𝕜 × GLFunction n 𝕜) :=
    P.prod P' ⊓ N.comap (T ∘ₗ LinearMap.snd ℂ _ _ - LinearMap.fst ℂ _ _)
  have mΓ : ∀ p, p ∈ Γ ↔ (p.1 ∈ P ∧ p.2 ∈ P') ∧ T p.2 - p.1 ∈ N := fun p => Iff.rfl
  have := InducedModule.coefficientsDeterminedByJets 𝕜 n χ χ' Γ q (fun p hp => ?_) f₀ (le m₀) f₀' (le' m₀') fun p hp => ?_
  · refine ⟨f₀', m₀', fun z => n₀ ?_, fun f' hf => ⟨T f', (hT _ hf).1, ?_⟩⟩
    · refine (inner_eq_pr_vl h u (T₀ ⟨f₁, h₁⟩)).symm.trans ((l1 _).symm.trans ((l2 _ h₁).trans ?_))
      simp [z, LocalHarmonicAnalysis.Lr.pr]
    · exact (this (T f', f') ((mΓ _).2 ⟨⟨(hT _ hf).1, hf⟩, by simp⟩)).symm
  · obtain ⟨⟨p1, p2⟩, p3⟩ := (mΓ _).1 hp
    refine ⟨le p1, le' p2, fun k hk => (mΓ _).2 ⟨⟨(gk _ p1).2.2.1 k hk, (gk' _ p2).2.2.1 k hk⟩, ?_⟩,
      fun X => (mΓ _).2 ⟨⟨(gk _ p1).2.2.2 X, (gk' _ p2).2.2.2 X⟩, ?_⟩⟩
    · have := add_mem ((hT _ p2).2.1 k hk) ((gN _ p3).2.2.1 k hk)
      rwa [show rt k (T p.2 - p.1) = rt (MonoidHom.id _ k) (T p.2) - rt k p.1 from rfl, sub_add_sub_cancel] at this
    · have := add_mem ((hT _ p2).2.2 X) ((gN _ p3).2.2.2 X)
      rwa [lie_sub (gk _ (hT _ p2).1).1 (gk _ p1).1, sub_add_sub_cancel] at this
  · obtain ⟨⟨p1, p2⟩, p3⟩ := (mΓ _).1 hp
    exact (inner_eq_pr_vl h u ⟨p.1, le p1⟩).symm.trans ((oN (T₀ ⟨p.2, p2⟩) _ p3).symm.trans ((l1 _).symm.trans (l2 _ p2)))
theorem perp_lt (q' : ∀ a, IsQuasiCharacter₂ (χ' a)) (ag : ∀ a x, ‖x‖ = 1 → χ a x = χ' a x) {N} (hN : N ≤ PrincipalSeriesSubmodule₂ χ) (ne : N ≠ ⊥) :
    perp χ' N hN < PrincipalSeriesSubmodule₂ χ' := by
  refine lt_of_le_of_ne (fun _ h => h.1) fun e => ?_
  obtain ⟨m, hm', z⟩ := (Submodule.ne_bot_iff _).1 ne
  obtain ⟨h, hh, e'⟩ := exists_mem_PR_eq_on_KK_of_agree q' ag (hN hm')
  exact z (eq_zero_of_pr_self_eq_zero (hN hm') ((pr_one_congr_right_on_KK e' m).symm.trans ((e.symm ▸ hh : h ∈ perp χ' N hN).2 m hm')))
theorem key (q : ∀ a, IsQuasiCharacter₂ (χ a)) (q' : ∀ a, IsQuasiCharacter₂ (χ' a)) (q'' : ∀ a, IsQuasiCharacter₂ (χ'' a))
    (hd : ∀ a x, x ≠ 0 → conj (χ a x) = (χ' a x)⁻¹) (ag : ∀ a x, ‖x‖ = 1 → χ a x = χ' a x)
    {Q N S : Submodule ℂ (G 𝕜 n → ℂ)} (le : Q ≤ PrincipalSeriesSubmodule₂ χ) (gQ : IsGK Q) (hN : N ≤ Q) (gN : IsGK N) (le'' : S ≤ PrincipalSeriesSubmodule₂ χ'')
    (gS : IsGK S) (r : HasNonzeroMapToQuotient (perp χ' N (hN.trans le)) (PrincipalSeriesSubmodule₂ χ') S) :
    ∃ s₀ ∈ S, s₀ ≠ 0 ∧ ∀ k ∈ MaximalCompactGL 𝕜 n, ∀ s ∈ S, ∃ f₀ ∈ Q, ∃ m ∈ N, ∀ g, ‖pr (rt k s₀) s g⁻¹‖ = ‖pr f₀ m g‖ := by
  obtain ⟨T, ⟨f₁, h₁, h₂⟩, hT⟩ := r
  obtain ⟨m, hm', z⟩ : ∃ m ∈ N, pr m (T f₁) 1 ≠ 0 := by
    by_contra! z
    exact h₂ ⟨(hT _ h₁).1, z⟩
  obtain ⟨h₀, hh, e⟩ := exists_mem_PR_eq_on_KK_of_agree q' ag (le (hN hm'))
  obtain ⟨s₀, a, b, c⟩ := shares_coefficients_of_map_dual (fun a => ⟨q' a, q'' a⟩) le_rfl le'' (span_principalSeriesKFinite χ' ▸ isGK_span_prin) gS
    (isGK_perp q' hd (hN.trans le) gN) h₁ hT hh (fun f hf => by rw [pr_congr_on_KK e]; exact hf.2 m hm') (by rwa [pr_congr_on_KK e])
  refine ⟨s₀, a, b, fun k hk s hs => ?_⟩
  obtain ⟨h, h1, h2⟩ := c s hs
  obtain ⟨h', h3, h4⟩ := exists_mem_PR_eq_on_KK_of_agree q (fun a x hx => (ag a x hx).symm) h1
  obtain ⟨f₀, h5, h6⟩ := proj q le gQ hN gN h3
  refine ⟨f₀, h5, rt k m, (gN m hm').2.2.1 k hk, fun g => ?_⟩
  rw [pr_rt_left hk, h2, pr_congr_on_KK e, ← _root_.mul_inv_rev, flip q' hd (le (hN hm')) h1, Complex.norm_conj, ← pr_congr_on_KK h4, h6 m hm', pr_rt_right]
end InducedModule.CompactPictureHermitianDual
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.CompactPictureHermitianDual
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L InducedModule.LanglandsExponentBounds
variable {𝕜 : Type} [RCLike 𝕜] {n j : ℕ} {χ : Fin n → 𝕜 → ℂ} {ν : Fin n → ℝ}
  {P : Submodule ℂ (G 𝕜 n → ℂ)} {S : Subgroup (G 𝕜 n)}
abbrev rr (n : ℕ) : Fin n → ℝ := fun a => (rhoB n a).re
theorem low (A : Adm χ ν P S) {p} (hp : p ∈ P) (p0 : p ≠ 0) (b : Brk ν j) :
    ∃ k ∈ MaximalCompactGL 𝕜 n, ∃ f ∈ P, ∃ L : ℝ, 0 < L ∧ Tendsto (fun t : ℝ => t ^ (-((dk 𝕜 : ℝ) * (sj j (rr n) - sj j ν))) *
        ‖Lr.pr (rt k p) f (at' 𝕜 n j t)⁻¹‖) (𝓝[>] 0) (𝓝 L) := by
  have hE : Ext 𝕜 := ext
  have hM : Mon 𝕜 := mon
  have hG : GK 𝕜 := gk
  have hP : Psi 𝕜 := psi
  have hI : Lr.Inv 𝕜 := Lr.inv
  have hB : Big 𝕜 := big
  obtain ⟨k0, hk, h2⟩ : ∃ k ∈ MaximalCompactGL 𝕜 n, p k ≠ 0 := by
    by_contra! z
    refine p0 (funext fun g => ?_)
    obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    rw [fe A hp b k hb, z k hk, mul_zero]; rfl
  have g0 := (A.gk _ hp).2.2.1 k0 hk
  let μ : Measure (LowerLeftBlockIndex n j → 𝕜) := Measure.addHaar
  obtain ⟨c, c0, hc⟩ := hB n j μ inferInstance
  have hc : CompactUnipotentIntegralFormula μ c := fun F a b => (hc F a b).2
  obtain ⟨v, x⟩ := ex_v hE A g0
  obtain ⟨f, hf, nz⟩ := exists_intertwining_integral_ne_zero hE hM hG hP μ A b g0 x (by simpa [rt] using h2)
  obtain ⟨C, db⟩ := exists_dominating_bound hE A b g0 x hf
  have L := lim hE hM hG μ A.anti b (fc A hf) x.c db
  have F := fun t (ht : 0 < t) => form hc (fc A hf) x.c (inDualPrincipalSeries_of_eqv_inv A.qc (fe A hf) x.e) ht fun y => x.e _ y (at_tri ht)
  refine ⟨k0, hk, f, hf, c * ‖∫ X, inn f v X 1 ∂μ‖, mul_pos c0 (norm_pos_iff.2 nz), ?_⟩
  refine ((L 1).2.norm.const_mul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have h1 := F t ht 1
  have h3 := coefficient_inv_eq_integral_compact hI A x hf (at' 𝕜 n j t * 1)
  rw [h1, mul_one] at h3
  rw [h3, norm_mul, norm_mul, nrm A b ht, Complex.norm_real, Real.norm_of_nonneg c0.le]
  have q : t ^ (-((dk 𝕜 : ℝ) * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν))) *
      t ^ ((dk 𝕜 : ℝ) * (sj j (fun a : Fin n => (rhoB n a).re) - sj j ν)) = 1 := by
    rw [← Real.rpow_add ht]; simp
  simp only [mul_one]
  linear_combination (-(c * ‖∫ X, inn f v X (nb j (t • X)) ∂μ‖)) * q
theorem exponent_le_of_tendsto_coefficient (A : Adm χ ν P S) {f₀ f} (h0 : f₀ ∈ P) (hf : f ∈ P) (hj : j ≤ n) {cc s L : ℝ} (hcc : ExponentLowerBound n j (-ν) cc) (L0 : 0 < L)
    (hL : Tendsto (fun t : ℝ => t ^ (-((dk 𝕜 : ℝ) * (sj j (rr n) - s))) * ‖Lr.pr f₀ f (at' 𝕜 n j t)‖) (𝓝[>] 0) (𝓝 L)) :
    s ≤ cc := by
  have hE : Ext 𝕜 := ext
  let μ : Measure (LowerLeftBlockIndex n j → 𝕜) := Measure.addHaar
  obtain ⟨c, c0, hc⟩ := (big : Big 𝕜) n j μ inferInstance
  have hc : CompactUnipotentIntegralFormula μ c := fun F a b => (hc F a b).2
  obtain ⟨v, x⟩ := ex_v hE A h0
  by_contra! lt
  have := A.sc
  obtain ⟨C', hC⟩ := A.db f hf _ h0 v x.c x.e x.k
  have hC := fun g => dbH (H := MaximalCompactGL 𝕜 n) hE A.sK (fc A hf) x.c hC g 1
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ n * n * ε < s - cc := by
    have : ∀ᶠ ε : ℝ in 𝓝 0, n * n * ε < s - cc :=
      Continuous.continuousAt (by fun_prop) |>.eventually_lt continuousAt_const (by simpa using lt)
    exact (eventually_mem_nhdsWithin.and (((eventually_le_nhds one_pos).and this).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  obtain ⟨D, hD⟩ := upU hE mon gk hc hj hcc e0 e1
  set δ := dk 𝕜 * (s - cc - n * n * ε)
  have d0 : 0 < δ := mul_pos (by exact_mod_cast realDegree_pos₁₁) (by linarith)
  have t0 : Tendsto (fun t : ℝ => |C'| * D * t ^ δ) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow d0.ne'] using (((Real.continuousAt_rpow_const 0 δ (.inr d0.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_mul (|C'| * D))
  refine absurd (le_of_tendsto_of_tendsto hL t0 ?_) (not_le.2 L0)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  have a := (hC (at' 𝕜 n j t)).trans (mul_le_mul_of_nonneg_left
    (by simpa only [neg_neg, mul_one, mul_comm (ph (-ν) _)] using hD t ht.1 ht.2) (abs_nonneg _))
  have E : Lr.pr f₀ f (at' 𝕜 n j t) = ∫ k : MaximalCompactGL 𝕜 n, f (k * at' 𝕜 n j t) * v (k * 1) ∂hm _ := by
    rw [Lr.pr]; congr 1; funext k; rw [mul_one, x.k k k.2, mul_comm]
  rw [← E] at a
  refine (mul_le_mul_of_nonneg_left a (Real.rpow_nonneg ht.1.le _)).trans (le_of_eq ?_)
  rw [show δ = -((dk 𝕜 : ℝ) * (sj j (rr n) - s)) + dk 𝕜 * (sj j (fun a : Fin n => (rhoB n a).re) - cc - n * n * ε) by
    simp only [δ]; ring, Real.rpow_add ht.1]
  ring
def ww (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : G 𝕜 n :=
  ⟨of fun a b => if b = a.rev then 1 else 0, of fun a b => if b = a.rev then 1 else 0,
    by ext a b; rw [mul_apply, sum_eq_single a.rev] <;> simp +contextual [one_apply, eq_comm],
    by ext a b; rw [mul_apply, sum_eq_single a.rev] <;> simp +contextual [one_apply, eq_comm]⟩
theorem ww_mem_KK : ww 𝕜 n ∈ MaximalCompactGL 𝕜 n := mem_unitaryMaximalCompact.2 (by
  have : (ww 𝕜 n).valᴴ = (ww 𝕜 n).val := by
    ext a b; simp only [ww, conjTranspose_apply, of_apply, apply_ite star, star_one, star_zero]
    congr 1; exact propext ⟨fun h => by simp [h], fun h => by simp [h]⟩
  rw [this]; exact (ww 𝕜 n).val_inv)
theorem at_mul_ww_mul_at {j l : ℕ} {t : ℝ} (ht : 0 < t) : at' 𝕜 (j + l) l t * ww 𝕜 (j + l) * at' 𝕜 (j + l) j t =
    at' 𝕜 (j + l) (j + l) t * ww 𝕜 (j + l) := by
  ext a b
  simp only [Units.val_mul, at_val ht, mul_diagonal, diagonal_mul, ww, of_apply, a.2, if_true]
  by_cases h : b = a.rev
  · subst h
    have := a.2
    have := a.val_rev
    by_cases h : a.val < l
    · rw [if_pos h, if_neg (show ¬ a.rev.val < j by omega)]; simp
    · rw [if_neg h, if_pos (show a.rev.val < j by omega)]; simp
  · simp [h]
theorem at_cen {t : ℝ} (ht : 0 < t) (k : G 𝕜 n) : k * at' 𝕜 n n t = at' 𝕜 n n t * k := by
  ext a b
  simp only [Units.val_mul, at_val ht, mul_diagonal, diagonal_mul, a.2, b.2, if_true, mul_comm]
theorem norm_pr_central_mul (A : Adm χ ν P S) (f₀) {f} (hf : f ∈ P) {t : ℝ} (ht : 0 < t) (g) :
    ‖Lr.pr f₀ f (at' 𝕜 n n t * g)‖ = t ^ (dk 𝕜 * sj n ν) * ‖Lr.pr f₀ f g‖ := by
  have b : Brk ν n := ⟨le_rfl, fun a b _ h => absurd b.2 (not_lt.2 h)⟩
  have e : Lr.pr f₀ f (at' 𝕜 n n t * g) = cB χ (at' 𝕜 n n t) * Lr.pr f₀ f g := by
    rw [Lr.pr, Lr.pr, ← integral_const_mul]; congr 1; funext k
    rw [← mul_assoc k.1, at_cen ht, mul_assoc, fe A hf _ _ (at_tri ht)]; ring
  have e2 : ∏ a, χ a ((at' 𝕜 n n t).val a a) = ∏ a : Fin n with a.val < n, χ a (t : 𝕜) := by
    rw [prod_filter]
    exact prod_congr rfl fun a _ => by rw [at_val ht, diagonal_apply_eq]; simp
  rw [e, norm_mul, cB, prod_mul_distrib, e2, norm_mul, A.cen n b t ht, norm_prod,
    prod_congr rfl fun a _ => Complex.norm_cpow_eq_rpow_re_of_pos (norm_pos_iff.2 (tri_ne (at_tri ht) a)) _, at_pow ht]
  have : sj n (fun a : Fin n => ((Module.finrank ℝ 𝕜 : ℂ) * rhoB n a).re) = 0 := by
    have := RankinSelbergTheory.LanglandsLimit.sj_re_rhoB (n := n) (j := n) le_rfl
    simp only [sj, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, ← mul_sum] at this ⊢
    rw [this]; simp
  rw [this, Real.rpow_zero, mul_one]; rfl
theorem norm_pr_at_eq_pow_mul_norm_pr_rt_ww {j l : ℕ} {χ : Fin (j + l) → 𝕜 → ℂ} {ν P S} (A : Adm χ ν P S) (f₀) {f} (hf : f ∈ P) {t : ℝ} (ht : 0 < t) :
    ‖Lr.pr f₀ f (at' 𝕜 (j + l) l t)‖ = t ^ (dk 𝕜 * sj (j + l) ν) *
      ‖Lr.pr (rt (ww 𝕜 _)⁻¹ f₀) (rt (ww 𝕜 _)⁻¹ f) (at' 𝕜 (j + l) j t)⁻¹‖ := by
  rw [pr_rt_left (inv_mem ww_mem_KK), pr_rt_right, inv_inv, ← norm_pr_central_mul A f₀ hf ht, ← mul_assoc, ← mul_assoc, ← at_mul_ww_mul_at ht]
  simp only [mul_inv_cancel_right]
end InducedModule.CompactPictureHermitianDual
end
end
section
open Matrix MeasureTheory Finset
open scoped ComplexConjugate Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.CompactPictureHermitianDual
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData sum_inducingCharacterData_eq_sum_blocks GG)
variable {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ}
theorem par (k d : ℕ) (w z : ℂ) :
    ((if ∃ m : ℤ, w - (k : ℂ) / 2 + ((k + 1 + d : ℕ) : ℂ) = z + 2 * m then 1 else 0) +
      if ∃ m : ℤ, w + (k : ℂ) / 2 + (d : ℂ) = z + 2 * m then 1 else 0 : ℕ) =
    if ∃ m : ℤ, w + (k : ℂ) / 2 = z + m then 1 else 0 := by
  by_cases h : ∃ m : ℤ, w + (k : ℂ) / 2 = z + m
  · rw [if_pos h]
    obtain ⟨j, h⟩ := h
    have e1 : ∀ m : ℤ, w - (k : ℂ) / 2 + ((k + 1 + d : ℕ) : ℂ) = z + 2 * m ↔ j + 1 + d = 2 * m := fun m => by
      rw [show w - (k : ℂ) / 2 + ((k + 1 + d : ℕ) : ℂ) = z + ((j + 1 + d : ℤ) : ℂ) by push_cast; linear_combination h,
        add_right_inj]; norm_cast
    have e2 : ∀ m : ℤ, w + (k : ℂ) / 2 + (d : ℂ) = z + 2 * m ↔ j + d = 2 * m := fun m => by
      rw [show w + (k : ℂ) / 2 + (d : ℂ) = z + ((j + d : ℤ) : ℂ) by push_cast; linear_combination h,
        add_right_inj]; norm_cast
    simp only [e1, e2]
    rcases Int.even_or_odd' (j + d) with ⟨m, e | e⟩
    · rw [if_neg (by rintro ⟨m', e'⟩; omega), if_pos ⟨m, e⟩]
    · rw [if_pos ⟨m + 1, by omega⟩, if_neg (by rintro ⟨m', e'⟩; omega)]
  · rw [if_neg h, if_neg, if_neg]
    · rintro ⟨m, e⟩; exact h ⟨2 * m - d, by push_cast; linear_combination e⟩
    · rintro ⟨m, e⟩; exact h ⟨2 * m - d - 1, by push_cast at e ⊢; linear_combination e⟩
theorem invt_hermitianDual (ε) (h : Card β a) : Invt (fun i => (InducingCharacterData β a ε i).1) (fun i => - conj (InducingCharacterData β a ε i).2) (univ.val.map (hermitianDual a)) := by
  have c1 : ∀ x t : ℝ, -conj ((x : ℂ) + t * Complex.I) = (-x : ℝ) + t * Complex.I := fun x t => by simp; ring
  have c2 : ∀ (x t : ℝ) (k : ℕ), -conj ((x : ℂ) + t * Complex.I + (k : ℂ) / 2) = (-x : ℝ) + t * Complex.I - (k : ℂ) / 2 :=
    fun x t k => by simp [map_ofNat]; ring
  have c3 : ∀ (x t : ℝ) (k : ℕ), -conj ((x : ℂ) + t * Complex.I - (k : ℂ) / 2) = (-x : ℝ) + t * Complex.I + (k : ℂ) / 2 :=
    fun x t k => by simp [map_ofNat]; ring
  refine ⟨?_, fun z => ?_⟩
  · rw [InducedModule.Flat.exponents_restrict_eq_map_blockExponents (a := hermitianDual a) ε h]
    ext y
    rw [InducedModule.Flat.cnt, InducedModule.Flat.cnt, sum_inducingCharacterData_eq_sum_blocks ε h (fun _ p => if y = - conj p.2 then 1 else 0),
      sum_inducingCharacterData_eq_sum_blocks (a := hermitianDual a) ε h (fun _ p => if y = p.2 then 1 else 0)]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold hermitianDual
    rcases a b with ⟨c | c, x⟩
    · simp only [GG, c1]
    · simp only [GG, c2, c3]; exact add_comm _ _
  · refine (sum_inducingCharacterData_eq_sum_blocks ε h fun _ p => if ∃ m : ℤ, - conj p.2 + p.1 = z + 2 * m then 1 else 0).trans ?_
    rw [ArchimedeanBaseChange.InducingCharacterParityCount, Multiset.map_map]
    refine sum_congr rfl fun b _ => ?_
    rw [Function.comp_apply]
    unfold hermitianDual
    rcases a b with ⟨c | ⟨k, t⟩, x⟩
    · simp only [GG, c1]
    · simp only [GG, c2, c3]; exact par _ _ _ _
theorem conj_chR_eq_inv (e : ℕ) (u : ℂ) (x : ℝ) (h : x ≠ 0) : conj (chR e u x) = (chR e (-conj u) x)⁻¹ := by
  have p : ((|x| : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (abs_nonneg x)]; exact Real.pi_ne_zero.symm
  rw [chR, chR, map_mul, mul_inv, Complex.cpow_neg, inv_inv, Complex.cpow_conj _ _ p, Complex.conj_ofReal, map_pow,
    Complex.conj_ofReal, ← inv_pow]
  congr 2
  rcases lt_or_gt_of_ne h with h | h <;> simp [h]
theorem chR_eq_of_norm_eq_one (e : ℕ) (u u' : ℂ) (x : ℝ) (h : ‖x‖ = 1) : chR e u x = chR e u' x := by
  rw [chR, chR, show |x| = 1 from h]; simp
def singleBlock (m : ℕ) (h : 0 < m) : SymplecticTransfer.Blocks m :=
  ⟨1, fun _ => 0, fun _ _ _ => le_rfl, fun i => ⟨⟨0, h⟩, Subsingleton.elim _ _⟩⟩
theorem card_singleBlock {m : ℕ} (h : 0 < m) (b : SymmetricPowerDeduction.RI × ℝ) (e : m = b.1.dim) : Card (singleBlock m h) fun _ => b := fun i => by
  have s (x : Fin m) : (singleBlock m h).blk x = i := Subsingleton.elim (α := Fin 1) _ _
  have : Fintype.card ((singleBlock m h).B i) = Fintype.card (Fin m) := by
    convert Fintype.card_congr (Equiv.subtypeUnivEquiv s)
  rw [this]; simpa using e
theorem dim_pos (r : SymmetricPowerDeduction.RI) : 0 < r.dim := by rcases r with _ | _ <;> simp [SymmetricPowerDeduction.RI.dim]
end InducedModule.CompactPictureHermitianDual
end
end
section
open Matrix MeasureTheory Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.CompactPictureHermitianDual
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {n : ℕ}
theorem std_ne (dI : OneBlockAndEqualRealPartSimple) (β : SymplecticTransfer.Blocks n) (a ε) (h : Card β a) : realStandardModule β a ε ≠ ⊥ := by
  let o : ∀ i, Fin (a i).1.dim ≃o β.B i := fun i => monoEquivOfFin _ (h i)
  let γ : ∀ i, SymplecticTransfer.Blocks (a i).1.dim := fun i => singleBlock _ (dim_pos _)
  have hc : ∀ i, Card (γ i) fun _ => a i := fun i => card_singleBlock _ _ rfl
  obtain ⟨γ', a', ε', c', e, E⟩ := InducedModule.StandardModuleBlocks.ind_list induction_in_stages β _ o γ (fun i _ => a i) (fun i _ => ε i) hc
  have e' : List.ofFn (fun u => (a' u, ε' u)) = List.ofFn fun i => (a i, ε i) := by
    rw [e, show (fun i => List.ofFn fun j : Fin (γ i).r => (a i, ε i)) = fun i => [(a i, ε i)] from
      funext fun i => List.ofFn_succ, show (fun i => [(a i, ε i)]) = (fun x => [x]) ∘ fun i => (a i, ε i) from rfl,
      ← List.map_ofFn]
    exact List.flatMap_singleton' _
  rw [← InducedModule.StandardModuleBlocks.std_congr γ' β a' a ε' ε c' h e', ← E]
  choose φ h1 h2 using fun i => (Submodule.ne_bot_iff _).1 (dI.1 _ (γ i) (fun _ => a i) (fun _ => ε i) (hc i) rfl).1
  choose x hx using fun i => Function.ne_iff.1 (h2 i)
  obtain ⟨F, hF, eF⟩ := evOn ℝ n β _ o (fun i => realStandardModule (γ i) (fun _ => a i) fun _ => ε i)
    (fun i => AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span (γ i) (fun _ => a i) (fun _ => ε i) ▸ AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard) (fun l => ∏ i, φ i (l i))
    (Submodule.subset_span ⟨φ, h1, rfl⟩)
  intro z
  rw [z, Submodule.mem_bot] at hF
  rw [hF, map_zero] at eF
  exact prod_ne_zero_iff.2 (fun i _ => hx i) (congrFun eF x).symm
theorem two {j l : ℕ} (hn : n = j + l) (w : Fin n → ℝ) (aw : Antitone w) {x y : ℝ} (h : y < x) (v : ∀ c, w c = x ∨ w c = y)
    (hs : ∑ c, w c = j * x + l * y) : Brk w j ∧ sj j w = j * x := by
  classical
  obtain ⟨b, hj⟩ := InducedModule.LanglandsExponentBounds.break_card_of_antitone w aw (fun z => x ≤ z) fun _ _ l h => h.trans l
  set i := #{c | x ≤ w c}
  have e1 : sj i w = i * x := by
    rw [sj, sum_congr rfl (g := fun _ => x) fun c hc => (v c).resolve_right fun e => by
      have := (hj c).1 (mem_filter.1 hc).2; linarith, sum_const, InducedModule.LanglandsExponentBounds.card_lt b.1, nsmul_eq_mul]
  have cr : (#(univ.filter fun c : Fin n => ¬ c.val < i) : ℝ) = n - i := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun c : Fin n => c.val < i)
    rw [InducedModule.LanglandsExponentBounds.card_lt b.1, card_univ, Fintype.card_fin] at this
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast at this; linarith
  have sp : ∑ c, w c = i * x + (n - i) * y := by
    rw [← e1, ← cr, ← nsmul_eq_mul, ← sum_const, sj, ← sum_filter_add_sum_filter_not univ (fun c : Fin n => c.val < i)]
    congr 1
    exact sum_congr rfl fun c hc => (v c).resolve_left fun e => (mem_filter.1 hc).2 ((hj c).2 e.ge)
  have : (i : ℝ) = j := by
    have hn' : (n : ℝ) = j + l := by exact_mod_cast hn
    rw [hs, hn'] at sp
    exact mul_right_cancel₀ (sub_pos.2 h).ne' (by linarith)
  obtain rfl : i = j := by exact_mod_cast this
  exact ⟨b, e1⟩
theorem fib (β : SymplecticTransfer.Blocks n) (F : Fin β.r → ℝ) : ∑ x, F (β.blk x) = ∑ i, Fintype.card (β.B i) * F i := by
  rw [← Fintype.sum_fiberwise β.blk]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (g := fun _ => F i) fun x _ => by rw [x.2], sum_const, card_univ, nsmul_eq_mul]
end InducedModule.CompactPictureHermitianDual
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.CompactPictureHermitianDual
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L InducedModule.LanglandsExponentBounds
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
theorem dk1 : (dk ℝ : ℝ) = 1 := by simp [dk]
theorem core {j l : ℕ} (β : SymplecticTransfer.Blocks (j + l)) (a ε) (ca : Card β a) (an : Antitone fun i => (a i).2) {x y : ℝ}
    (h : y < x) (h1 : x < y + 1) (v : ∀ i, (a i).2 = x ∨ (a i).2 = y) (hs : ∑ c, (a (β.blk c)).2 = j * x + l * y)
    {N} (hN : N ≤ realStandardModule β a ε) (gN : IsGK N) (ne : N ≠ ⊥) : ∃ f₀ ∈ realStandardModule β a ε, ∃ f ∈ N, ∃ L : ℝ, 0 < L ∧
    Tendsto (fun t : ℝ => t ^ (sj j (fun x => (a (β.blk x)).2) - sj j fun x : Fin (j + l) => (rhoB (j + l) x).re) *
      ‖Lr.pr f₀ f (at' ℝ (j + l) j t)⁻¹‖) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨S, A⟩ := LocalHarmonicAnalysis.Lr.admissible_real ext Lr.inv _ β a ε ca an
  have le := LocalHarmonicAnalysis.Lr.P.std_le β a ε
  have ag : ∀ (i : Fin (j + l)) (x : ℝ), ‖x‖ = 1 → chR (InducingCharacterData β a ε i).1 (InducingCharacterData β a ε i).2 x =
    chR (InducingCharacterData β a ε i).1 (-conj (InducingCharacterData β a ε i).2) x := fun i x => chR_eq_of_norm_eq_one _ _ _ x
  have hd : ∀ (i : Fin (j + l)) (x : ℝ), x ≠ 0 → conj (chR (InducingCharacterData β a ε i).1 (InducingCharacterData β a ε i).2 x) =
    (chR (InducingCharacterData β a ε i).1 (-conj (InducingCharacterData β a ε i).2) x)⁻¹ := fun i x => conj_chR_eq_inv _ _ x
  obtain ⟨φ, iv', β', a', ε', ca', an', rfl, rq⟩ := realStandardMapExists_holds _ (fun i => (InducingCharacterData β a ε i).1) (fun i => -conj (InducingCharacterData β a ε i).2) _
    (perp_lt (fun i => LocalHarmonicAnalysis.Lr.P.qcR _ _) ag (hN.trans le) ne) (isGK_perp (fun i => LocalHarmonicAnalysis.Lr.P.qcR _ _) hd (hN.trans le) gN)
  obtain ⟨S', A'⟩ := LocalHarmonicAnalysis.Lr.admissible_real ext Lr.inv _ β' a' ε' ca' an'
  obtain ⟨s₀, m₀, n₀, K⟩ := key (fun i => LocalHarmonicAnalysis.Lr.P.qcR _ _) (fun i => LocalHarmonicAnalysis.Lr.P.qcR _ _) A'.qc hd ag le A.gk hN gN A'.le A'.gk rq
  have lw : ∀ i, Brk (fun c => (a' (β'.blk c)).2) i → ∃ f₀ ∈ realStandardModule β a ε, ∃ f ∈ N, ∃ L : ℝ, 0 < L ∧
      Tendsto (fun t : ℝ => t ^ (-((dk ℝ : ℝ) * (sj i (rr (j + l)) - sj i fun c => (a' (β'.blk c)).2))) *
        ‖Lr.pr f₀ f (at' ℝ (j + l) i t)‖) (𝓝[>] 0) (𝓝 L) := fun i b => by
    obtain ⟨k, hk, s, hs, L, L0, hL⟩ := low A' m₀ n₀ b
    obtain ⟨f₀, h₀, f, hf, e⟩ := K k hk s hs
    simp only [e] at hL
    exact ⟨f₀, h₀, f, hf, L, L0, hL⟩
  have iv := invt_hermitianDual ε ca
  have pe : pz (restrictRealParameterToComplex (univ.val.map (hermitianDual a))) = pz (restrictRealParameterToComplex (univ.val.map a')) := iv.1.symm.trans iv'.1
  have sm : ∑ c, (-fun c => (a (β.blk c)).2) c = ∑ c, (a' (β'.blk c)).2 := by
    rw [StripReordering.sum_blk ca', ← pe]; exact StripReordering.sum_blk (a := hermitianDual a) ca
  have hν : ∀ c, -x ≤ (-fun c => (a (β.blk c)).2) c ∧ (-fun c => (a (β.blk c)).2) c ≤ -y := fun c => by
    simp only [Pi.neg_apply]
    rcases v (β.blk c) with e | e <;> rw [e] <;> constructor <;> linarith
  have bd := InducedModule.LanglandsExponentBounds.comb _ A'.anti _ (-x) (-y) (fun i b => by
    obtain ⟨f₀, h₀, f, hf, L, L0, hL⟩ := lw i b
    exact ⟨exponent_le_of_tendsto_coefficient A h₀ (hN hf) b.1 (fun ℓ L _ hL hs => (lin _ ℓ L _ _ hL hs hν).1) L0 hL,
      exponent_le_of_tendsto_coefficient A h₀ (hN hf) b.1 (fun ℓ L _ hL hs => (lin _ ℓ L _ _ hL hs hν).2) L0 hL⟩) sm
  have eq := InducedModule.comb (-(x + y) / 2) _ _ (fun b hb => by
    rcases Multiset.mem_add.1 hb with hb | hb <;> obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hb
    · show |-(a i).2 - _| < _
      rcases v i with e | e <;> rw [e, abs_lt] <;> constructor <;> linarith
    · obtain ⟨c, rfl⟩ := β'.surj i
      have := bd c
      rw [abs_lt]; constructor <;> linarith [this.1, this.2]) pe fun z => (iv.2 z).symm.trans (iv'.2 z)
  have v' : ∀ c, (a' (β'.blk c)).2 = -y ∨ (a' (β'.blk c)).2 = -x := fun c => by
    have : a' (β'.blk c) ∈ univ.val.map (hermitianDual a) := eq ▸ Multiset.mem_map_of_mem _ (mem_univ_val _)
    obtain ⟨i, -, e⟩ := Multiset.mem_map.1 this
    rw [← e]
    show -(a i).2 = _ ∨ -(a i).2 = _
    rcases v i with e | e <;> simp [e]
  obtain ⟨b', s'⟩ := two (add_comm j l) _ A'.anti (neg_lt_neg h) v' (by
    rw [← sm]; simp only [Pi.neg_apply, sum_neg_distrib, hs]; ring)
  obtain ⟨b, s⟩ := two rfl _ A.anti h (fun c => v _) hs
  obtain ⟨f₀, h₀, f, hf, L, L0, hL⟩ := lw l b'
  refine ⟨_, (A.gk _ h₀).2.2.1 _ (inv_mem ww_mem_KK), _, (gN _ hf).2.2.1 _ (inv_mem ww_mem_KK), L, L0, hL.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  have sn : sj (j + l) (fun c => (a (β.blk c)).2) = j * x + l * y := by
    rw [← hs, sj, filter_true_of_mem fun c _ => c.2]
  rw [norm_pr_at_eq_pow_mul_norm_pr_rt_ww A f₀ (hN hf) ht, ← mul_assoc, ← Real.rpow_add ht, s, s', sn, RankinSelbergTheory.LanglandsLimit.sj_re_rhoB b.1, RankinSelbergTheory.LanglandsLimit.sj_re_rhoB b'.1, dk1]
  congr 2
  push_cast; ring
end InducedModule.CompactPictureHermitianDual
open InducedModule.CompactPictureHermitianDual AutomorphicRepresentationsGL in
theorem InducedModule.asTw : InducedModule.AsTw := by
  intro dI lz n β a ε s t ca r2 st lt lt1
  refine ⟨std_ne dI β a ε ca, fun N hN gN => ?_⟩
  by_contra! ne
  obtain ⟨r, blk, mono, surj⟩ := β
  obtain rfl : r = 2 := r2
  obtain ⟨rfl, rfl⟩ : s = (0 : Fin 2) ∧ t = (1 : Fin 2) := by
    have : s.val < t.val := st
    have : t.val < 2 := t.2
    exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  have fb := fun F : Fin 2 → ℝ => (fib ⟨2, blk, mono, surj⟩ F).trans (Fin.sum_univ_two _)
  simp only [ca _] at fb
  obtain ⟨j, hj⟩ : ∃ j, j = (a (0 : Fin 2)).1.dim := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (a (1 : Fin 2)).1.dim := ⟨_, rfl⟩
  rw [← hj, ← hl] at fb
  obtain rfl : n = j + l := by
    have := fb fun _ => 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  have j0 : 0 < j := hj ▸ dim_pos _
  have l0 : 0 < l := hl ▸ dim_pos _
  have an : Antitone fun i => (a i).2 := fun (p : Fin 2) (q : Fin 2) h => by
    fin_cases p <;> fin_cases q
    exacts [le_rfl, lt.le, absurd (show (1 : Fin 2) ≤ 0 from h) (by decide), le_rfl]
  obtain ⟨f₀, h₀, f, hf, L, L0, hL⟩ := core ⟨2, blk, mono, surj⟩ a ε ca an lt lt1
    (fun (p : Fin 2) => by fin_cases p; exacts [.inl rfl, .inr rfl]) (fb fun i => (a i).2) hN gN ne.1
  have c1 := card_singleBlock j0 _ hj
  have c2 := card_singleBlock l0 _ hl
  have := lz j l (singleBlock j j0) (fun _ => a (0 : Fin 2)) (fun _ => ε (0 : Fin 2)) (singleBlock l l0) (fun _ => a (1 : Fin 2))
    (fun _ => ε (1 : Fin 2)) ⟨2, blk, mono, surj⟩ a ε c1 c2 ca an rfl (fun _ _ => lt) j0 l0 (dI.1 _ _ _ _ c1 rfl)
    (dI.1 _ _ _ _ c2 rfl) N (lt_of_le_of_ne hN ne.2) gN f hf f₀ h₀
  exact L0.ne' (tendsto_nhds_unique hL this)
end
end
