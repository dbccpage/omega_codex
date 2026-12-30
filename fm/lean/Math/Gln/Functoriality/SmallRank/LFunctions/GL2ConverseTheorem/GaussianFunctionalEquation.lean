import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.Datum
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.GaussianFunctionalEquation02
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.BohrMean
section
open MeasureTheory Filter Topology Complex Set NumberField Matrix Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.LaurentConverseDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Cp BaseChangeAndInduction.G BaseChangeAndInduction.GL2ConverseAnalysis RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La lR QuotientZetaIntegral Cv emb)
open AutomorphicRepresentationsGL.Loc (cp)
variable {k : Fld} [NumberField k]
theorem sides (D : Dat k) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) {χ : Hecke k} (u : UH χ) (ur : ∀ v ∈ D.S, χ.Unr v) :
    ∃ P Pd ε, D.φ.LE χ.cusp P Pd ε ∧ ∃ e e' : AutomorphicTensorProduct.Pl k → ℂ → ℂ,
      (∀ v ∉ D.S, Differentiable ℂ (e v) ∧ RankinSelbergTheory.Poly (e v) ∧ Differentiable ℂ (e' v) ∧ RankinSelbergTheory.Poly (e' v) ∧
        ∀ s, e' v (1 - s) = χ.loc v (-1) * ((D.φ.D v).map fun a => ε v a s).prod * e v s) ∧
      (∀ᶠ v in cofinite, ∀ s, ((D.φ.D v).map fun a => ε v a s).prod = 1) ∧
      (∀ E, (∀ᶠ s in lR, HasProd (fun v : {v // v ∉ D.S} => ((D.φ.D v).map fun a => evq v.1 (P v a) s).prod⁻¹) (E s)) →
        Side D.S (fun v => ψv v) (extendByZeroWhittaker W) χ (fun v => ((D.φ.D v).map (P v)).prod) e E) ∧
      ∀ E, (∀ᶠ s in lR, HasProd (fun v : {v // v ∉ D.S} => ((D.φ.D v).map fun a => evq v.1 (Pd v a) s).prod⁻¹) (E s)) →
        Side D.S (fun v => (ψv v)⁻¹) (fun v => tilde (extendByZeroWhittaker W v)) (χ.pow (-1)) (fun v => ((D.φ.D v).map (Pd v)).prod) e' E := by
  have G := fun v : AutomorphicTensorProduct.Pl k => CuspFormLocalComponents₂.psi_good v
  have gχ := fun v => (LocalCoefficients.BaseChangeRankOne.one_loc χ v).good (χ.loc_cont v)
  have wχ : ∀ v ψ, Generic (χ.cusp.loc v) ψ := fun v ψ => ⟨_, charCompDet_mem_whittaker χ ψ, fun e => by simpa [cg] using congrFun e 1⟩
  have cχ : ∀ v, 0 < dm (localComponentClass χ.cusp v) ∧ IsGenericClass (ψv v) (localComponentClass χ.cusp v) := fun v =>
    ⟨by rw [CuspFormLocalComponents₂.rank_localComponent]; exact one_pos, (generic_class_iff_generic (gχ v)).2 (wχ v _)⟩
  choose! P Pd ε hP using fun v (a : Cl (ptV k v)) (h : 0 < dm a ∧ IsGenericClass (ψv v) a) => exists_classRankinSelbergData (G v) (cχ v).1 h.1 (cχ v).2 h.2
  have L : ∀ v ∉ D.S, HasPairLAndEpsilonFactors (rho D.φ v) (χ.cusp.loc v) (ψv v) ((D.φ.D v).map (P v)).prod ((D.φ.D v).map (Pd v)).prod
      fun s => ((D.φ.D v).map fun a => ε v a s).prod := fun v h => by
    obtain ⟨g, w, sp⟩ := LocalWhittakerBounds₃.rho_spec D.φ h
    obtain ⟨Q, Qd, η, q⟩ := exists_classRankinSelbergData (G v) (a := cl (rho D.φ v)) (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simp) (cχ v).1 ((generic_class_iff_generic g).2 w) (cχ v).2
    obtain ⟨rfl, rfl, rfl⟩ := gammaData_irreducible_product (G v) (D.φ.gen v h).1 (D.loc v h).1 sp (fun a m => hP v a ((D.φ.gen v h).1 a m)) q
    exact q.any g (gχ v)
  have gw : ∀ v ∉ D.S, RankinSelbergTheory.IsIrreducibleGeneric₂ (rho D.φ v) (ψv v) := fun v h =>
    RankinSelbergTheory.isIrreducibleGeneric_of_generic (LocalWhittakerBounds₃.rho_spec D.φ h).1 (G v).1 (G v).2 (LocalWhittakerBounds₃.rho_spec D.φ h).2.1
  have gw' : ∀ v, RankinSelbergTheory.IsIrreducibleGeneric₂ (χ.cusp.loc v) (ψv v) := fun v => RankinSelbergTheory.isIrreducibleGeneric_of_generic (gχ v) (G v).1 (G v).2 (wχ v _)
  have wh : ∀ v ∉ D.S, extendByZeroWhittaker W v ∈ Wh (rho D.φ v) (ψv v) := fun v h => by
    obtain ⟨Λ, S⟩ := gw v h
    obtain ⟨y, e⟩ := LocalWhittakerBounds₃.wf_of_mem S (hW.1 ⟨v, h⟩)
    rw [extendByZeroWhittaker, dif_neg h, e]; exact ⟨Λ, S.w, y, rfl⟩
  have lt : ∀ v ∉ D.S, LEpsilonFactorsOfLt (rho D.φ v) (χ.cusp.loc v) (ψv v) ((D.φ.D v).map (P v)).prod ((D.φ.D v).map (Pd v)).prod
      fun s => ((D.φ.D v).map fun a => ε v a s).prod := fun v h => by
    rcases L v h with a | a | ⟨a, -⟩
    · exact a.2
    · exact absurd a.1 (by norm_num)
    · exact absurd a (by norm_num)
  choose! e e' q1 q2 q3 using fun v (h : v ∉ D.S) => RankinSelbergTheory.feJ (gw v h) one_lt_two (lt v h) (wh v h) (charCompDet_mem_whittaker χ _)
  have wd : ∀ v ∉ D.S, tilde (extendByZeroWhittaker W v) ∈ Wh (RankinSelbergTheory.tR (rho D.φ v)) (ψv v)⁻¹ := fun v h => (gw v h).tilde.2 ⟨_, wh v h, rfl⟩
  obtain ⟨b, hb⟩ := D.φ.unr
  have gd : ∀ᶠ v in cofinite, ∃ α, SymplecticTransfer.IsCasselmanShalika (ψv v) α (extendByZeroWhittaker W v) ∧ (∀ i, α i ≠ 0 ∧ ‖α i‖ ≤ SymplecticTransfer.qv v ^ max b 0 ∧ ‖α⁻¹ i‖ ≤ SymplecticTransfer.qv v ^ max b 0) ∧
      ((D.φ.D v).map (P v)).prod = RankinSelbergTheory.rankinSelbergEulerPolynomial α (fun _ : Fin 1 => (χ.loc v (SymplecticTransfer.unif v) : ℂ)) ∧
      ((D.φ.D v).map (Pd v)).prod = RankinSelbergTheory.rankinSelbergEulerPolynomial α⁻¹ (fun _ : Fin 1 => (χ.loc v (SymplecticTransfer.unif v) : ℂ))⁻¹ ∧
      ∀ s, ((D.φ.D v).map fun a => ε v a s).prod = 1 := by
    have s : ∀ᶠ v in cofinite, ∀ h : v ∉ D.S, SymplecticTransfer.IsNormalizedSphericalGL (W ⟨v, h⟩) := by
      refine eventually_cofinite.2 (((eventually_cofinite.1 hW.2).image Subtype.val).subset fun v hv => ?_)
      push Not at hv; obtain ⟨h, n⟩ := hv; exact ⟨⟨v, h⟩, n, rfl⟩
    filter_upwards [hb, s, D.S.eventually_cofinite_notMem, RankinSelbergTheory.psi_unr k, LocalCoefficients.BaseChangeRankOne.unr_ae χ] with v a s h c d
    obtain ⟨g, w, -⟩ := LocalWhittakerBounds₃.rho_spec D.φ h
    have s' : SymplecticTransfer.IsNormalizedSphericalGL (extendByZeroWhittaker W v) := by rw [extendByZeroWhittaker, dif_neg h]; exact s h
    have hK : ∀ k₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∀ g, extendByZeroWhittaker W v (g * k₀) = extendByZeroWhittaker W v g := fun k₀ hk g => congrFun (s'.2 k₀ hk) g
    obtain ⟨Λ, S⟩ := gw v h
    obtain ⟨y, e⟩ := LocalWhittakerBounds₃.wf_of_mem S (Submodule.subset_span (wh v h))
    obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex g ⟨y, fun z => by simpa [e, z, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf] using s'.1, fun k₀ hk =>
      sub_eq_zero.1 (RankinSelbergTheory.eq_zero_of_whittakerFunctional_eq_zero S fun x => by
        have := hK k₀ hk x
        simp only [e, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul, Module.End.mul_apply] at this
        rw [map_sub, map_sub, this, sub_self])⟩
    have a' : ∀ x ∈ D.φ.D v, ∃ z : ℂ, |z.re| ≤ max b 0 ∧ x = ch (nu _ z) := fun x m =>
      (a x m).imp fun z p => ⟨p.1.trans (le_max_left _ _), p.2⟩
    obtain ⟨r1, r2, r3⟩ := RankinSelbergTheory.le_unr two_pos one_pos g (gχ v) hα (((LocalCoefficients.BaseChangeRankOne.one_loc χ v).hecke (χ.loc_cont v) fun _ => (χ.loc v (SymplecticTransfer.unif v) : ℂ)).2 ⟨d, rfl⟩)
      (G v).1 (G v).2 w (wχ v _) (L v h)
    exact ⟨α, RankinSelbergTheory.cs_of_fix ⟨Λ, S⟩ hα c (wh v h) s'.1 hK, fun i => ⟨RankinSelbergTheory.hecke_ne hα i, LocalWhittakerBounds₃.sat_bd _ h hα a' i, sat_bd' _ h hα a' i⟩,
      r1, r2, congrFun (r3 c)⟩
  have li : ∀ v x, (χ.pow (-1)).loc v x = (χ.loc v x)⁻¹ := fun v x => by simp [Hecke.loc_apply, Hecke.pow]
  refine ⟨P, Pd, ε, fun v h a m => ?_, e, e', fun v h => ⟨(RankinSelbergTheory.quot_ent (q1 v h)).1, (RankinSelbergTheory.quot_ent (q1 v h)).2,
    (RankinSelbergTheory.quot_ent (q2 v h)).1, (RankinSelbergTheory.quot_ent (q2 v h)).2, fun s => by simpa [sgn_loc] using q3 v h s⟩,
    gd.mono fun v ⟨_, a⟩ => a.2.2.2.2, fun E hE => ⟨u, ur, fun v h => ⟨(gw v h).cont (wh v h), ?_⟩, fun v h => ⟨?_, ?_⟩,
      ⟨_, le_max_right b 0, gd.mono fun v ⟨α, a⟩ => ⟨α, a.1, fun i => ⟨(a.2.1 i).1, (a.2.1 i).2.1⟩, a.2.2.1⟩⟩, ?_⟩,
    fun E hE => ⟨fun a => by simp [Hecke.pow, u a], fun v h x n => by rw [li, ur v h x n, inv_one],
      fun v h => ⟨(gw v h).contragredient_inv.cont (wd v h), ?_⟩, fun v h => ⟨?_, ?_⟩,
      ⟨_, le_max_right b 0, gd.mono fun v ⟨α, a⟩ => ⟨α⁻¹, RankinSelbergTheory.cs_tilde a.1 fun i => (a.2.1 i).1,
        fun i => ⟨inv_ne_zero (a.2.1 i).1, (a.2.1 i).2.2⟩, by rw [a.2.2.2.1]; congr 1; funext; simp [li]⟩⟩, ?_⟩⟩
  · exact IsClassRankinSelbergData.any (gχ v) (out_good ((D.φ.gen v h).1 a m).1).1 (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact hP v a ((D.φ.gen v h).1 a m))
  · have := RankinSelbergTheory.cvJ (χ := ψv v) (j := 0) (gw v h) (gw' v).inv (by norm_num) (wh v h) (charCompDet_mem_whittaker χ _)
    rwa [fj0 (wh v h)] at this
  · exact fun z => by simpa [z] using (lt v h).1.1
  · have := q1 v h
    rw [RankinSelbergTheory.psiJ_eq_zeta_integrand, fj0 (wh v h)] at this; norm_num at this ⊢; exact this
  · exact hE.mono fun s a => a.congr_fun fun v => congrArg Inv.inv (evq_multiset_prod₂ _ _ _)
  · have := RankinSelbergTheory.converges_dual_zetaIntegrand (χ := ψv v) (j := 0) (gw v h) (gw' v).inv (by norm_num) (wh v h) (charCompDet_mem_whittaker χ _) 1
    rwa [SymplecticTransfer.rightTranslate_one₃, fj0 (wd v h), tilde_cg_eq_cg_inv] at this
  · exact fun z => by simpa [z] using (lt v h).2.1.1
  · have := q2 v h
    rw [weylElement_two_one, SymplecticTransfer.rightTranslate_one₃, RankinSelbergTheory.psiJ_eq_zeta_integrand, show 2 - 1 - 1 = 0 from rfl, fj0 (wd v h), tilde_cg_eq_cg_inv] at this; norm_num at this ⊢; exact this
  · exact hE.mono fun s a => a.congr_fun fun v => congrArg Inv.inv (evq_multiset_prod₂ _ _ _)

theorem mellin_sum_finite_family {ι : Type} (J : Finset ι) (x : ι → ℂ) (m : ι → AutomorphicTensorProduct.Pl k → ℤ) (p : (AutomorphicTensorProduct.Pl k → ℤ) → G k 1 → ℂ) (X : G k 1 → ℂ)
    (Y : G k 1 → ℂ → ℂ) {η : Measure (G k 1)} (S : Finset (AutomorphicTensorProduct.Pl k)) (e : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (K E : ℂ → ℂ) (B : AutomorphicTensorProduct.Pl k → ℂ → ℂ)
    (H : ∀ m, ∃ T : Finset (AutomorphicTensorProduct.Pl k), Disjoint S T ∧ (∀ v ∉ S, v ∉ T → e v = 1) ∧ ∀ᶠ s in lR,
      Integrable (fun g => p m g * X g * Y g s) η ∧
      ∫ g, p m g * X g * Y g s ∂η = K s * (E s * (∏ v ∈ T, e v s) * ∏ u ∈ S, B u s ^ m u)) :
    ∃ T : Finset (AutomorphicTensorProduct.Pl k), Disjoint S T ∧ (∀ v ∉ S, v ∉ T → e v = 1) ∧ ∀ᶠ s in lR,
      Integrable (fun g => (∑ i ∈ J, x i * p (m i) g) * X g * Y g s) η ∧
      ∫ g, (∑ i ∈ J, x i * p (m i) g) * X g * Y g s ∂η =
        K s * (E s * (∏ v ∈ T, e v s) * ∑ i ∈ J, x i * ∏ u ∈ S, B u s ^ m i u) := by
  choose T d o z using H
  let T' := T 0 ∪ J.biUnion fun i => T (m i)
  have dT : Disjoint S T' := Finset.disjoint_union_right.2 ⟨d 0, (Finset.disjoint_biUnion_right _ _ _).2 fun i _ => d _⟩
  refine ⟨T', dT, fun v h n => o 0 v h fun c => n (Finset.mem_union_left _ c), ?_⟩
  filter_upwards [(Filter.eventually_all_finset J).2 fun i _ => z (m i)] with s hs
  have e1 : ∀ i ∈ J, ∏ v ∈ T (m i), e v s = ∏ v ∈ T', e v s := fun i hi =>
    Finset.prod_subset (fun v m' => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hi, m'⟩)) fun v hv n => by
      rw [o (m i) v (Finset.disjoint_right.1 dT hv) n]; rfl
  have eg : ∀ g, (∑ i ∈ J, x i * p (m i) g) * X g * Y g s = ∑ i ∈ J, x i * (p (m i) g * X g * Y g s) := fun g => by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [eg]
  refine ⟨integrable_finsetSum _ fun i hi => (hs i hi).1.const_mul _, ?_⟩
  rw [integral_finsetSum _ fun i hi => (hs i hi).1.const_mul _]
  simp only [integral_const_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(hs i hi).2, e1 i hi]; ring
theorem pol_eq {S : Finset (AutomorphicTensorProduct.Pl k)} (c : (S → ℤ) →₀ ℂ) (χ : Hecke k) (m₀ : AutomorphicTensorProduct.Pl k → ℤ) (s : ℂ) :
    ∑ n ∈ c.support, (c n * hf n) * ∏ u ∈ S, ((χ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) ^ (ex n + m₀) u =
      pol c χ s * ∏ u ∈ S, ((χ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) ^ m₀ u := by
  rw [pol, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have X0 : ∀ u : AutomorphicTensorProduct.Pl k, ((χ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) ≠ 0 := fun u =>
    mul_ne_zero (Units.ne_zero _) (by rw [Ne, cpow_eq_zero_iff]; exact fun h => LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0 h.1)
  simp only [Pi.add_apply, zpow_add₀ (X0 _), Finset.prod_mul_distrib]
  have key : hf n * ∏ u ∈ S, ((χ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) ^ ex n u =
      ∏ u : S, ((χ.loc u.1 (SymplecticTransfer.unif u.1) : ℂ) * (SymplecticTransfer.qv u.1 : ℂ) ^ (-s)) ^ n u := by
    rw [← Finset.prod_coe_sort S, hf, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [ex_mem n u.2, ← mul_zpow]
    congr 1
    rw [mul_left_comm, ← cpow_add _ _ LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0]
    congr 2; ring
  rw [← key]; ring

variable (D : Dat k) (W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2) (A : RP k → GL (Fin 2) ℝ → ℂ) (B : CP k → GL (Fin 2) ℂ → ℂ)
def WeightedWhittakerSum : G k 1 → ℂ := fun x => ∑ n ∈ D.c.support, (D.c n * hf n) *
  pW (fA (fun w x => A w (d1 x)) fun w x => B w (d1 x)) (HS D.S (ex n + -ex D.n₀) (extendByZeroWhittaker W)) x
def DualWeightedWhittakerSum : G k 1 → ℂ := fun x => ∑ n ∈ D.c'.support, (D.c' n * hf n) *
  pW (fA (fun w x => A w (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹)) fun w x => B w (SymplecticTransfer.Jn 2 ℂ * d1 x⁻¹)) (HS D.S (ex n + ex D.n₀) fun v => tilde (extendByZeroWhittaker W v)) x
theorem gaussian_weighted_functional_equation (tg : ∀ χ : Hecke k, UH χ → ∃ e t l r, AtInf χ e t l r) (η : Measure (G k 1)) [η.IsHaarMeasure]
    [η.IsInvInvariant] [SFinite η] : ∀ W, UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W → ∀ A B, (∀ w, A w ∈ D.𝒲R w) →
    (∀ w, B w ∈ D.𝒲C w) → ∀ χ : Hecke k, UH χ → (∀ v ∈ D.S, χ.Unr v) →
    Integrable (fun x => WeightedWhittakerSum D W A B x * χ.χ (adelicDet x) * cexp (-(lg x : ℂ) ^ 2)) η ∧
    Integrable (fun x => DualWeightedWhittakerSum D W A B x⁻¹ * χ.χ (adelicDet x) * cexp (-(lg x : ℂ) ^ 2)) η ∧
    ∫ x, WeightedWhittakerSum D W A B x * χ.χ (adelicDet x) * cexp (-(lg x : ℂ) ^ 2) ∂η =
      ∫ x, DualWeightedWhittakerSum D W A B x⁻¹ * χ.χ (adelicDet x) * cexp (-(lg x : ℂ) ^ 2) ∂η := by
  obtain ⟨ν, hν, N⟩ := ex_nu k giMeas
  obtain ⟨c, -, C⟩ := euler_ex RankinSelbergTheory.Eu.euler inferInstance (fd_univ η) (sec_of ν)
  intro W hW A B hA hB χ u ur
  obtain ⟨e₀, t, l, r, ai⟩ := tg χ u
  obtain ⟨E, Ed, dE, pE, dEd, pEd, H⟩ := D.nice χ e₀ t l r u ur ai
  obtain ⟨P, Pd', ε, le, e, e', loc, ε1, s1, s2⟩ := sides D hW u ur
  obtain ⟨H1, H2⟩ := H P Pd' ε le
  choose! a b g1 g2 g3 g4 using H1
  have big : ∀ᶠ s in lR, D.x₀ ≤ s.re := tendsto_comap.eventually_ge_atTop _
  have ir : ∀ w x, ((χ.pow (-1)).re w x : ℂ) = chR (e₀ w) (-(t w * I)) x := fun w x => by
    rw [← Loc.realChar_inv _ _ x.ne_zero, ← Units.val_inv_eq_inv_val, ← ai.1, map_inv]; simp [Hecke.re, Hecke.pow]
  have ic : ∀ w x, ((χ.pow (-1)).co w x : ℂ) = chC (-l w) (-(r w * I)) x := fun w x => by
    rw [← Loc.chC_inv _ _ x.ne_zero, ← Units.val_inv_eq_inv_val, ← ai.2, map_inv]; simp [Hecke.co, Hecke.pow]
  have Z1 := fun m => zeta_integral_one_side (s1 a (big.mono fun s p => g1 s p)) m (fun w => kf1 (D.re w).1 (hA w))
    (fun w => kf1 (D.co w).1 (hB w)) ai.1 ai.2 C N
  have Z2 := fun m => zeta_integral_one_side (s2 b (big.mono fun s p => g3 s p)) m
    (fun w => kf2 (D.re w).1 (fun _ => D.uh _) (hA w)) (fun w => kf2 (D.co w).1 (fun _ => D.uh _) (hB w)) ir ic C N
  have h1 := (Z1 0).1
  have h2 := (Z2 0).1
  obtain ⟨T, d1', o1, z1⟩ := mellin_sum_finite_family D.c.support (fun n => D.c n * hf n) (fun n => ex n + -ex D.n₀)
    (fun m g => pW (fA (fun w x => A w (d1 x)) fun w x => B w (d1 x)) (HS D.S m (extendByZeroWhittaker W)) g) (fun g => (χ.χ (adelicDet g) : ℂ))
    (fun g s => (ad g : ℂ) ^ (s - 1 / 2)) (η := η) D.S e
    (fun s => c * ((∏ w, Zk (fun x => A w (d1 x)) (chR (e₀ w) (t w * I)) s) * ∏ w, Zk (fun x => B w (d1 x)) (chC (l w) (r w * I)) s)) a
    (fun u s => (χ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) fun m => (Z1 m).2
  obtain ⟨T', d2', o2, z2⟩ := mellin_sum_finite_family D.c'.support (fun n => D.c' n * hf n) (fun n => ex n + ex D.n₀)
    (fun m g => pW (fA (fun w x => A w (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹)) fun w x => B w (SymplecticTransfer.Jn 2 ℂ * d1 x⁻¹)) (HS D.S m fun v => tilde (extendByZeroWhittaker W v)) g)
    (fun g => ((χ.pow (-1)).χ (adelicDet g) : ℂ)) (fun g s => (ad g : ℂ) ^ (s - 1 / 2)) (η := η) D.S e'
    (fun s => c * ((∏ w, Zk (fun x => A w (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹)) (chR (e₀ w) (-(t w * I))) s) *
      ∏ w, Zk (fun x => B w (SymplecticTransfer.Jn 2 ℂ * d1 x⁻¹)) (chC (-l w) (-(r w * I))) s)) b
    (fun u s => ((χ.pow (-1)).loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) fun m => (Z2 m).2
  have nS : ∀ {T : Finset (AutomorphicTensorProduct.Pl k)}, Disjoint D.S T → ∀ v ∈ T, v ∉ D.S := fun d v m => Finset.disjoint_right.1 d m
  obtain ⟨L1, hL1⟩ : ∃ L : ℂ → ℂ, L = fun s => c * ((∏ w, Zk (fun x => A w (d1 x)) (chR (e₀ w) (t w * I)) s) *
    ∏ w, Zk (fun x => B w (d1 x)) (chC (l w) (r w * I)) s) * (E s * (∏ v ∈ T, e v s) *
      ∏ u ∈ D.S, ((χ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) ^ (-ex D.n₀) u) := ⟨_, rfl⟩
  obtain ⟨L2, hL2⟩ : ∃ L : ℂ → ℂ, L = fun s => c * ((∏ w, Zk (fun x => A w (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹)) (chR (e₀ w) (-(t w * I))) s) *
    ∏ w, Zk (fun x => B w (SymplecticTransfer.Jn 2 ℂ * d1 x⁻¹)) (chC (-l w) (-(r w * I))) s) * (Ed s * (∏ v ∈ T', e' v s) *
      ∏ u ∈ D.S, (((χ.pow (-1)).loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) ^ ex D.n₀ u) := ⟨_, rfl⟩
  have b1 : PolyBoundedInVerticalStrips D.α L1 := hL1 ▸ ((PolyBoundedInVerticalStrips.const _ _).mul h1).mul (((PolyBoundedInVerticalStrips.of dE pE).mul
    (PolyBoundedInVerticalStrips.prod _ fun v m => .of (loc v (nS d1' v m)).1 (loc v (nS d1' v m)).2.1)).mul (PolyBoundedInVerticalStrips.prod _ fun u _ => polyBoundedInVerticalStrips_monomial_zpow _ _ _ _))
  have b2 : PolyBoundedInVerticalStrips D.α L2 := hL2 ▸ ((PolyBoundedInVerticalStrips.const _ _).mul h2).mul (((PolyBoundedInVerticalStrips.of dEd pEd).mul
    (PolyBoundedInVerticalStrips.prod _ fun v m => .of (loc v (nS d2' v m)).2.2.1 (loc v (nS d2' v m)).2.2.2.1)).mul (PolyBoundedInVerticalStrips.prod _ fun u _ => polyBoundedInVerticalStrips_monomial_zpow _ _ _ _))
  have eq : ∀ s : ℂ, D.α < s.re → s.re < 1 - D.α → L1 s = L2 (1 - s) := fun s p q => by
    have fin := eventually_cofinite.1 (ε1.and (LocalCoefficients.BaseChangeRankOne.unr_ae χ))
    let U := (T ∪ T' ∪ fin.toFinset) \ D.S
    have g : ∀ v, v ∉ T ∪ T' ∪ fin.toFinset → (∀ s, ((D.φ.D v).map fun a => ε v a s).prod = 1) ∧ LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ.loc v) :=
      fun v m => by_contra fun k => m (Finset.mem_union_right _ (fin.mem_toFinset.2 k))
    have x1 : ∏ v ∈ T, e v s = ∏ v ∈ U, e v s := Finset.prod_subset (fun v m => by simp [U, m, nS d1' v m]) fun v m n => by
      rw [o1 v (Finset.mem_sdiff.1 m).2 n]; rfl
    have x2 : ∏ v ∈ T', e' v (1 - s) = ∏ v ∈ U, e' v (1 - s) := Finset.prod_subset (fun v m => by simp [U, m, nS d2' v m])
      fun v m n => by rw [o2 v (Finset.mem_sdiff.1 m).2 n]; rfl
    have x3 := Ai.fpS (S := D.S) (fun v => ((D.φ.D v).map fun a => ε v a s).prod) _ fun v m _ => (g v m).1 s
    have x4 := neg_one χ U fun v m => by
      by_cases h : v ∈ D.S
      · exact ur v h _ (by simp)
      · exact (g v fun k => m (Finset.mem_sdiff.2 ⟨k, h⟩)).2 _ (by simp)
    have x5 : ∏ u ∈ D.S, ((χ.loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(s - 1 / 2))) ^ (-ex D.n₀) u =
        ∏ u ∈ D.S, (((χ.pow (-1)).loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(1 - s - 1 / 2))) ^ ex D.n₀ u := by
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Pi.neg_apply, _root_.zpow_neg, ← _root_.inv_zpow, mul_inv, ← cpow_neg]
      congr 2
      · simp [Hecke.loc_apply, Hecke.pow]
      · congr 1; ring
    simp only [hL1, hL2, (D.re _).2 _ _ _ (hA _) s p q, (D.co _).2 _ _ _ (hB _) s p q, x1, x2, Finset.prod_mul_distrib]
    rw [H2 s p q, x3, x5, Finset.prod_congr rfl fun v m => (loc v (Finset.mem_sdiff.1 m).2).2.2.2.2 s]
    simp only [Finset.prod_mul_distrib]
    simp only [ai.1, ai.2, Units.val_neg, Units.val_one] at x4
    linear_combination (-(c * (∏ u ∈ D.S, (((χ.pow (-1)).loc u (SymplecticTransfer.unif u) : ℂ) * (SymplecticTransfer.qv u : ℂ) ^ (-(1 - s - 1 / 2))) ^ ex D.n₀ u) *
      (∏ w, Zk (fun x => A w (d1 x)) (chR (e₀ w) (t w * I)) s) * (∏ w, Zk (fun x => B w (d1 x)) (chC (l w) (r w * I)) s) *
      (∏ w, D.γR w (e₀ w) (t w) s) * (∏ w, D.γC w (l w) (r w) s) * (∏ v ∈ U, ((D.φ.D v).map fun a => ε v a s).prod) *
      Ed (1 - s) * ∏ v ∈ U, e v s)) * x4
  obtain ⟨x, hx⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.1 ((z1.and z2).and big)
  let β := max x 0 + 1
  have hb : ∀ s : ℂ, s.re = β → x < (s + 1 / 2).re := fun s p => by simp [p, β]; linarith [le_max_left x 0]
  have b0 : 1 ≤ β := by simp [β]
  have y1 : ∀ s : ℂ, s.re = β → Integrable (fun g => WeightedWhittakerSum D W A B g * χ.χ (adelicDet g) * cexp (s * lg g)) η ∧
      ∫ g, WeightedWhittakerSum D W A B g * χ.χ (adelicDet g) * cexp (s * lg g) ∂η = L1 (s + 1 / 2) := fun s p => by
    obtain ⟨⟨i, -⟩, j⟩ := hx _ (hb s p)
    have i' := i.1
    have j' := i.2
    simp only [add_sub_cancel_right, ad_exp] at i' j'
    refine ⟨i', ?_⟩
    have pe := pol_eq D.c χ (-ex D.n₀) (s + 1 / 2)
    simp only [add_sub_cancel_right] at pe
    refine j'.trans ?_
    rw [pe]; simp only [hL1, add_sub_cancel_right]; rw [g2 _ j]; ring
  have y2 : ∀ s : ℂ, s.re = -β → Integrable (fun g => DualWeightedWhittakerSum D W A B g⁻¹ * χ.χ (adelicDet g) * cexp (s * lg g)) η ∧
      ∫ g, DualWeightedWhittakerSum D W A B g⁻¹ * χ.χ (adelicDet g) * cexp (s * lg g) ∂η = L2 (1 - (s + 1 / 2)) := fun s p => by
    obtain ⟨⟨-, ⟨i, j⟩⟩, q⟩ := hx (-s + 1 / 2) (hb _ (by simp [p]))
    have k : ∀ g : G k 1, DualWeightedWhittakerSum D W A B g⁻¹ * (χ.pow (-1)).χ (adelicDet g⁻¹) * (ad g⁻¹ : ℂ) ^ (-s + 1 / 2 - 1 / 2) =
        DualWeightedWhittakerSum D W A B g⁻¹ * χ.χ (adelicDet g) * cexp (s * lg g) := fun g => by simp [ad_exp, logAbsDet_inv, adelicDet_inv, Hecke.pow]
    refine ⟨i.comp_inv.congr (.of_forall k), ?_⟩
    simp only [← k]
    rw [integral_inv_eq_self fun g => DualWeightedWhittakerSum D W A B g * (χ.pow (-1)).χ (adelicDet g) * (ad g : ℂ) ^ (-s + 1 / 2 - 1 / 2),
      show 1 - (s + 1 / 2) = -s + 1 / 2 by ring]
    refine j.trans ?_
    rw [pol_eq D.c' (χ.pow (-1)) (ex D.n₀) (-s + 1 / 2)]; simp only [hL2]; rw [g4 _ q]; ring
  exact ⟨gauss_int (y1 β rfl).1, gauss_int (b := -β) (y2 (-β : ℝ) rfl).1, glue D.a1 b0 b1 b2 eq (y1 β rfl).1
    (y2 (-β : ℝ) rfl).1 (fun s p => (y1 s p).2) fun s p => (y2 s p).2⟩
end CyclicBaseChange.E.LaurentConverseDatum
end
end
section
open MeasureTheory Filter Topology Complex Set NumberField Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.LaurentConverseDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Cp BaseChangeAndInduction.GL2ConverseAnalysis RankinSelbergTheory RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
variable {k : Fld} [NumberField k]
variable (D : Dat k) {W : UnitaryConverseTheorem.LocalFunctionFamily₃ D.S 2} (g : G2 k) (f : AutomorphicTensorProduct.Pl k → ℤ)

theorem ph1 (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (x : G k 1) :
    pW (fA (fun w x => SymplecticTransfer.rt (g.1.1 w) (D.WR w) (d1 x)) fun w x => SymplecticTransfer.rt (g.1.2 w) (D.WC w) (d1 x))
      (HS D.S f (extendByZeroWhittaker (fun v => SymplecticTransfer.rt (cp v.1 g.2) (W v)))) x = iS D.S f x * GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (e2 x * g) := by
  have e : ∀ v, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (cp v x.2) = cp v (e2 x).2 := fun v => (emb_map _ _).symm
  rw [pW, hs_eq x (by simp only [e]; exact spherical_eventually_eq_one (hW.rt hF g.2).2 _), GlobalWhittakerGL2, UnitaryConverseTheorem.productOutside_def, fA]
  simp only [diagOne_glOneEntry, e, SymplecticTransfer.rightTranslate_apply₂, Prod.snd_mul, map_mul]
  rw [mul_left_comm]; congr 2
  exact finprod_congr fun v => by rw [extendByZeroWhittaker, dif_neg v.2]; rfl
theorem pd1 (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (x : G k 1) :
    pW (fA (fun w x => SymplecticTransfer.rt (g.1.1 w) (D.WR w) (SymplecticTransfer.Jn 2 ℝ * d1 x⁻¹)) fun w x => SymplecticTransfer.rt (g.1.2 w) (D.WC w) (SymplecticTransfer.Jn 2 ℂ * d1 x⁻¹))
      (HS D.S f fun v => tilde (extendByZeroWhittaker (fun v => SymplecticTransfer.rt (cp v.1 g.2) (W v)) v)) x⁻¹ =
      iS D.S f x⁻¹ * GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 x * g) := by
  have e : ∀ v, SymplecticTransfer.Jn 2 _ * SymplecticTransfer.invTranspose (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb one_le_two (cp v (x⁻¹).2)) = cp v (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 x).2 := fun v => by
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_embed, Prod.snd_mul, map_mul, localComponent_rationalPoint, J_map]; congr 1
    refine Eq.trans (congrArg _ ?_) (emb_map _ _).symm
    rw [Prod.snd_inv, map_inv]; ext i j; rw [Subsingleton.elim i j]; simp [SymplecticTransfer.invTranspose]
  rw [pW, hs_eq x⁻¹ (by simp only [RankinSelbergTheory.tilde_eq, e]; exact spherical_eventually_eq_one (hW.rt hF g.2).2 _), GlobalWhittakerGL2, UnitaryConverseTheorem.productOutside_def, fA]
  simp only [RankinSelbergTheory.tilde_eq, e]
  simp only [← glOneEntry_inv, diagOne_glOneEntry, SymplecticTransfer.rightTranslate_apply₂, Prod.fst_inv, Prod.snd_inv, Pi.inv_apply, inv_inv]
  rw [mul_left_comm]; congr 2
  · congr 1 <;> refine Finset.prod_congr rfl fun w _ => ?_ <;> congr 1 <;>
      exact congrArg (· * _ * _) (J_map _).symm
  · exact finprod_congr fun v => by rw [extendByZeroWhittaker, dif_neg v.2, Prod.snd_mul (_ * _), map_mul]; rfl
def WeightedIndicatorSum : G k 1 → ℂ := fun x => ∑ n ∈ D.c.support, (D.c n * hf n) * iS D.S (ex n + -ex D.n₀) x
def DualWeightedIndicatorSum : G k 1 → ℂ := fun x => ∑ n ∈ D.c'.support, (D.c' n * hf n) * iS D.S (ex n + ex D.n₀) x
theorem integrand_eq_indicatorSum_mul_globalWhittaker (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (x : G k 1) :
    WeightedWhittakerSum D (fun v => SymplecticTransfer.rt (cp v.1 g.2) (W v)) (fun w => SymplecticTransfer.rt (g.1.1 w) (D.WR w)) (fun w => SymplecticTransfer.rt (g.1.2 w) (D.WC w)) x =
      WeightedIndicatorSum D x * GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (e2 x * g) := by
  rw [WeightedWhittakerSum, WeightedIndicatorSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by rw [ph1 D g _ hF hW]; ring
theorem dualIntegrand_eq_dualIndicatorSum_mul_globalWhittaker (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (x : G k 1) :
    DualWeightedWhittakerSum D (fun v => SymplecticTransfer.rt (cp v.1 g.2) (W v)) (fun w => SymplecticTransfer.rt (g.1.1 w) (D.WR w)) (fun w => SymplecticTransfer.rt (g.1.2 w) (D.WC w)) x⁻¹ =
      DualWeightedIndicatorSum D x⁻¹ * GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 x * g) := by
  rw [DualWeightedWhittakerSum, DualWeightedIndicatorSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by rw [pd1 D g _ hF hW]; ring
theorem cen (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) (a : kˣ) (h : G2 k) :
    ‖GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (GeneralLinearGroup.scalar _ a) * h)‖ = ‖GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) h‖ := by
  rw [← adelicScalar_principalIdele]
  simp only [GlobalWhittakerGL2, norm_mul, norm_prod, UnitaryConverseTheorem.productOutside_def]
  rw [show ∀ z, ‖z‖ = normHom (α := ℂ) z from fun _ => rfl, show ∀ z, ‖z‖ = normHom (α := ℂ) z from fun _ => rfl,
    map_finprod _ (UnitaryConverseTheorem.finite_mulSupport_local_factors hW.2 _), map_finprod _ (UnitaryConverseTheorem.finite_mulSupport_local_factors hW.2 _)]
  congr 1
  · congr 1 <;> refine Finset.prod_congr rfl fun w _ => ?_
    · exact (congrArg _ ((D.re w).1.cen _ (D.hWR w).1 _ _)).trans ((norm_mul _ _).trans ((congrArg (· * _) (D.uh _)).trans (one_mul _)))
    · exact (congrArg _ ((D.co w).1.cen _ (D.hWC w).1 _ _)).trans ((norm_mul _ _).trans ((congrArg (· * _) (D.uh _)).trans (one_mul _)))
  · refine finprod_congr fun v => ?_
    obtain ⟨g, w, sp⟩ := LocalWhittakerBounds₃.rho_spec D.φ v.2
    obtain ⟨Λ, S⟩ := RankinSelbergTheory.isIrreducibleGeneric_of_generic g (CuspFormLocalComponents₂.psi_good v.1).1 (CuspFormLocalComponents₂.psi_good v.1).2 w
    obtain ⟨y, e⟩ := LocalWhittakerBounds₃.wf_of_mem S (hW.1 v)
    have c := cc_spec (x := ptV k v.1) g
    rw [← multisetCentralChar_support (by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simp), sp, (D.loc v v.2).2] at c
    rw [e, Prod.snd_mul, map_mul, show cp v.1 (scA (principalIdele₂ k a) : G2 k).2 = GeneralLinearGroup.scalar _ _ from (scalar_map' (ev v.1) _).symm]
    have c' : ∀ z y, (rho D.φ v.1).π (GeneralLinearGroup.scalar _ z) y = (D.ω.loc v.1 z : ℂ) • y := fun z y =>
      LinearMap.congr_fun (c z) y
    simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul, Module.End.mul_apply, c', map_smul, smul_eq_mul, normHom_apply, Hecke.loc_apply, D.uh _, one_mul]

def tV (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (a : UnitsOfValuation D.S f) (h : G2 k) : ℂ := GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k * dk1 ((a : kˣ) : k)) * h)
theorem v_bd (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) :
    (∀ h, Summable fun a => ‖tV D f (UnitaryConverseTheorem.productOutside W) a h‖) ∧ Continuous fun h => ∑' a, tV D f (UnitaryConverseTheorem.productOutside W) a h := by
  rcases isEmpty_or_nonempty (UnitsOfValuation D.S f) with n | ⟨⟨β⟩⟩
  · exact ⟨fun _ => .of_finite, by simpa using continuous_const⟩
  let i : UnitsOfValuation D.S f → SU D.S := fun a => ⟨β * a.1⁻¹, fun u m => by
    simp [β.2 u m, a.2 u m, (zpow_pos (SymplecticTransfer.residueCard_pos₃ u) _).ne']⟩
  have inj : Function.Injective i := fun a b e => Subtype.ext (by simpa [i] using e)
  let γ := rationalToAdelicGL₄ k _ (dk1 ((β.1⁻¹ : kˣ) : k) * SymplecticTransfer.Jn 2 k)
  have e : ∀ a h, ‖tV D f (UnitaryConverseTheorem.productOutside W) a h‖ = ‖GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (dk1 ((i a : kˣ) : k)) * (γ * h))‖ := fun a h => by
    rw [tV, ← cen D hW a.1 (_ * (γ * h)), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 4; ext1
    simp only [Units.val_mul, antidiagonal_two_val, diagOne_unit_val]
    ext p q; fin_cases p <;> fin_cases q <;> simp [mul_apply, i]
    field_simp
  refine ⟨fun h => (by simp only [e]; exact (sum_pure D hF hW (γ * h)).comp_injective inj),
    continuous_iff_continuousAt.2 fun h₀ => ?_⟩
  obtain ⟨Ω, c, n⟩ := exists_compact_mem_nhds (γ * h₀)
  obtain ⟨t, C, B, ts, t0, c0, hb⟩ := norm_globalWhittaker_sUnit_translate_le D hF hW (c.image continuous_snd)
  obtain ⟨M, hM⟩ := c.exists_bound_of_continuousOn LocalWhittakerBounds₃.hI_cont.continuousOn
  refine (continuousOn_tsum (s := (γ * ·) ⁻¹' Ω) (u := fun a => C * M ^ B * t (i a)) (fun a =>
    ((continuous_globalWhittakerGL2 D hF hW.mem).comp (continuous_const.mul continuous_id)).continuousOn)
    ((ts.comp_injective inj).mul_left _) fun a h m => ?_).continuousAt ((continuous_const.mul continuous_id).continuousAt n)
  refine (e a h).trans_le ((hb _ _ ⟨_, m, rfl⟩).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ c0) (t0 _)))
  exact pow_le_pow_left₀ (zero_le_one.trans (LocalWhittakerBounds₃.hI_one_le _)) ((le_abs_self _).trans (hM _ m)) _

def V1 (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (h : G2 k) : ℂ := ∑' a : kˣ, wd D a * GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k * dk1 (a : k)) * h)
theorem v1 (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) (hW : UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W) :
    (∀ h, Summable fun a : kˣ => ‖wd D a * GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k * dk1 (a : k)) * h)‖) ∧
      Continuous (V1 D (UnitaryConverseTheorem.productOutside W)) := by
  have H := fun h => wt_sum (J := D.c'.support) (x := fun n => D.c' n * hf n) (A := fun n => UnitsOfValuation D.S (-(ex n + ex D.n₀)))
    (f := fun a : kˣ => GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k * dk1 (a : k)) * h)) fun n _ => (v_bd D _ hF hW).1 h
  have e : V1 D (UnitaryConverseTheorem.productOutside W) = fun h => ∑ n ∈ D.c'.support, (D.c' n * hf n) *
      ∑' a, tV D (-(ex n + ex D.n₀)) (UnitaryConverseTheorem.productOutside W) a h := funext fun h => (H h).2
  refine ⟨fun h => (H h).1, ?_⟩
  rw [e]; exact continuous_finset_sum _ fun n _ => continuous_const.mul (v_bd D _ hF hW).2
theorem uv (tg : ∀ χ : Hecke k, UH χ → ∃ e t l r, AtInf χ e t l r) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) :
    ∀ W, UnitaryConverseTheorem.Pure (WhittakerSpan D.φ) W → ∀ g, U1 D (UnitaryConverseTheorem.productOutside W) g = V1 D (UnitaryConverseTheorem.productOutside W) g := by
  obtain ⟨η, η1, η2, η3⟩ := exists_invInvariant_haar_glOne (k := k)
  have H := gaussian_weighted_functional_equation D tg η
  refine fun W hW g => ?_
  replace H := H _ (hW.rt hF g.2) _ _ (fun w => (D.re w).1.rt _ (D.hWR w).1 (g.1.1 w)) fun w => (D.co w).1.rt _ (D.hWC w).1 (g.1.2 w)
  simp only [integrand_eq_indicatorSum_mul_globalWhittaker D g hF hW, dualIntegrand_eq_dualIndicatorSum_mul_globalWhittaker D g hF hW] at H
  let Ψ : G k 1 → ℂ := fun x => (WeightedIndicatorSum D x * GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (e2 x * g) -
    DualWeightedIndicatorSum D x⁻¹ * GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 x * g)) * cexp (-(lg x : ℂ) ^ 2)
  obtain ⟨i1, i2, -⟩ := H (Hecke.one k) (fun _ => by simp [Hecke.one]) fun v _ x _ => by simp [Hecke.loc_apply, Hecke.one]
  have z := tsum_eq_zero_of_char_integrals_vanish (η := η) (Ψ := Ψ) (T := fun x => (U1 D (UnitaryConverseTheorem.productOutside W) (e2 x * g) - V1 D (UnitaryConverseTheorem.productOutside W) (e2 x * g)) *
      cexp (-(lg x : ℂ) ^ 2)) ((i1.sub i2).congr (.of_forall fun x => by simp [Ψ, Hecke.one]; ring))
    (fun χ u t => ?_) ((((summable_weighted_globalWhittakerGL2 D hF hW.mem).2.1.comp (e2_cont.mul continuous_const)).sub
      ((v1 D hF hW).2.comp (e2_cont.mul continuous_const))).mul (by have := continuous_logAbsDet₃ (k := k); fun_prop)) ?_
  · simpa [e2_one, sub_eq_zero] using z
  · let χ' : Hecke k := ⟨(χ.comp scH).toHomUnits, Units.isEmbedding_val₀.continuous_iff.2 (u.1.comp continuous_adelicScalar), fun a =>
      Units.ext (t _ ⟨_, (adelicScalar_principalIdele a).symm⟩)⟩
    have e : ∀ x, (χ'.χ (adelicDet x) : ℂ) = χ x := fun x => congrArg χ (adelicScalar_adelicDet x)
    by_cases ur : ∀ v ∈ D.S, χ'.Unr v
    · obtain ⟨j1, j2, j3⟩ := H χ' (fun a => u.2 _) ur
      simp only [e] at j1 j2 j3
      rw [← sub_eq_zero, ← integral_sub j1 j2] at j3
      rw [← j3]; exact integral_congr_ae (.of_forall fun x => by simp only [Ψ]; ring)
    · simp only [Hecke.Unr, not_forall] at ur
      obtain ⟨v, m, y, n, ne⟩ := ur
      let j : G k 1 := scA (localIdeleEmbedding₂ v y)
      have j2 : ∀ u, cp u j.2 = GeneralLinearGroup.scalar _ (evI u (localIdeleEmbedding₂ v y)) := fun u => (scalar_map' (ev u) _).symm
      have j3 : ∀ u, ‖(cp u j.2).val.det‖ = 1 := fun u => by
        rw [j2]; by_cases h : u = v
        · subst h; simp [coe_ideleComponent₃, localIdeleEmbedding₂]; exact (congrArg _ (ev_update_self u 1 y.val)).trans n
        · simp [coe_ideleComponent₃, localIdeleEmbedding₂]; exact (congrArg Norm.norm (ev_update_ne h 1 y.val)).trans (by simp)
      have j4 : ∀ m x, iS D.S m (j * x) = iS D.S m x := fun m x => by
        simp only [iS_eq, Prod.snd_mul, map_mul, Units.val_mul, det_mul, norm_mul, j3, one_mul]
      have j5 : ∀ γ x, GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (γ * e2 (j * x) * g) = GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (γ * e2 x * g) := fun γ x => by
        have a : (e2 j).1 = 1 := by simp [e2, j, scA, localIdeleEmbedding₂]; exact ⟨rfl, rfl⟩
        simp only [GlobalWhittakerGL2, e2_mul, Prod.fst_mul, a, one_mul]; congr 1
        refine UnitaryConverseTheorem.apply_congr hW.mem fun u hu => ?_
        have : cp u (e2 j).2 = 1 := (emb_map _ _).trans (by
          rw [show GeneralLinearGroup.map (ev u) j.2 = _ from j2 u, show evI u (localIdeleEmbedding₂ v y) = 1 from
            Units.ext (ev_update_ne (fun h : u = v => hu (by rw [h]; exact m)) 1 y.val), map_one, map_one])
        simp only [Prod.snd_mul, map_mul, this, one_mul]
      have j6 : ∀ x, Ψ (j * x) = Ψ x := fun x => by
        have l : lg j = 0 := by rw [lg, ad, adelicDet_adelicScalar_fin_one, ideleNorm_localIdeleInclusion, n, Real.log_one]
        have := j5 1 x
        simp only [one_mul] at this
        have k : DualWeightedIndicatorSum D (j * x)⁻¹ = DualWeightedIndicatorSum D x⁻¹ := by
          simp only [DualWeightedIndicatorSum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← j4 _ (j * x)⁻¹]; congr 2; rw [comm1 j x, _root_.mul_inv_rev, mul_inv_cancel_left]
        have k' : WeightedIndicatorSum D (j * x) = WeightedIndicatorSum D x := by simp only [WeightedIndicatorSum, j4]
        simp only [Ψ, k', j5, this, k, logAbsDet_mul₂, l, zero_add]
      have := integral_mul_left_eq_self (μ := η) (fun x => χ x * Ψ x) j
      simp only [map_mul, j6, mul_assoc, integral_const_mul] at this
      exact (mul_eq_zero.1 (show (χ j - 1) * _ = 0 by rw [sub_mul, this, one_mul, sub_self])).resolve_left fun h => ne (Units.ext ((congrArg _ (χ'.loc_apply v y)).trans (sub_eq_zero.1 h)))
  · have o : ∀ᶠ x : G k 1 in 𝓝 1, ∀ u ∈ D.S, ‖(cp u x.2).val.det‖ = 1 := (eventually_all_finset _).2 fun u _ =>
      ((SymplecticTransfer.integralGLSubgroup_open.preimage ((SymplecticTransfer.glMap_cont (ev_cont u)).comp continuous_snd)).eventually_mem
        (show cp u (1 : G k 1).2 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 1) by simp [one_mem])).mono fun x m => SymplecticTransfer.norm_det_K m
    filter_upwards [o] with x hx
    rw [sum_sc fun γ => Ψ (γ * x)]
    have a1 : ∀ a : kˣ, WeightedIndicatorSum D (sc a * x) = w D a := fun a => by
      simp only [WeightedIndicatorSum, w, wt, sub_eq_add_neg]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [iS_eq]
      have : (∀ u ∈ D.S, ‖(cp u (sc a * x).2).val.det‖ = SymplecticTransfer.qv u ^ (-(ex n + -ex D.n₀) u)) ↔ a ∈ UnitsOfValuation D.S (ex n + -ex D.n₀) :=
        forall₂_congr fun u m => by rw [norm_det_scalar_mul, hx u m, mul_one]
      simp only [this]
      split_ifs <;> simp
    have a2 : ∀ a : kˣ, DualWeightedIndicatorSum D (sc a * x)⁻¹ = wd D a := fun a => by
      simp only [DualWeightedIndicatorSum, wd, wt]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [iS_eq]
      have : (∀ u ∈ D.S, ‖(cp u (sc a * x)⁻¹.2).val.det‖ = SymplecticTransfer.qv u ^ (-(ex n + ex D.n₀) u)) ↔ a ∈ UnitsOfValuation D.S (-(ex n + ex D.n₀)) :=
        forall₂_congr fun u m => by
          rw [norm_det_inv₂, norm_det_scalar_mul, hx u m, mul_one, inv_eq_iff_eq_inv, Pi.neg_apply, neg_neg, _root_.zpow_neg, inv_inv]
      simp only [this]
      split_ifs <;> simp
    have e3 : ∀ a : kˣ, GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (e2 (sc a * x) * g) = GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (dk1 (a : k)) * (e2 x * g)) := fun a => by
      rw [e2_mul, e2_sc, mul_assoc]
    have e4 : ∀ a : kˣ, GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k) * e2 (sc a * x) * g) =
        GlobalWhittakerGL2 D (UnitaryConverseTheorem.productOutside W) (rationalToAdelicGL₄ k _ (SymplecticTransfer.Jn 2 k * dk1 (a : k)) * (e2 x * g)) := fun a => by
      rw [e2_mul, e2_sc]; simp only [map_mul, mul_assoc]
    have l : ∀ a, lg (sc a * x) = lg x := fun a => by rw [logAbsDet_mul₂, @Lat.lg _ cg1 _ _ _ _ lat (sc a) ⟨_, rfl⟩, zero_add]
    simp only [Ψ, a1, a2, e3, e4, l]
    have s1 := ((summable_weighted_globalWhittakerGL2 D hF hW.mem).1 (e2 x * g)).of_norm
    have s2 := ((v1 D hF hW).1 (e2 x * g)).of_norm
    rw [tsum_mul_right, s1.tsum_sub s2]
    rfl
theorem exists_r {ι : Type} (J : Finset ι) (f : ι → AutomorphicTensorProduct.Pl k) (p : ι → ℝ) (hp : ∀ i ∈ J, 0 < p i) :
    ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ i ∈ J, SymplecticTransfer.qv (f i) ^ (-(r : ℤ)) ≤ p i := by
  have : ∀ i, ∃ r : ℕ, i ∈ J → ∀ r' : ℕ, r ≤ r' → SymplecticTransfer.qv (f i) ^ (-(r' : ℤ)) ≤ p i := fun i => by
    by_cases h : i ∈ J
    · have q1 := SymplecticTransfer.one_lt_residueCard₇ (f i)
      have q0 := SymplecticTransfer.residueCard_pos₃ (f i)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (hp i h) (inv_lt_one_of_one_lt₀ q1)
      refine ⟨n, fun _ r' hr => ?_⟩
      rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
      exact (pow_le_pow_of_le_one (inv_nonneg.2 q0.le) (inv_lt_one_of_one_lt₀ q1).le hr).trans hn.le
    · exact ⟨0, fun c => absurd c h⟩
  choose r hr using this
  exact ⟨J.sup r, fun r' h i hi => hr i hi r' ((Finset.le_sup hi).trans h)⟩
theorem diagonal_mul_lowerUnipotent {a : k} (ha : a ≠ 0) (b : k) : dk1 a * lowerUnipotentGL2₂ b = lowerUnipotentGL2₂ (b / a) * dk1 a := by
  apply Units.ext
  simp only [Units.val_mul, diagOne_val ha, lowerUnipotent_val₄]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, div_mul_cancel₀ _ ha]
theorem Jn_mul_dk1_mul_nL {a : k} (ha : a ≠ 0) (b : k) : SymplecticTransfer.Jn 2 k * dk1 a * lowerUnipotentGL2₂ b = nU (b / a) * (SymplecticTransfer.Jn 2 k * dk1 a) := by
  apply Units.ext
  simp only [Units.val_mul, antidiagonal_two_val, diagOne_val ha, upperUnipotent_val₅, lowerUnipotent_val₄]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, div_mul_cancel₀ _ ha]
theorem lowB (tg : ∀ χ : Hecke k, UH χ → ∃ e t l r, AtInf χ e t l r) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) :
    ∃ r₀ : ℕ, ∀ r, r₀ ≤ r → ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∀ q : k, InP D.S r q → ∀ g, U D ξ (rationalToAdelicGL₄ k _ (lowerUnipotentGL2₂ q) * g) = U D ξ g := by
  have H := uv D tg hF
  have τ0 : ∀ u : AutomorphicTensorProduct.Pl k, 0 < ‖AdelicSymplecticBasics.toV u (D.τ : k)‖ := fun u => norm_pos_iff.2 ((map_ne_zero _).2 D.τ.ne_zero)
  obtain ⟨r₀, hr₀⟩ := exists_r (D.S ×ˢ D.c'.support) (fun i => i.1)
    (fun i => ‖AdelicSymplecticBasics.toV i.1 (D.τ : k)‖ * SymplecticTransfer.qv i.1 ^ (ex i.2 + ex D.n₀) i.1)
    fun i _ => mul_pos (τ0 _) (zpow_pos (SymplecticTransfer.residueCard_pos₃ _) _)
  refine ⟨r₀, fun r hr ξ hξ q hq => ?_⟩
  refine UnitaryConverseTheorem.Pif_ind (p := fun ξ => ∀ g, U D ξ (rationalToAdelicGL₄ k _ (lowerUnipotentGL2₂ q) * g) = U D ξ g) (fun W hW g => ?_) (fun g => by simp only [U, U1_zero])
    (fun x a y b p p' g => ?_) (fun s x a p g => by simp only [U, U1_smul] at p ⊢; rw [p]) hξ
  · unfold U
    rw [← mul_assoc, ← map_mul, diagonal_mul_lowerUnipotent D.τ.ne_zero, map_mul, mul_assoc, H W hW, H W hW]
    unfold V1
    refine tsum_congr fun a => ?_
    by_cases h0 : wd D a = 0
    · simp [h0]
    congr 1
    rw [← mul_assoc, ← map_mul, Jn_mul_dk1_mul_nL a.ne_zero, map_mul, mul_assoc, globalWhittakerGL2_upperUnipotent_mul D hW.mem _ fun u m => ?_]
    obtain ⟨n, hn, ma⟩ := wt_ne h0
    have q0 := SymplecticTransfer.residueCard_pos₃ u
    have b := hr₀ r hr (u, n) (Finset.mem_product.2 ⟨m, hn⟩)
    simp only at b
    have ha := ma u m
    rw [map_div₀, map_div₀, norm_div, norm_div, ha, Pi.neg_apply, neg_neg, div_div, div_le_one (mul_pos (τ0 u) (zpow_pos q0 _))]
    exact ((vle_iff _ r).1 (hq u m)).trans b
  · simp only [U] at p p' ⊢
    rw [U1_add D hF a b, U1_add D hF a b, p, p']
end CyclicBaseChange.E.LaurentConverseDatum
end
end
section
open NumberField Filter MeasureTheory Complex Topology Metric
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.LaurentConverseDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Cp
variable {k : Fld} [NumberField k]
def Phi (D : Dat k) (r : ℕ) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (g : G2 k) : ℂ :=
  U D ξ ((rationalToAdelicGL₄ k (Fin 2) (Classical.epsilon fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2))⁻¹ * g)
def LowAt (D : Dat k) (r : ℕ) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) : Prop :=
  ∀ c : k, InP D.S r c → ∀ g, U D ξ (rationalToAdelicGL₄ k (Fin 2) (lowerUnipotentGL2₂ c) * g) = U D ξ g
theorem U_gam (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (γ : GL (Fin 2) k) (hγ : InCongruenceSubgroup D.S r (rationalToAdelicGL₄ k (Fin 2) γ).2) (g : G2 k) :
    U D ξ (rationalToAdelicGL₄ k (Fin 2) γ * g) = U D ξ g :=
  inv_gen hr D.ne (U D ξ) (fun b hb => whittakerSeries_upperUnipotent_mul D hξ b hb) hL (fun a ha hu => whittakerSeries_diagonal_mul D ξ a ha hu) γ
    ((inCongruenceSubgroup_rational_iff_entries γ).1 hγ) g
theorem phi_eq (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (γ : GL (Fin 2) k) (g : G2 k) (hγ : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2) :
    Phi D r ξ g = U D ξ ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2
  have h0 : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g).2 :=
    Classical.epsilon_spec (p := fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2) ⟨γ, hγ⟩
  have e : (rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g = rationalToAdelicGL₄ k (Fin 2) (γ0⁻¹ * γ) * ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g) := by
    rw [map_mul, map_inv]; group
  have hd : InCongruenceSubgroup D.S r (rationalToAdelicGL₄ k (Fin 2) (γ0⁻¹ * γ)).2 := by
    have := inCongruenceSubgroup_mul_inv hr h0 hγ
    convert this using 1
    rw [map_mul, map_inv]
    simp only [Prod.snd_mul, Prod.snd_inv, mul_inv_rev, inv_inv]
    group
  show U D ξ ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g) = _
  rw [e, U_gam D hξ hr hL _ hd]
theorem extension_eq_whittakerSeries (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (g : G2 k) (hg : InCongruenceSubgroup D.S r g.2) : Phi D r ξ g = U D ξ g := by
  rw [phi_eq D hξ hr hL 1 g (by simpa using hg), map_one, inv_one, one_mul]
theorem phi_rat (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hW : WAt D.S r) (η : GL (Fin 2) k) (g : G2 k) : Phi D r ξ (rationalToAdelicGL₄ k (Fin 2) η * g) = Phi D r ξ g := by
  obtain ⟨γ, hγ⟩ := hW g.2
  have e : (rationalToAdelicGL₄ k (Fin 2) (η * γ))⁻¹ * (rationalToAdelicGL₄ k (Fin 2) η * g) = (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g := by
    rw [map_mul]; group
  rw [phi_eq D hξ hr hL γ g hγ, phi_eq D hξ hr hL (η * γ) _ (by rw [e]; exact hγ), e]
theorem extension_rightTranslate₂ (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hW : WAt D.S r) (h : UnitaryConverseTheorem.GLFiniteAdeles k 2) (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S 2) (g : G2 k) :
    Phi D r (SymplecticTransfer.rt h ξ) g = Phi D r ξ (g * ((1, h) : G2 k)) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2
  have h0 : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g).2 := by
    obtain ⟨γ, hγ⟩ := hW g.2
    exact Classical.epsilon_spec (p := fun γ : GL (Fin 2) k => InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2) ⟨γ, hγ⟩
  have h1 : InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * (g * ((1, h) : G2 k))).2 := by
    rw [← mul_assoc, Prod.snd_mul]; exact inCongruenceSubgroup_mul_awayFromS h0 hh
  show U D (SymplecticTransfer.rt h ξ) ((rationalToAdelicGL₄ k (Fin 2) γ0)⁻¹ * g) = _
  rw [whittakerSeries_rightTranslate₂, phi_eq D hξ hr hL γ0 _ h1, mul_assoc]
theorem phi_cont (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hU : Continuous (U D ξ)) : Continuous (Phi D r ξ) := by
  rw [continuous_iff_continuousAt]
  intro g0
  obtain ⟨γ, hγ⟩ := wAt (S := D.S) hr g0.2
  have hc : Continuous fun g : G2 k => (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g := continuous_const.mul continuous_id
  have hO : {g : G2 k | InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * g).2} ∈ 𝓝 g0 :=
    ((isOpen_inCongruenceSubgroup D.S r).preimage (continuous_snd.comp hc)).mem_nhds hγ
  refine ((hU.comp hc).continuousAt).congr ?_
  filter_upwards [hO] with g hg
  exact (phi_eq D hξ hr hL γ g hg).symm
theorem moderateGrowth_extension (D : Dat k) {ξ} (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)) {r : ℕ} (hr : 1 ≤ r) (hL : LowAt D r ξ)
    (hM : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (U D ξ)) : UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (Phi D r ξ) := by
  intro Ω hΩ
  have hopen : ∀ γ : GL (Fin 2) k, IsOpen {x : UnitaryConverseTheorem.GLFiniteAdeles k 2 | InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹.2 * x)} := fun γ =>
    (isOpen_inCongruenceSubgroup D.S r).preimage (continuous_const.mul continuous_id)
  obtain ⟨t, ht⟩ := hΩ.elim_finite_subcover _ hopen fun x _ => Set.mem_iUnion.2 (wAt (S := D.S) hr x)
  have hb : ∀ γ : GL (Fin 2) k, ∃ C A : ℝ, ∀ b : G2 k, b.2 ∈ (fun x => (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹.2 * x) '' Ω →
      ‖U D ξ b‖ ≤ C * UnitaryConverseTheorem.hI b ^ A := fun γ => hM _ (hΩ.image (continuous_const.mul continuous_id))
  choose C A hCA using hb
  set c : GL (Fin 2) k → ℝ := fun γ => 1 + 2 * UnitaryConverseTheorem.nI (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ + 2 * UnitaryConverseTheorem.nI ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹)⁻¹
  have hc1 : ∀ γ, 1 ≤ c γ := fun γ => by
    have := archNorm_nonneg₂ (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹; have := archNorm_nonneg₂ ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹)⁻¹; simp only [c]; linarith
  set A' : ℝ := ∑ γ ∈ t, |A γ|
  refine ⟨∑ γ ∈ t, |C γ| * c γ ^ |A γ|, A', fun a ha => ?_⟩
  obtain ⟨γ, hγt, hγ⟩ : ∃ γ ∈ t, InCongruenceSubgroup D.S r ((rationalToAdelicGL₄ k (Fin 2) γ)⁻¹.2 * a.2) := by
    have := ht ha; simp only [Set.mem_iUnion] at this; obtain ⟨γ, hγt, h⟩ := this; exact ⟨γ, hγt, h⟩
  set b := (rationalToAdelicGL₄ k (Fin 2) γ)⁻¹ * a
  have hΦ : Phi D r ξ a = U D ξ b := phi_eq D hξ hr hL γ a hγ
  have hbI : UnitaryConverseTheorem.hI b ≤ c γ * UnitaryConverseTheorem.hI a := hI_mul _ a
  have hb1 := hI_ge b
  have ha1 := hI_ge a
  have hU := hCA γ b ⟨a.2, ha, rfl⟩
  rw [hΦ]
  calc ‖U D ξ b‖ ≤ C γ * UnitaryConverseTheorem.hI b ^ A γ := hU
    _ ≤ |C γ| * UnitaryConverseTheorem.hI b ^ |A γ| := mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow_of_exponent_le hb1 (le_abs_self _)) (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    _ ≤ |C γ| * (c γ * UnitaryConverseTheorem.hI a) ^ |A γ| := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) hbI (abs_nonneg _)) (abs_nonneg _)
    _ = |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ |A γ| := by
        rw [Real.mul_rpow (by linarith [hc1 γ]) (by linarith), mul_assoc]
    _ ≤ |C γ| * c γ ^ |A γ| * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ha1 (Finset.single_le_sum (f := fun γ => |A γ|) (fun _ _ => abs_nonneg _) hγt))
        (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _))
    _ ≤ (∑ γ ∈ t, |C γ| * c γ ^ |A γ|) * UnitaryConverseTheorem.hI a ^ A' := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun γ => |C γ| * c γ ^ |A γ|)
          (fun γ _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [hc1 γ]) _)) hγt)
        (Real.rpow_nonneg (by linarith) _)

theorem exists_automorphic_extension_whittakerSeries (tg : ∀ χ : Hecke k, UH χ → ∃ e t l r, AtInf χ e t l r) (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) :
    ∃ r : ℕ, ∃ Ψ : (UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) →ₗ[ℂ] (G2 k → ℂ),
      (∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), Continuous (Ψ ξ) ∧ UnitaryConverseTheorem.HasLocallyUniformModerateGrowth (Ψ ξ) ∧ (∀ γ a, Ψ ξ (rationalToAdelicGL₄ k _ γ * a) = Ψ ξ a) ∧
        (∀ h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S 2, Ψ (SymplecticTransfer.rt h ξ) = SymplecticTransfer.rt ((1, h) : G2 k) (Ψ ξ)) ∧ ∀ g, InCongruenceSubgroup D.S r g.2 → Ψ ξ g = U D ξ g) := by
  obtain ⟨r₀, hr₀⟩ := lowB D tg hF
  refine ⟨max r₀ 1, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = max r₀ 1 := ⟨_, rfl⟩
  rw [← hr]
  have hr1 : 1 ≤ r := hr ▸ le_max_right _ _
  have hL : ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), LowAt D r ξ := fun ξ hξ => hr₀ r (hr ▸ le_max_left _ _) ξ hξ
  have hUadd : ∀ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∀ η ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∀ g, U D (ξ + η) g = U D ξ g + U D η g :=
    fun ξ hξ η hη g => U1_add D hF hξ hη _
  have hUsmul : ∀ (c : ℂ) ξ g, U D (c • ξ) g = c * U D ξ g := fun c ξ g => U1_smul D c ξ _
  let L : UnitaryConverseTheorem.Pif (WhittakerSpan D.φ) →ₗ[ℂ] (G2 k → ℂ) :=
    { toFun := fun ξ => Phi D r ξ.1
      map_add' := fun ξ η => funext fun g => hUadd ξ.1 ξ.2 η.1 η.2 _
      map_smul' := fun c ξ => funext fun g => hUsmul c ξ.1 _ }
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend L
  have hΨξ : ∀ ξ (hξ : ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ)), Ψ ξ = Phi D r ξ := fun ξ hξ =>
    congrArg (fun f => f ⟨ξ, hξ⟩) hΨ
  refine ⟨Ψ, fun ξ hξ => ?_⟩
  have hW := wAt (S := D.S) hr1
  rw [hΨξ ξ hξ]
  refine ⟨phi_cont D hξ hr1 (hL ξ hξ) (conv D hF hξ).1, moderateGrowth_extension D hξ hr1 (hL ξ hξ) (conv D hF hξ).2,
    fun γ a => phi_rat D hξ hr1 (hL ξ hξ) hW γ a, fun h hh => ?_, fun g hg => extension_eq_whittakerSeries D hξ hr1 (hL ξ hξ) g hg⟩
  rw [hΨξ _ (rightTranslate_mem_finiteTensor D.φ h hξ)]
  funext g
  rw [extension_rightTranslate₂ D hξ hr1 (hL ξ hξ) hW h hh g, SymplecticTransfer.rightTranslate_apply₂]
theorem globalWhittakerGL2_diagonal_mul_oneParameter (D : Dat k) (ξ : UnitaryConverseTheorem.GLFiniteAdeles k 2 → ℂ) (x : (RP k → ℝ) × (CP k → ℂ)) {a : k} (ha : a ≠ 0) (t : ℝ) :
    GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t) = GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 a)) * eR (lam x a) t := by
  have hR : ∀ w, D.WR w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t).1.1 w) =
      cexp (2 * Real.pi * I * (dk ℝ * RCLike.re (reE w a * (t * x.1 w)) : ℝ)) * D.WR w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a)).1.1 w) :=
    fun w => by
      show D.WR w (Matrix.GeneralLinearGroup.map (reE w) (dk1 a) * toGL !![(1 : ℝ), t * x.1 w; 0, 1]) =
        _ * D.WR w (Matrix.GeneralLinearGroup.map (reE w) (dk1 a))
      rw [map_diagOne _ ha, d_n ((reE w).injective.ne ha |>.trans_eq (map_zero _)) _]
      exact (D.re w).1.wh _ (D.hWR w).1 _ _
  have hC : ∀ w, D.WC w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t).1.2 w) =
      cexp (2 * Real.pi * I * (dk ℂ * RCLike.re (coE w a * ((t : ℂ) * x.2 w)) : ℝ)) *
        D.WC w ((rationalToAdelicGL₄ k (Fin 2) (dk1 a)).1.2 w) := fun w => by
      show D.WC w (Matrix.GeneralLinearGroup.map (coE w) (dk1 a) * toGL !![(1 : ℂ), (t : ℂ) * x.2 w; 0, 1]) =
        _ * D.WC w (Matrix.GeneralLinearGroup.map (coE w) (dk1 a))
      rw [map_diagOne _ ha, d_n ((coE w).injective.ne ha |>.trans_eq (map_zero _)) _]
      exact (D.co w).1.wh _ (D.hWC w).1 _ _
  have hf : (rationalToAdelicGL₄ k (Fin 2) (dk1 a) * gt x t).2 = (rationalToAdelicGL₄ k (Fin 2) (dk1 a)).2 := by
    simp [gt]
  rw [GlobalWhittakerGL2, GlobalWhittakerGL2, Finset.prod_congr rfl fun w _ => hR w, Finset.prod_congr rfl fun w _ => hC w, hf,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
  have e : (∑ w : RP k, 2 * Real.pi * I * ((dk ℝ * RCLike.re (reE w a * (t * x.1 w)) : ℝ) : ℂ)) +
      ∑ w : CP k, 2 * Real.pi * I * ((dk ℂ * RCLike.re (coE w a * ((t : ℂ) * x.2 w)) : ℝ) : ℂ) =
      2 * Real.pi * I * ((lam x a * t : ℝ) : ℂ) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    rw [BaseChangeAndInduction.Cp.lam, add_mul, Finset.sum_mul, Finset.sum_mul]
    push_cast
    congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_
    · simp only [RCLike.re_to_real]; push_cast; ring
    · rw [show coE w a * ((t : ℂ) * x.2 w) = (t : ℂ) * (coE w a * x.2 w) by ring, RCLike.re_to_complex,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
      push_cast; ring
  rw [eR, ← e, Complex.exp_add]
  ring

theorem w_one (D : Dat k) : w D 1 ≠ 0 := by
  have hf0 : ∀ n : D.S → ℤ, hf n ≠ 0 := fun n => Finset.prod_ne_zero_iff.2 fun u _ =>
    zpow_ne_zero _ (by rw [Ne, cpow_eq_zero_iff]; exact fun h => LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0 h.1)
  have e : w D 1 = D.c D.n₀ * hf D.n₀ := by
    rw [w, wt, Finset.sum_eq_single D.n₀ (fun n _ hn => if_neg fun m => hn ?_) (fun h => absurd (Finsupp.mem_support_iff.2 D.hc) h),
      if_pos (show (1 : kˣ) ∈ UnitsOfValuation D.S (ex D.n₀ - ex D.n₀) from fun u hu => by simp)]
    funext u
    have := m u.1 u.2
    simp only [Units.val_one, map_one, norm_one, Pi.sub_apply, ex_mem _ u.2] at this
    simp only [Subtype.coe_eta] at this
    have z : -(n u - D.n₀ u) = 0 := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ u.1) (SymplecticTransfer.one_lt_residueCard₇ u.1).ne'
      (by show SymplecticTransfer.qv u.1 ^ _ = SymplecticTransfer.qv u.1 ^ (0 : ℤ); rw [zpow_zero]; exact this.symm)
    omega
  rw [e]; exact mul_ne_zero D.hc (hf0 _)
theorem nz1 (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) : ∃ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∃ g : G2 k, g.2 = 1 ∧ U1 D ξ g ≠ 0 := by
  obtain ⟨ξ, hξ, h1⟩ := UnitaryConverseTheorem.exists_one hF
  refine ⟨ξ, hξ, ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨x, hx⟩ := exists_x (k := k)
  haveI := countable_k (k := k)
  haveI : Countable kˣ := Function.Injective.countable Units.val_injective
  have hinj : Function.Injective fun a : kˣ => BaseChangeAndInduction.Cp.lam x (a : k) := fun a b e => by
    by_contra hab
    have : (a : k) - (b : k) ≠ 0 := sub_ne_zero.2 fun e' => hab (Units.ext e')
    exact hx _ this (by rw [lam_sub]; exact sub_eq_zero.2 e)
  have hsum : Summable fun a : kˣ => ‖w D a * GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 (a : k)))‖ := by
    simpa using (summable_weighted_globalWhittakerGL2 D hF hξ).1 1
  have h0 : ∀ t : ℝ, ∑' a : kˣ, (w D a * GlobalWhittakerGL2 D ξ (rationalToAdelicGL₄ k (Fin 2) (dk1 (a : k)))) * eR (BaseChangeAndInduction.Cp.lam x (a : k)) t = 0 :=
    fun t => by
      have := hcon (gt x t) rfl
      unfold U1 at this
      rw [← this]
      exact tsum_congr fun a => by rw [globalWhittakerGL2_diagonal_mul_oneParameter D ξ x a.ne_zero t, mul_assoc]
  have := bohr _ _ hinj hsum h0 1
  have hd : dk1 (1 : k) = 1 := Units.ext (by
    rw [diagOne_val (one_ne_zero : (1 : k) ≠ 0)]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  simp only [Units.val_one, hd, map_one, GlobalWhittakerGL2] at this
  refine (mul_ne_zero (w_one D) (mul_ne_zero (mul_ne_zero ?_ ?_) h1)) this
  · exact Finset.prod_ne_zero_iff.2 fun w _ => (D.hWR w).2
  · exact Finset.prod_ne_zero_iff.2 fun w _ => (D.hWC w).2
theorem nz (D : Dat k) (hF : UnitaryConverseTheorem.LocFam (WhittakerSpan D.φ)) : ∃ ξ ∈ UnitaryConverseTheorem.Pif (WhittakerSpan D.φ), ∃ g : G2 k, g.2 = 1 ∧ U D ξ g ≠ 0 := by
  obtain ⟨ξ, hξ, g, hg, h⟩ := nz1 D hF
  set d : G2 k := rationalToAdelicGL₄ k (Fin 2) (dk1 (D.τ : k))
  refine ⟨SymplecticTransfer.rt d.2⁻¹ ξ, rightTranslate_mem_finiteTensor D.φ _ hξ, ((d⁻¹).1 * g.1, 1), rfl, ?_⟩
  rw [U, weightedWhittakerSum_rightTranslate]
  convert h using 2
  refine Prod.ext ?_ ?_
  · show d.1 * ((d⁻¹).1 * g.1) * 1 = g.1
    rw [mul_one]; exact mul_inv_cancel_left d.1 g.1
  · show d.2 * 1 * d.2⁻¹ = g.2
    rw [hg, mul_one, mul_inv_cancel]
end CyclicBaseChange.E.LaurentConverseDatum
end
end
