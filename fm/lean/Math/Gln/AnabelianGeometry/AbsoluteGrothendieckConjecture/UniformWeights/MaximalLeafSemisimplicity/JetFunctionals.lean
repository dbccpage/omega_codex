import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MaximalLeafSemisimplicity.FunctionalVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenbasisStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.CycleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.JetFunctionals.DivisibilitySubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.AugmentationIdeal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.JetFunctionals.IteratedDifferences

namespace AbsoluteGrothendieck.UniformWeights.LA
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries
  Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_jetFunctional_of_mem_polynomialFunctionAlgebra {Y : Type} {m : ℕ} (φ : Fin (m + 1) → Y → ℂ_[p]) {f : Y → ℂ_[p]} (hf : f ∈ PolynomialFunctionAlgebra p φ) :
    ∃ (j : ℕ) (lam : PS m ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]), (∀ g ∈ KoszulLine.k1_J m ℂ_[p] j, lam g = 0) ∧
      ∀ y, lam (ex fun i => φ i y) = f y := by
  classical
  rw [PolynomialFunctionAlgebra, Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨P, rfl⟩ := hf
  refine ⟨P.support.sup Finsupp.degree + 1,
    ∑ d ∈ P.support, (P.coeff d * ∏ i, ((d i).factorial : ℂ_[p])) • coeff d, fun g hg => ?_, fun y => ?_⟩
  · rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [LinearMap.smul_apply, hg d (Nat.lt_succ_of_le (Finset.le_sup (f := Finsupp.degree) hd)), smul_zero]
  · show _ = MvPolynomial.aeval φ P y
    rw [LinearMap.sum_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [LinearMap.smul_apply, coeff_expSeries, smul_eq_mul, mul_assoc, ← Finset.prod_mul_distrib, Pi.mul_apply,
      Finset.prod_apply]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have : ((d i).factorial : ℂ_[p]) ≠ 0 := by exact_mod_cast (d i).factorial_ne_zero
    rw [Pi.pow_apply]; field_simp

variable {X : TM.SurfaceGroupLiftData p} (M : TM.OpenSubgroupAugmentationModule X) {ζ : Fin M.h → ℂ_[p]} {m : ℕ} (b : Fin (m + 1) → Fin M.h → ℂ_[p])

abbrev powDivisibleSubgroup₂ (n : ℕ) : Subgroup X.F := JetFunctionals.powDivisibleSubgroup p M.V M.ab M.pair.2.2.1 n
def leafCoordinate (n : ℕ) (i : Fin (m + 1)) (y : powDivisibleSubgroup₂ M n) : ℂ_[p] := form (b i) (M.ab y)
abbrev leafRestriction : padicComplexPowerSeries p M.h → PS m ℂ_[p] := onL (RingHom.id _) (fun i a => form (b i) a)

theorem leafRestriction_th (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {a : Fin M.h → ℤ_[p]}
    (ha : constantCoeff (iwasawaShiftRingHom hζ (th p a - 1)) = 0) :
    leafRestriction M b (iwasawaShiftRingHom hζ (th p a)) = ex fun i => form (b i) a := by
  rw [shift_th_eq_of_constantCoeff_eq_zero hζ ha]
  exact onL_th _ _ (fun i a => by simp only [form_single_one₅]; rfl) a

theorem leafRestriction_smul (c : ℂ_[p]) (f : padicComplexPowerSeries p M.h) : leafRestriction M b (c • f) = c • leafRestriction M b f := by
  rw [smul_eq_C_mul, smul_eq_C_mul, leafRestriction, onL_mul, onL_C]; rfl

theorem Qs_antitone {j k : ℕ} (hjk : j ≤ k) {x : Fin M.R → padicComplexPowerSeries p M.h} (hx : x ∈ relationSpanModOrder p M.toDat ζ k) :
    x ∈ relationSpanModOrder p M.toDat ζ j := by
  obtain ⟨c, hc⟩ := (mem_relationSpanModOrder_iff M.toDat ζ k).1 hx
  exact (mem_relationSpanModOrder_iff M.toDat ζ j).2 ⟨c, fun r I hI => hc r I (lt_of_lt_of_le hI hjk)⟩

theorem pi_mem_S_of_mem_Qs (w : Fin (m + 1) → ℤ) {j : ℕ} {x : Fin M.R → padicComplexPowerSeries p M.h} (hx : x ∈ relationSpanModOrder p M.toDat ζ j) :
    (fun r => leafRestriction M b (x r)) ∈ KoszulLine.k1_S (lfb p M.toDat b w ζ) j := by
  obtain ⟨c, hc⟩ := (mem_relationSpanModOrder_iff M.toDat ζ j).1 hx
  refine ⟨fun k => leafRestriction M b (c k), fun r => ?_⟩
  have h1 := KoszulLine.leafRestriction_mem_vanishingIdeal (RingHom.id ℂ_[p]) (fun i a => form (b i) a) (j := j) (hc r)
  simp only [onL_sub, onL_sum, onL_mul] at h1
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact h1

theorem functional_eq_zero_of_congr_cycle (hb : LinearIndependent ℂ_[p] b) (w : Fin (m + 1) → ℤ) (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {n : ℕ}
    (hn : ∀ a : Fin M.h → ℤ_[p], (∀ i, (p : ℤ_[p]) ^ n ∣ a i) → constantCoeff (iwasawaShiftRingHom hζ (th p a - 1)) = 0)
    {j : ℕ} {l : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p]} (hl : ∀ x ∈ relationSpanModOrder p M.toDat ζ j, l x = 0)
    (hf : (fun y : powDivisibleSubgroup₂ M n => l (translatedVector hζ (M.D (surfaceGroupLiftSection p X y)))) ∈ PolynomialFunctionAlgebra p (leafCoordinate M b n))
    (v : Fin M.R → PS m ℂ_[p]) (hv : ∑ r, v r * (lfb p M.toDat b w ζ).d r = 0) (x : Fin M.R → padicComplexPowerSeries p M.h)
    (hx : ∀ r, v r - leafRestriction M b (x r) ∈ KoszulLine.k1_J m ℂ_[p] j) : l x = 0 := by
  obtain ⟨j1, lam, hlam, hex⟩ := exists_jetFunctional_of_mem_polynomialFunctionAlgebra _ hf
  let d := (lfb p M.toDat b w ζ).d
  let l' : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p] :=
    { toFun := fun x => lam (∑ r, leafRestriction M b (x r) * d r)
      map_add' := fun x y => by
        simp only [Pi.add_apply, onL_add, add_mul, Finset.sum_add_distrib, map_add]
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, leafRestriction_smul, smul_mul_assoc, ← Finset.smul_sum, map_smul, RingHom.id_apply] }
  have hd : ∀ x : Fin M.R → padicComplexPowerSeries p M.h, leafRestriction M b (∑ r, x r * iwasawaShiftRingHom hζ (th p (M.δ r) - 1)) =
      ∑ r, leafRestriction M b (x r) * d r := fun x => by
    simp only [onL_sum, onL_mul]; rfl
  have h1 : ∀ x ∈ relationSpanModOrder p M.toDat ζ j1, l' x = 0 := fun x hx => by
    obtain ⟨q, hq⟩ := pi_mem_S_of_mem_Qs M b w hx
    refine hlam _ ?_
    have h2 := sum_mem fun r (_ : r ∈ Finset.univ) => Ideal.mul_mem_right (d r) _ (hq r)
    have h3 : ∀ k, ∑ r, (lfb p M.toDat b w ζ).ρ k r * d r = 0 := fun k => KoszulLine.torsionLeaf_sum_relation_mul_d_eq_zero M.toDat hζ k
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul, mul_assoc] at h2
    rw [Finset.sum_comm (f := fun r k => q k * ((lfb p M.toDat b w ζ).ρ k r * d r))] at h2
    simpa only [← Finset.mul_sum, h3, mul_zero, Finset.sum_const_zero, sub_zero] using h2
  have hR := ((TM.OpenSubgroupModule.Rel.relation_module_properties_hold p) X M.V M.V_open).2 M.h M.R M.f M.act M.ab M.b M.D M.U M.q M.pair M.full M.free
    M.foxDerivationMatrix M.cos
  have h4 : ∀ y : powDivisibleSubgroup₂ M n, l' (translatedVector hζ (M.D (surfaceGroupLiftSection p X y))) = l (translatedVector hζ (M.D (surfaceGroupLiftSection p X y))) - lam 1 := fun y => by
    have e1 := hR.2.2.2.1 _ (surfaceGroupLiftSection_mem_comap (V := M.V) y.2.1)
    rw [pr_surfaceGroupLiftSection, ← funext M.δ_eq] at e1
    have e2 : ∑ r, translatedVector hζ (M.D (surfaceGroupLiftSection p X y)) r * iwasawaShiftRingHom hζ (th p (M.δ r) - 1) =
        iwasawaShiftRingHom hζ (th p (M.ab y)) - 1 := by
      have := congrArg (iwasawaShiftRingHom hζ) e1
      rw [dZ, map_sum, map_sub, map_one] at this
      rw [← this]
      exact Finset.sum_congr rfl fun r _ => (map_mul _ _ _).symm
    show lam _ = _
    rw [← hd, e2, leafRestriction, onL_sub, onL_one, map_sub]
    congr 1
    exact (congrArg lam (leafRestriction_th M b hζ (hn _ y.2.2))).trans (hex y)
  have h5 : lam 1 = 0 := by
    have e1 := functional_D_lift_mul M hζ hl M.V.one_mem M.V.one_mem
    rw [mul_one, ab_one_eq_zero₂, OpenGroupFoxCalculus.binomialMonomial_zero, map_one, one_smul] at e1
    have e2 := hex 1
    have e3 : (fun i => leafCoordinate M b n i 1) = 0 := funext fun i => by
      show form (b i) (M.ab 1) = 0
      rw [ab_one_eq_zero₂]; simp [form]
    rw [e3, expSeries_zero₂] at e2
    rw [e2]
    exact left_eq_add.1 e1
  choose y hy1 hy2 using fun r => exists_le_order_sub_onL_mem hb j _ (hx r) (j1 + 1)
  have h6 : ∑ r, leafRestriction M b ((x + y) r) * d r ∈ KoszulLine.k1_J m ℂ_[p] (j1 + 1) := by
    have h2 := neg_mem (sum_mem fun r (_ : r ∈ Finset.univ) => Ideal.mul_mem_right (d r) _ (hy2 r))
    simp only [sub_mul, Finset.sum_sub_distrib] at h2
    rw [hv] at h2
    convert h2 using 1
    simp only [Pi.add_apply, onL_add, add_mul, Finset.sum_add_distrib]
    ring
  have h7 := functional_eq_zero_of_constantCoeff_eq_zero M hζ hn (j := j + j1) (μ := l - l') (fun x hx => by
      rw [LinearMap.sub_apply, hl x (Qs_antitone M (by omega) hx), h1 x (Qs_antitone M (by omega) hx), sub_zero])
    (fun z hz hd => by rw [LinearMap.sub_apply, h4 ⟨z, hz, hd⟩, h5, sub_zero, sub_self]) (x + y) (by
      have := KoszulLine.k1_J_one.1 (KoszulLine.k1_J_mono (by omega) h6)
      rwa [← hd, onL_constantCoeff] at this)
  have h8 : l' (x + y) = 0 := hlam _ (KoszulLine.k1_J_mono (by omega) h6)
  have h9 : l y = 0 := jetFunctional_eq_zero_of_low_coeff_eq_zero hl _ fun r I hI => coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hI) (hy1 r))
  rwa [LinearMap.sub_apply, h8, sub_zero, map_add, h9, add_zero] at h7

end
end AbsoluteGrothendieck.UniformWeights.LA
