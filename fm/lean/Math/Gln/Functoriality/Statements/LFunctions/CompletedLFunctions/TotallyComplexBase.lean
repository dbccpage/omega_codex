import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLiftStatements
import Gln.Functoriality.SmallRank.LFunctions.Asai.OrderCaseAnalysis
import Gln.Functoriality.SmallRank.LFunctions.Asai.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.LFunctions.Asai.FirstCoefficientMeans
import Gln.Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.TotallyComplexBase₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open CyclicBaseChange.A CyclicBaseChange.A.AsaiOrderAnalysis
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem spl (h : SolubleTowers.SplitC) (C : CycExt k k' 2 s σ η) (a b : CF k')
    (H : ∀ᶠ w in cofinite, CMBaseChange.tau σ w ≠ w → satI {a} w = satI {b} w) : a = b :=
  Multiset.singleton_inj.1 (h k k' 2 s σ η C Nat.prime_two {a} {b}
    (H.mono fun w hw hs => hw (CMBaseChange.tau_ne C _ hs w (BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl))))
theorem eDu (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (hS : SolubleTowers.SplitC) (ρ₁ : CF k') (u : ρ₁.f.Unitary) (t : ℝ)
    (h : E (fun w => CMBaseChange.tau σ w ≠ w) σ ρ₁ t) : RankinSelbergTheory.Du ρ₁.f (ρ₁.f.cj σ) t := by
  have key := spl hS C (cf ((ρ₁.f.cj σ).twAbs ((t : ℂ) * Complex.I)) ρ₁.2) (cf ρ₁.f.dual ρ₁.2)
    (by
      unfold E at h
      filter_upwards [sides I hPl C ρ₁ u t, h] with w a b n
      rw [isobaricSatake_singleton₄, isobaricSatake_singleton₄]
      exact a.1.trans ((b n).trans a.2.symm))
  have e1 := congrArg Subtype.val key
  exact ⟨rfl, eq_of_heq (Sigma.mk.inj e1).2⟩
theorem fin (I : In) (hPl : AutomorphicTensorProduct.Places) {s} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) (hS : SolubleTowers.SplitC)
    (ρ : CF k') (g g₂ : Hecke k') (u₁ : (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.Unitary) (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hg : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g w = c v) (hg₂ : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g₂ w = c v * cx η v)
    (S' : Finset (AutomorphicTensorProduct.Pl k)) {t₁ t₂ x₁ x₂ : ℝ} {f₁ f₂ : ℂ → ℂ} (d₁ : Differentiable ℂ f₁) (d₂ : Differentiable ℂ f₂)
    (p₁ : ∀ z : ℂ, x₁ < z.re → ∃ a, HasProd (fun v : {v // v ∉ S'} => (evq v.1 (CMBaseChange.asE C.le {CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g} v.1) z)⁻¹) a ∧ f₁ z = (z - 1 - t₁ * Complex.I) * a)
    (p₂ : ∀ z : ℂ, x₂ < z.re → ∃ a, HasProd (fun v : {v // v ∉ S'} => (evq v.1 (CMBaseChange.asE C.le {CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g₂} v.1) z)⁻¹) a ∧ f₂ z = (z - 1 - t₂ * Complex.I) * a)
    (n₁ : f₁ (1 + t₁ * Complex.I) ≠ 0 → CyclicBaseChange.A.IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g) (fun _ => 1) t₁)
    (n₂ : f₂ (1 + t₂ * Complex.I) ≠ 0 → CyclicBaseChange.A.IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g₂) (fun _ => 1) t₂)
    (b1 : ∀ v ∉ S', ∀ z : ℂ, evq v (CMBaseChange.asE C.le {CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g} v) z = (CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))
    (b2 : ∀ v ∉ S', ∀ z : ℂ, evq v (CMBaseChange.asE C.le {CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g₂} v) z = (CMBaseChange.asE C.le {ρ} v).eval (c v * cx η v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))
    (b3 : ∀ v ∉ S', ∀ z : ℂ, ∏ w ∈ ov C.le v, (RankinSelbergTheory.eul (UnitarityOfLifts.sa I.glob (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g) w) (UnitarityOfLifts.sa I.glob (cf ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) ρ.2) w) ((SymplecticTransfer.qv w : ℂ) ^ (-z)))⁻¹ =
      ((CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))⁻¹ * ((CMBaseChange.asE C.le {ρ} v).eval (c v * cx η v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))⁻¹)
    (b4 : ∀ v ∉ S', ∀ w ∈ ov C.le v, ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.loc w).Sph ∧ ((cf ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) ρ.2).f.loc w).Sph) :
    ((∀ t, ¬ CyclicBaseChange.A.IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ c t) → AsL C.le ρ c S' 1 ∧ AsL C.le ρ (fun v => c v * cx η v) S' 1) ∧
    ∀ t : ℝ, CyclicBaseChange.A.IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ c t →
      (AsL C.le ρ c S' (fun s => s - 1 - t * Complex.I) ∧ AsL C.le ρ (fun v => c v * cx η v) S' 1) ∨
      (AsL C.le ρ c S' 1 ∧ AsL C.le ρ (fun v => c v * cx η v) S' fun s => s - 1 - t * Complex.I) := by
  have uc : (cf ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) ρ.2).f.Unitary := AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u₁ σ
  have hG := I.glob
  let S'' := S'.biUnion (ov C.le)
  have good : ∀ w ∉ S'', ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.loc w).Sph ∧ ((cf ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) ρ.2).f.loc w).Sph := fun w hw =>
    b4 (und C.le w) (fun m => hw (Finset.mem_biUnion.2 ⟨_, m, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl⟩)) w (BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl)
  have sA : RankinSelbergTheory.Sat (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f S'' (UnitarityOfLifts.sa hG (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g)) := fun w hw => (UnitarityOfLifts.sa_spec hG _ w (good w hw).1).1
  have sB : RankinSelbergTheory.Sat (cf ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) ρ.2).f S'' (UnitarityOfLifts.sa hG (cf ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) ρ.2)) := fun w hw => (UnitarityOfLifts.sa_spec hG _ w (good w hw).2).1
  have P := I.part k' _ _ (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f (cf ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) ρ.2).f S'' _ _ ρ.2 ρ.2 u₁ uc sA sB
  have A := pa p₁ b1
  have B := pa (c := fun v => c v * cx η v) p₂ b2
  let X : ℝ := max 1 (max x₁ x₂)
  have y0 : ∀ z : ℂ, X < z.re → 1 < z.re := fun z hz => lt_of_le_of_lt (le_max_left _ _) hz
  have y1 : ∀ z : ℂ, X < z.re → x₁ < z.re := fun z hz => lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hz
  have y2 : ∀ z : ℂ, X < z.re → x₂ < z.re := fun z hz => lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hz
  have LS : ∀ L, RankinSelbergTheory.IsPartialRankinSelbergL S'' (UnitarityOfLifts.sa hG (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g)) (UnitarityOfLifts.sa hG (cf ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) ρ.2)) L → ∀ z : ℂ, X < z.re →
      L z = PartialAsaiProduct C.le ρ c S' z * PartialAsaiProduct C.le ρ (fun v => c v * cx η v) S' z := by
    intro L hL z hz
    have h1 := BaseChangeAndInduction.UnitarityOfLifts.regroup C.le S' (fun w => (RankinSelbergTheory.eul (UnitarityOfLifts.sa hG (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g) w) (UnitarityOfLifts.sa hG (cf ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) ρ.2) w) ((SymplecticTransfer.qv w : ℂ) ^ (-z)))⁻¹) _ (hL z (y0 z hz))
    have h2 := (A z (y1 z hz)).1.mul (B z (y2 z hz)).1
    have e : (fun v : {v // v ∉ S'} => ∏ w ∈ ov C.le v.1, (RankinSelbergTheory.eul (UnitarityOfLifts.sa hG (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g) w) (UnitarityOfLifts.sa hG (cf ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) ρ.2) w) ((SymplecticTransfer.qv w : ℂ) ^ (-z)))⁻¹) =
        fun v : {v // v ∉ S'} => ((CMBaseChange.asE C.le {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹ * ((CMBaseChange.asE C.le {ρ} v.1).eval (c v.1 * cx η v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹ :=
      funext fun v => b3 v.1 v.2 z
    rw [e] at h1
    exact h1.unique h2
  have T1 := fun (G : AutomorphicTensorProduct.Pl k' → Prop) (t : ℝ) => E_tw hG hPl C ρ g c (eventually_cx_tau_mul_cx hPl C g c hg) G t
  have D1 : f₁ (1 + t₁ * Complex.I) ≠ 0 → RankinSelbergTheory.Du (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) t₁ := fun h =>
    eDu I hPl C hS _ u₁ t₁ ((E_one C.le _ _ _).2 (n₁ h))
  have D2 : f₂ (1 + t₂ * Complex.I) ≠ 0 → RankinSelbergTheory.Du (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) t₂ := fun h =>
    eDu I hPl C hS _ u₁ t₂ ((T1 _ t₂).2 (isConjugateSelfDualTwist_of_mul_quadraticChar hPl C ρ c t₂
      ((E_tw hG hPl C ρ g₂ _ (eventually_cx_tau_mul_cx hPl C g₂ _ hg₂) _ t₂).1 ((E_one C.le _ _ _).2 (n₂ h)))))
  have ha : ∀ z : ℂ, X < z.re → f₁ z = (z - (1 + t₁ * Complex.I)) * PartialAsaiProduct C.le ρ c S' z := fun z hz => (A z (y1 z hz)).2
  have hb : ∀ z : ℂ, X < z.re → f₂ z = (z - (1 + t₂ * Complex.I)) * PartialAsaiProduct C.le ρ (fun v => c v * cx η v) S' z := fun z hz => (B z (y2 z hz)).2
  have qa : ∀ z : ℂ, X < z.re → _ := fun z hz => (A z (y1 z hz)).1
  have qb : ∀ z : ℂ, X < z.re → _ := fun z hz => (B z (y2 z hz)).1
  refine ⟨fun hno => ?_, fun t hC => ?_⟩
  · have nd : ∀ t, ¬ RankinSelbergTheory.Du (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) t := fun t d => hno t ((T1 _ t).1 (satake_relation_of_dual_conj I hPl C _ u₁ t _ d))
    obtain ⟨L, dL, -, hL, hL0⟩ := P.1 nd
    have R := core_none d₁ d₂ ha hb dL hL0 (fun z hz => LS L hL z hz)
      (by_contra fun h => nd _ (D1 h)) (by_contra fun h => nd _ (D2 h))
    exact ⟨asaiL_of_hasProd R.1 qa, asaiL_of_hasProd R.2 qb⟩
  · have d : RankinSelbergTheory.Du (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) t := eDu I hPl C hS _ u₁ t ((T1 _ t).2 (isConjugateSelfDualTwist_of_all_places hC))
    obtain ⟨F, L, dF, -, hL, hF0, e⟩ := P.2 t d
    have eP : (fun s : ℂ => s - 1 - t * Complex.I) = fun s => s - (1 + t * Complex.I) := by funext s; ring
    have R := core_pole (c := 1 + t * Complex.I) (by simp) d₁ d₂ ha hb dF hF0
      (fun z hz => by rw [e z (y0 z hz), LS L hL z hz]; ring)
      (fun h => by rw [dual_twist_parameter_unique I.part _ _ S'' _ _ ρ.2 ρ.2 u₁ uc sA sB (D1 h) d])
      (fun h => by rw [dual_twist_parameter_unique I.part _ _ S'' _ _ ρ.2 ρ.2 u₁ uc sA sB (D2 h) d])
    rw [eP]
    rcases R with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · exact Or.inl ⟨asaiL_of_hasProd r1 qa, asaiL_of_hasProd r2 qb⟩
    · exact Or.inr ⟨asaiL_of_hasProd r1 qa, asaiL_of_hasProd r2 qb⟩
end CompletedLFunctionTheory.TotallyComplexBase₂
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.TotallyComplexBase₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
open CyclicBaseChange.A.AsaiCoefficientMeans
open CyclicBaseChange.A (cx IsTwistedSelfDual AsL Tm p2 Mean HasPlaceMean IsSummableNormSystem Bdd DirichletMeanRules₂ LogEulerProductOrderEqMean PlK)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem mean_eq_pm_one_or_zero (lg : LogEulerProductOrderEqMean) (mb : DirichletMeanRules₂) (pk : PlK) (hF : TotallyComplexQuadraticStatement) (hT : IsTotallyComplex k) (ρ : UC k) (χ : Hecke k) (tm : Tm {ρ}) (uχ : UH χ)
    (C' : CycExt k k' 2 s σ η) (ρ' : UC k')
    (hsa : ∀ᶠ w in cofinite, sa ρ' w = (sa ρ (und C'.le w)).map (· ^ fd C'.le w)) :
    ∃ m : ℤ, HasPlaceMean (fun v => p2 {ρ} v * cx χ v * (1 + -cx η v)) m ∧
      (CyclicBaseChange.A.IsConjugateSelfDualTwist₂ (fun _ => True) C'.le σ (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) 0 → m = 1 ∨ m = -1) ∧
      (¬ CyclicBaseChange.A.IsConjugateSelfDualTwist₂ (fun _ => True) C'.le σ (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) 0 → m = 0) := by
  have hp := (pk k).1
  obtain ⟨sphE, cardP⟩ := (pk k).2.2 ρ
  obtain ⟨-, m2, m3, -⟩ := mb _ _ hp
  obtain ⟨m1, -⟩ := mb _ _ hp
  set r := ρ.1.1 with hrdef
  let Gq : AutomorphicTensorProduct.Pl k → Prop := fun v => η.Unr v ∧ CMBaseChange.IsSplitOrInertPlace C'.le σ v ∧ (∀ a ∈ sa ρ v, ‖a‖ = 1) ∧ Multiset.card (sa ρ v) = r ∧
    ∀ w, und C'.le w = v → sa ρ' w = (sa ρ v).map (· ^ fd C'.le w)
  have hG : ∀ᶠ v in cofinite, Gq v := by
    filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae η, CMBaseChange.eventually_goodPlace_quadratic AutomorphicTensorProduct.places C', tm, sphE, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C'.le)).1 hsa] with v a b c d e
    refine ⟨a, b, fun x hx => c x (by rwa [unitarySatake_singleton]), (cardP v d).2.1, fun w hw => ?_⟩
    have := e w (BaseChangeAndInduction.mem_placesOver₆.2 hw)
    rwa [hw] at this
  obtain ⟨S₀, hS⟩ := hF k k' s σ η C' hT (TotallyRealFunctoriality.ofUnitaryCusp ρ') χ ρ'.2.2 uχ
  let S : Finset (AutomorphicTensorProduct.Pl k) := S₀ ∪ (Filter.eventually_cofinite.1 hG).toFinset
  have hSG : ∀ v ∉ S, Gq v := fun v hv => by
    by_contra c
    exact hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 c))
  have sub : S ⊇ S₀ := Finset.subset_union_left
  have F : ∀ v ∉ S, (cx η v = 1 ∧ ∀ c : ℂ, ‖c‖ = 1 → Gd (AsaiRankBound r) ((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C c * X)) ∧
      -((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C c * X)).coeff 1 = c * (sa ρ v).sum ^ 2) ∨
    (cx η v = -1 ∧ ∀ c : ℂ, ‖c‖ = 1 → Gd (AsaiRankBound r) ((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C c * X)) ∧
      -((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C c * X)).coeff 1 = c * ((sa ρ v).map (· ^ 2)).sum) := fun v hv => by
    obtain ⟨a, b, c, d, e⟩ := hSG v hv
    exact fac C' (TotallyRealFunctoriality.ofUnitaryCusp ρ') (sa ρ v) v b a c d fun w hw => by rw [isobaricSatake_ofUnitaryCusp]; exact e w hw
  have n1 : ∀ v, ‖cx χ v‖ = 1 := norm_heckeUniformizerValue_eq_one uχ
  have n2 : ∀ v ∉ S, ‖cx χ v * cx η v‖ = 1 := fun v hv => by
    rcases F v hv with ⟨a, -⟩ | ⟨a, -⟩ <;> simp [a, n1 v]
  have g1 : ∀ v ∉ S, Gd (AsaiRankBound r) (TwistedAsaiFactor C'.le (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) v) := fun v hv => by
    rcases F v hv with ⟨-, a⟩ | ⟨-, a⟩ <;> exact (a _ (n1 v)).1
  have g2 : ∀ v ∉ S, Gd (AsaiRankBound r) (TwistedAsaiFactor C'.le (TotallyRealFunctoriality.ofUnitaryCusp ρ') (fun v => cx χ v * cx η v) v) := fun v hv => by
    rcases F v hv with ⟨-, a⟩ | ⟨-, a⟩ <;> exact (a _ (n2 v hv)).1
  let a₁ : AutomorphicTensorProduct.Pl k → ℂ := fun v => -(TwistedAsaiFactor C'.le (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) v).coeff 1
  let a₂ : AutomorphicTensorProduct.Pl k → ℂ := fun v => -(TwistedAsaiFactor C'.le (TotallyRealFunctoriality.ofUnitaryCusp ρ') (fun v => cx χ v * cx η v) v).coeff 1
  have D : ∀ v ∉ S, a₁ v + -1 * a₂ v = p2 {ρ} v * cx χ v * (1 + -cx η v) ∧ ‖a₁ v‖ ≤ (r : ℝ) * r + r ∧ ‖a₂ v‖ ≤ (r : ℝ) * r + r := fun v hv => by
    obtain ⟨-, -, c, d, -⟩ := hSG v hv
    have e2 : p2 {ρ} v = ((sa ρ v).map (· ^ 2)).sum := by rw [p2, unitarySatake_singleton]
    have e1 : a₁ v = -((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C (cx χ v) * X)).coeff 1 := rfl
    have e3 : a₂ v = -((CMBaseChange.asE C'.le {TotallyRealFunctoriality.ofUnitaryCusp ρ'} v).comp (C (cx χ v * cx η v) * X)).coeff 1 := rfl
    rcases F v hv with ⟨h, a⟩ | ⟨h, a⟩
    · rw [e1, e3, (a _ (n1 v)).2, (a _ (n2 v hv)).2, e2, h]
      refine ⟨by ring, (nb _ c d (n1 v)).1, (nb _ c d (by simpa [h] using n1 v)).1⟩
    · rw [e1, e3, (a _ (n1 v)).2, (a _ (n2 v hv)).2, e2, h]
      refine ⟨by ring, (nb _ c d (n1 v)).2, (nb _ c d (by simpa [h] using n1 v)).2⟩
  have b1 : Bdd a₁ := ⟨_, (ev_notin S).mono fun v hv => (D v hv).2.1⟩
  have b2 : Bdd fun v => -1 * a₂ v := ⟨(r : ℝ) * r + r, (ev_notin S).mono fun v hv => by
    simpa using (D v hv).2.2⟩
  have two : ∀ x y : ℤ, HasPlaceMean a₁ x → HasPlaceMean a₂ y → HasPlaceMean (fun v => p2 {ρ} v * cx χ v * (1 + -cx η v)) ((x - y : ℤ) : ℂ) := fun x y hx hy => by
    have := m1 _ _ _ ((ev_notin S).mono fun v hv => (D v hv).1) (m2 _ _ _ _ b1 b2 hx (m3 _ _ (-1) hy))
    have e : ((x - y : ℤ) : ℂ) = (x : ℂ) + -1 * (y : ℂ) := by push_cast; ring
    rw [e]; exact this
  by_cases h0 : CyclicBaseChange.A.IsConjugateSelfDualTwist₂ (fun _ => True) C'.le σ (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) 0
  · rcases (hS S sub).2 0 h0 with ⟨l1, l2⟩ | ⟨l1, l2⟩
    · exact ⟨1 - 0, two 1 0 (by simpa using hasPlaceMean_asai_coeff_one_of_pole_at_one lg hp g1 l1) (by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g2 l2), fun _ => by simp, fun c => absurd h0 c⟩
    · exact ⟨0 - 1, two 0 1 (by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g1 l1) (by simpa using hasPlaceMean_asai_coeff_one_of_pole_at_one lg hp g2 l2), fun _ => by simp, fun c => absurd h0 c⟩
  · have M : HasPlaceMean a₁ ((0 : ℤ) : ℂ) ∧ HasPlaceMean a₂ ((0 : ℤ) : ℂ) := by
      by_cases ht : ∀ t, ¬ CyclicBaseChange.A.IsConjugateSelfDualTwist₂ (fun _ => True) C'.le σ (TotallyRealFunctoriality.ofUnitaryCusp ρ') (cx χ) t
      · obtain ⟨l1, l2⟩ := (hS S sub).1 ht
        exact ⟨by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g1 l1, by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g2 l2⟩
      · simp only [not_forall, not_not] at ht
        obtain ⟨t, ht⟩ := ht
        have t0 : t ≠ 0 := fun e => h0 (e ▸ ht)
        rcases (hS S sub).2 t ht with ⟨l1, l2⟩ | ⟨l1, l2⟩
        · exact ⟨by simpa using hasPlaceMean_asai_coeff_zero_of_shifted_pole lg hp g1 t t0 l1, by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g2 l2⟩
        · exact ⟨by simpa using hasPlaceMean_asai_coeff_zero_of_no_pole lg hp g1 l1, by simpa using hasPlaceMean_asai_coeff_zero_of_shifted_pole lg hp g2 t t0 l2⟩
    exact ⟨0 - 0, two 0 0 M.1 M.2, fun c => absurd c h0, fun _ => by simp⟩
end CompletedLFunctionTheory.TotallyComplexBase₂
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.TotallyComplexBase₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
open CyclicBaseChange.A.AsaiCoefficientMeans
open CyclicBaseChange.A (cx IsTwistedSelfDual AsL Tm p2 Mean HasPlaceMean IsSummableNormSystem Bdd DirichletMeanRules₂ LogEulerProductOrderEqMean PlK Bes FSk)
theorem fTc (hF : TotallyComplexQuadraticStatement) (hB : BCa) (lg : LogEulerProductOrderEqMean) (mb : DirichletMeanRules₂) (bs : Bes) (pk : PlK) (E : Fld) [NumberField E] (hE : SolubleTowers.Adm E)
    (tc : IsTotallyComplex E) : FSk E := fun ρ χ tm uχ => by
  obtain ⟨Q, ρ', -, ho, hi⟩ := hB E hE ρ χ tm uχ
  have : ∀ i, ∃ m : ℤ, HasPlaceMean (fun v => p2 {ρ} v * cx χ v * (1 + -cx (Q i).η v)) m ∧
      (IsTwistedSelfDual ρ (cx χ) → m = 1 ∨ m = -1) ∧ (¬ IsTwistedSelfDual ρ (cx χ) → m = 0) := fun i => by
    obtain ⟨m, a, b, c⟩ := mean_eq_pm_one_or_zero lg mb pk hF tc ρ χ tm uχ (Q i).C (ρ' i) (hi i).1
    have e := (conjugateDual_iff (Q i).C ρ (ρ' i) (cx χ) (hi i).1).trans (hi i).2
    exact ⟨m, a, fun h => b (e.2 h), fun h => c (mt e.1 h)⟩
  choose m hm using this
  exact exists_mean_sign_of_twisted_means bs _ _ (fun i v => -cx (Q i).η v) (pk E).1 (bdd_g ρ pk χ tm uχ) (pk E).2.1
    (fun i => by
      obtain ⟨C, hC⟩ := bounded_heckeUniformizerValue (TotallyRealFunctoriality.InductionCentralCharacter.quadraticChar_unitary (Q i).C)
      exact ⟨C, hC.mono fun v h => by simpa using h⟩)
    (fun i j => by simpa using ho i j) _ m hm
end CompletedLFunctionTheory.TotallyComplexBase₂
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArtinSatoTate (sa saI pr)
open CyclicBaseChange.A.AsaiCoefficientMeans
open CyclicBaseChange.A CyclicBaseChange.A.AsaiOrderAnalysis
theorem asX : AsX := by
  intro I k k' _ _ s σ η C hTC ρ χ uρ uχ
  have hPl : AutomorphicTensorProduct.Places := AutomorphicTensorProduct.places
  have uη : UH η := BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime C Nat.prime_two
  have uχη : UH (χ.mul η) := fun a => by
    show ‖(((χ.χ * η.χ) a : ℂˣ) : ℂ)‖ = 1
    rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, uχ a, uη a, one_mul]
  obtain ⟨g, ug, hg⟩ := CyclicBaseChange.A.unramifiedHeckeExtension_of_extension (SolubleTowers.extC SolubleTowers.extA) k k' s σ η C hTC χ uχ
  obtain ⟨g₂, ug₂, hg₂'⟩ := CyclicBaseChange.A.unramifiedHeckeExtension_of_extension (SolubleTowers.extC SolubleTowers.extA) k k' s σ η C hTC (χ.mul η) uχη
  have hg₂ : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g₂ w = cx χ v * cx η v := hg₂'.mono fun v e => e.trans (by
    rw [cx, localCharacter_mul]; rfl)
  have u₁ : (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.Unitary := CuspFormLocalComponents₂.tw_unitary _ _ ug uρ
  have u₂ : (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g₂).f.Unitary := CuspFormLocalComponents₂.tw_unitary _ _ ug₂ uρ
  obtain ⟨t₁, S₁, H₁⟩ := CyclicBaseChange.A.flickerIntegralPole_holds k k' s σ η C hTC (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g) u₁
  obtain ⟨t₂, S₂, H₂⟩ := CyclicBaseChange.A.flickerIntegralPole_holds k k' s σ η C hTC (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g₂) u₂
  have hQ := (eval_tw I.glob hPl C ρ g _ hg).and ((eval_tw I.glob hPl C ρ g₂ _ hg₂).and ((eulerFactor_eq_asai_mul_twisted_asai I hPl C ρ g u₁ _ hg).and
    (BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ C.le ((UnitarityOfLifts.glob_sph I.glob (CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g)).and (UnitarityOfLifts.glob_sph I.glob (cf ((CyclicBaseChange.A.AsaiOrderAnalysis.CuspFormTwist ρ g).f.cj σ) ρ.2))))))
  have fn := Filter.eventually_cofinite.1 hQ
  refine ⟨S₁ ∪ S₂ ∪ fn.toFinset, fun S' hS' => ?_⟩
  have gd := fun v (hv : v ∉ S') => by_contra fun c => hv (hS' (Finset.mem_union_right _ (fn.mem_toFinset.2 c)))
  obtain ⟨f₁, x₁, d₁, p₁, n₁⟩ := H₁ S' (fun a m => hS' (Finset.mem_union_left _ (Finset.mem_union_left _ m)))
  obtain ⟨f₂, x₂, d₂, p₂, n₂⟩ := H₂ S' (fun a m => hS' (Finset.mem_union_left _ (Finset.mem_union_right _ m)))
  exact TotallyComplexBase₂.fin I hPl C (SolubleTowers.splitC I) ρ g g₂ u₁ _ hg hg₂ S' d₁ d₂ p₁ p₂ n₁ n₂ (fun v hv => (gd v hv).1) (fun v hv => (gd v hv).2.1)
    (fun v hv => (gd v hv).2.2.1) (fun v hv => (gd v hv).2.2.2)
theorem fSx : FSx := fun hF hB k _ hk ρ χ tm uχ => by
  obtain ⟨Q, ρ', ad, ho, hi⟩ := hB k hk ρ χ tm uχ
  have : ∀ i, ∃ m : ℤ, HasPlaceMean (fun v => p2 {ρ} v * cx χ v * (1 + cx (Q i).η v)) m ∧
      (IsTwistedSelfDual ρ (cx χ) → m = 1 ∨ m = -1) ∧ (¬ IsTwistedSelfDual ρ (cx χ) → m = 0) := fun i => by
    have uN : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (Q i).C.le χ) := fun a => uχ _
    obtain ⟨ε, a, b, c⟩ := TotallyComplexBase₂.fTc hF hB logEulerProductOrderEqMean_holds meanB besselInequality_holds plK' (Q i).E (ad i) (Q i).tc (ρ' i) (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (Q i).C.le χ)
      (tempered_of_sa_eq_map_pow (h := (Q i).C.le) ρ (ρ' i) tm (hi i).1) uN
    have e := (sd_congr (ρ' i) (eventually_cx_nmH (Q i).C χ)).trans (hi i).2
    exact ⟨ε, down meanB plK' (Q i).C ρ (ρ' i) χ uχ tm (hi i).1 _ a, fun h => b (e.2 h), fun h => c (mt e.1 h)⟩
  choose m hm using this
  exact exists_mean_sign_of_twisted_means besselInequality_holds _ _ (fun i v => cx (Q i).η v) (plK' k).1 (bdd_g ρ plK' χ tm uχ) (plK' k).2.1
    (fun i => bounded_heckeUniformizerValue (TotallyRealFunctoriality.InductionCentralCharacter.quadraticChar_unitary (Q i).C)) ho _ m hm
end CompletedLFunctionTheory
end
end
