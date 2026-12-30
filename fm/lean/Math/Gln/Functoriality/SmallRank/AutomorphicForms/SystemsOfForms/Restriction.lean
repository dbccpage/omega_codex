import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.InductionConfiguration
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.ArtinOverTowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.UnramifiedConstituents
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakLiftUniqueness
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactInduction
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.BaseFieldChange
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SupercuspidalGlobalisation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.SphericalBaseChange
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.CocycleRestriction
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PlacesInExtensions
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.LocalDataStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.N.SystemRestriction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section sat
variable {k K k' K' : Fld} [NumberField k] [NumberField K] [NumberField k'] [NumberField K']
theorem weakInduction_eq_baseChange (I : In) {h : k ≤ K} {d : ℕ} {s t : G} {σ : k' ≃+* k'} {τ : K' ≃+* K'} {η : Hecke k}
    (C : CycExt k k' d s σ η) (D : CycExt K K' d t τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η)) (pr : d.Prime) (h' : k' ≤ K')
    (cp : ∀ a, τ (incl h' a) = incl h' (σ a)) {A : Isob k} {B : Isob K} {A₁ A' : Isob k'} {B₁ : Isob K'}
    (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA₁ : AutomorphicTensorProduct.Unit A₁) (uB₁ : AutomorphicTensorProduct.Unit B₁) (uA' : AutomorphicTensorProduct.Unit A')
    (W : IsWeakAutomorphicInduction h B A) (b₁ : WBC C.le A A₁) (b₂ : WBC D.le B B₁) (wA : IsWeakAutomorphicInduction h' B₁ A') : A' = A₁ := by
  have pD := (I.p1 K K' d t τ _ D pr B B B₁ B₁ uB uB uB₁ uB₁).1 b₂
  have pC := (I.p1 k k' d s σ _ C pr A A A₁ A₁ uA uA uA₁ uA₁).1 b₁
  have c1 : IsWeakAutomorphicInduction h' (cjI τ B₁) (cjI σ A') := ((I.wops k' K' h' A' 0 B₁ 0).1 wA).2.2.2.2 σ τ cp
  rw [pD.1] at c1
  have cA : cjI σ A' = A' := CMBaseChange.isWeakInduction_unique I (AutomorphicTensorProduct.unitary_galoisConj_of_unitary σ uA') uA' c1 wA
  have a3 := CMBaseChange.isWeakInduction_twistOrbit I W η d
  have a5 : IsWeakAutomorphicInduction C.le A' (twistOrbitSum η d A) :=
    CMBaseChange.isWeakInduction_cancel (h := C.le) (h' := h') (PolarisedDeformation.da.isWeakInduction_trans₂ a3 pD.2.2.2.2) wA
  have uZ : AutomorphicTensorProduct.Unit (twistOrbitSum η d A) := LocalBaseChange₃.unitary_twistOrbit₂ I.glob (BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime C pr) _ uA
  have e1 := ((I.p1 k k' d s σ _ C pr _ _ A' A' uZ uZ uA' uA').2.1.1 a5).1
  have e2 := ((I.p1 k k' d s σ _ C pr _ _ A₁ A₁ uZ uZ uA₁ uA₁).2.1.1 pC.2.2.2.2).1
  have e3 := CMBaseChange.weakBaseChange_unique₂ I (LocalBaseChange₃.unit_orb uA' σ d) (LocalBaseChange₃.unit_orb uA₁ σ d) e1 e2
  rw [CMBaseChange.orbit_eq_nsmul_of_fixed cA, CMBaseChange.orbit_eq_nsmul_of_fixed pC.1] at e3
  exact CMBaseChange.isobaric_nsmul_left_cancel pr.pos e3
end sat
section sys
variable {K K₁ : Fld} [NumberField K] [NumberField K₁]
abbrev rs (hl : K ≤ K₁) (ψ : Gal K →* ℂˣ) : Gal K₁ →* ℂˣ := ψ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti hl))
theorem finiteLevel_rs (hl : K ≤ K₁) {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : HasFiniteLevel₅ (rs hl ψ) := by
  obtain ⟨N, hN, e⟩ := f
  exact ⟨N, hN, fun g hg => e _ hg⟩
theorem finiteLevel_contC {ψ : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) : Continuous ψ := by
  obtain ⟨N, hN, h⟩ := f
  exact continuous_of_continuousAt_one ψ (continuousAt_const.congr (f := fun _ => 1) (by
    filter_upwards [((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (one_mem (Gal N))] with g hg
    exact (h g hg).symm))
theorem extendZero_restrict_eq_of_mem_gal (hl : K ≤ K₁) (ψ : Gal K →* ℂˣ) {g : G} (hg : g ∈ Gal K₁) :
    subgroupExtendByZero₃ (fun x : Gal K₁ => ((rs hl ψ x : ℂˣ) : ℂ)) g = subgroupExtendByZero₃ (fun x : Gal K => ((ψ x : ℂˣ) : ℂ)) g := by
  rw [subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (CharactersWithLocalConditions.Gal_anti hl hg)]
  rfl
theorem res_mul (hl : K ≤ K₁) (Θ : PrimeIndexedFunctionSystem) (ψ : Gal K →* ℂˣ) :
    CharacterSystemRestriction K₁ (Θ * cS K ψ) = CharacterSystemRestriction K₁ Θ * cS K₁ (rs hl ψ) := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K₁ P
    · have hg' : g ∈ WW K P := weilGroup_le_of_le hl hg
      have a₁ : g ∈ Gal K₁ := (weilGroup_le_loc.trans loc_le) hg
      have a : g ∈ Gal K := (weilGroup_le_loc.trans loc_le) hg'
      simp [CharacterSystemRestriction, cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg, hg', a, a₁]
      exact Or.inl rfl
    · simp [CharacterSystemRestriction, cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg]
  · simp [CharacterSystemRestriction, cS, hP, restrictConjCharacter, subgroupExtendByZero₃]
end sys
section kf
variable (c : Kf)
theorem cp (a : c.F₁) : c.τ (incl c.h₁ a) = incl c.h₁ (c.σ a) := by
  apply Subtype.ext
  have e1 : ((c.τ (incl c.h₁ a) : c.K₁) : Qb) = c.t ((incl c.h₁ a : c.K₁) : Qb) := c.D.res _
  have e2 : ((c.σ a : c.F₁) : Qb) = c.s (a : Qb) := c.C.res a
  have e3 := mem_Gal.1 c.ts (a : Qb) a.2
  have e4 : c.s (a : Qb) = c.t (a : Qb) := by
    have := congrArg c.t e3
    simpa using this
  show ((c.τ (incl c.h₁ a) : c.K₁) : Qb) = ((c.σ a : c.F₁) : Qb)
  rw [e1, e2, e4]
  rfl
theorem dec : ∀ g ∈ Gal c.F, ∃ a ∈ Gal c.K, a⁻¹ * g ∈ Gal c.F₁ := by
  intro g hg
  obtain ⟨ξ, h1, h2⟩ := c.C.hom
  have : NeZero c.p := ⟨c.pp.ne_zero⟩
  have tF : c.t ∈ Gal c.F := CharactersWithLocalConditions.Gal_anti c.h c.D.mem
  have e : ξ ⟨c.t, tF⟩ = Multiplicative.ofAdd 1 := by
    have k1 : ξ (⟨c.t, tF⟩⁻¹ * ⟨c.s, c.C.mem⟩) = 1 := (h1 _).2 c.ts
    rw [map_mul, map_inv, h2, inv_mul_eq_one] at k1
    exact k1
  refine ⟨c.t ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val, pow_mem c.D.mem _, ?_⟩
  have k2 : ξ ((⟨c.t, tF⟩ ^ (Multiplicative.toAdd (ξ ⟨g, hg⟩)).val)⁻¹ * ⟨g, hg⟩) = 1 := by
    rw [map_mul, map_inv, map_pow, e, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    simp
  exact (h1 _).1 k2
theorem lvl_sub {N : Fld} (l : Lvl c.F c.K₁ N) : Lvl c.F₁ c.K₁ N ∧ Lvl c.F c.K N :=
  ⟨⟨l.1, ⟨c.h₁.trans l.2.2, fun g hg x hx => l.2.1.2 g (CharactersWithLocalConditions.Gal_anti c.C.le hg) x hx⟩, l.2.2⟩,
   ⟨l.1, l.2.1, c.D.le.trans l.2.2⟩⟩
theorem deep_restrict₂ {N : Fld} {ψ : Gal c.K →* ℂˣ} {P : Ideal Zb} (l : Lvl c.F c.K₁ N) (dp : Deep c.F N ψ P) :
    Deep c.F₁ N (rs c.D.le ψ) P := by
  intro t ht t' ht' hn
  have hnK : t⁻¹ * t' ∉ Gal c.K := fun hk => hn (by
    rw [c.e, Gal_sup]
    exact ⟨hk, (Gal c.F₁).mul_mem ((Gal c.F₁).inv_mem ht) ht'⟩)
  obtain ⟨u, hu, ne⟩ := dp t (CharactersWithLocalConditions.Gal_anti c.C.le ht) t' (CharactersWithLocalConditions.Gal_anti c.C.le ht') hnK
  refine ⟨u, hu, ?_⟩
  have cj : ∀ x ∈ Gal c.F₁, x⁻¹ * u * x ∈ Gal c.K₁ := fun x hx => by
    have := l.2.1.2 x⁻¹ ((Gal c.F).inv_mem (CharactersWithLocalConditions.Gal_anti c.C.le hx)) u hu.2
    rw [inv_inv] at this
    exact CharactersWithLocalConditions.Gal_anti l.2.2 this
  rw [extendZero_restrict_eq_of_mem_gal _ _ (cj t ht), extendZero_restrict_eq_of_mem_gal _ _ (cj t' ht')]
  exact ne
theorem lev_mono {F N N' : Fld} {Θ : PrimeIndexedFunctionSystem} {P : Ideal Zb} (le : N ≤ N') (l : LevAt F N Θ P) : LevAt F N' Θ P :=
  fun t ht u hu g => l t ht u ⟨hu.1, CharactersWithLocalConditions.Gal_anti le hu.2⟩ g
theorem lev_sub {F F' N : Fld} {Θ : PrimeIndexedFunctionSystem} {P : Ideal Zb} (le : F ≤ F') (l : LevAt F N Θ P) : LevAt F' N Θ P :=
  fun t ht u hu g => l t (CharactersWithLocalConditions.Gal_anti le ht) u hu g
end kf
end SolubleTowers.N.SystemRestriction
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.N.SystemRestriction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem res1 (I : In) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hS : SyA) (hD : DeepEx) (hC : CliffU) (hXC : WeakCyclicLiftsExact₂) (hArt : ArtinReciprocityForCharacters) (hAC : CyclicInductionAndBaseChange)
    (hA : MtA) (hTw : TwF) (n : ℕ) (hQ : ExactLiftsUpToDegree n) (c : Kf) (hc : c.F.relfinrank c.M ≤ n) : c.WeakCyclicLiftsExact := by
  intro a S₁ ua ai uS w
  have sA := (hW c.K {a} 0).1
  have rk : rank S₁ = rank ({a} : Isob c.K) := ((I.wops c.K c.K₁ c.D.le {a} 0 S₁ 0).2 w).2.1
  refine ⟨rk ▸ sA, ?_, fun ψ f => ai ψ f⟩
  have sΘ : IsCharacterSystem c.K₁ (rank ({a} : Isob c.K)) (CharacterSystemRestriction c.K₁ (wS ({a} : Isob c.K))) :=
    (hS c.K c.K₁ c.D.le _ 0 (wS ({a} : Isob c.K)) 0).2.1 sA
  have sΘ' := (hW c.K₁ S₁ 0).1
  funext P
  by_cases hP : P.IsMaximal
  swap
  · rw [sΘ.2.1 P hP, sΘ'.2.1 P hP]
  have hFK : c.F ≤ c.K₁ := c.h.trans c.D.le
  obtain ⟨N₁, l₁, -, v₁⟩ := ((hS c.F c.K₁ hFK _ 0 _ 0).1 sΘ).2.2.2.1 P hP c.K₁ inferInstance
  obtain ⟨N, l, le, v⟩ := ((hS c.F c.K₁ hFK _ 0 _ 0).1 sΘ').2.2.2.1 P hP N₁ l₁.1
  have v₁' := lev_mono le v₁
  obtain ⟨ψ, f, dp⟩ := hD c.F c.K c.h N {P} (lvl_sub c l).2 (by simpa using hP)
  have dpP : Deep c.F N ψ P := dp P (by simp)
  obtain ⟨μ, art, -⟩ := (hArt c.K).1 ψ f
  obtain ⟨-, -, -, -, -, -, -, -, c9, -, -, -⟩ := hA c.K 0 0 0 0 (SolubleTowers.Up.mt0 c.K)
  have uμ : UH μ := (c9 ψ μ f art).1
  have uB : AutomorphicTensorProduct.Unit (twI μ ({a} : Isob c.K)) := AutomorphicTensorProduct.Ar.unit_tw uμ (by
    intro π m
    rw [Multiset.mem_singleton.1 m]
    exact ua)
  have wB : wS (twI μ ({a} : Isob c.K)) = wS {a} * cS c.K ψ := (hW c.K {a} 0).2.2.2.1 ψ μ f art
  obtain ⟨y, uy, ey⟩ := ai ψ f
  have W : IsWeakAutomorphicInduction c.h (twI μ ({a} : Isob c.K)) y := (hX c.F c.K c.h y _).1 uB ⟨uy, by rw [wB]; exact ey⟩
  have bc := (hAC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp (SolubleTowers.InductionConfiguration.adm c.toCfg hTw)).2.1
  obtain ⟨Y, uY, bY, -⟩ := SolubleTowers.Up.exists_weakBaseChange_isobaric I c.C.le bc y uy
  have xY := ((hXC c.F c.F₁ c.p c.s c.σ c.η c.C c.pp c.tc y Y uy uY).1 bY).2
  have uμ₁ : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) := by
    have isArtin_comp_norm := AutomorphicTensorProduct.isArt_res c.D.le (finiteLevel_contC f) art
    obtain ⟨-, -, -, -, -, -, -, -, c9', -, -, -⟩ := hA c.K₁ 0 0 0 0 (SolubleTowers.Up.mt0 c.K₁)
    exact (c9' _ _ (finiteLevel_rs c.D.le f) isArtin_comp_norm).1
  have uS₂ : AutomorphicTensorProduct.Unit (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) := AutomorphicTensorProduct.Ar.unit_tw uμ₁ uS
  have wS₂ : wS (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) = wS S₁ * cS c.K₁ (rs c.D.le ψ) :=
    (hW c.K₁ S₁ 0).2.2.2.1 _ _ (finiteLevel_rs c.D.le f) (AutomorphicTensorProduct.isArt_res c.D.le (finiteLevel_contC f) art)
  have b₂ : WBC c.D.le (twI μ ({a} : Isob c.K)) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) :=
    ((I.wops c.K c.K₁ c.D.le {a} 0 S₁ 0).2 w).2.2.2.1 μ
  have leM : c.K₁ ≤ c.M := c.e ▸ sup_le c.hM c.le
  obtain ⟨A₁, uA₁, eA₁⟩ := (hQ c.F₁ c.M c.F₁ c.K₁ (SolubleTowers.InductionConfiguration.tc₁ c.toCfg) (SolubleTowers.InductionConfiguration.sol₁ c.toCfg hTw)
    (lt_of_lt_of_le (SolubleTowers.InductionConfiguration.rank_lt c.toCfg) hc) le_rfl c.h₁ leM).1 _ uS₂
  have wA : IsWeakAutomorphicInduction c.h₁ (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) S₁) A₁ := (hX c.F₁ c.K₁ c.h₁ A₁ _).1 uS₂ ⟨uA₁, eA₁⟩
  have eY : A₁ = Y := weakInduction_eq_baseChange I c.C c.D c.pp c.h₁ (cp c) uy uB uY uS₂ uA₁ W bY b₂ wA
  have sB : IsCharacterSystem c.K (rank (twI μ ({a} : Isob c.K))) (wS {a} * cS c.K ψ) := wB ▸ (hW c.K _ 0).1
  have E := ((hS c.F c.K c.h _ 0 _ 0).1 sB).2.2.2.2 c.F₁ (SolubleTowers.SolubleArtinAutomorphy.gal_of c.C) (dec c)
  rw [← c.e] at E
  have key : IndS c.F₁ c.K₁ (CharacterSystemRestriction c.K₁ (wS {a}) * cS c.K₁ (rs c.D.le ψ)) =
      IndS c.F₁ c.K₁ (wS S₁ * cS c.K₁ (rs c.D.le ψ)) := by
    rw [← res_mul c.D.le, ← E, ← ey, ← xY, ← eY, eA₁, wS₂]
  have := hC c.F₁ c.K₁ c.h₁ N (rs c.D.le ψ) P _ _ _ _ (lvl_sub c l).1 (finiteLevel_rs c.D.le f) hP (deep_restrict₂ c l dpP) sΘ sΘ'
    (lev_sub c.C.le v₁') (lev_sub c.C.le v) (congrFun key P) 1 (one_mem _)
  simpa using this
end SolubleTowers.N.SystemRestriction
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.SystemRestriction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {K L : Fld} [NumberField K] [NumberField L]
theorem sum_ap {ι : Type} (s : Multiset ι) (f : ι → G → ℂ) (g : G) : (s.map f).sum g = (s.map fun i => f i g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]
theorem nu_eq (P : Ideal Zb) (hP : P.IsMaximal) (z : ℂ) : (nu (ptV K (PolarisedDeformation.pt K P hP).v) z : Chr (PolarisedDeformation.pt K P hP)) = nu (PolarisedDeformation.pt K P hP) z := by
  refine MonoidHom.ext fun a => Units.ext ?_
  exact (BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply (x := ptV K (PolarisedDeformation.pt K P hP).v) z a).trans (BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply (x := PolarisedDeformation.pt K P hP) z a).symm
theorem weilSystem_eq_satake_sum_of_spherical (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob K) (P : Ideal Zb) (hP : P.IsMaximal) (s : SphI A (PolarisedDeformation.pt K P hP).v)
    (g : G) (hg : g ∈ WW K P) : wS A P g = ((satI A (PolarisedDeformation.pt K P hP).v).map (· ^ (-deg K P g))).sum := by
  obtain ⟨Zs, a, b, -⟩ := CMBaseChange.exists_exponents_satake_support A (PolarisedDeformation.pt K P hP).v (fun _ => True) fun π m => by
    obtain ⟨-, Z', e1, e2⟩ := (I.glob K π.rk π.f (PolarisedDeformation.pt K P hP).v π.2).2.2.2.2.2.2.2.2.2.1 (s π m)
    exact ⟨Z', e1, e2, fun _ _ => trivial⟩
  obtain ⟨t, ht⟩ := Z (PolarisedDeformation.pt K P hP)
  have e0 : wS A P = LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) A := dif_pos hP
  rw [e0, LocalLanglandsCorrespondence.bct.isobaricChar_eq_sum_map_support Z I.glob (LocalLanglandsCorrespondence.recS LocalLanglandsCorrespondence.galA) (PolarisedDeformation.pt K P hP) A, b, a, Multiset.map_map, Multiset.map_map, sum_ap]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => ?_)
  simp only [Function.comp_apply]
  have e2 : (BaseChangeAndInduction.ch (nu (ptV K (PolarisedDeformation.pt K P hP).v) z) : Cl (PolarisedDeformation.pt K P hP)) = BaseChangeAndInduction.ch (x := PolarisedDeformation.pt K P hP) (nu (PolarisedDeformation.pt K P hP) z) :=
    (congrArg (BaseChangeAndInduction.ch (x := ptV K (PolarisedDeformation.pt K P hP).v)) (nu_eq P hP z)).trans rfl
  refine (congrFun ((congrArg (LocalLanglandsCorrespondence.wc (PolarisedDeformation.pt K P hP)) e2).trans (LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z ht (χ := nu (PolarisedDeformation.pt K P hP) z) (BaseChangeAndInduction.nu_cont z))) g).trans ?_
  unfold chQ
  rw [subgroupExtendByZero_of_mem₂ _ hg, BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, show E.F.od (weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, hg⟩) = -deg K P g from
    WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt K P hP) ⟨g, hg⟩]
theorem resSystem_mul_distrib (Θ Θ' : PrimeIndexedFunctionSystem) : CharacterSystemRestriction L (Θ * Θ') = CharacterSystemRestriction L Θ * CharacterSystemRestriction L Θ' := by
  funext P g
  by_cases hg : g ∈ WW L P
  · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
  · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
theorem hqR (h : K ≤ L) (χ : Hecke K) : CharacterSystemRestriction L (LocalLanglandsCorrespondence.hq χ) = LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) :=
  funext fun P => LocalLanglandsCorrespondence.mr.restrict_heckeLocalChar_eq_compNorm LocalLanglandsCorrespondence.galA h χ P
theorem charSystem_eq_heckeSystem_of_artin (hArt : ArtinReciprocityForCharacters) {ψ : Gal K →* ℂˣ} {μ : Hecke K} (f : HasFiniteLevel₅ ψ) (a : AutomorphicRepresentationsGL.IsArt ψ μ) : cS K ψ = LocalLanglandsCorrespondence.hq μ := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · have hk : g ∈ Gal K := (weilGroup_le_loc.trans loc_le) hg
      have := ((hArt K).2.2 ψ μ f a).2 P hP ⟨g, hk⟩ ⟨g, hg⟩ rfl
      have l : cS K ψ P g = (ψ ⟨g, hk⟩ : ℂ) := by simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg, hk]
      have r : LocalLanglandsCorrespondence.hq μ P g = (μ.loc (PolarisedDeformation.pt K P hP).v (weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, hg⟩) : ℂ) := by
        simp only [LocalLanglandsCorrespondence.hq, dif_pos hP, chQ]
        exact subgroupExtendByZero_of_mem₂ _ hg
      rw [l, r, this]
    · have l : cS K ψ P g = 0 := by simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg]
      have r : LocalLanglandsCorrespondence.hq μ P g = 0 := by
        simp only [LocalLanglandsCorrespondence.hq, dif_pos hP, chQ]
        exact subgroupExtendByZero_of_not_mem _ hg
      rw [l, r]
  · simp [cS, LocalLanglandsCorrespondence.hq, hP]
theorem heckeSystem_mul_eq (a b : Hecke K) : LocalLanglandsCorrespondence.hq (a.mul b) = LocalLanglandsCorrespondence.hq a * LocalLanglandsCorrespondence.hq b := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · simp only [LocalLanglandsCorrespondence.hq, dif_pos hP, Pi.mul_apply, chQ]
      rw [subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ hg]
      exact congrArg Units.val (LocalCoefficients.Lift.mul_loc a b _ _)
    · simp only [LocalLanglandsCorrespondence.hq, dif_pos hP, Pi.mul_apply, chQ]
      rw [subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ hg]
      simp
  · simp [LocalLanglandsCorrespondence.hq, hP]
theorem mul_hq_one_of_isCharacterSystem {θ : PrimeIndexedFunctionSystem} {m : ℕ} (hθ : IsCharacterSystem K m θ) : θ * LocalLanglandsCorrespondence.hq (Hecke.one K) = θ := by
  funext P
  by_cases hP : P.IsMaximal
  · have e : LocalLanglandsCorrespondence.hq (Hecke.one K) P = chQ (PolarisedDeformation.pt K P hP) 1 := by
      simp only [LocalLanglandsCorrespondence.hq, dif_pos hP]
      congr 1
      ext u
      rw [Hecke.loc_apply]
      rfl
    show θ P * LocalLanglandsCorrespondence.hq (Hecke.one K) P = θ P
    rw [e]
    exact LocalLanglandsCorrespondence.iso.mul_trivialChar_of_properties LocalLanglandsCorrespondence.galA (hθ.1 P hP)
  · show θ P * _ = θ P
    rw [hθ.2.1 P hP, zero_mul]
theorem uq (I : In) (Z : SupercuspidalCorrespondenceExists) (hE : Eig) (hM : MtE) {A B : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (S : Finset (AutomorphicTensorProduct.Pl K))
    (h : ∀ P hP, (PolarisedDeformation.pt K P hP).v ∉ S → wS A P = wS B P) : A = B := by
  refine I.smo K A B uA uB ?_
  have cS' : ∀ᶠ v in cofinite, v ∉ S := (Set.Finite.compl_mem_cofinite S.finite_toSet)
  filter_upwards [AutomorphicTensorProduct.sph_ev I A, AutomorphicTensorProduct.sph_ev I B, cS'] with v a b c
  obtain ⟨P, hP, rfl⟩ := (CMBaseChange.f1 K K ⟨le_rfl, fun g hg h hh => (Gal K).mul_mem ((Gal K).mul_mem hg hh) ((Gal K).inv_mem hg)⟩).2.2.2.2.2.1 v
  obtain ⟨w, rfl⟩ := (hM K).1 P hP
  refine hE.1 _ _ fun j => ?_
  have m : ((w.g : G) ^ j) ∈ WW K w.P := pow_mem w.mem j
  have dj : -deg K w.P ((w.g : G) ^ j) = (j : ℤ) := by
    rw [(SolubleTowers.M9.deg_pow w.P hP w.mem j).2, w.dg]
    ring
  have ea := weilSystem_eq_satake_sum_of_spherical I Z A w.P hP a _ m
  have eb := weilSystem_eq_satake_sum_of_spherical I Z B w.P hP b _ m
  rw [h w.P hP c, eb, dj] at ea
  simpa using ea.symm
end SolubleTowers.N.SystemRestriction
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.SystemRestriction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
structure Hy : Prop where
  I : In
  Z : SupercuspidalCorrespondenceExists
  W : WsA
  X : ExactLiftsAreWeakLifts
  S : SyA
  WeakCyclicLiftsHypothesis : WeakCyclicLiftsExact₂
  AC : CyclicInductionAndBaseChange
  Art : ArtinReciprocityForCharacters
  A : MtA
  T : TwF
  E : Eig
  M : MtE
section
variable {K L : Fld} [NumberField K] [NumberField L]
theorem unitary_isobaric_of_unitaryHecke {a : Hecke K} (u : UH a) : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric a) := fun π m => by
  have e : π = cf a.cusp one_pos := Multiset.mem_singleton.1 m
  rw [e]
  exact (Hecke.unitary_iff _).2 u
theorem wS_one1_eq_hq (H : Hy) (η : Hecke K) : wS (CMBaseChange.heckeCharIsobaric η) = LocalLanglandsCorrespondence.hq η := ((H.W K 0 0).2.2.2.2.1 η).2
theorem wS_twI_eq_mul_hq (H : Hy) (η : Hecke K) (A : Isob K) : wS (twI η A) = wS A * LocalLanglandsCorrespondence.hq η := ((H.W K A 0).2.2.2.2.1 η).1
theorem sy (H : Hy) (A : Isob K) : IsCharacterSystem K (rank A) (wS A) := (H.W K A 0).1
theorem res_res (H : Hy) {k k₁ k₂ : Fld} [NumberField k] [NumberField k₁] [NumberField k₂] (a : k ≤ k₁) (b : k₁ ≤ k₂) (Θ : PrimeIndexedFunctionSystem) :
    CharacterSystemRestriction k₂ (CharacterSystemRestriction k₁ Θ) = CharacterSystemRestriction k₂ Θ := ((H.S k k₁ a 0 0 Θ 0).2.2.2 k₂ b).2
theorem res_self {Θ : PrimeIndexedFunctionSystem} {m : ℕ} (s : IsCharacterSystem K m Θ) : CharacterSystemRestriction K Θ = Θ := by
  funext P g
  by_cases hg : g ∈ WW K P
  · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
  · have e : CharacterSystemRestriction K Θ P g = 0 := by simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
    rw [e]
    by_cases hP : P.IsMaximal
    · exact ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) m 0 (Θ P) 0).1 (s.1 P hP)).2.1 g hg |>.symm
    · rw [s.2.1 P hP]; rfl
theorem exists_exact_baseChange_prime_cyclic (H : Hy) {k k₁ : Fld} [NumberField k] [NumberField k₁] {d : ℕ} {s σ η} (C : CycExt k k₁ d s σ η) (pr : d.Prime)
    (tc : IsTowerOverCMField k) {y : Isob k} (uy : AutomorphicTensorProduct.Unit y) : ∃ Y : Isob k₁, AutomorphicTensorProduct.Unit Y ∧ WBC C.le y Y ∧ wS Y = CharacterSystemRestriction k₁ (wS y) := by
  have ad : Adm k := (H.T.2.2.2.2.2.1 k).2.1 (Or.inr tc)
  obtain ⟨Y, uY, bY, -⟩ := SolubleTowers.Up.exists_weakBaseChange_isobaric H.I C.le (H.AC k k₁ d s σ η C pr ad).2.1 y uy
  exact ⟨Y, uY, bY, ((H.WeakCyclicLiftsHypothesis k k₁ d s σ η C pr tc y Y uy uY).1 bY).2⟩
theorem bcT (H : Hy) : ∀ (m : ℕ) (k F' : Fld) [NumberField k] [NumberField F'], IsTowerOverCMField k → SolStep k F' → k.relfinrank F' ≤ m →
    ∀ y : Isob k, AutomorphicTensorProduct.Unit y → ∃ y' : Isob F', AutomorphicTensorProduct.Unit y' ∧ wS y' = CharacterSystemRestriction F' (wS y) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k F' _ _ tc sol hm y uy
    by_cases e : k = F'
    · subst e
      exact ⟨y, uy, (res_self (sy H y)).symm⟩
    · obtain ⟨k₁, nk₁, d, s, σ, η, pr, C, sol₁, lt⟩ := H.T.2.2.1 k F' sol e
      obtain ⟨Y, uY, -, eY⟩ := exists_exact_baseChange_prime_cyclic H C pr tc uy
      have tc₁ : IsTowerOverCMField k₁ := by
        obtain ⟨k₀, n₀, m₀, cm, tw⟩ := tc
        exact ⟨k₀, n₀, m₀ + 1, cm, PrimeCyclicTowerLe.step m₀ k₀ k k₁ d s σ η C tw pr⟩
      obtain ⟨y', uy', ey'⟩ := ih _ (lt_of_lt_of_le lt hm) k₁ F' tc₁ sol₁ le_rfl Y uY
      exact ⟨y', uy', by rw [ey', eY, res_res H C.le sol₁.1]⟩
end
structure Rel (c c' : Kf) (L : Fld) : Prop where
  hF : c.F ≤ c'.F
  lK : c.K ≤ c'.K
  eK : c'.K = c.K ⊔ c'.F
  eF₁ : c'.F₁ = c'.F ⊔ c.F₁
  eη : c'.η = LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hF c.η
  sol : SolStep c.F c'.F
  gL : GalOver c.F L
  lL : c.K₁ ≤ L
  dis : ∀ g ∈ Gal c.F, ∃ h ∈ Gal c'.F, h⁻¹ * g ∈ Gal L
namespace Rel
variable {c c' : Kf} {L : Fld} (R : Rel c c' L)
include R
theorem lF₁ : c.F₁ ≤ c'.F₁ := R.eF₁ ▸ le_sup_right
theorem eK₁ : c'.K₁ = c.K₁ ⊔ c'.F₁ := by
  rw [c'.e, c.e, R.eK, R.eF₁]
  refine le_antisymm (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)) le_sup_right)
    (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right)) le_sup_right)
theorem lK₁ : c.K₁ ≤ c'.K₁ := R.eK₁ ▸ le_sup_left
theorem exists_inv_mul_mem_gal_of_disjoint : ∀ g ∈ Gal c.F, ∃ a ∈ Gal L, a⁻¹ * g ∈ Gal c'.F := fun g hg => by
  obtain ⟨h, hh, hm⟩ := R.dis g hg
  refine ⟨g * h⁻¹, ?_, ?_⟩
  · have := R.gL.2 g hg _ hm
    have e : g * (h⁻¹ * g) * g⁻¹ = g * h⁻¹ := by group
    rwa [e] at this
  · have e : (g * h⁻¹)⁻¹ * g = h := by group
    rwa [e]
theorem exists_top_inv_mul_mem_gal : ∀ g ∈ Gal c.F, ∃ a ∈ Gal c.K, a⁻¹ * g ∈ Gal c'.F := fun g hg => by
  obtain ⟨a, ha, hm⟩ := R.exists_inv_mul_mem_gal_of_disjoint g hg
  exact ⟨a, CharactersWithLocalConditions.Gal_anti (c.D.le.trans R.lL) ha, hm⟩
theorem exists_gal_K1_inv_mul_mem : ∀ g ∈ Gal c.F₁, ∃ a ∈ Gal c.K₁, a⁻¹ * g ∈ Gal c'.F₁ := fun g hg => by
  obtain ⟨a, ha, hm⟩ := R.exists_inv_mul_mem_gal_of_disjoint g (CharactersWithLocalConditions.Gal_anti c.C.le hg)
  have a₁ : a ∈ Gal c.K₁ := CharactersWithLocalConditions.Gal_anti R.lL ha
  refine ⟨a, a₁, ?_⟩
  rw [R.eF₁, Gal_sup]
  exact ⟨hm, (Gal c.F₁).mul_mem ((Gal c.F₁).inv_mem (CharactersWithLocalConditions.Gal_anti c.h₁ a₁)) hg⟩
theorem gal₁ : GalOver c.F₁ c'.F₁ := by
  have := SolubleTowers.Up.gal_sup c.C.le (SolubleTowers.Up.gal_sol R.sol)
  rwa [← R.eF₁] at this
end Rel
end SolubleTowers.N.SystemRestriction
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.SystemRestriction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem hq2 (H : Hy) {K K₁ K' K₁' : Fld} [NumberField K] [NumberField K₁] [NumberField K'] [NumberField K₁']
    (a : Hecke K) (l₁ : K ≤ K₁) (l₂ : K ≤ K') (l₃ : K' ≤ K₁') (l₄ : K₁ ≤ K₁') :
    LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm l₃ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm l₂ a)) = CharacterSystemRestriction K₁' (LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm l₁ a)) := by
  rw [← hqR l₃, ← hqR l₂, ← hqR l₁, res_res H l₂ l₃, res_res H l₁ l₄]
theorem unitaryHecke_zpow {K : Fld} [NumberField K] {φ : Hecke K} (u : UH φ) (j : ℤ) : UH (φ.pow j) := fun a => by
  simp [Hecke.pow, u a]
variable {c c' : Kf} {L : Fld}
theorem core (H : Hy) {n : ℕ} (hQ : ExactLiftsUpToDegree n) (hc : c.F.relfinrank c.M ≤ n) (R : Rel c c' L)
    (χ : Hecke c.K) (uχ : UH χ) {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (f : HasFiniteLevel₅ ψ) (art : AutomorphicRepresentationsGL.IsArt ψ μ) (y : Isob c.F)
    (dy : c.IsInductionDescent (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) y)
    (φ : Hecke c'.K) (uφ : UH φ) (hφ : φ.pow c'.p = LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm R.lK χ)
    (des : c'.DeepInductionsCuspidalDistinct) (fds : c'.FlatSystemDescent) (aip : c'.AIp) {P : Ideal Zb} {N' : Fld} (hP : P.IsMaximal) (lv : Lvl c'.F c'.M N')
    (lev : LevAt c'.F N' (LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm R.lK χ))) P) (dp : Deep c'.F N' (rs R.lK ψ) P) :
    ∃ j : ℕ, CharacterSystemRestriction c'.F (wS y) = CharacterSystemRestriction c'.F (IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ)) * CharacterSystemRestriction c'.F (LocalLanglandsCorrespondence.hq (c.η.pow j)) := by
  obtain ⟨uy, Y, uY, bY, wY⟩ := dy
  have I := H.I
  have uμ : UH μ := by
    obtain ⟨-, -, -, -, -, -, -, -, c9, -, -, -⟩ := H.A c.K 0 0 0 0 (SolubleTowers.Up.mt0 c.K)
    exact (c9 ψ μ f art).1
  have uμ₁ := BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm c.D.le uμ
  have uχ₁ := BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm c.D.le uχ
  have uS₂ : AutomorphicTensorProduct.Unit (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) := AutomorphicTensorProduct.Ar.unit_tw uμ₁ (unitary_isobaric_of_unitaryHecke uχ₁)
  have leM : c.K₁ ≤ c.M := c.e ▸ sup_le c.hM c.le
  obtain ⟨A₁, uA₁, eA₁⟩ := (hQ c.F₁ c.M c.F₁ c.K₁ (SolubleTowers.InductionConfiguration.tc₁ c.toCfg) (SolubleTowers.InductionConfiguration.sol₁ c.toCfg H.T)
    (lt_of_lt_of_le (SolubleTowers.InductionConfiguration.rank_lt c.toCfg) hc) le_rfl c.h₁ leM).1 _ uS₂
  have wA : IsWeakAutomorphicInduction c.h₁ _ A₁ := (H.X c.F₁ c.K₁ c.h₁ A₁ _).1 uS₂ ⟨uA₁, eA₁⟩
  have eA : A₁ = Y := CMBaseChange.isWeakInduction_unique I uA₁ uY wA wY
  have xY := ((H.WeakCyclicLiftsHypothesis c.F c.F₁ c.p c.s c.σ c.η c.C c.pp c.tc y Y uy uY).1 bY).2
  have eY : wS Y = IndS c.F₁ c.K₁ (wS (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)))) := eA ▸ eA₁
  obtain ⟨y', uy', ey'⟩ := bcT H _ c.F c'.F c.tc R.sol le_rfl y uy
  obtain ⟨Y', uY', bY', xY'⟩ := exists_exact_baseChange_prime_cyclic H c'.C c'.pp c'.tc uy'
  have art' : AutomorphicRepresentationsGL.IsArt (rs R.lK ψ) (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm R.lK μ) := AutomorphicTensorProduct.isArt_res R.lK (finiteLevel_contC f) art
  have f' : HasFiniteLevel₅ (rs R.lK ψ) := finiteLevel_rs R.lK f
  have uμ' := BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm R.lK uμ
  have uφp := unitaryHecke_zpow uφ c'.p
  have uS₁' : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (φ.pow c'.p))) := unitary_isobaric_of_unitaryHecke (BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm c'.D.le uφp)
  have uS₂' : AutomorphicTensorProduct.Unit (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm R.lK μ)) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (φ.pow c'.p)))) :=
    AutomorphicTensorProduct.Ar.unit_tw (BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm c'.D.le uμ') uS₁'
  have hS₂ : wS (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm R.lK μ)) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (φ.pow c'.p)))) =
      CharacterSystemRestriction c'.K₁ (wS (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)))) := by
    rw [wS_twI_eq_mul_hq H, wS_twI_eq_mul_hq H, wS_one1_eq_hq H, wS_one1_eq_hq H, resSystem_mul_distrib, hφ, hq2 H χ c.D.le R.lK c'.D.le R.lK₁, hq2 H μ c.D.le R.lK c'.D.le R.lK₁]
  have s₂ := sy H (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)))
  have E₂ := ((H.S c.F₁ c.K₁ c.h₁ _ 0 _ 0).1 s₂).2.2.2.2 c'.F₁ R.gal₁ R.exists_gal_K1_inv_mul_mem
  rw [← R.eK₁] at E₂
  have chain : wS Y' = IndS c'.F₁ c'.K₁ (wS (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm R.lK μ)) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (φ.pow c'.p))))) := by
    rw [hS₂, ← E₂, ← eY, xY, xY', ey', res_res H R.hF c'.C.le, res_res H c.C.le R.lF₁]
  have ds1 : c'.IsInductionDescent _ y' := ⟨uy', Y', uY', bY', (H.X c'.F₁ c'.K₁ c'.h₁ Y' _).1 uS₂' ⟨uY', chain⟩⟩
  have eΘ : wS ({cf (φ.pow c'.p).cusp one_pos} : Isob c'.K) = LocalLanglandsCorrespondence.hq (φ.pow c'.p) := wS_one1_eq_hq H _
  have sΘ := sy H ({cf (φ.pow c'.p).cusp one_pos} : Isob c'.K)
  have rk₁ : rank (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (φ.pow c'.p))) = rank ({cf (φ.pow c'.p).cusp one_pos} : Isob c'.K) := by
    simp [rank, CMBaseChange.heckeCharIsobaric]
  have fl : c'.IsFlatSystemOf (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (φ.pow c'.p))) (wS {cf (φ.pow c'.p).cusp one_pos}) :=
    ⟨rk₁ ▸ sΘ, by rw [eΘ, hqR c'.D.le, wS_one1_eq_hq H], fun ψ' g => aip φ uφ ψ' g⟩
  obtain ⟨Pf, hunitOffPush, obj73⟩ := aip φ uφ _ f'
  have tw : c'.IsArtinTwist (rs R.lK ψ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (φ.pow c'.p))) _ := ⟨_, art', rfl⟩
  have ds2 := fds _ _ _ _ Pf uS₁' fl f' tw hunitOffPush obj73
  have inv : c'.Inv (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (φ.pow c'.p))) := by
    refine ⟨uS₁', ?_⟩
    have ua : AutomorphicTensorProduct.Unit ({cf (φ.pow c'.p).cusp one_pos} : Isob c'.K) := unitary_isobaric_of_unitaryHecke uφp
    have wb : WBC c'.D.le ({cf (φ.pow c'.p).cusp one_pos} : Isob c'.K) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (φ.pow c'.p))) :=
      (H.X c'.K c'.K₁ c'.D.le _ _).2.1 ua ⟨uS₁', by rw [eΘ, hqR c'.D.le, wS_one1_eq_hq H]⟩
    exact ((I.p1 c'.K c'.K₁ c'.p c'.t c'.τ _ c'.D c'.pp _ _ _ _ ua ua uS₁' uS₁').1 wb).1
  have lev' : LevAt c'.F N' (wS (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (φ.pow c'.p)))) P := by
    rw [wS_one1_eq_hq H, hφ]; exact lev
  obtain ⟨-, -, third⟩ := des _ P N' _ _ inv hP lv f' lev' dp tw
  obtain ⟨-, j, ej⟩ := third (by simp [CMBaseChange.heckeCharIsobaric]) Pf y' ds2 ds1
  refine ⟨j, ?_⟩
  have s₀ : IsCharacterSystem c.K (rank (twI μ (CMBaseChange.heckeCharIsobaric χ))) (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) := by
    have := sy H (twI μ (CMBaseChange.heckeCharIsobaric χ))
    rwa [wS_twI_eq_mul_hq H, wS_one1_eq_hq H, ← charSystem_eq_heckeSystem_of_artin H.Art f art] at this
  have E₀ := ((H.S c.F c.K c.h _ 0 _ 0).1 s₀).2.2.2.2 c'.F (SolubleTowers.Up.gal_sol R.sol) R.exists_top_inv_mul_mem_gal
  rw [← R.eK] at E₀
  rw [← ey', ej, wS_twI_eq_mul_hq H, obj73, eΘ, hφ, ← hqR R.lK, ← res_mul R.lK, ← E₀, R.eη, ← CMBaseChange.nmH_pow, hqR R.hF]
end SolubleTowers.N.SystemRestriction
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.SystemRestriction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
section
variable {K : Fld} [NumberField K]
theorem unr_of_nu {v : AutomorphicTensorProduct.Pl K} {χ : Chr (ptV K v)} {z : ℂ} (e : χ = nu (ptV K v) z) : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar χ := fun u hu => by
  have h1 : ¬ Valued.v (u : (ptV K v).K) < 1 := fun l => by
    have := (norm_lt_one_iff' (v := v) (u : (ptV K v).K)).2 l
    rw [hu] at this
    exact lt_irrefl _ this
  have hi : ‖((u⁻¹ : (ptV K v).Kˣ) : (ptV K v).K)‖ = 1 := by
    rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]
  have h2 : ¬ Valued.v ((u⁻¹ : (ptV K v).Kˣ) : (ptV K v).K) < 1 := fun l => by
    have := (norm_lt_one_iff' (v := v) ((u⁻¹ : (ptV K v).Kˣ) : (ptV K v).K)).2 l
    rw [hi] at this
    exact lt_irrefl _ this
  have h3 : Valued.v (u : (ptV K v).K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀] at h2
    refine le_antisymm ?_ (not_lt.1 h1)
    by_contra c
    exact h2 (inv_lt_one_of_one_lt₀ (not_le.1 c))
  rw [e]
  exact BaseChangeAndInduction.QuadraticCharacterInduction.nu_unit z (WeilDeligneTheory.F.mem_completionUnits_iff_valued.2 h3)
theorem unr_ev (I : In) (χ : Hecke K) : ∀ᶠ v in cofinite, χ.Unr v := by
  filter_upwards [AutomorphicTensorProduct.sph_ev I (CMBaseChange.heckeCharIsobaric χ)] with v s
  have s₀ : (χ.cusp.loc v).Sph := s (cf χ.cusp one_pos) (Multiset.mem_singleton_self _)
  obtain ⟨-, Z, e1, e2⟩ := (I.glob K 1 χ.cusp v one_pos).2.2.2.2.2.2.2.2.2.1 s₀
  rw [DworkFamily.BrauerDescentLocalParameters.localComponentClass_hecke_cusp, LocalHarmonicAnalysis.LinkedSegments.Cu.supp (BaseChangeAndInduction.cuspidal_charClass (χ.loc_cont v))] at e2
  obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 (e2 ▸ Multiset.mem_singleton_self _ : BaseChangeAndInduction.ch (lch χ v) ∈ Z.map fun z => BaseChangeAndInduction.ch (nu _ z))
  exact unr_of_nu (BaseChangeAndInduction.charClass_injective hz).symm
end
theorem nle {c : Kf} {F' L : Fld} (lL : c.K₁ ≤ L) (dis : ∀ g ∈ Gal c.F, ∃ h ∈ Gal F', h⁻¹ * g ∈ Gal L) :
    ∃ h ∈ Gal F' ⊓ Gal c.K, h ∉ Gal c.F₁ := by
  obtain ⟨h, hh, hm⟩ := dis c.t (CharactersWithLocalConditions.Gal_anti c.h c.D.mem)
  have mK₁ : h⁻¹ * c.t ∈ Gal c.K₁ := CharactersWithLocalConditions.Gal_anti lL hm
  have mK : h⁻¹ * c.t ∈ Gal c.K := CharactersWithLocalConditions.Gal_anti c.D.le mK₁
  have mF : h⁻¹ * c.t ∈ Gal c.F₁ := CharactersWithLocalConditions.Gal_anti c.h₁ mK₁
  have e : h = c.t * (h⁻¹ * c.t)⁻¹ := by group
  refine ⟨h, ⟨hh, e ▸ (Gal c.K).mul_mem c.D.mem ((Gal c.K).inv_mem mK)⟩, fun q => ?_⟩
  have tF : c.t ∈ Gal c.F₁ := by
    have e' : c.t = h * (h⁻¹ * c.t) := by group
    rw [e']
    exact (Gal c.F₁).mul_mem q mF
  have sF : c.s ∈ Gal c.F₁ := by
    have e' : c.s = c.t * (c.t⁻¹ * c.s) := by group
    rw [e']
    exact (Gal c.F₁).mul_mem tF c.ts
  obtain ⟨ξ, h1, h2⟩ := c.C.hom
  have := (h1 ⟨c.s, c.C.mem⟩).2 sF
  rw [h2] at this
  have f : Fact c.p.Prime := ⟨c.pp⟩
  exact one_ne_zero (Multiplicative.ofAdd.injective this)
theorem exKf (hCmp : Cmp) (hT : TwF) (c : Kf) {F' L : Fld} [NumberField F'] (hF : c.F ≤ F') (sol : SolStep c.F F')
    (gL : GalOver c.F L) (lL : c.K₁ ≤ L) (dis : ∀ g ∈ Gal c.F, ∃ h ∈ Gal F', h⁻¹ * g ∈ Gal L) :
    ∃ c' : Kf, ∃ R : Rel c c' L, c'.F = F' ∧ c'.p = c.p ∧ c'.M = c.M ⊔ F' ∧ c'.F.relfinrank c'.M ≤ c.F.relfinrank c.M := by
  obtain ⟨h, ⟨h1, h2⟩, h3⟩ := nle lL dis
  have nF₁ : NumberField (F' ⊔ c.F₁ : Fld) := { to_finiteDimensional := inferInstance }
  have nM : NumberField (c.M ⊔ F' : Fld) := { to_finiteDimensional := inferInstance }
  have nK : NumberField (c.K ⊔ F' : Fld) := { to_finiteDimensional := inferInstance }
  have nK₁ : NumberField ((c.K ⊔ F') ⊔ (F' ⊔ c.F₁) : Fld) := { to_finiteDimensional := inferInstance }
  have lK : F' ≤ c.K ⊔ F' := le_sup_right
  obtain ⟨t', τ', -, C'⟩ := (hCmp c.F c.F₁ c.p c.s c.σ c.η c.C c.pp F' (F' ⊔ c.F₁) hF rfl).resolve_left
    fun l => h3 (CharactersWithLocalConditions.Gal_anti l h1)
  obtain ⟨t'', τ'', ts, D'⟩ := (hCmp F' (F' ⊔ c.F₁) c.p t' τ' _ C' c.pp (c.K ⊔ F') _ lK rfl).resolve_left fun l => h3 (by
    have l' : c.F₁ ≤ c.K ⊔ F' := le_sup_right.trans l
    refine CharactersWithLocalConditions.Gal_anti l' ?_
    rw [Gal_sup]
    exact ⟨h2, h1⟩)
  have tc' : IsTowerOverCMField F' := by
    obtain ⟨k₀, n₀, m₀, cm, tw⟩ := c.tc
    obtain ⟨m₁, tw₁⟩ := hT.2.1 c.F F' inferInstance sol
    exact ⟨k₀, n₀, m₀ + m₁, cm, (hT.1 m₀ k₀ c.F tw).2.2.2.1 m₁ F' tw₁⟩
  have sM := hT.2.2.2.1 c.F c.M F' inferInstance hF c.sol
  let c₀ : Cfg := {
    F := F', M := c.M ⊔ F', F₁ := F' ⊔ c.F₁, nF := inferInstance, nM := nM, n₁ := nF₁, p := c.p, s := t', σ := τ',
    η := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hF c.η, C := C', pp := c.pp, tc := tc', sol := sM.1, le := sup_le le_sup_right (c.le.trans le_sup_left) }
  let c' : Kf := {
    toCfg := c₀, K := c.K ⊔ F', K₁ := (c.K ⊔ F') ⊔ (F' ⊔ c.F₁), nK := nK, nK₁ := nK₁, h := lK,
    hM := sup_le_sup_right c.hM _, e := rfl, t := t'', τ := τ'', ts := ts, D := D' }
  refine ⟨c', ⟨hF, le_sup_left, rfl, rfl, rfl, sol, gL, lL, dis⟩, rfl, rfl, rfl, sM.2⟩
end SolubleTowers.N.SystemRestriction
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.SystemRestriction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem res_split {F F' : Fld} [NumberField F] [NumberField F'] (hF : F ≤ F') {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (hW : WW F Q ≤ Gal F') (Θ : PrimeIndexedFunctionSystem) : CharacterSystemRestriction F' Θ Q = CharacterSystemRestriction F Θ Q := by
  have e : WW F' Q = WW F Q := by
    rw [weilGroup_eq_inf_gal hF]
    exact inf_eq_left.2 hW
  simp only [CharacterSystemRestriction]
  rw [e]
theorem sXi (H : Hy) (c : Kf) (χ : Hecke c.K) {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (f : HasFiniteLevel₅ ψ) (art : AutomorphicRepresentationsGL.IsArt ψ μ) :
    ∃ m, IsCharacterSystem c.K m (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) ∧ IsCharacterSystem c.F (m * c.F.relfinrank c.K) (IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ)) := by
  have s₀ : IsCharacterSystem c.K (rank (twI μ (CMBaseChange.heckeCharIsobaric χ))) (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) := by
    have := sy H (twI μ (CMBaseChange.heckeCharIsobaric χ))
    rwa [wS_twI_eq_mul_hq H, wS_one1_eq_hq H, ← charSystem_eq_heckeSystem_of_artin H.Art f art] at this
  exact ⟨_, s₀, ((H.S c.F c.K c.h _ 0 _ 0).1 s₀).1⟩
theorem lev_up (H : Hy) {c c' : Kf} {L : Fld} (R : Rel c c' L) (χ : Hecke c.K) {N N' : Fld} {P : Ideal Zb} (hP : P.IsMaximal)
    (fN' : FiniteDimensional ℚ N') (lN : Gal N' ≤ Gal N) (lK : c'.K₁ ≤ N')
    (lev : LevAt c.F N (LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)) P) :
    LevAt c'.F N' (LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c'.D.le (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm R.lK χ))) P := by
  rw [hq2 H χ c.D.le R.lK c'.D.le R.lK₁]
  intro t ht u hu g
  have hQ : (t • P).IsMaximal := WeilDeligneTheory.A.max_smul hP t
  have uW : u ∈ WW c'.K₁ (t • P) := localInertiaGroup_le_weilGroup ⟨hu.1, CharactersWithLocalConditions.Gal_anti lK hu.2⟩
  by_cases hg : g ∈ WW c'.K₁ (t • P)
  · have hgu : g * u ∈ WW c'.K₁ (t • P) := mul_mem hg uW
    have := lev t (CharactersWithLocalConditions.Gal_anti R.hF ht) u ⟨hu.1, lN hu.2⟩ g
    simpa [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg, hgu] using this
  · have hgu : g * u ∉ WW c'.K₁ (t • P) := fun q => hg (by simpa using mul_mem q (inv_mem uW))
    simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg, hgu]
theorem deep_up {c c' : Kf} {L : Fld} (R : Rel c c' L) {ψ : Gal c.K →* ℂˣ} {N N' : Fld} {P : Ideal Zb}
    (eN : N' = N ⊔ c'.F) (gN : GalOver c'.F N') (lK : c'.K ≤ N') (un : Ine P ⊓ Gal c.F ≤ Gal c'.F)
    (lF : c.F ≤ N) (dp : Deep c.F N ψ P) : Deep c'.F N' (rs R.lK ψ) P := by
  intro t ht t' ht' hn
  have hnK : t⁻¹ * t' ∉ Gal c.K := fun hk => hn (by
    rw [R.eK, Gal_sup]
    exact ⟨hk, (Gal c'.F).mul_mem ((Gal c'.F).inv_mem ht) ht'⟩)
  obtain ⟨u, hu, ne⟩ := dp t (CharactersWithLocalConditions.Gal_anti R.hF ht) t' (CharactersWithLocalConditions.Gal_anti R.hF ht') hnK
  have uN : u ∈ Gal N' := by
    rw [eN, Gal_sup]
    exact ⟨hu.2, un ⟨hu.1, CharactersWithLocalConditions.Gal_anti lF hu.2⟩⟩
  refine ⟨u, ⟨hu.1, uN⟩, ?_⟩
  have cj : ∀ x ∈ Gal c'.F, x⁻¹ * u * x ∈ Gal c'.K := fun x hx => by
    have := gN.2 x⁻¹ ((Gal c'.F).inv_mem hx) u uN
    rw [inv_inv] at this
    exact CharactersWithLocalConditions.Gal_anti lK this
  rw [extendZero_restrict_eq_of_mem_gal _ _ (cj t ht), extendZero_restrict_eq_of_mem_gal _ _ (cj t' ht')]
  exact ne
variable {c : Kf}
theorem pair (H : Hy) (hCmp : Cmp) (hKap : Kap) (hRt : RtU) {n : ℕ} (hQ : ExactLiftsUpToDegree n)
    (Hc : ∀ c : Kf, c.F.relfinrank c.M ≤ n → c.DeepInductionsCuspidalDistinct ∧ c.FlatSystemDescent ∧ c.AIp) (hc : c.F.relfinrank c.M ≤ n)
    (χ : Hecke c.K) (g0 : G0 c.p χ) {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (f : HasFiniteLevel₅ ψ) (art : AutomorphicRepresentationsGL.IsArt ψ μ) (y : Isob c.F)
    (dy : c.IsInductionDescent (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) y) {N : Fld} {Pu : Ideal Zb} (hPu : Pu.IsMaximal)
    (lv : Lvl c.F c.M N) (lev : LevAt c.F N (LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)) Pu) (dp : Deep c.F N ψ Pu)
    (S₀ : Finset (AutomorphicTensorProduct.Pl c.F)) (h₁ : ∀ w : AutomorphicTensorProduct.Pl c.K, ¬ χ.Unr w → und c.h w ∈ S₀) (h₂ : (PolarisedDeformation.pt c.F Pu hPu).v ∈ S₀)
    {P P₀ : Ideal Zb} (hP : P.IsMaximal) (hP₀ : P₀.IsMaximal) (n₁ : (PolarisedDeformation.pt c.F P hP).v ∉ S₀) (n₀ : (PolarisedDeformation.pt c.F P₀ hP₀).v ∉ S₀) :
    ∃ j : ℕ, wS y P = (IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) * LocalLanglandsCorrespondence.hq (c.η.pow j)) P ∧
      wS y P₀ = (IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) * LocalLanglandsCorrespondence.hq (c.η.pow j)) P₀ := by
  have nN : NumberField N := { to_finiteDimensional := lv.1 }
  have fX : Finite (Gal c.F ⧸ (Gal c.K).subgroupOf (Gal c.F)) := by
    have := WeilDeligneTheory.gal_fi (N := c.K) inferInstance
    exact Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨ζ, z1, z2⟩ := SolubleTowers.PointCocycles.prim_root c.pp (Nat.card (Gal c.F ⧸ (Gal c.K).subgroupOf (Gal c.F)))
  let z : AutomorphicTensorProduct.Pl c.F → ℂˣ := fun v => if v ∈ S₀ then ζ else 1
  have zf : ∀ v ∈ S₀ ∪ {(PolarisedDeformation.pt c.F P hP).v, (PolarisedDeformation.pt c.F P₀ hP₀).v}, IsOfFinOrder (z v) := fun v _ => by
    by_cases h : v ∈ S₀
    · simp only [z, if_pos h]; exact isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos c.pp.pos _, z1⟩
    · simp [z, if_neg h]
  have leN : c.K₁ ≤ N := (c.e ▸ sup_le c.hM c.le : c.K₁ ≤ c.M).trans lv.2.2
  obtain ⟨F', κ, sol', ker, dis, val⟩ := hKap c.F N _ z lv.1 lv.2.1 zf
  have nF' : NumberField F' := { to_finiteDimensional := sol'.2.1 }
  obtain ⟨c', R, eF, ep, eM, hr⟩ := exKf hCmp H.T c sol'.1 sol' lv.2.1 leN dis
  subst eF
  obtain ⟨des', fds', aip'⟩ := Hc c' (hr.trans hc)
  have tcK : IsTotallyComplex c.K := SolubleTowers.PointCocycles.isTotallyComplex_mono c.h ((H.T.2.2.2.2.2.1 c.F).2.2 c.tc)
  have val' : ∀ Q hQ, (PolarisedDeformation.pt c.F Q hQ).v ∈ S₀ → ∀ g : Gal c.F, (g : G) ∈ WW c.F Q → κ g = ζ ^ (-deg c.F Q g) := fun Q hQ m g hg => by
    rw [val Q hQ (Finset.mem_union_left _ m) g hg]
    have t : z (PolarisedDeformation.pt c.F Q hQ).v = ζ := if_pos m
    rw [t]
  obtain ⟨φ, uφ, hφ₀⟩ := hRt c.K c'.K R.lK c.p χ c.pp g0 tcK fun Q hQ => by
    by_cases hu : χ.Unr (PolarisedDeformation.pt c.K Q hQ).v
    · exact Or.inl hu
    · right
      have m : (PolarisedDeformation.pt c.F Q hQ).v ∈ S₀ := by
        have := h₁ _ hu
        rwa [SolubleTowers.PointCocycles.under_pointPlace c.h Q hQ] at this
      obtain ⟨u, rfl⟩ := (H.M c.F).1 Q hQ
      obtain ⟨e, e0, ea, ex⟩ := SolubleTowers.PointCocycles.pow_fix u.g (QuotientGroup.mk 1 : Gal c.F ⧸ (Gal c.K).subgroupOf (Gal c.F))
      have hgK : (u.g : G) ^ e ∈ Gal c.K := by
        have t : (QuotientGroup.mk (u.g ^ e * 1) : Gal c.F ⧸ (Gal c.K).subgroupOf (Gal c.F)) = QuotientGroup.mk 1 := ex
        have := QuotientGroup.eq.1 t
        have t2 : ((u.g ^ e * 1)⁻¹ * 1 : Gal c.F) = (u.g ^ e)⁻¹ := by group
        rw [t2, Subgroup.mem_subgroupOf] at this
        simpa using this
      have := SolubleTowers.PointCocycles.dec_idx c.h κ ker u.P hQ c.pp ζ z1 (val' _ hQ m) u.g u.mem u.dg (z2 e e0 ea) hgK
      rwa [← R.eK] at this
  have hφ : φ.pow c'.p = LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm R.lK χ := Hecke.ext' fun a => by
    rw [ep]
    have := congrArg Units.val (hφ₀ a)
    simpa [Hecke.pow] using this
  have un : Ine Pu ⊓ Gal c.F ≤ Gal c'.F := fun u hu => by
    have m : u ∈ WW c.F Pu := by
      have := hPu
      exact localInertiaGroup_le_weilGroup hu
    have d0 : deg c.F Pu u = 0 := SolubleTowers.FrobeniusMatching.deg_eq_zero_of_mem_inertia Pu hPu hu
    have := val' Pu hPu h₂ ⟨u, hu.2⟩ m
    rw [d0] at this
    exact (ker ⟨u, hu.2⟩).2 (by simpa using this)
  have nN' : NumberField (N ⊔ c'.F : Fld) := { to_finiteDimensional := inferInstance }
  have lv' : Lvl c'.F c'.M (N ⊔ c'.F) := ⟨inferInstance, SolubleTowers.Up.gal_sup R.hF lv.2.1, eM ▸ sup_le_sup_right lv.2.2 _⟩
  have lK₁' : c'.K₁ ≤ N ⊔ c'.F := (c'.e ▸ sup_le c'.hM c'.le : c'.K₁ ≤ c'.M).trans lv'.2.2
  have lev' := lev_up H R χ hPu (inferInstance) (CharactersWithLocalConditions.Gal_anti le_sup_left) lK₁' lev
  have dp' := deep_up R rfl lv'.2.1 (c'.D.le.trans lK₁') un (lv.2.1.1) dp
  obtain ⟨j, ej⟩ := core H hQ hc R χ g0.1 f art y dy φ uφ hφ des' fds' aip' hPu lv' lev' dp'
  obtain ⟨m, -, sΞ⟩ := sXi H c χ f art
  have fin : ∀ Q (hQ : Q.IsMaximal), (PolarisedDeformation.pt c.F Q hQ).v ∈ S₀ ∪ {(PolarisedDeformation.pt c.F P hP).v, (PolarisedDeformation.pt c.F P₀ hP₀).v} →
      (PolarisedDeformation.pt c.F Q hQ).v ∉ S₀ → wS y Q = (IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) * LocalLanglandsCorrespondence.hq (c.η.pow j)) Q := fun Q hQ m₁ m₂ => by
    have hW : WW c.F Q ≤ Gal c'.F := fun g hg => by
      have gF : g ∈ Gal c.F := (weilGroup_le_loc.trans loc_le) hg
      refine (ker ⟨g, gF⟩).2 ?_
      rw [val Q hQ m₁ ⟨g, gF⟩ hg]
      have t : z (PolarisedDeformation.pt c.F Q hQ).v = 1 := if_neg m₂
      rw [t, one_zpow]
    have e := congrFun ej Q
    have e2 : CharacterSystemRestriction c'.F (IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ)) Q * CharacterSystemRestriction c'.F (LocalLanglandsCorrespondence.hq (c.η.pow j)) Q = _ := (Pi.mul_apply _ _ _).symm.trans e.symm
    rw [res_split R.hF hQ hW, res_split R.hF hQ hW, res_split R.hF hQ hW, res_self (sy H y), res_self sΞ] at e2
    have sJ := sy H (CMBaseChange.heckeCharIsobaric (c.η.pow j))
    rw [wS_one1_eq_hq H] at sJ
    rw [res_self sJ] at e2
    exact e2.symm
  exact ⟨j, fin P hP (by simp) n₁, fin P₀ hP₀ (by simp) n₀⟩
end SolubleTowers.N.SystemRestriction
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.SystemRestriction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem heckeSystem_pow_add {K : Fld} [NumberField K] (η : Hecke K) (a b : ℕ) :
    LocalLanglandsCorrespondence.hq (η.pow ((a + b : ℕ) : ℤ)) = LocalLanglandsCorrespondence.hq (η.pow a) * LocalLanglandsCorrespondence.hq (η.pow b) := by
  rw [← heckeSystem_mul_eq]
  congr 1
  exact Hecke.ext' fun x => by simp [Hecke.pow, Hecke.mul, zpow_add]
theorem pow_p (c : Kf) (m : ℕ) : c.η.pow ((c.p * m : ℕ) : ℤ) = Hecke.one c.F := Hecke.ext' fun x => by
  have e := BaseChangeAndInduction.Ar.eta_pow c.C c.pp x
  have : c.η.χ x ^ (c.p * m) = 1 := by rw [pow_mul, e, one_pow]
  show (((c.η.χ ^ ((c.p * m : ℕ) : ℤ)) x : ℂˣ) : ℂ) = ((1 : ℂˣ) : ℂ)
  have e2 : (c.η.χ ^ ((c.p * m : ℕ) : ℤ)) x = c.η.χ x ^ ((c.p * m : ℕ) : ℤ) := rfl
  rw [e2, zpow_natCast, this]
theorem alg {W : G → ℂ} {E : ℕ → G → ℂ} {p : ℕ} (pp : p.Prime) (hadd : ∀ a b, E (a + b) = E a * E b)
    (hp : ∀ m, W * E (p * m) = W) {i : ℕ} (hi : W * E i = W) (ni : ¬ p ∣ i) : W * E 1 = W := by
  have rep : ∀ m, W * E (i * m) = W := fun m => by
    induction m with
    | zero => simpa using hp 0
    | succ m ih => rw [Nat.mul_succ, hadd, ← mul_assoc, ih, hi]
  have cop : Nat.Coprime i p := ((Nat.Prime.coprime_iff_not_dvd pp).2 ni).symm
  obtain ⟨m, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop pp.one_lt
  have e : i * m = 1 + p * (i * m / p) := by
    have := (Nat.mod_add_div (i * m) p).symm
    rwa [hm.2] at this
  have r := rep m
  rw [e, hadd, mul_comm (E 1), ← mul_assoc, hp] at r
  exact r
variable {c : Kf}
theorem tw_ne (H : Hy) {a : CF c.K₁}
    (two : ∀ a' ∈ ({a} : Isob c.K₁), ∀ b ∈ ({a} : Isob c.K₁), ∀ A B : Isob c.F₁, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B →
      IsWeakAutomorphicInduction c.h₁ {a'} A → IsWeakAutomorphicInduction c.h₁ {b} B → ipI A B = if a' = b then 1 else 0) {y : Isob c.F} (dy : c.IsInductionDescent {a} y)
    (card : y.card = 1) : twI (c.η.pow (1 : ℕ)) y ≠ y := by
  intro e
  obtain ⟨uy, Y, uY, bY, wY⟩ := dy
  have i1 := two a (Multiset.mem_singleton_self _) a (Multiset.mem_singleton_self _) Y Y uY uY wY wY
  rw [if_pos rfl] at i1
  have i2 := ((H.I.p1 c.F c.F₁ c.p c.s c.σ _ c.C c.pp y y Y Y uy uy uY uY).1 bY).2.2.1 bY
  have uη : ∀ j : ℕ, UH (c.η.pow j) := fun j => (Hecke.unitary_iff _).1 (BaseChangeAndInduction.Ar.unitary_cyclicChar_pow c.C c.pp j)
  have s1 : wS y * LocalLanglandsCorrespondence.hq (c.η.pow (1 : ℕ)) = wS y := by rw [← wS_twI_eq_mul_hq H, e]
  have st : ∀ j : ℕ, wS y * LocalLanglandsCorrespondence.hq (c.η.pow j) = wS y := fun j => by
    induction j with
    | zero =>
      have : c.η.pow ((0 : ℕ) : ℤ) = Hecke.one c.F := Hecke.ext' fun x => by simp [Hecke.pow, Hecke.one]
      rw [this, mul_hq_one_of_isCharacterSystem (sy H y)]
    | succ j ih => rw [heckeSystem_pow_add, ← mul_assoc, ih, s1]
  have tw : ∀ j : ℕ, twI (c.η.pow j) y = y := fun j =>
    uq H.I H.Z H.E H.M (AutomorphicTensorProduct.Ar.unit_tw (uη j) uy) uy ∅ fun P hP _ => by rw [wS_twI_eq_mul_hq H, st]
  rw [twistOrbitSum, Finset.sum_congr rfl fun j _ => tw j, Finset.sum_const, Finset.card_range] at i2
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 card
  have : ipI ({π} : Isob c.F) (c.p • {π}) = c.p := by simp [ipI, Multiset.count_nsmul]
  rw [this, i1] at i2
  exact c.pp.one_lt.ne i2
theorem descent_twist_of_ind_heckeSystem (H : Hy) {χ : Hecke c.K} (uχ : UH χ) {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (f : HasFiniteLevel₅ ψ) (art : AutomorphicRepresentationsGL.IsArt ψ μ) {y : Isob c.F}
    (uy : AutomorphicTensorProduct.Unit y) (ey : wS y = IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ)) :
    c.IsInductionDescent (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) y := by
  obtain ⟨Y, uY, bY, xY⟩ := exists_exact_baseChange_prime_cyclic H c.C c.pp c.tc uy
  obtain ⟨m, s₀, -⟩ := sXi H c χ f art
  have E := ((H.S c.F c.K c.h _ 0 _ 0).1 s₀).2.2.2.2 c.F₁ (SolubleTowers.SolubleArtinAutomorphy.gal_of c.C) (dec c)
  rw [← c.e] at E
  have uμ : UH μ := by
    obtain ⟨-, -, -, -, -, -, -, -, c9, -, -, -⟩ := H.A c.K 0 0 0 0 (SolubleTowers.Up.mt0 c.K)
    exact (c9 ψ μ f art).1
  have uS₂ : AutomorphicTensorProduct.Unit (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) :=
    AutomorphicTensorProduct.Ar.unit_tw (BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm c.D.le uμ) (unitary_isobaric_of_unitaryHecke (BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm c.D.le uχ))
  refine ⟨uy, Y, uY, bY, (H.X c.F₁ c.K₁ c.h₁ Y _).1 uS₂ ⟨uY, ?_⟩⟩
  rw [xY, ey, E, wS_twI_eq_mul_hq H, wS_one1_eq_hq H, charSystem_eq_heckeSystem_of_artin H.Art f art, resSystem_mul_distrib, hqR c.D.le, hqR c.D.le]
theorem exists_deep_descent_weilSystem_eq_ind (H : Hy) (hCmp : Cmp) (hKap : Kap) (hRt : RtU) (hXV : VirtualRealizationExact) {n : ℕ} (hQ : ExactLiftsUpToDegree n)
    (Hc : ∀ c : Kf, c.F.relfinrank c.M ≤ n → c.DeepInductionsCuspidalDistinct ∧ c.FlatSystemDescent ∧ c.AIp) (hc : c.F.relfinrank c.M ≤ n)
    (χ : Hecke c.K) (g0 : G0 c.p χ) {ψ : Gal c.K →* ℂˣ} {μ : Hecke c.K} (f : HasFiniteLevel₅ ψ) (art : AutomorphicRepresentationsGL.IsArt ψ μ)
    {N : Fld} {Pu : Ideal Zb} (hPu : Pu.IsMaximal)
    (lv : Lvl c.F c.M N) (lev : LevAt c.F N (LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)) Pu) (dp : Deep c.F N ψ Pu) :
    ∃ y, c.IsInductionDescent (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) y ∧ wS y = IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) := by
  have I := H.I
  have uχ := g0.1
  have uS₁ := unitary_isobaric_of_unitaryHecke (BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm c.D.le uχ)
  have wb : WBC c.D.le (CMBaseChange.heckeCharIsobaric χ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)) :=
    (H.X c.K c.K₁ c.D.le _ _).2.1 (unitary_isobaric_of_unitaryHecke uχ) ⟨uS₁, by rw [wS_one1_eq_hq H, wS_one1_eq_hq H, hqR c.D.le]⟩
  have inv : c.Inv (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)) :=
    ⟨uS₁, ((I.p1 c.K c.K₁ c.p c.t c.τ _ c.D c.pp _ _ _ _ (unitary_isobaric_of_unitaryHecke uχ) (unitary_isobaric_of_unitaryHecke uχ) uS₁ uS₁).1 wb).1⟩
  have lev' : LevAt c.F N (wS (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) Pu := by rw [wS_one1_eq_hq H]; exact lev
  obtain ⟨⟨y, dy⟩, two, three⟩ := (Hc c hc).1 _ Pu N ψ _ inv hPu lv f lev' dp ⟨μ, art, rfl⟩
  have cd := (three (by simp [CMBaseChange.heckeCharIsobaric]) y y dy dy).1
  have ne := tw_ne H two dy cd
  have uy := dy.1
  have uη : ∀ j : ℕ, UH (c.η.pow j) := fun j => (Hecke.unitary_iff _).1 (BaseChangeAndInduction.Ar.unitary_cyclicChar_pow c.C c.pp j)
  have ram : {w : AutomorphicTensorProduct.Pl c.K | ¬ χ.Unr w}.Finite := Filter.eventually_cofinite.1 (unr_ev I χ)
  let S₀ : Finset (AutomorphicTensorProduct.Pl c.F) := ram.toFinset.image (und c.h) ∪ {(PolarisedDeformation.pt c.F Pu hPu).v}
  have h₁ : ∀ w : AutomorphicTensorProduct.Pl c.K, ¬ χ.Unr w → und c.h w ∈ S₀ := fun w hw =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (ram.mem_toFinset.2 hw))
  have h₂ : (PolarisedDeformation.pt c.F Pu hPu).v ∈ S₀ := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have exP : ∃ P₀, ∃ hP₀ : P₀.IsMaximal, (PolarisedDeformation.pt c.F P₀ hP₀).v ∉ S₀ ∧ wS y P₀ ≠ wS (twI (c.η.pow (1 : ℕ)) y) P₀ := by
    by_contra q
    push Not at q
    exact ne (uq I H.Z H.E H.M (AutomorphicTensorProduct.Ar.unit_tw (uη 1) uy) uy S₀ fun P hP h => (q P hP h).symm)
  obtain ⟨P₀, hP₀, n₀, dn⟩ := exP
  obtain ⟨j₀, a₀, -⟩ := pair H hCmp hKap hRt hQ Hc hc χ g0 f art y dy hPu lv lev dp S₀ h₁ h₂ hP₀ hP₀ n₀ n₀
  obtain ⟨m, -, sΞ⟩ := sXi H c χ f art
  have hp : ∀ l, wS y P₀ * LocalLanglandsCorrespondence.hq (c.η.pow ((c.p * l : ℕ) : ℤ)) P₀ = wS y P₀ := fun l => by
    rw [pow_p]
    exact congrFun (mul_hq_one_of_isCharacterSystem (sy H y)) P₀
  have key : ∀ P hP, (PolarisedDeformation.pt c.F P hP).v ∉ S₀ →
      wS y P * LocalLanglandsCorrespondence.hq (c.η.pow (((c.p - 1) * j₀ : ℕ) : ℤ)) P = IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) P := fun P hP nv => by
    obtain ⟨j, a, b⟩ := pair H hCmp hKap hRt hQ Hc hc χ g0 f art y dy hPu lv lev dp S₀ h₁ h₂ hP hP₀ nv n₀
    have eP : j₀ + (c.p - 1) * j₀ = c.p * j₀ := by
      have := c.pp.one_lt
      obtain ⟨q, hq⟩ : ∃ q, c.p = q + 1 := ⟨c.p - 1, by omega⟩
      rw [hq]; simp; ring
    have dv : c.p ∣ j + (c.p - 1) * j₀ := by
      by_contra nd
      refine dn ?_
      have hi : wS y P₀ * LocalLanglandsCorrespondence.hq (c.η.pow ((j + (c.p - 1) * j₀ : ℕ) : ℤ)) P₀ = wS y P₀ := by
        have e1 := congrFun (heckeSystem_pow_add c.η j ((c.p - 1) * j₀)) P₀
        have e2 := congrFun (heckeSystem_pow_add c.η j₀ ((c.p - 1) * j₀)) P₀
        rw [eP] at e2
        simp only [Pi.mul_apply] at a₀ b e1 e2
        rw [e1]
        nth_rw 1 [a₀]
        calc _ = (IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) P₀ * LocalLanglandsCorrespondence.hq (c.η.pow j) P₀) *
              (LocalLanglandsCorrespondence.hq (c.η.pow j₀) P₀ * LocalLanglandsCorrespondence.hq (c.η.pow (((c.p - 1) * j₀ : ℕ) : ℤ)) P₀) := by ring
          _ = _ := by rw [← e2, ← b, hp]
      have := alg (E := fun k => LocalLanglandsCorrespondence.hq (c.η.pow (k : ℤ)) P₀) c.pp (fun a b => congrFun (heckeSystem_pow_add c.η a b) P₀) hp hi nd
      rw [wS_twI_eq_mul_hq H]
      exact this.symm
    obtain ⟨l, hl⟩ := dv
    have e1 := congrFun (heckeSystem_pow_add c.η j ((c.p - 1) * j₀)) P
    rw [hl, pow_p] at e1
    simp only [Pi.mul_apply] at a e1
    rw [a, mul_assoc, ← e1]
    exact congrFun (mul_hq_one_of_isCharacterSystem sΞ) P
  have uy₀ : AutomorphicTensorProduct.Unit (twI (c.η.pow (((c.p - 1) * j₀ : ℕ) : ℤ)) y) := AutomorphicTensorProduct.Ar.unit_tw (uη _) uy
  have key₀ : ∀ P hP, (PolarisedDeformation.pt c.F P hP).v ∉ S₀ → wS (twI (c.η.pow (((c.p - 1) * j₀ : ℕ) : ℤ)) y) P =
      IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) P := fun P hP nv => by rw [wS_twI_eq_mul_hq H]; exact key P hP nv
  have uμ : UH μ := by
    obtain ⟨-, -, -, -, -, -, -, -, c9, -, -, -⟩ := H.A c.K 0 0 0 0 (SolubleTowers.Up.mt0 c.K)
    exact (c9 ψ μ f art).1
  let hc₀ : LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver c.F := { K := c.K, nf := inferInstance, le := c.h, χ := χ.mul μ, u := fun a => by simp [Hecke.mul, uχ a, uμ a] }
  have eRR : ∀ P, LocalLanglandsCorrespondence.RR {hc₀} P = IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) P := fun P => by
    have e : LocalLanglandsCorrespondence.RR {hc₀} P = hc₀.R P := by simp [LocalLanglandsCorrespondence.RR]
    rw [e, charSystem_eq_heckeSystem_of_artin H.Art f art, ← heckeSystem_mul_eq]
    rfl
  have sp := AutomorphicTensorProduct.sph_ev I (twI (c.η.pow (((c.p - 1) * j₀ : ℕ) : ℤ)) y)
  have fs := Filter.eventually_cofinite.1 sp
  obtain ⟨B, hB⟩ := (H.M c.F).2.2.1 (S₀ ∪ fs.toFinset)
  have real : LocalLanglandsCorrespondence.Real (twI (c.η.pow (((c.p - 1) * j₀ : ℕ) : ℤ)) y) (fun P => LocalLanglandsCorrespondence.RR {hc₀} P - LocalLanglandsCorrespondence.RR (0 : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver c.F)) P) := by
    refine ⟨uy₀, B, fun P hP o g hg => ?_⟩
    have nv := hB P hP o
    have n1 : (PolarisedDeformation.pt c.F P hP).v ∉ S₀ := fun q => nv (Finset.mem_union_left _ q)
    have n2 : SphI (twI (c.η.pow (((c.p - 1) * j₀ : ℕ) : ℤ)) y) (PolarisedDeformation.pt c.F P hP).v := by
      by_contra q
      exact nv (Finset.mem_union_right _ (fs.mem_toFinset.2 q))
    have e0 : LocalLanglandsCorrespondence.RR (0 : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver c.F)) P = 0 := by simp [LocalLanglandsCorrespondence.RR]
    show (LocalLanglandsCorrespondence.RR {hc₀} P - LocalLanglandsCorrespondence.RR (0 : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver c.F)) P) g = _
    rw [e0, sub_zero, eRR, ← key₀ P hP n1]
    exact weilSystem_eq_satake_sum_of_spherical I H.Z _ P hP n2 g hg
  have xv := hXV c.F _ {hc₀} 0 c.tc real
  have ey₀ : wS (twI (c.η.pow (((c.p - 1) * j₀ : ℕ) : ℤ)) y) = IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) := by
    funext P
    by_cases hP : P.IsMaximal
    · have := xv P hP
      have e0 : LocalLanglandsCorrespondence.RR (0 : Multiset (LocalLanglandsCorrespondence.UnitaryHeckeCharacterOver c.F)) P = 0 := by simp [LocalLanglandsCorrespondence.RR]
      rw [e0, add_zero, eRR] at this
      exact this
    · rw [(sy H _).2.1 P hP, sΞ.2.1 P hP]
  exact ⟨_, descent_twist_of_ind_heckeSystem H uχ f art uy₀ ey₀, ey₀⟩
end SolubleTowers.N.SystemRestriction
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.SystemRestriction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section
variable {F K : Fld} [NumberField F] [NumberField K]
theorem exists_level_on_finset (H : Hy) (h : F ≤ K) {Θ : PrimeIndexedFunctionSystem} {m : ℕ} (s : IsCharacterSystem K m Θ) {P₁ : Ideal Zb} (h₁ : P₁.IsMaximal) (T : Finset (Ideal Zb)) :
    (∀ P ∈ T, P.IsMaximal) → ∀ N₀ : Fld, FiniteDimensional ℚ N₀ → ∃ N, Lvl F K N ∧ N₀ ≤ N ∧ ∀ P ∈ T, LevAt F N Θ P := by
  have cl := ((H.S F K h _ 0 _ 0).1 s).2.2.2.1
  induction T using Finset.induction_on with
  | empty =>
    intro _ N₀ f₀
    obtain ⟨N, l, le, -⟩ := cl P₁ h₁ N₀ f₀
    exact ⟨N, l, le, by simp⟩
  | insert a T _ ih =>
    intro hT N₀ f₀
    obtain ⟨N₁, l₁, le₁, v₁⟩ := ih (fun P m => hT P (Finset.mem_insert_of_mem m)) N₀ f₀
    obtain ⟨N, l, le, v⟩ := cl a (hT a (Finset.mem_insert_self _ _)) N₁ l₁.1
    refine ⟨N, l, le₁.trans le, fun P m => ?_⟩
    rcases Finset.mem_insert.1 m with rfl | m
    · exact v
    · exact lev_mono le (v₁ P m)
theorem cS_mul (ψ ψ' : Gal K →* ℂˣ) : cS K (ψ * ψ') = cS K ψ * cS K ψ' := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · have hk : g ∈ Gal K := (weilGroup_le_loc.trans loc_le) hg
      simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg, hk]
    · simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg]
  · simp [cS, hP]
theorem mul_cS_one {Θ : PrimeIndexedFunctionSystem} {m : ℕ} (s : IsCharacterSystem K m Θ) : Θ * cS K 1 = Θ := by
  funext P g
  by_cases hP : P.IsMaximal
  · by_cases hg : g ∈ WW K P
    · have hk : g ∈ Gal K := (weilGroup_le_loc.trans loc_le) hg
      simp [cS, hP, restrictConjCharacter, subgroupExtendByZero₃, hg, hk]
    · have := ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt K P hP) m 0 (Θ P) 0).1 (s.1 P hP)).2.1 g hg
      simp [this]
  · simp [s.2.1 P hP]
theorem hasFiniteLevel_galChar_mul {ψ ψ' : Gal K →* ℂˣ} (f : HasFiniteLevel₅ ψ) (f' : HasFiniteLevel₅ ψ') : HasFiniteLevel₅ (ψ * ψ') := by
  obtain ⟨N, hN, e⟩ := f
  obtain ⟨N', hN', e'⟩ := f'
  refine ⟨N ⊔ N', inferInstance, fun g hg => ?_⟩
  rw [Gal_sup] at hg
  simp [e g hg.1, e' g hg.2]
theorem deep_mul {ψ ψ₀ : Gal K →* ℂˣ} {N : Fld} {P : Ideal Zb} (l : Lvl F K N) (e : ∀ g : Gal K, (g : G) ∈ Gal N → ψ g = 1)
    (dp : Deep F N ψ₀ P) : Deep F N (ψ * ψ₀) P := by
  intro t ht t' ht' hn
  obtain ⟨u, hu, ne⟩ := dp t ht t' ht' hn
  refine ⟨u, hu, ?_⟩
  have cj : ∀ x ∈ Gal F, subgroupExtendByZero₃ (fun g : Gal K => (((ψ * ψ₀) g : ℂˣ) : ℂ)) (x⁻¹ * u * x) =
      subgroupExtendByZero₃ (fun g : Gal K => ((ψ₀ g : ℂˣ) : ℂ)) (x⁻¹ * u * x) := fun x hx => by
    have m := l.2.1.2 x⁻¹ ((Gal F).inv_mem hx) u hu.2
    rw [inv_inv] at m
    have mK := CharactersWithLocalConditions.Gal_anti l.2.2 m
    rw [subgroupExtendByZero_of_mem₂ _ mK, subgroupExtendByZero_of_mem₂ _ mK]
    simp [e ⟨_, mK⟩ m]
  rw [cj t ht, cj t' ht']
  exact ne
theorem invariantPart_unique (H : Hy) {N : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (l : Lvl F K N) {y y' : Isob F} {a b : G → ℂ}
    (ia : InvPart N P (wS y P * wS y' P) a) (ib : InvPart N P (wS y P * wS y' P) b) : a = b := by
  have cl := fun {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (s : IsCharacterSystem F m Θ) => ((H.S F F le_rfl _ 0 _ 0).1 s).2.2.2.1 P hP
  obtain ⟨N₁, l₁, le₁, v₁⟩ := cl (sy H y) N l.1
  obtain ⟨N', l', le', v'⟩ := cl (sy H y') N₁ l₁.1
  have v₁' := lev_mono le' v₁
  have gN : GalOver N N' := ⟨le₁.trans le', fun g hg x hx => l'.2.1.2 g (CharactersWithLocalConditions.Gal_anti l.2.1.1 hg) x hx⟩
  have inv : ∀ u ∈ Ine P ⊓ Gal N', ∀ g, (wS y P * wS y' P) (g * u) = (wS y P * wS y' P) g := fun u hu g => by
    have a₁ := v₁' 1 (one_mem _) u (by simpa using hu) g
    have a₂ := v' 1 (one_mem _) u (by simpa using hu) g
    simp only [one_smul] at a₁ a₂
    simp [a₁, a₂]
  have ea := ia N' l'.1 gN inv
  have eb := ib N' l'.1 gN inv
  have fi := WeilDeligneTheory.gal_fi l'.1
  have r0 : (Ine P ⊓ Gal N').relIndex (Ine P ⊓ Gal N) ≠ 0 := by
    have e : Ine P ⊓ Gal N' = Gal N' ⊓ (Ine P ⊓ Gal N) := by
      exact le_antisymm (le_inf inf_le_right (le_inf inf_le_left (inf_le_right.trans (CharactersWithLocalConditions.Gal_anti (le₁.trans le')))))
        (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
    rw [e, Subgroup.inf_relIndex_right]
    show ((Gal N').subgroupOf (Ine P ⊓ Gal N)).index ≠ 0
    exact Subgroup.FiniteIndex.index_ne_zero
  funext g
  have := (ea g).trans (eb g).symm
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 r0) this
end
end SolubleTowers.N.SystemRestriction
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.N.SystemRestriction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {c : Kf}
theorem onT (H : Hy) (hCmp : Cmp) (hKap : Kap) (hRt : RtU) (hXV : VirtualRealizationExact) (hD : DeepEx) (hU : InvariantsOfInductionProduct) {n : ℕ} (hQ : ExactLiftsUpToDegree n)
    (Hc : ∀ c : Kf, c.F.relfinrank c.M ≤ n → c.DeepInductionsCuspidalDistinct ∧ c.Fin ∧ c.Diag ∧ c.FiniteOrderCharactersFlat ∧ c.FlatSystemDescent ∧ c.AIp) (hc : c.F.relfinrank c.M ≤ n)
    (χ : Hecke c.K) (g0 : G0 c.p χ) {ψ : Gal c.K →* ℂˣ} {μ e : Hecke c.K} (f : HasFiniteLevel₅ ψ) (art : AutomorphicRepresentationsGL.IsArt ψ μ)
    (ae : AutomorphicRepresentationsGL.IsArt (1 : Gal c.K →* ℂˣ) e) (fe : IsOfFinOrder e.χ) (T : Finset (Ideal Zb)) (hT : ∀ P ∈ T, P.IsMaximal) :
    ∃ Z, c.IsInductionDescent (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le e) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)))) Z ∧
      ∀ P ∈ T, wS Z P = IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) P := by
  have I := H.I
  have uχ := g0.1
  have fl1 : HasFiniteLevel₅ (1 : Gal c.K →* ℂˣ) := ⟨c.K, inferInstance, fun _ _ => rfl⟩
  obtain ⟨-, -, -, -, -, -, -, -, c9, -, -, -⟩ := H.A c.K 0 0 0 0 (SolubleTowers.Up.mt0 c.K)
  obtain ⟨-, -, -, -, -, -, -, -, c9', -, -, -⟩ := H.A c.K₁ 0 0 0 0 (SolubleTowers.Up.mt0 c.K₁)
  have uμ : UH μ := (c9 ψ μ f art).1
  have ue : UH e := (c9 1 e fl1 ae).1
  have nm := fun {ν : Hecke c.K} (u : UH ν) => BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm c.D.le u
  have uS₁ := unitary_isobaric_of_unitaryHecke (nm uχ)
  have wb : WBC c.D.le (CMBaseChange.heckeCharIsobaric χ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)) :=
    (H.X c.K c.K₁ c.D.le _ _).2.1 (unitary_isobaric_of_unitaryHecke uχ) ⟨uS₁, by rw [wS_one1_eq_hq H, wS_one1_eq_hq H, hqR c.D.le]⟩
  have uS : AutomorphicTensorProduct.Unit (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) := AutomorphicTensorProduct.Ar.unit_tw (nm uμ) uS₁
  have uA : AutomorphicTensorProduct.Unit (twI μ (CMBaseChange.heckeCharIsobaric χ)) := AutomorphicTensorProduct.Ar.unit_tw uμ (unitary_isobaric_of_unitaryHecke uχ)
  have wS' : WBC c.D.le (twI μ (CMBaseChange.heckeCharIsobaric χ)) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) :=
    ((I.wops c.K c.K₁ c.D.le _ 0 _ 0).2 wb).2.2.2.1 μ
  have invS : c.Inv (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) :=
    ⟨uS, ((I.p1 c.K c.K₁ c.p c.t c.τ _ c.D c.pp _ _ _ _ uA uA uS uS).1 wS').1⟩
  have uS' := unitary_isobaric_of_unitaryHecke (nm ue)
  have wb' : WBC c.D.le (CMBaseChange.heckeCharIsobaric e) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le e)) :=
    (H.X c.K c.K₁ c.D.le _ _).2.1 (unitary_isobaric_of_unitaryHecke ue) ⟨uS', by rw [wS_one1_eq_hq H, wS_one1_eq_hq H, hqR c.D.le]⟩
  have invS' : c.Inv (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le e)) :=
    ⟨uS', ((I.p1 c.K c.K₁ c.p c.t c.τ _ c.D c.pp _ _ _ _ (unitary_isobaric_of_unitaryHecke ue) (unitary_isobaric_of_unitaryHecke ue) uS' uS').1 wb').1⟩
  have artE := AutomorphicTensorProduct.isArt_res c.D.le (finiteLevel_contC fl1) ae
  have tp : CMBaseChange.IsTemperedAlmostEverywhere₃ (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le e)) := by
    have m := (c9' _ _ (finiteLevel_rs c.D.le fl1) artE).2.1
    exact ((H.A c.K₁ _ 0 _ 0 m).2.2.2.2.2.2.1) (SolubleTowers.Up.charFn_chr (finiteLevel_rs c.D.le fl1))
  obtain ⟨P₁, hP₁⟩ := Ideal.exists_maximal Zb
  have hT' : ∀ P ∈ insert P₁ T, P.IsMaximal := fun P m => by
    rcases Finset.mem_insert.1 m with rfl | m
    · exact hP₁
    · exact hT P m
  obtain ⟨Nψ, fNψ, eψ⟩ := f
  have f := (⟨Nψ, fNψ, eψ⟩ : HasFiniteLevel₅ ψ)
  have hFK₁ : c.F ≤ c.K₁ := c.h.trans c.D.le
  obtain ⟨N₁, l₁, le₁, v₁⟩ := exists_level_on_finset H hFK₁ (sy H (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)))) hP₁ _ hT' (c.M ⊔ Nψ) inferInstance
  obtain ⟨N₂, l₂, le₂, v₂⟩ := exists_level_on_finset H hFK₁ (sy H (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le e))) hP₁ _ hT' N₁ l₁.1
  obtain ⟨N₃, l₃, le₃, v₃⟩ := exists_level_on_finset H hFK₁ (sy H (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) hP₁ _ hT' N₂ l₂.1
  obtain ⟨m₁, s₁, -⟩ := sXi H c χ f art
  obtain ⟨N₄, l₄, le₄, v₄⟩ := exists_level_on_finset H c.h s₁ hP₁ _ hT' N₃ l₃.1
  have s₂ : IsCharacterSystem c.K (rank (CMBaseChange.heckeCharIsobaric e)) (LocalLanglandsCorrespondence.hq e) := by
    have := sy H (CMBaseChange.heckeCharIsobaric e)
    rwa [wS_one1_eq_hq H] at this
  obtain ⟨N, l, le₅, v₅⟩ := exists_level_on_finset H c.h s₂ hP₁ _ hT' N₄ l₄.1
  have a4 := fun {N' : Fld} {Θ : PrimeIndexedFunctionSystem} {P : Ideal Zb} (h : N' ≤ N₄) (w : LevAt c.F N' Θ P) => lev_mono (h.trans le₅) w
  have lM : Lvl c.F c.M N := ⟨l.1, l.2.1, le_sup_left.trans (le₁.trans (le₂.trans (le₃.trans (le₄.trans le₅))))⟩
  have eψN : ∀ g : Gal c.K, (g : G) ∈ Gal N → ψ g = 1 := fun g hg =>
    eψ g (CharactersWithLocalConditions.Gal_anti (le_sup_right.trans (le₁.trans (le₂.trans (le₃.trans (le₄.trans le₅))))) hg)
  obtain ⟨ψ₀, f₀, dp₀⟩ := hD c.F c.K c.h N _ l hT'
  obtain ⟨μ₀, art₀, -⟩ := (H.Art c.K).1 ψ₀ f₀
  obtain ⟨μ₁, isArtin_comp_norm, -⟩ := (H.Art c.K).1 (ψ * ψ₀) (hasFiniteLevel_galChar_mul f f₀)
  have f₂ : HasFiniteLevel₅ ψ₀⁻¹ := by
    obtain ⟨N₀, hN₀, e₀⟩ := f₀
    exact ⟨N₀, hN₀, fun g hg => by simp [e₀ g hg]⟩
  obtain ⟨μ₂, art₂, -⟩ := (H.Art c.K).1 ψ₀⁻¹ f₂
  have mP₁ : P₁ ∈ insert P₁ T := Finset.mem_insert_self _ _
  have dp := deep_mul l eψN (dp₀ P₁ mP₁)
  have lev : LevAt c.F N (LocalLanglandsCorrespondence.hq (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)) P₁ := by
    have := a4 le₄ (v₃ P₁ mP₁)
    rwa [wS_one1_eq_hq H] at this
  obtain ⟨y, dy, ey⟩ := exists_deep_descent_weilSystem_eq_ind H hCmp hKap hRt hXV hQ (fun c h => ⟨(Hc c h).1, (Hc c h).2.2.2.2.1, (Hc c h).2.2.2.2.2⟩) hc χ g0
    (hasFiniteLevel_galChar_mul f f₀) isArtin_comp_norm hP₁ lM lev dp
  have uμ₀ : UH μ₀ := (c9 ψ₀ μ₀ f₀ art₀).1
  have uμ₁ : UH μ₁ := (c9 _ μ₁ (hasFiniteLevel_galChar_mul f f₀) isArtin_comp_norm).1
  have eW : wS (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ₀) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)))) =
      wS (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ₁) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) := by
    rw [wS_twI_eq_mul_hq H, wS_twI_eq_mul_hq H, wS_twI_eq_mul_hq H, ← hqR c.D.le μ₁, ← charSystem_eq_heckeSystem_of_artin H.Art (hasFiniteLevel_galChar_mul f f₀) isArtin_comp_norm, cS_mul, charSystem_eq_heckeSystem_of_artin H.Art f art,
      charSystem_eq_heckeSystem_of_artin H.Art f₀ art₀, resSystem_mul_distrib, hqR c.D.le, hqR c.D.le, mul_assoc]
  have eS : twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ₀) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) =
      twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ₁) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)) :=
    uq I H.Z H.E H.M (AutomorphicTensorProduct.Ar.unit_tw (nm uμ₀) uS) (AutomorphicTensorProduct.Ar.unit_tw (nm uμ₁) uS₁) ∅ fun P hP _ => congrFun eW P
  have dyS : c.IsInductionDescent (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ₀) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)))) y := by
    rw [eS]; exact dy
  obtain ⟨-, -, diag, fl0, fds, -⟩ := Hc c hc
  have flE := fl0 e fe
  obtain ⟨y', uy', ey'⟩ := flE.2.2 ψ₀⁻¹ f₂
  have tw₂ : c.IsArtinTwist ψ₀⁻¹ (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le e)) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ₂) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le e))) := ⟨μ₂, art₂, rfl⟩
  have dy' := fds _ _ _ _ y' uS' flE f₂ tw₂ uy' ey'
  have xt : IsExactTensor (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le e))
      (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le e) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)))) :=
    ⟨AutomorphicTensorProduct.Ar.unit_tw (nm ue) uS, by rw [wS_twI_eq_mul_hq H, wS_one1_eq_hq H]⟩
  obtain ⟨Z, dZ, iZ⟩ := diag _ _ _ _ _ y y' (insert P₁ T) N ψ₀ invS invS' tp (Finset.insert_nonempty _ _) lM f₀
    (fun P m => ⟨hT' P m, dp₀ P m, lev_mono (le₂.trans (le₃.trans (le₄.trans le₅))) (v₁ P m),
      lev_mono (le₃.trans (le₄.trans le₅)) (v₂ P m)⟩) ⟨μ₀, art₀, rfl⟩ tw₂ dyS dy' xt
  refine ⟨Z, dZ, fun P m => ?_⟩
  have m' : P ∈ insert P₁ T := Finset.mem_insert_of_mem m
  have hP := hT P m
  have iU := hU c.F c.K c.h N ψ₀ P _ _ _ _ l f₀ hP (dp₀ P m') s₁ s₂ (lev_mono le₅ (v₄ P m')) (v₅ P m')
  have e1 : (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) * cS c.K ψ₀ = LocalLanglandsCorrespondence.hq χ * cS c.K (ψ * ψ₀) := by rw [cS_mul, mul_assoc]
  have e3 : (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) * LocalLanglandsCorrespondence.hq e = LocalLanglandsCorrespondence.hq χ * cS c.K ψ := by
    rw [← charSystem_eq_heckeSystem_of_artin H.Art fl1 ae]
    exact mul_cS_one s₁
  rw [e1, e3, ← ey, ← ey'] at iU
  exact invariantPart_unique H hP l (iZ P m') iU
theorem ai0 (H : Hy) (hCmp : Cmp) (hKap : Kap) (hRt : RtU) (hXV : VirtualRealizationExact) (hD : DeepEx) (hU : InvariantsOfInductionProduct) {n : ℕ} (hQ : ExactLiftsUpToDegree n)
    (Hc : ∀ c : Kf, c.F.relfinrank c.M ≤ n → c.DeepInductionsCuspidalDistinct ∧ c.Fin ∧ c.Diag ∧ c.FiniteOrderCharactersFlat ∧ c.FlatSystemDescent ∧ c.AIp) (hc : c.F.relfinrank c.M ≤ n) : c.HeckeCharactersHaveInduction := by
  intro χ g0 ψ f
  have fl1 : HasFiniteLevel₅ (1 : Gal c.K →* ℂˣ) := ⟨c.K, inferInstance, fun _ _ => rfl⟩
  obtain ⟨μ, art, -⟩ := (H.Art c.K).1 ψ f
  obtain ⟨e, ae, fe⟩ := (H.Art c.K).1 1 fl1
  obtain ⟨-, fin, -⟩ := Hc c hc
  have fs := fin.1 (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le e) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ))))
  have ex : ∃ Z, c.IsInductionDescent (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le e) (twI (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le μ) (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm c.D.le χ)))) Z ∧
      ∀ P, P.IsMaximal → wS Z P = IndS c.F c.K (LocalLanglandsCorrespondence.hq χ * cS c.K ψ) P := by
    by_contra q
    push Not at q
    choose! Pf hm hn using q
    obtain ⟨Z, dZ, hZ⟩ := onT H hCmp hKap hRt hXV hD hU hQ Hc hc χ g0 f art ae fe (fs.toFinset.image Pf) fun P m => by
      obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.1 m
      exact hm Z (fs.mem_toFinset.1 hZ)
    exact hn Z dZ (hZ _ (Finset.mem_image_of_mem _ (fs.mem_toFinset.2 dZ)))
  obtain ⟨Z, dZ, hZ⟩ := ex
  refine ⟨Z, dZ.1, ?_⟩
  have e₁ : wS ({cf χ.cusp one_pos} : Isob c.K) = LocalLanglandsCorrespondence.hq χ := wS_one1_eq_hq H χ
  rw [e₁]
  obtain ⟨m, -, sΞ⟩ := sXi H c χ f art
  funext P
  by_cases hP : P.IsMaximal
  · exact hZ P hP
  · rw [(sy H Z).2.1 P hP, sΞ.2.1 P hP]
end SolubleTowers.N.SystemRestriction
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem g0' (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hS : SyA) (hXC : WeakCyclicLiftsExact₂) (hAC : CyclicInductionAndBaseChange) (hArt : ArtinReciprocityForCharacters) (hA : MtA) (hTw : TwF) (hE : Eig)
    (hM : MtE) (hCmp : Cmp) (hKap : Kap) (hRt : RtU) (hXV : VirtualRealizationExact) (hD : DeepEx) (hU : InvariantsOfInductionProduct) : G0' := fun n hQ Hc c hc =>
  SystemRestriction.ai0 ⟨I, Z, hW, hX, hS, hXC, hAC, hArt, hA, hTw, hE, hM⟩ hCmp hKap hRt hXV hD hU hQ Hc hc
theorem gRes (I : In) (hW : WsA) (hX : ExactLiftsAreWeakLifts) (hS : SyA) (hD : DeepEx) (hC : CliffU) (hXC : WeakCyclicLiftsExact₂) (hArt : ArtinReciprocityForCharacters) (hAC : CyclicInductionAndBaseChange) (hA : MtA)
    (hTw : TwF) : AllWeakCyclicLiftsExact := fun n hQ c hc => SystemRestriction.res1 I hW hX hS hD hC hXC hArt hAC hA hTw n hQ c hc
end SolubleTowers.N
end
end
