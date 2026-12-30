import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasselmanStatements
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.SumOfImages
import Gln.Functoriality.Statements.HarmonicAnalysis.CompactAveraging.Main
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Projection
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.HermitianDual
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.StableSumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open InducedModule (GLFunction HasNonzeroMapToQuotient)
open InducedModule.SumOfImages (Adm PlaceDerivativeProperties Rel ext_op lie_ad lieD_smul_of_mem)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open RankinSelbergTheory (Sm)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']
def IsAdmissibleMapKilling (W V : Submodule ℂ (Fa K n)) (j : GLFin n 𝕜 →* GK K n) (P' N : Submodule ℂ (GLFunction n 𝕜)) (T : GLFunction n 𝕜 →ₗ[ℂ] Fa K n) : Prop :=
  Adm W V j P' T ∧ ∀ f ∈ N, T f ∈ W
def VpN (W V : Submodule ℂ (Fa K n)) (j : GLFin n 𝕜 →* GK K n) (P' N : Submodule ℂ (GLFunction n 𝕜)) : Submodule ℂ (Fa K n) :=
  W ⊔ ⨆ T : {T // IsAdmissibleMapKilling W V j P' N T}, P'.map T.1
variable {W V : Submodule ℂ (Fa K n)} {j : GLFin n 𝕜 →* GK K n} {P' N : Submodule ℂ (GLFunction n 𝕜)}
theorem le_imageSum : W ≤ VpN W V j P' N := le_sup_left
theorem apply_mem_imageSum {T} (h : IsAdmissibleMapKilling W V j P' N T) {f} (hf : f ∈ P') : T f ∈ VpN W V j P' N :=
  le_sup_of_le_right (le_iSup (fun T : {T // IsAdmissibleMapKilling W V j P' N T} => P'.map T.1) ⟨T, h⟩) ⟨f, hf, rfl⟩
theorem imageSum_le (hWV : W ≤ V) : VpN W V j P' N ≤ V :=
  sup_le hWV (iSup_le fun T => by rintro _ ⟨f, hf, rfl⟩; exact (T.2.1 f hf).1)
theorem imageSum_stable_of_generators (hWV : W ≤ V) (D : Fa K n → Fa K n) (ad : ∀ a ∈ V, ∀ b ∈ V, D (a + b) = D a + D b)
    (sm : ∀ (c : ℂ), ∀ a ∈ V, D (c • a) = c • D a) (mw : ∀ a ∈ W, D a ∈ W)
    (hT : ∀ T, IsAdmissibleMapKilling W V j P' N T → ∀ f ∈ P', D (T f) ∈ VpN W V j P' N) : ∀ a ∈ VpN W V j P' N, D a ∈ VpN W V j P' N := by
  let S : Submodule ℂ (Fa K n) :=
    { carrier := {a | a ∈ V ∧ D a ∈ VpN W V j P' N}
      add_mem' := fun {a b} ha hb => ⟨V.add_mem ha.1 hb.1, by rw [ad a ha.1 b hb.1]; exact Submodule.add_mem _ ha.2 hb.2⟩
      zero_mem' := ⟨V.zero_mem, by
        have := sm 0 0 V.zero_mem
        rw [zero_smul, zero_smul] at this
        rw [this]; exact Submodule.zero_mem _⟩
      smul_mem' := fun c a ha => ⟨V.smul_mem c ha.1, by rw [sm c a ha.1]; exact Submodule.smul_mem _ c ha.2⟩ }
  have : VpN W V j P' N ≤ S := sup_le (fun a ha => ⟨hWV ha, le_imageSum (mw a ha)⟩)
    (iSup_le fun T => by rintro _ ⟨f, hf, rfl⟩; exact ⟨(T.2.1 f hf).1, hT T.1 T.2 f hf⟩)
  exact fun a ha => (this ha).2
theorem keep_otherN (hWV : W ≤ V) (hVK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ V, rt (j k) a ∈ V) (hVL : ∀ X, ∀ a ∈ V, lieDerivativeAlong j X a ∈ V)
    (D : Fa K n → Fa K n) (ad : ∀ a ∈ V, ∀ b ∈ V, D (a + b) = D a + D b)
    (sm : ∀ (c : ℂ), ∀ a ∈ V, D (c • a) = c • D a) (mv : ∀ a ∈ V, D a ∈ V) (mw : ∀ a ∈ W, D a ∈ W)
    (cK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ V, D (rt (j k) a) = rt (j k) (D a))
    (cL : ∀ X, ∀ a ∈ V, D (lieDerivativeAlong j X a) = lieDerivativeAlong j X (D a)) : ∀ a ∈ VpN W V j P' N, D a ∈ VpN W V j P' N := by
  obtain ⟨L, hL⟩ := ext_op D ad sm
  refine imageSum_stable_of_generators hWV D ad sm mw fun T hT f hf => ?_
  have h2 : IsAdmissibleMapKilling W V j P' N (L ∘ₗ T) := ⟨fun f hf => by
    obtain ⟨h1, h2, h3⟩ := hT.1 f hf
    refine ⟨?_, fun k hk => ?_, fun X => ?_⟩
    · rw [LinearMap.comp_apply, hL _ h1]; exact mv _ h1
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hL _ h1, ← cK k hk _ h1, ← hL _ (hVK k hk _ h1), ← map_sub,
        hL _ (hWV (h2 k hk))]
      exact mw _ (h2 k hk)
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, hL _ h1, ← cL X _ h1, ← hL _ (hVL X _ h1), ← map_sub,
        hL _ (hWV (h3 X))]
      exact mw _ (h3 X), fun f hf => by
    rw [LinearMap.comp_apply, hL _ (hWV (hT.2 f hf))]
    exact mw _ (hT.2 f hf)⟩
  have := apply_mem_imageSum h2 hf
  rwa [LinearMap.comp_apply, hL _ (hT.1 f hf).1] at this
section
variable (pk : PlaceDerivativeProperties j) (hI : IsIrreducibleAdelicSubquotient W V) (hF : ∀ φ ∈ V, Fin' φ) (hP' : IsGK P')
include pk hI hF hP'
theorem rightTranslate_compact_mem_imageSum {k} (hk : k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : ∀ a ∈ VpN W V j P' N, rt (j k) a ∈ VpN W V j P' N := by
  obtain ⟨κ, hκ, e⟩ := pk.kk k hk
  refine imageSum_stable_of_generators hI.2.2.1.le _ (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun a ha => e ▸ (hI.1 a ha).2.1 κ hκ)
    fun T hT f hf => ?_
  have := Submodule.sub_mem _ (apply_mem_imageSum hT ((hP' f hf).2.2.1 k hk)) (le_imageSum ((hT.1 f hf).2.1 k hk))
  rwa [sub_sub_cancel] at this
theorem lieDeriv_mem_imageSum (X) : ∀ a ∈ VpN W V j P' N, lieDerivativeAlong j X a ∈ VpN W V j P' N := by
  refine imageSum_stable_of_generators hI.2.2.1.le _ (lie_ad pk.gd hF X) (lieD_smul_of_mem pk.gd hF X) (fun a ha => pk.gd.lieDerivativeStable W hI.1 X a ha)
    fun T hT f hf => ?_
  have := Submodule.sub_mem _ (apply_mem_imageSum hT ((hP' f hf).2.2.2 X)) (le_imageSum ((hT.1 f hf).2.2 X))
  rwa [sub_sub_cancel] at this
theorem rightTranslate_commuting_mem_imageSum (h : GK K n) (hc : ∀ y, h * j y = j y * h) (hV : ∀ a ∈ V, rt h a ∈ V) (hW : ∀ a ∈ W, rt h a ∈ W) :
    ∀ a ∈ VpN W V j P' N, rt h a ∈ VpN W V j P' N :=
  keep_otherN hI.2.2.1.le (InducedModule.SumOfImages.vK pk hI hF hP') (fun X a ha => pk.gd.lieDerivativeStable V hI.2.1 X a ha) (rt h) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) hV hW
    (fun k hk a ha => funext fun g => by
      show a (g * h * j k) = a (g * j k * h)
      rw [mul_assoc, mul_assoc, hc])
    fun X a ha => funext fun g => by
      show deriv (fun t : ℝ => a (g * h * j (matrixExpGL X t))) 0 = deriv (fun t : ℝ => a (g * j (matrixExpGL X t) * h)) 0
      simp only [mul_assoc, hc]
theorem lieDeriv_other_place_mem_imageSum {j' : GLFin n 𝕜' →* GK K n} (g : AutomorphicRepComparison.CapelliOperators.Good j') (r : Rel j j') (Y) :
    ∀ a ∈ VpN W V j P' N, lieDerivativeAlong j' Y a ∈ VpN W V j P' N := by
  rcases r with s | ⟨cl, cg⟩
  · obtain ⟨X, hX⟩ := s Y
    intro a ha
    have e : lieDerivativeAlong j' Y a = lieDerivativeAlong j X a := funext fun x => by
      show deriv (fun t : ℝ => a (x * j' (matrixExpGL Y t))) 0 = deriv (fun t : ℝ => a (x * j (matrixExpGL X t))) 0
      simp only [hX]
    rw [e]; exact lieDeriv_mem_imageSum pk hI hF hP' X a ha
  · refine keep_otherN hI.2.2.1.le (InducedModule.SumOfImages.vK pk hI hF hP') (fun X a ha => pk.gd.lieDerivativeStable V hI.2.1 X a ha) (lieDerivativeAlong j' Y)
      (lie_ad g hF Y) (lieD_smul_of_mem g hF Y) (fun a ha => g.lieDerivativeStable V hI.2.1 Y a ha) (fun a ha => g.lieDerivativeStable W hI.1 Y a ha)
      (fun k hk a ha => funext fun x => ?_) fun X a ha => (cl X Y a (hF a ha).sm).symm
    show deriv (fun t : ℝ => a (x * j' (matrixExpGL Y t) * j k)) 0 = deriv (fun t : ℝ => a (x * j k * j' (matrixExpGL Y t))) 0
    simp only [mul_assoc, cg]
end
theorem isAdelicLieCompactSubmodule_imageSum (pk : PlaceDerivativeProperties j) (hI : IsIrreducibleAdelicSubquotient W V) (hF : ∀ φ ∈ V, Fin' φ) (hP' : IsGK P') : IsAdelicLieCompactSubmodule (VpN W V j P' N) := fun φ hφ => by
  refine ⟨⟨fun w => ?_, fun w => ⟨?_, ?_⟩⟩, fun κ hκ => ?_, fun h => ?_⟩
  · exact fun X => lieDeriv_other_place_mem_imageSum pk hI hF hP' (AutomorphicRepComparison.CapelliOperators.good_R w) (pk.rel.1 w) X φ hφ
  · exact fun X => lieDeriv_other_place_mem_imageSum pk hI hF hP' (AutomorphicRepComparison.CapelliOperators.good_C w) (pk.rel.2 w).1 X φ hφ
  · exact fun X => lieDeriv_other_place_mem_imageSum pk hI hF hP' (AutomorphicRepComparison.CapelliOperators.good_D w) (pk.rel.2 w).2 X φ hφ
  · obtain ⟨x, hx, κ', hκ', e, hc⟩ := pk.dec κ hκ
    rw [e, AutomorphicRepComparison.CapelliOperators.rightTranslate_mul₇]
    exact rightTranslate_compact_mem_imageSum pk hI hF hP' hx _ (rightTranslate_commuting_mem_imageSum pk hI hF hP' _ hc (fun a ha => (hI.2.1 a ha).2.1 κ' hκ')
      (fun a ha => (hI.1 a ha).2.1 κ' hκ') φ hφ)
  · refine rightTranslate_commuting_mem_imageSum pk hI hF hP' _ (fun y => Prod.ext (by simp) (by simp [pk.gd.ctr y]))
      (fun a ha => (hI.2.1 a ha).2.2 h) (fun a ha => (hI.1 a ha).2.2 h) φ hφ
theorem imageSum_eq_of_irreducible (pk : PlaceDerivativeProperties j) (hI : IsIrreducibleAdelicSubquotient W V) (hF : ∀ φ ∈ V, Fin' φ) (hP' : IsGK P') {T} (hT : IsAdmissibleMapKilling W V j P' N T)
    {f} (hf : f ∈ P') (hn : T f ∉ W) : VpN W V j P' N = V := by
  rcases hI.2.2.2 _ (isAdelicLieCompactSubmodule_imageSum pk hI hF hP') le_imageSum (imageSum_le hI.2.2.1.le) with e | e
  · exact absurd (e ▸ apply_mem_imageSum (T := T) hT hf) hn
  · exact e
end AutomorphicRepComparison.StableSumOfImages
end
end
section
open NumberField Matrix MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.StableSumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open InducedModule (GLFunction HasNonzeroMapToQuotient)
open InducedModule.SumOfImages (Adm PlaceDerivativeProperties)
open InducedModule.AveragingAwayFromPlace
section tuple
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (C : Subgroup H)
def sheet {ι : Type} (i : ι) : (H → ℂ) →ₗ[ℂ] (ι × H → ℂ) where
  toFun φ p := if p.1 = i then φ p.2 else 0
  map_add' φ ψ := by funext p; by_cases h : p.1 = i <;> simp [h]
  map_smul' c φ := by funext p; by_cases h : p.1 = i <;> simp [h]
theorem tuple_act [CompactSpace C] {χ : H → ℂ} (hχ : Continuous fun κ : C => χ κ) (S : Finset (H → ℂ))
    (hc : ∀ φ ∈ S, Continuous φ) (hf : ∀ φ ∈ S, IsRightTranslationFinite C φ) :
    ∃ x : H →₀ ℂ, (∀ c ∈ x.support, c ∈ C) ∧ ∀ φ ∈ S, act x φ = eI C χ φ := by
  let Φ : H → (S × H → ℂ) := fun κ p => p.1.1 (p.2 * κ)
  let U : Submodule ℂ (S × H → ℂ) := ⨆ i : S, (Tr C i.1).map (sheet i)
  have fdT : ∀ i : S, FiniteDimensional ℂ ((Tr C i.1).map (sheet i)) := fun i => by
    have : FiniteDimensional ℂ (Tr C i.1) := hf i.1 i.2
    infer_instance
  have fdU : FiniteDimensional ℂ U := Submodule.finiteDimensional_iSup _
  have hle : Submodule.span ℂ (Φ '' (C : Set H)) ≤ U := Submodule.span_le.2 (by
    rintro _ ⟨c, hc', rfl⟩
    have e : Φ c = ∑ i : S, sheet i (rt c i.1) := by
      funext p
      rw [Finset.sum_apply]
      simp only [sheet, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single p.1]
      · rw [if_pos rfl]; rfl
      · intro b _ hb; exact if_neg (Ne.symm hb)
      · intro h; exact absurd (Finset.mem_univ _) h
    show Φ c ∈ U
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨_, rt_mem_Tr_of_mem C i.1 hc', rfl⟩)
  have fd' : FiniteDimensional ℂ (Submodule.span ℂ (Φ '' (C : Set H))) := Submodule.finiteDimensional_of_le hle
  have := hC_prob C
  have h := LocalHarmonicAnalysis.Lr.P.avg (X' := Unit) (hC C) (Submodule.span ℂ (Φ '' (C : Set H))) (fun κ : C => χ κ • Φ (κ : H))
    (fun κ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨κ, κ.2, rfl⟩))
    (fun p => by
      show Continuous fun y : C => χ y * p.1.1 (p.2 * y)
      exact hχ.mul ((hc _ p.1.2).comp (continuous_const.mul continuous_subtype_val)))
  obtain ⟨l, hl, e⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h.1
  refine ⟨l, fun c hc' => (Finsupp.mem_supported ℂ l).1 hl hc', fun φ hφ => ?_⟩
  funext g
  have := congrFun e (⟨φ, hφ⟩, g)
  rw [act_apply]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at this
  simpa [Φ, eI] using this
end tuple
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
variable {W V : Submodule ℂ (Fa K n)} {j : GLFin n 𝕜 →* GK K n}
def placeGroupAlgebraAction (j : GLFin n 𝕜 →* GK K n) (x : GLFin n 𝕜 →₀ ℂ) : Fa K n →ₗ[ℂ] Fa K n :=
  ∑ c ∈ x.support, x c • InducedModule.TypeSpaceFiniteDim.rtL (j c)
theorem act_T {T : GLFunction n 𝕜 →ₗ[ℂ] Fa K n} {u : GLFunction n 𝕜} (h : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), T (rt k u) - rt (j k) (T u) ∈ W)
    {x : GLFin n 𝕜 →₀ ℂ} (hx : ∀ c ∈ x.support, c ∈ UnitaryMaximalCompact 𝕜 (Fin n)) : T (act x u) - placeGroupAlgebraAction j x (T u) ∈ W := by
  have e : T (act x u) - placeGroupAlgebraAction j x (T u) = ∑ c ∈ x.support, x c • (T (rt c u) - rt (j c) (T u)) := by
    simp only [act, placeGroupAlgebraAction, Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      InducedModule.TypeSpaceFiniteDim.rtL_apply, smul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact Submodule.sum_mem _ fun c hc => W.smul_mem _ (h c (hx c hc))
theorem placeGroupAlgebraAction_mem (h : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ W, rt (j k) a ∈ W) {x : GLFin n 𝕜 →₀ ℂ}
    (hx : ∀ c ∈ x.support, c ∈ UnitaryMaximalCompact 𝕜 (Fin n)) {a} (ha : a ∈ W) : placeGroupAlgebraAction j x a ∈ W := by
  simp only [placeGroupAlgebraAction, LinearMap.sum_apply, LinearMap.smul_apply, InducedModule.TypeSpaceFiniteDim.rtL_apply]
  exact Submodule.sum_mem _ fun c hc => W.smul_mem _ (h c (hx c hc) a ha)
theorem star (pk : PlaceDerivativeProperties j) (hI : IsIrreducibleAdelicSubquotient W V) (hF : ∀ φ ∈ V, Fin' φ) {N U Q₀ : Submodule ℂ (GLFunction n 𝕜)} (hU : IsGK U)
    (hNU : N < U) (hUQ : U ≤ Q₀) (gQ : IsGK Q₀) {L : GLFunction n 𝕜 →ₗ[ℂ] Fa K n} (hL : Adm W V j Q₀ L)
    (hLN : ∀ f ∈ Q₀, L f ∈ W ↔ f ∈ N) {g₀} (hg : g₀ ∈ Q₀) (hgN : g₀ ∉ N) {χ : GLFunction n 𝕜}
    (hχ : Continuous fun κ : UnitaryMaximalCompact 𝕜 (Fin n) => χ κ) (he : eI (UnitaryMaximalCompact 𝕜 (Fin n)) χ g₀ = g₀) :
    ∃ u ∈ U, eI (UnitaryMaximalCompact 𝕜 (Fin n)) χ u ∉ N := by
  by_contra hc
  push Not at hc
  have hAd : IsAdmissibleMapKilling W V j U N L := ⟨fun f hf => hL f (hUQ hf), fun f hf => (hLN f (hUQ (hNU.le hf))).2 hf⟩
  obtain ⟨u₁, hu₁, hu₁N⟩ := SetLike.exists_of_lt hNU
  have hV := imageSum_eq_of_irreducible pk hI hF hU hAd hu₁ fun h => hu₁N ((hLN _ (hUQ hu₁)).1 h)
  have hψ : L g₀ ∈ VpN W V j U N := by rw [hV]; exact (hL g₀ hg).1
  obtain ⟨w, hw, b, hb, hwb⟩ := Submodule.mem_sup.1 hψ
  obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hb
  have hch : ∀ T : {T // IsAdmissibleMapKilling W V j U N T}, ∃ u ∈ U, f T = T.1 u := fun T => by
    obtain ⟨u, hu, e⟩ := hf T
    exact ⟨u, hu, e.symm⟩
  choose u hu hfu using hch
  let S : Finset (GLFunction n 𝕜) := insert g₀ (f.support.image u)
  have mS : ∀ φ ∈ S, φ ∈ Q₀ := fun φ hφ => by
    rcases Finset.mem_insert.1 hφ with rfl | h
    · exact hg
    · obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 h
      exact hUQ (hu T)
  obtain ⟨x, hx, hxS⟩ := tuple_act (UnitaryMaximalCompact 𝕜 (Fin n)) hχ S (fun φ hφ => LocalHarmonicAnalysis.Lr.F.continuous_of_smooth_on_generalLinear (gQ φ (mS φ hφ)).1)
    fun φ hφ => (gQ φ (mS φ hφ)).2.1
  have wK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ W, rt (j k) a ∈ W := fun k hk a ha => by
    obtain ⟨κ, hκ, e⟩ := pk.kk k hk
    rw [e]; exact (hI.1 a ha).2.1 κ hκ
  have h1 : L g₀ - placeGroupAlgebraAction j x (L g₀) ∈ W := by
    have := act_T (W := W) (j := j) (T := L) (u := g₀) (fun k hk => ((hL g₀ hg).2.1 k hk)) hx
    rwa [hxS g₀ (Finset.mem_insert_self _ _), he] at this
  have h3 : ∀ T ∈ f.support, placeGroupAlgebraAction j x (f T) ∈ W := fun T hT => by
    have hm : u T ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hT)
    have a1 := act_T (W := W) (j := j) (T := T.1) (u := u T) (fun k hk => ((T.2.1 _ (hu T)).2.1 k hk)) hx
    rw [hxS _ hm] at a1
    have a2 := T.2.2 _ (hc _ (hu T))
    have := Submodule.sub_mem _ a2 a1
    rwa [sub_sub_cancel, ← hfu] at this
  have h2 : placeGroupAlgebraAction j x (L g₀) ∈ W := by
    rw [← hwb, ← hs, map_add, Finsupp.sum, map_sum]
    exact W.add_mem (placeGroupAlgebraAction_mem wK hx hw) (Submodule.sum_mem _ h3)
  have : L g₀ ∈ W := by
    have := W.add_mem h1 h2
    rwa [sub_add_cancel] at this
  exact hgN ((hLN _ hg).1 this)
end AutomorphicRepComparison.StableSumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.StableSumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open InducedModule (GLFunction HasNonzeroMapToQuotient IsArchimedeanModuleMap IsSpannedByArchimedeanImages)
open InducedModule.SumOfImages (Adm PlaceDerivativeProperties lie_ad)
open InducedModule.AveragingAwayFromPlace
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
def typ (P : Submodule ℂ (GLFunction n 𝕜)) (Fl : Finset (GLFin n 𝕜)) (c : GLFin n 𝕜 → GLFin n 𝕜 → ℂ) : Submodule ℂ (GLFunction n 𝕜) where
  carrier := {φ | φ ∈ P ∧ ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), φ k = ∑ p ∈ Fl, c k p * φ p}
  add_mem' := fun {a b} ha hb => ⟨P.add_mem ha.1 hb.1, fun k hk => by
    simp only [Pi.add_apply, ha.2 k hk, hb.2 k hk, mul_add, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨P.zero_mem, fun k hk => by simp⟩
  smul_mem' := fun z a ha => ⟨P.smul_mem z ha.1, fun k hk => by
    simp only [Pi.smul_apply, smul_eq_mul, ha.2 k hk, Finset.mul_sum, mul_left_comm]⟩
theorem finiteDimensional_typ {P : Submodule ℂ (GLFunction n 𝕜)} {Fl : Finset (GLFin n 𝕜)} {c : GLFin n 𝕜 → GLFin n 𝕜 → ℂ}
    (hinj : ∀ φ ∈ P, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), φ k = 0) → φ = 0) : FiniteDimensional ℂ (typ P Fl c) := by
  let Γ : typ P Fl c →ₗ[ℂ] (Fl → ℂ) :=
    { toFun := fun φ p => φ.1 p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective Γ ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  refine Subtype.ext (hinj φ.1 φ.2.1 fun k hk => ?_)
  rw [φ.2.2 k hk]
  exact Finset.sum_eq_zero fun p hp => by
    have := congrFun hφ ⟨p, hp⟩
    rw [show φ.1 p = 0 from this, mul_zero]
theorem act_lc {H : Type} [Group H] (x : H →₀ ℂ) (φ : H → ℂ) :
    act x φ = Finsupp.linearCombination ℂ (fun c => rt c φ) x := by
  rw [Finsupp.linearCombination_apply]; rfl
theorem eI_mem_typ {P : Submodule ℂ (GLFunction n 𝕜)} {Fl : Finset (GLFin n 𝕜)} {c : GLFin n 𝕜 → GLFin n 𝕜 → ℂ} {g₀ χ u : GLFunction n 𝕜}
    (hFl : ∀ p ∈ Fl, p ∈ UnitaryMaximalCompact 𝕜 (Fin n)) (hχ : Continuous fun κ : UnitaryMaximalCompact 𝕜 (Fin n) => χ κ) (hk : KilledByTranslateAnnihilator (UnitaryMaximalCompact 𝕜 (Fin n)) g₀ χ)
    (hrel : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ y ∈ Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀, rt k y = ∑ p ∈ Fl, c k p • rt p y)
    (hu : Continuous u) (hP : eI (UnitaryMaximalCompact 𝕜 (Fin n)) χ u ∈ P) : eI (UnitaryMaximalCompact 𝕜 (Fin n)) χ u ∈ typ P Fl c := by
  refine ⟨hP, fun k hk' => ?_⟩
  let x : GLFin n 𝕜 →₀ ℂ := Finsupp.single k 1 - ∑ p ∈ Fl, Finsupp.single p (c k p)
  have e : ∀ ψ : GLFunction n 𝕜, act x ψ = rt k ψ - ∑ p ∈ Fl, c k p • rt p ψ := fun ψ => by
    rw [act_lc, map_sub, map_sum, Finsupp.linearCombination_single, one_smul]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => Finsupp.linearCombination_single _ _ _)
  have hx : ∀ h ∈ x.support, h ∈ UnitaryMaximalCompact 𝕜 (Fin n) := fun h hh => by
    have hs := Finsupp.support_sub hh
    rcases Finset.mem_union.1 hs with h1 | h1
    · rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at h1
      exact h1 ▸ hk'
    · obtain ⟨p, hp, h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum h1)
      have := Finsupp.support_single_subset h2
      rw [Finset.mem_singleton] at this
      exact this ▸ hFl p hp
  have z := act_eI_eq_zero (UnitaryMaximalCompact 𝕜 (Fin n)) hχ hu hk x hx fun d hd => by
    rw [e, hrel k hk' _ (rt_mem_Tr_of_mem _ g₀ hd), sub_self]
  rw [e] at z
  have := congrFun z 1
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt, one_mul, Pi.zero_apply] at this
  exact sub_eq_zero.1 this
theorem irr_exists {N Q₀ Pa : Submodule ℂ (GLFunction n 𝕜)} [FiniteDimensional ℂ Pa] (gN : IsGK N) (gQ : IsGK Q₀) (hNQ : N < Q₀)
    (st : ∀ U, IsGK U → N < U → U ≤ Q₀ → ∃ y ∈ U, y ∈ Pa ∧ y ∉ N) : ∃ Q ≤ Q₀, IsIrreducibleArchimedeanSubquotient N Q := by
  let d : Submodule ℂ (GLFunction n 𝕜) → ℕ := fun U => Module.finrank ℂ ↥(U ⊓ Pa)
  let Sd : Set ℕ := {m | ∃ U, IsGK U ∧ N < U ∧ U ≤ Q₀ ∧ d U = m}
  have ne : Sd.Nonempty := ⟨_, Q₀, gQ, hNQ, le_rfl, rfl⟩
  obtain ⟨U, gU, hNU, hUQ, hd⟩ := Nat.sInf_mem ne
  have hmin : ∀ U', IsGK U' → N < U' → U' ≤ Q₀ → d U ≤ d U' := fun U' a b c => hd ▸ Nat.sInf_le ⟨U', a, b, c, rfl⟩
  let F : Set (Submodule ℂ (GLFunction n 𝕜)) := {U' | IsGK U' ∧ N ≤ U' ∧ U ⊓ Pa ≤ U' ∧ U' ≤ U}
  have hUF : U ∈ F := ⟨gU, hNU.le, inf_le_left, le_rfl⟩
  have gQ' : IsGK (sInf F) := fun f hf => by
    have hfm : ∀ U' ∈ F, f ∈ U' := fun U' h => (Submodule.mem_sInf.1 hf) U' h
    obtain ⟨a, b, c, d'⟩ := gU f (hfm U hUF)
    exact ⟨a, b, fun k hk => Submodule.mem_sInf.2 fun U' h => (h.1 f (hfm U' h)).2.2.1 k hk,
      fun X => Submodule.mem_sInf.2 fun U' h => (h.1 f (hfm U' h)).2.2.2 X⟩
  have hQU : sInf F ≤ U := sInf_le hUF
  have hNQ' : N ≤ sInf F := le_sInf fun U' h => h.2.1
  have hPQ : U ⊓ Pa ≤ sInf F := le_sInf fun U' h => h.2.2.1
  obtain ⟨y, hy, hyP, hyN⟩ := st U gU hNU hUQ
  have lt : N < sInf F := lt_of_le_of_ne hNQ' fun e => hyN (e ▸ hPQ ⟨hy, hyP⟩)
  refine ⟨sInf F, hQU.trans hUQ, gN, gQ', lt, fun U' gU' h1 h2 => ?_⟩
  by_cases e : U' = N
  · exact .inl e
  refine .inr ?_
  have lt' : N < U' := lt_of_le_of_ne h1 (Ne.symm e)
  have hle : U' ⊓ Pa ≤ U ⊓ Pa := inf_le_inf_right _ (h2.trans hQU)
  have fd : FiniteDimensional ℂ ↥(U ⊓ Pa) := Submodule.finiteDimensional_inf_right U Pa
  have eq := Submodule.eq_of_le_of_finrank_le hle (hmin U' gU' lt' (h2.trans (hQU.trans hUQ)))
  have h3 : U ⊓ Pa ≤ U' := eq ▸ inf_le_left
  exact le_antisymm h2 (sInf_le ⟨gU', h1, h3, h2.trans hQU⟩)
end AutomorphicRepComparison.StableSumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.StableSumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open InducedModule (GLFunction HasNonzeroMapToQuotient IsArchimedeanModuleMap IsSpannedByArchimedeanImages)
open InducedModule.SumOfImages (Adm PlaceDerivativeProperties lie_ad)
open InducedModule.AveragingAwayFromPlace
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
variable {j : GLFin n 𝕜 →* GK K n} {I : Submodule ℂ (Fa K n)} {P : Submodule ℂ (GLFunction n 𝕜)}
def IsPlaceStableIn (j : GLFin n 𝕜 →* GK K n) (I Z : Submodule ℂ (Fa K n)) : Prop :=
  Z ≤ I ∧ (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ a ∈ Z, rt (j k) a ∈ Z) ∧ ∀ X, ∀ a ∈ Z, lieDerivativeAlong j X a ∈ Z
theorem isPlaceStableIn_sup {A B : Submodule ℂ (Fa K n)} (hA : IsPlaceStableIn j I A) (hB : IsPlaceStableIn j I B)
    (ad : ∀ X, ∀ a ∈ I, ∀ b ∈ I, lieDerivativeAlong j X (a + b) = lieDerivativeAlong j X a + lieDerivativeAlong j X b) : IsPlaceStableIn j I (A ⊔ B) := by
  refine ⟨sup_le hA.1 hB.1, fun k hk a ha => ?_, fun X a ha => ?_⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
    exact Submodule.mem_sup.2 ⟨_, hA.2.1 k hk x hx, _, hB.2.1 k hk y hy, rfl⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha
    rw [ad X x (hA.1 hx) y (hB.1 hy)]
    exact Submodule.add_mem_sup (hA.2.2 X x hx) (hB.2.2 X y hy)
theorem isPlaceStableIn_bot : IsPlaceStableIn j I ⊥ := by
  refine ⟨bot_le, fun k hk a ha => ?_, fun X a ha => ?_⟩
  · rw [Submodule.mem_bot] at ha ⊢
    subst ha; rfl
  · rw [Submodule.mem_bot] at ha ⊢
    subst ha
    funext g
    simp [lieDerivativeAlong]
theorem isPlaceStableIn_map (gP : IsGK P) {T} (hT : IsArchimedeanModuleMap j P I T) : IsPlaceStableIn j I (P.map T) := by
  refine ⟨by rintro _ ⟨f, hf, rfl⟩; exact (hT f hf).1, ?_, ?_⟩
  · rintro k hk _ ⟨f, hf, rfl⟩
    exact ⟨_, (gP f hf).2.2.1 k hk, (hT f hf).2.1 k hk⟩
  · rintro X _ ⟨f, hf, rfl⟩
    exact ⟨_, (gP f hf).2.2.2 X, (hT f hf).2.2 X⟩
theorem js_of_stb_of_le (pk : PlaceDerivativeProperties j) {U : Submodule ℂ (Fa K n)} (hU : IsAdelicLieCompactSubmodule U) (hI : U ≤ I) : IsPlaceStableIn j I U :=
  ⟨hI, fun k hk a ha => by
    obtain ⟨κ, hκ, e⟩ := pk.kk k hk
    rw [e]; exact (hU a ha).2.1 κ hκ, fun X a ha => pk.gd.lieDerivativeStable U hU X a ha⟩
theorem isGK_inf_comap₂ (gP : IsGK P) {T} (hT : IsArchimedeanModuleMap j P I T) {Z} (hZ : IsPlaceStableIn j I Z) : IsGK (P ⊓ Z.comap T) := fun f hf => by
  obtain ⟨s1, s2, s3, s4⟩ := gP f hf.1
  obtain ⟨t1, t2, t3⟩ := hT f hf.1
  refine ⟨s1, s2, fun k hk => ⟨s3 k hk, ?_⟩, fun X => ⟨s4 X, ?_⟩⟩
  · show T (rt k f) ∈ Z
    rw [t2 k hk]; exact hZ.2.1 k hk _ hf.2
  · show T (lieDerivativeAlong _ X f) ∈ Z
    rw [t3 X]; exact hZ.2.2 X _ hf.2
theorem filt (gP : IsGK P) (ad : ∀ X, ∀ a ∈ I, ∀ b ∈ I, lieDerivativeAlong j X (a + b) = lieDerivativeAlong j X a + lieDerivativeAlong j X b)
    {W V : Submodule ℂ (Fa K n)} (s : Finset {T // IsArchimedeanModuleMap j P I T})
    (hs : ¬ V ⊓ (s.sup (fun T => P.map T.1) ⊔ W) ≤ W) :
    ∃ Y T, IsArchimedeanModuleMap j P I T ∧ IsPlaceStableIn j I Y ∧ V ⊓ (Y ⊔ W) ≤ W ∧ ¬ V ⊓ (Y ⊔ P.map T ⊔ W) ≤ W := by
  have js : ∀ s : Finset {T // IsArchimedeanModuleMap j P I T}, IsPlaceStableIn j I (s.sup (fun T => P.map T.1)) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact isPlaceStableIn_bot
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      exact isPlaceStableIn_sup (isPlaceStableIn_map gP a.2) ih ad
  induction s using Finset.induction_on with
  | empty =>
    exact absurd (by simp) hs
  | insert a s _ ih =>
    by_cases h : V ⊓ (s.sup (fun T => P.map T.1) ⊔ W) ≤ W
    · refine ⟨_, a.1, a.2, js s, h, ?_⟩
      rwa [Finset.sup_insert, sup_comm (P.map a.1)] at hs
    · exact ih h
theorem lift (pk : PlaceDerivativeProperties j) (gP : IsGK P) (hIF : ∀ φ ∈ I, Fin' φ) {W V : Submodule ℂ (Fa K n)} (hWV : W ≤ V)
    (jW : IsPlaceStableIn j I W) (jV : IsPlaceStableIn j I V) {Y T} (hT : IsArchimedeanModuleMap j P I T) (jY : IsPlaceStableIn j I Y) (h1 : V ⊓ (Y ⊔ W) ≤ W)
    (h2 : ¬ V ⊓ (Y ⊔ P.map T ⊔ W) ≤ W) : ∃ (N Q₀ : Submodule ℂ (GLFunction n 𝕜)) (L : GLFunction n 𝕜 →ₗ[ℂ] Fa K n), IsGK N ∧ IsGK Q₀ ∧
      N < Q₀ ∧ Q₀ ≤ P ∧ Adm W V j Q₀ L ∧ ∀ f ∈ Q₀, L f ∈ W ↔ f ∈ N := by
  have ad := fun X => lie_ad (V := I) pk.gd hIF X
  let Q₀ := P ⊓ (V ⊔ Y).comap T
  let N := P ⊓ (Y ⊔ W).comap T
  have gQ : IsGK Q₀ := isGK_inf_comap₂ gP hT (isPlaceStableIn_sup jV jY ad)
  have gN : IsGK N := isGK_inf_comap₂ gP hT (isPlaceStableIn_sup jY jW ad)
  let A : (V × Y) →ₗ[ℂ] Fa K n := V.subtype.coprod Y.subtype
  have hrange : ∀ f ∈ Q₀, T f ∈ LinearMap.range A := fun f hf => by
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 hf.2
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), by simpa [A] using e⟩
  obtain ⟨sec, hsec⟩ := A.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict A)
  let R : Q₀ →ₗ[ℂ] LinearMap.range A := (T.domRestrict Q₀).codRestrict _ fun f => hrange f.1 f.2
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (V.subtype ∘ₗ LinearMap.fst ℂ V Y ∘ₗ sec ∘ₗ R)
  have hLV : ∀ f ∈ Q₀, L f ∈ V := fun f hf => by
    have := LinearMap.congr_fun hL ⟨f, hf⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this]; exact (sec (R ⟨f, hf⟩)).1.2
  have hLY : ∀ f ∈ Q₀, T f - L f ∈ Y := fun f hf => by
    have e1 := LinearMap.congr_fun hL ⟨f, hf⟩
    have e2 := congrArg Subtype.val (LinearMap.congr_fun hsec (R ⟨f, hf⟩))
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at e1
    have e3 : ((sec (R ⟨f, hf⟩)).1 : Fa K n) + ((sec (R ⟨f, hf⟩)).2 : Fa K n) = T f := by
      refine Eq.trans ?_ (show ((R ⟨f, hf⟩ : LinearMap.range A) : Fa K n) = T f from rfl)
      simpa [A] using e2
    have : T f - L f = ((sec (R ⟨f, hf⟩)).2 : Fa K n) := by
      rw [e1]
      simp only [LinearMap.fst_apply]
      rw [← e3]; abel
    rw [this]; exact (sec (R ⟨f, hf⟩)).2.2
  have toW : ∀ z, z ∈ V → z ∈ Y → z ∈ W := fun z a b => h1 ⟨a, Submodule.mem_sup_left b⟩
  refine ⟨N, Q₀, L, gN, gQ, ?_, inf_le_left, fun f hf => ⟨hLV f hf, fun k hk => ?_, fun X => ?_⟩, fun f hf => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine lt_of_le_of_ne (fun f hf => ⟨hf.1, ?_⟩) ?_
    · exact (sup_le le_sup_right (hWV.trans le_sup_left) : Y ⊔ W ≤ V ⊔ Y) hf.2
    · intro e
      apply h2
      rintro a ⟨haV, ha⟩
      obtain ⟨b, hb, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨y, hy, _, ⟨g, hg, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
      have hgQ : g ∈ Q₀ := ⟨hg, by
        have e1 : T g = (y + T g + w - w) - y := by abel
        show T g ∈ V ⊔ Y
        rw [e1]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left (V.sub_mem haV (hWV hw))) (Submodule.mem_sup_right hy)⟩
      have hgN : g ∈ N := e ▸ hgQ
      have hT' : T g ∈ Y ⊔ W := hgN.2
      exact h1 ⟨haV, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left hy) hT') (Submodule.mem_sup_right hw)⟩
  · have hk' := (gQ f hf).2.2.1 k hk
    have e : L (rt k f) - rt (j k) (L f) = rt (j k) (T f - L f) - (T (rt k f) - L (rt k f)) := by
      rw [(hT f hf.1).2.1 k hk]
      funext g
      simp [rt]
    refine toW _ (V.sub_mem (hLV _ hk') (jV.2.1 k hk _ (hLV f hf))) ?_
    rw [e]
    exact Y.sub_mem (jY.2.1 k hk _ (hLY f hf)) (hLY _ hk')
  · have hk' := (gQ f hf).2.2.2 X
    have aL := ad X (L f) (jV.1 (hLV f hf)) (T f - L f) (jY.1 (hLY f hf))
    rw [add_sub_cancel] at aL
    have e : L (lieDerivativeAlong (.id _) X f) - lieDerivativeAlong j X (L f) = lieDerivativeAlong j X (T f - L f) - (T (lieDerivativeAlong (.id _) X f) - L (lieDerivativeAlong (.id _) X f)) := by
      rw [(hT f hf.1).2.2 X, aL]
      abel
    refine toW _ (V.sub_mem (hLV _ hk') (jV.2.2 X _ (hLV f hf))) ?_
    rw [e]
    exact Y.sub_mem (jY.2.2 X _ (hLY f hf)) (hLY _ hk')
  · refine ⟨hf.1, ?_⟩
    show T f ∈ Y ⊔ W
    have e : T f = (T f - L f) + L f := by abel
    rw [e]
    exact Submodule.add_mem_sup (hLY f hf) h
  · refine h1 ⟨hLV f hf, ?_⟩
    have e : L f = T f - (T f - L f) := by abel
    rw [e]
    exact Submodule.sub_mem _ h.2 (Submodule.mem_sup_left (hLY f hf))
theorem at_place (pk : PlaceDerivativeProperties j) {W V : Submodule ℂ (Fa K n)} (hI : IsIrreducibleAdelicSubquotient W V) (hVI : V ≤ I) (hIF : ∀ φ ∈ I, Fin' φ)
    (gP : IsGK P) (hs : IsSpannedByArchimedeanImages j P I) (hinj : ∀ φ ∈ P, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), φ k = 0) → φ = 0) :
    ∃ N Q, Q ≤ P ∧ IsIrreducibleArchimedeanSubquotient N Q ∧ ∀ M, HasNonzeroMapToQuotient N Q M → SubquotientReceivesModule W V j M := by
  have ad := fun X => lie_ad (V := I) pk.gd hIF X
  have hWV := hI.2.2.1.le
  have jW := js_of_stb_of_le pk hI.1 (hWV.trans hVI)
  have jV := js_of_stb_of_le pk hI.2.1 hVI
  obtain ⟨f₀, hf₀, hn₀⟩ := SetLike.exists_of_lt hI.2.2.1
  have hmem : f₀ ∈ ⨆ T : {T // IsArchimedeanModuleMap j P I T}, P.map T.1 :=
    (Submodule.span_le.2 (by
      rintro φ ⟨T, hT, hφ⟩
      exact Submodule.mem_iSup_of_mem ⟨T, hT⟩ hφ) : _ ≤ _) (hs (hVI hf₀))
  obtain ⟨s, hsm⟩ := (Submodule.mem_iSup_iff_exists_finset).1 hmem
  have h0 : ¬ V ⊓ (s.sup (fun T => P.map T.1) ⊔ W) ≤ W := fun h =>
    hn₀ (h ⟨hf₀, Submodule.mem_sup_left (by rw [Finset.sup_eq_iSup]; exact hsm)⟩)
  obtain ⟨Y, T, hT, jY, h1, h2⟩ := filt gP ad s h0
  obtain ⟨N, Q₀, L, gN, gQ, hNQ, hQP, hL, hLN⟩ := lift pk gP hIF hWV jW jV hT jY h1 h2
  obtain ⟨g₀, hg, hgN⟩ := SetLike.exists_of_lt hNQ
  have cont : ∀ f ∈ Q₀, Continuous f := fun f hf => LocalHarmonicAnalysis.Lr.F.continuous_of_smooth_on_generalLinear (gQ f hf).1
  obtain ⟨χ, hχ, hk, he⟩ := exists_chi (UnitaryMaximalCompact 𝕜 (Fin n)) (cont g₀ hg) (gQ g₀ hg).2.1
  have fdE : FiniteDimensional ℂ (Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀) := (gQ g₀ hg).2.1
  have hE : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), ∀ y ∈ Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀, rt k y ∈ Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀ := fun k hk y hy => by
    refine (Submodule.span_le.2 ?_ : Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀ ≤ (Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀).comap (InducedModule.TypeSpaceFiniteDim.rtL k)) hy
    rintro _ ⟨d, hd, rfl⟩
    have e : InducedModule.TypeSpaceFiniteDim.rtL k (rt d g₀) = rt (k * d) g₀ := by
      funext x; simp [InducedModule.TypeSpaceFiniteDim.rtL_apply, rt, mul_assoc]
    show InducedModule.TypeSpaceFiniteDim.rtL k (rt d g₀) ∈ Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀
    rw [e]
    exact rt_mem_Tr_of_mem _ g₀ (mul_mem hk hd)
  obtain ⟨Fl, hFl, hc⟩ := InducedModule.TypeSpaceFiniteDim.rel_fin (UnitaryMaximalCompact 𝕜 (Fin n)) (Tr (UnitaryMaximalCompact 𝕜 (Fin n)) g₀) hE
  choose! c hc using hc
  have fd : FiniteDimensional ℂ (typ P Fl c) := finiteDimensional_typ hinj
  obtain ⟨Q, hQ, hirr⟩ := irr_exists (Pa := typ P Fl c) gN gQ hNQ fun U gU hNU hUQ => by
    obtain ⟨u, hu, hun⟩ := star pk hI (fun φ hφ => hIF φ (hVI hφ)) gU hNU hUQ gQ hL hLN hg hgN hχ he
    have hm : eI (UnitaryMaximalCompact 𝕜 (Fin n)) χ u ∈ U :=
      Tr_le _ U (fun d hd => (gU u hu).2.2.1 d hd) (eI_mem_Tr_and_map_eq_integral _ hχ (cont u (hUQ hu)) (gU u hu).2.1).1
    exact ⟨_, hm, eI_mem_typ hFl hχ hk hc (cont u (hUQ hu)) (hQP (hUQ hm)), hun⟩
  refine ⟨N, Q, hQ.trans hQP, hirr, fun M hM => ?_⟩
  obtain ⟨T', ⟨f, hfM, hfn⟩, hT'⟩ := hM
  have gQ' := hirr.2.1
  have hNle : N ≤ Q₀ := hNQ.le
  have wN : ∀ a ∈ N, L a ∈ W := fun a ha => (hLN a (hNle ha)).2 ha
  refine ⟨L ∘ₗ T', ⟨f, hfM, fun h => hfn ((hLN _ (hQ (hT' f hfM).1)).1 h)⟩, fun f hf => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hT' f hf
  refine ⟨(hL _ (hQ a1)).1, fun k hk' => ?_, fun X => ?_⟩
  · have b1 := wN _ (a2 k hk')
    have b2 := (hL _ (hQ a1)).2.1 k hk'
    have := W.add_mem b1 b2
    rw [map_sub] at this
    simpa using this
  · have b1 := wN _ (a3 X)
    have b2 := (hL _ (hQ a1)).2.2 X
    have := W.add_mem b1 b2
    rw [map_sub] at this
    simpa using this
end AutomorphicRepComparison.StableSumOfImages
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.StableSumOfImages
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open RamanujanSelberg (GK GLFin SquareMatrix₇ cj)
open SymplecticTransfer (rt)
open InducedModule (GLFunction HasNonzeroMapToQuotient IsArchimedeanModuleMap IsSpannedByArchimedeanImages)
open InducedModule.SumOfImages (Adm PlaceDerivativeProperties lie_ad)
open InducedModule.AveragingAwayFromPlace
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {𝕜 : Type} [RCLike 𝕜]
theorem span_comp {j : GLFin n 𝕜 →* GK K n} {I : Submodule ℂ (Fa K n)} {P₁ P₂ : Submodule ℂ (GLFunction n 𝕜)} {A : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜}
    (hs : IsSpannedByArchimedeanImages j P₂ I) (hA : IsGKModuleMap (.id _) P₁ P₂ A) (hsur : ∀ f ∈ P₂, ∃ f' ∈ P₁, A f' = f) : IsSpannedByArchimedeanImages j P₁ I := fun φ hφ =>
  (Submodule.span_mono (by
    rintro φ ⟨T, hT, f, hf, rfl⟩
    obtain ⟨f', hf', rfl⟩ := hsur f hf
    refine ⟨T ∘ₗ A, fun F hF => ?_, f', hf', rfl⟩
    obtain ⟨b1, b2, b3⟩ := hT _ (hA F hF).1
    refine ⟨b1, fun k hk => ?_, fun X => ?_⟩
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, (hA F hF).2.1 k hk]; exact b2 k hk
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, InducedModule.PrincipalSeriesImageFinGen.lie_eq hA hF X]; exact b3 X)) (hs hφ)
theorem principalSeries_eq_zero_of_compact {χ : Fin n → 𝕜 → ℂ} : ∀ φ ∈ AutomorphicRepresentationsGL.BadulescuRenardClassification.PrincipalSeriesSubmodule₂ χ, (∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), φ k = 0) → φ = 0 := fun φ hφ h0 =>
  InducedModule.CompactPictureHermitianDual.eq_zero_of_pr_self_eq_zero hφ (by
    have : ∀ k : LocalHarmonicAnalysis.Lr.MaximalCompactGL 𝕜 n, φ k = 0 := fun k => h0 k k.2
    simp [LocalHarmonicAnalysis.Lr.pr, this])
end AutomorphicRepComparison.StableSumOfImages
namespace AutomorphicRepComparison
open AutomorphicRepComparison.StableSumOfImages
theorem constituent_has_principalSeries_subquotient : ConstituentContainsPrincipalSubquotient := by
  intro K _ _ r m h π V₀ V₁ hI hle
  have hIF : ∀ φ ∈ InducedModule.globalInducedModule π, Fin' φ := fun φ hφ => (((InducedModule.ind0 K r m h π).1 φ).1 hφ).1
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨β, a, ε, bl, hc, -, -, -, hs⟩ := InducedModule.PrincipalSeriesImageFinGen.exists_ordered_standardModule_span_real InducedModule.induction_in_stages InducedModule.infSp h π w
    obtain ⟨e, u, A, -, hA, hsur⟩ := InducedModule.flat _ β a ε hc
    obtain ⟨N, Q, h1, h2, h3⟩ := at_place (InducedModule.SumOfImages.placeDerivativeProperties_real w) hI hle hIF InducedModule.PrincipalSeriesImageFinGen.isGK_PR₂ (span_comp hs hA hsur) principalSeries_eq_zero_of_compact
    exact ⟨e, u, N, Q, h1, h2, h3⟩
  · obtain ⟨a, bl, -, -, -, hs⟩ := InducedModule.PrincipalSeriesImageFinGen.exists_ordered_principalSeries_span_complex InducedModule.induction_in_stages InducedModule.infSp h π w
    obtain ⟨N, Q, h1, h2, h3⟩ := at_place (InducedModule.SumOfImages.placeDerivativeProperties_complex w) hI hle hIF InducedModule.PrincipalSeriesImageFinGen.isGK_PR₂ hs principalSeries_eq_zero_of_compact
    exact ⟨fun i => (a i).1, fun i => (a i).2, N, Q, h1, h2, h3⟩
end AutomorphicRepComparison
end
end
