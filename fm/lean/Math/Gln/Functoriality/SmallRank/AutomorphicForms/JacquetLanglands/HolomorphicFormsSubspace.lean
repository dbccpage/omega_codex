import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.PadicGroups.Characters.LinearIndependence
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
section
open scoped Classical
open MeasureTheory Filter Matrix Complex
open AutomorphicRepresentationsGL (rationalToAdelicGL₄ jR RP)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HolomorphicFormsSubspace
variable {F : Type} [Field F] [NumberField F]

theorem hd {φ : AdelicGL2₂ F → ℂ} (h : ∀ w g, AutomorphicRepresentationsGL.SmoothG fun h => φ (g * jR w h)) (w : RP F)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (g : AdelicGL2₂ F) :
    HasDerivAt (fun t : ℝ => φ (g * jR w (AutomorphicRepresentationsGL.matrixExpGL X t))) (AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X φ g) 0 := by
  have e := (AutomorphicRepresentationsGL.Loc.hasDerivAt_lD_of_smoothG (h w g) X 1).differentiableAt
  simp only [one_mul] at e
  exact e.hasDerivAt

theorem cusp_int {φ : AdelicGL2₂ F → ℂ} (a : Hol φ) {U : Subgroup (AdelicGL2₂ F)} {ν : Measure U} {E : Set U}
    (hq : SymplecticTransfer.IsQ (ΓA F) U ν E) (g : AdelicGL2₂ F) : IntegrableOn (fun u : U => φ (u.1 * g)) E ν := by
  obtain ⟨C, hC⟩ := a.bdd
  have c : Continuous fun u : U => φ (u.1 * g) := a.cont.comp (continuous_subtype_val.mul continuous_const)
  refine Measure.integrableOn_of_bounded (M := C) (by rw [hq.2.2.1]; simp) c.aestronglyMeasurable ?_
  exact ae_of_all _ fun u => hC _

theorem hol_zero : Hol (0 : AdelicGL2₂ F → ℂ) where
  cont := continuous_const
  inv _ _ := rfl
  cen _ _ := rfl
  bdd := ⟨0, fun _ => by simp⟩
  cusp _ _ _ _ _ _ := by simp
  wt _ _ _ := by simp
  sm _ _ := AutomorphicRepresentationsGL.Loc.smoothG_const 0
  hol w := by funext g; simp [dS, AutomorphicRepresentationsGL.lieDerivativeAlong]

theorem hol_add {φ ψ : AdelicGL2₂ F → ℂ} (a : Hol φ) (b : Hol ψ) : Hol (φ + ψ) where
  cont := a.cont.add b.cont
  inv γ g := by simp [a.inv, b.inv]
  cen s g := by simp [a.cen, b.cen]
  bdd := by
    obtain ⟨C, hC⟩ := a.bdd; obtain ⟨D, hD⟩ := b.bdd
    exact ⟨C + D, fun g => (norm_add_le _ _).trans (add_le_add (hC g) (hD g))⟩
  cusp U hU ν E hq g := by
    have e : ∫ u in E, (φ + ψ) (u.1 * g) ∂ν = ∫ u in E, φ (u.1 * g) ∂ν + ∫ u in E, ψ (u.1 * g) ∂ν :=
      integral_add (cusp_int a hq g) (cusp_int b hq g)
    rw [e, a.cusp U hU ν E hq g, b.cusp U hU ν E hq g, add_zero]
  wt w g θ := by simp [a.wt w g θ, b.wt w g θ, mul_add]
  sm w g := AutomorphicRepresentationsGL.Loc.smoothG_add₂ (a.sm w g) (b.sm w g)
  hol w := by
    funext g
    have l : ∀ X, AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X (φ + ψ) g = AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X φ g + AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X ψ g := fun X =>
      ((hd a.sm w X g).add (hd b.sm w X g)).deriv
    have e1 := congrFun (a.hol w) g
    have e2 := congrFun (b.hol w) g
    simp only [dS, l, Pi.zero_apply] at e1 e2 ⊢
    linear_combination e1 + e2

theorem hol_smul (c : ℂ) {φ : AdelicGL2₂ F → ℂ} (a : Hol φ) : Hol (c • φ) where
  cont := continuous_const.mul a.cont
  inv γ g := by simp [a.inv]
  cen s g := by simp [a.cen]
  bdd := by
    obtain ⟨C, hC⟩ := a.bdd
    exact ⟨‖c‖ * C, fun g => by rw [Pi.smul_apply, smul_eq_mul, norm_mul]; gcongr; exact hC g⟩
  cusp U hU ν E hq g := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, a.cusp U hU ν E hq g, mul_zero]
  wt w g θ := by simp [a.wt w g θ]; ring
  sm w g := by
    obtain ⟨G, hG, e⟩ := a.sm w g
    exact ⟨fun x => c * G x, contDiffOn_const.mul hG, fun h => by simp [e]⟩
  hol w := by
    funext g
    have l : ∀ X, AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X (c • φ) g = c * AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X φ g := fun X =>
      ((hd a.sm w X g).const_mul c).deriv
    have e1 := congrFun (a.hol w) g
    simp only [dS, l, Pi.zero_apply] at e1 ⊢
    linear_combination c * e1

theorem holomorphic_of_mem_holomorphicForms {K : Subgroup (FiniteAdelicGL2 F)} {φ : AdelicGL2₂ F → ℂ} (h : φ ∈ HolomorphicFormsOfLevel K) : Hol φ := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx.1
  | zero => exact hol_zero
  | add x y _ _ hx hy => exact hol_add hx hy
  | smul c x _ hx => exact hol_smul c hx

end QuaternionJacquetLanglands.HolomorphicFormsSubspace
end
end
section
open scoped Classical
open MeasureTheory
open AutomorphicComparison (Rp)
open SimpleTraceFormula (opR trR IsLocallyConstantCompactSupport₂ BiInv finiteRankTrace₃)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.LevelFixedVectors₃
section gen
variable {H : Type} [Group H] [TopologicalSpace H] (V : Rp H)
def IsStableSubmodule₁₀ (W : Submodule ℂ V.Y) : Prop := ∀ g, ∀ y ∈ W, V.π g y ∈ W
def Irr (W : Submodule ℂ V.Y) : Prop := W ≠ ⊥ ∧ IsStableSubmodule₁₀ V W ∧ ∀ W' ≤ W, IsStableSubmodule₁₀ V W' → W' = ⊥ ∨ W' = W
abbrev sub (W : Submodule ℂ V.Y) (hW : IsStableSubmodule₁₀ V W) : Rp H where
  Y := W
  π := { toFun := fun g => (V.π g).restrict (hW g)
         map_one' := by ext x; simp
         map_mul' := fun g h => by ext x; simp }
variable {V}
theorem sub_val {W : Submodule ℂ V.Y} (hW : IsStableSubmodule₁₀ V W) (g : H) (y : W) :
    W.subtype ((sub V W hW).π g y) = V.π g y := rfl
theorem IsStableSubmodule₁₀.sup {A B : Submodule ℂ V.Y} (hA : IsStableSubmodule₁₀ V A) (hB : IsStableSubmodule₁₀ V B) : IsStableSubmodule₁₀ V (A ⊔ B) := fun g y hy => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add]; exact Submodule.add_mem_sup (hA g a ha) (hB g b hb)
theorem IsStableSubmodule₁₀.inf {A B : Submodule ℂ V.Y} (hA : IsStableSubmodule₁₀ V A) (hB : IsStableSubmodule₁₀ V B) : IsStableSubmodule₁₀ V (A ⊓ B) :=
  fun g y hy => ⟨hA g y hy.1, hB g y hy.2⟩
theorem IsStableSubmodule₁₀.ker {A : Submodule ℂ V.Y} (hA : IsStableSubmodule₁₀ V A) {φ : V.Y →ₗ[ℂ] V.Y} (hφ : ∀ g y, φ (V.π g y) = V.π g (φ y)) :
    IsStableSubmodule₁₀ V (A ⊓ LinearMap.ker φ) := fun g y hy => ⟨hA g y hy.1,
  LinearMap.mem_ker.2 (by rw [hφ, LinearMap.mem_ker.1 hy.2, map_zero])⟩
theorem IsStableSubmodule₁₀.stable_finset_sup {T : Finset (Submodule ℂ V.Y)} (h : ∀ W ∈ T, IsStableSubmodule₁₀ V W) : IsStableSubmodule₁₀ V (T.sup id) := by
  induction T using Finset.induction_on with
  | empty => intro g y hy; rw [Finset.sup_empty, Submodule.mem_bot] at hy; rw [hy, map_zero]; exact zero_mem _
  | insert W T hW ih =>
    rw [Finset.sup_insert]
    exact (h W (Finset.mem_insert_self _ _)).sup (ih fun W' h' => h W' (Finset.mem_insert_of_mem h'))
theorem smooth_sub {W : Submodule ℂ V.Y} (hW : IsStableSubmodule₁₀ V W) (hs : SymplecticTransfer.Smooth V.π) : SymplecticTransfer.Smooth (sub V W hW).π := fun y => by
  have : {h | (sub V W hW).π h y = y} = {h | V.π h y = y} := by
    ext h; simp only [Set.mem_ofPred_eq]; exact Subtype.ext_iff
  rw [this]; exact hs y
theorem admis_sub {W : Submodule ℂ V.Y} (hW : IsStableSubmodule₁₀ V W) (ha : SymplecticTransfer.Admis V.π) : SymplecticTransfer.Admis (sub V W hW).π := by
  refine ⟨smooth_sub hW ha.1, fun J hJ => ?_⟩
  obtain ⟨U, hU, hx⟩ := ha.2 J hJ
  refine ⟨U.comap W.subtype, ?_, fun y hy => hx y (fun j hj => congrArg Subtype.val (hy j hj))⟩
  exact FiniteDimensional.of_injective ((W.subtype).restrict (p := U.comap W.subtype) (q := U) fun x hx => hx)
    fun a b e => Subtype.ext (Subtype.ext (congrArg (fun z : U => (z : V.Y)) e))
theorem irred_sub {W : Submodule ℂ V.Y} (hW : Irr V W) : SymplecticTransfer.Irred (sub V W hW.2.1).π := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 hW.1, fun U hU => ?_⟩
  have hs : IsStableSubmodule₁₀ V (U.map W.subtype) := by
    rintro g _ ⟨y, hy, rfl⟩; exact ⟨_, hU g y hy, rfl⟩
  rcases hW.2.2 _ (by rintro _ ⟨y, -, rfl⟩; exact y.2) hs with e | e
  · left; exact Submodule.map_injective_of_injective W.injective_subtype (e.trans (Submodule.map_bot _).symm)
  · right; exact Submodule.map_injective_of_injective W.injective_subtype (e.trans (Submodule.map_subtype_top W).symm)
theorem good_sub {W : Submodule ℂ V.Y} (hW : Irr V W) (hs : SymplecticTransfer.Smooth V.π) : (sub V W hW.2.1).Good :=
  ⟨smooth_sub _ hs, irred_sub hW⟩
theorem ext_indep (T0 : Finset (Submodule ℂ V.Y)) (h : ∀ W ∈ T0, Irr V W) :
    ∃ T ⊆ T0, T.SupIndep id ∧ T0.sup id ≤ T.sup id := by
  induction T0 using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, Finset.supIndep_empty _, le_rfl⟩
  | insert W T0 hW ih =>
    obtain ⟨T, hT, hi, hle⟩ := ih fun W' h' => h W' (Finset.mem_insert_of_mem h')
    have hWi := h W (Finset.mem_insert_self _ _)
    by_cases hc : W ≤ T.sup id
    · exact ⟨T, hT.trans (Finset.subset_insert _ _), hi, by rw [Finset.sup_insert]; exact sup_le hc hle⟩
    · refine ⟨insert W T, Finset.insert_subset_insert _ hT, hi.insert ?_, ?_⟩
      · have hs : IsStableSubmodule₁₀ V (T.sup id) := IsStableSubmodule₁₀.stable_finset_sup fun W' h' => (h W' (Finset.mem_insert_of_mem (hT h'))).2.1
        rcases hWi.2.2 _ inf_le_left (hWi.2.1.inf hs) with e | e
        · exact disjoint_iff.2 e
        · exact absurd (le_trans e.ge inf_le_right) hc
      · rw [Finset.sup_insert, Finset.sup_insert]; exact sup_le_sup_left hle _
theorem dec (hss : ∀ W, IsStableSubmodule₁₀ V W → W ≤ sSup {W' | Irr V W' ∧ W' ≤ W}) (U : Submodule ℂ V.Y) [FiniteDimensional ℂ U] :
    ∃ T : Finset (Submodule ℂ V.Y), (∀ W ∈ T, Irr V W) ∧ T.SupIndep id ∧ U ≤ T.sup id := by
  have h1 : U ≤ ⨆ a : {W' | Irr V W' ∧ W' ≤ ⊤}, (a : Submodule ℂ V.Y) := by
    rw [← sSup_eq_iSup']; exact le_top.trans (hss ⊤ fun _ _ _ => trivial)
  have hc : IsCompactElement U :=
    (Submodule.fg_iff_compact U).1 ((Submodule.fg_iff_finiteDimensional U).2 inferInstance)
  obtain ⟨s, hs⟩ := CompleteLattice.IsCompactElement.exists_finset_of_le_iSup _ hc _ h1
  obtain ⟨T, hT, hi, hle⟩ := ext_indep (s.image Subtype.val) (by
    intro W hW; obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hW; exact a.2.1)
  refine ⟨T, fun W hW => ?_, hi, hs.trans (le_trans (iSup₂_le fun a ha => ?_) hle)⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (hT hW); exact a.2.1
  · exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ ha)
theorem uniq_sum {T : Finset (Submodule ℂ V.Y)} (hi : T.SupIndep id) {a b : Submodule ℂ V.Y → V.Y}
    (ha : ∀ W ∈ T, a W ∈ W) (hb : ∀ W ∈ T, b W ∈ W) (e : ∑ W ∈ T, a W = ∑ W ∈ T, b W) :
    ∀ W ∈ T, a W = b W := by
  intro W hW
  have h1 : a W - b W ∈ W := sub_mem (ha W hW) (hb W hW)
  have h2 : a W - b W ∈ (T.erase W).sup id := by
    have : a W - b W = ∑ W' ∈ T.erase W, (b W' - a W') := by
      rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
      rw [← Finset.add_sum_erase T a hW, ← Finset.add_sum_erase T b hW] at e
      rw [e, add_comm]
    rw [this]
    exact Submodule.sum_mem _ fun W' h' => Finset.le_sup (f := id) h'
      (sub_mem (hb W' (Finset.mem_of_mem_erase h')) (ha W' (Finset.mem_of_mem_erase h')))
  have hd := hi (Finset.erase_subset W T) hW (Finset.notMem_erase W T)
  exact sub_eq_zero.1 ((Submodule.disjoint_def.1 hd) _ h1 h2)
theorem fx_eq {T : Finset (Submodule ℂ V.Y)} (hst : ∀ W ∈ T, IsStableSubmodule₁₀ V W) (hi : T.SupIndep id) {K : Subgroup H}
    (hle : SymplecticTransfer.LB.fx V.π K ≤ T.sup id) : SymplecticTransfer.LB.fx V.π K = ⨆ W ∈ T, W ⊓ SymplecticTransfer.LB.fx V.π K := by
  refine le_antisymm (fun x hx => ?_) (iSup₂_le fun W _ => inf_le_right)
  have hx' := hle hx
  rw [Finset.sup_eq_iSup] at hx'
  obtain ⟨c, hc⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ x).1 hx'
  have hfix : ∀ W ∈ T, (c W : V.Y) ∈ SymplecticTransfer.LB.fx V.π K := fun W hW k hk => by
    refine uniq_sum hi (a := fun W => V.π k (c W)) (b := fun W => c W) (fun W' h' => hst W' h' k _ (c W').2)
      (fun W' _ => (c W').2) ?_ W hW
    rw [← map_sum, hc]; exact hx k hk
  rw [← hc]
  exact Submodule.sum_mem _ fun W hW =>
    Submodule.mem_iSup_of_mem W (Submodule.mem_iSup_of_mem hW ⟨(c W).2, hfix W hW⟩)
end gen
end QuaternionJacquetLanglands.LevelFixedVectors₃
end
end
section
open scoped Classical
open MeasureTheory
open AutomorphicComparison (Rp)
open SimpleTraceFormula (opR trR IsLocallyConstantCompactSupport₂ BiInv finiteRankTrace₃)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.LevelFixedVectors₃
section tr
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H] {μ : Measure H} [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] {V : Rp H}
theorem op_sub {W : Submodule ℂ V.Y} (hW : IsStableSubmodule₁₀ V W) (hs : SymplecticTransfer.Smooth V.π) {f : H → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (y : W) :
    W.subtype (opR μ (sub V W hW) f y) = opR μ V f y :=
  SimpleTraceFormula.SmoothConvolutionOperator.op_map (smooth_sub hW hs) hs hf W.subtype (fun _ _ => rfl) y
theorem tr_piece {W : Submodule ℂ V.Y} (hW : IsStableSubmodule₁₀ V W) (hs : SymplecticTransfer.Smooth V.π) {K : Subgroup H}
    (hfd : FiniteDimensional ℂ (SymplecticTransfer.LB.fx V.π K)) {f : H → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv K f)
    (h : Set.MapsTo (opR μ V f) (W ⊓ SymplecticTransfer.LB.fx V.π K : Submodule ℂ V.Y) (W ⊓ SymplecticTransfer.LB.fx V.π K : Submodule ℂ V.Y)) :
    trR μ (sub V W hW) f = LinearMap.trace ℂ ↥(W ⊓ SymplecticTransfer.LB.fx V.π K) ((opR μ V f).restrict h) := by
  have hv : ∀ x : W, W.subtype (opR μ (sub V W hW) f x) = opR μ V f x := op_sub hW hs hf
  have hB : ∀ x, opR μ (sub V W hW) f x ∈ (W ⊓ SymplecticTransfer.LB.fx V.π K).comap W.subtype := fun x => by
    refine Submodule.mem_comap.2 ⟨(opR μ (sub V W hW) f x).2, ?_⟩
    rw [hv]; exact SimpleTraceFormula.SmoothConvolutionOperator.op_mem hs hf hb x
  let e := Submodule.comapSubtypeEquivOfLe (inf_le_left : W ⊓ SymplecticTransfer.LB.fx V.π K ≤ W)
  have : FiniteDimensional ℂ (W ⊓ SymplecticTransfer.LB.fx V.π K : Submodule ℂ V.Y) := Submodule.finiteDimensional_of_le inf_le_right
  have : FiniteDimensional ℂ ((W ⊓ SymplecticTransfer.LB.fx V.π K).comap W.subtype) := Module.Finite.equiv e.symm
  rw [SimpleTraceFormula.trR, SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_eq_trace_restrict₂ (opR μ (sub V W hW) f) _ hB, ← LinearMap.trace_conj' _ e]
  congr 1
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact hv _
theorem tr_dec (hs : SymplecticTransfer.Smooth V.π) {K : Subgroup H} (hfd : FiniteDimensional ℂ (SymplecticTransfer.LB.fx V.π K))
    {T : Finset (Submodule ℂ V.Y)} (hst : ∀ W ∈ T, IsStableSubmodule₁₀ V W) (hi : T.SupIndep id) (hle : SymplecticTransfer.LB.fx V.π K ≤ T.sup id)
    {f : H → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv K f) :
    trR μ V f = ∑ W : T, trR μ (sub V W.1 (hst W.1 W.2)) f := by
  have hA : ∀ x, opR μ V f x ∈ SymplecticTransfer.LB.fx V.π K := SimpleTraceFormula.SmoothConvolutionOperator.op_mem hs hf hb
  let N : T → Submodule ℂ V.Y := fun W => W.1 ⊓ SymplecticTransfer.LB.fx V.π K
  have hN : ∀ W : T, Set.MapsTo (opR μ V f) (N W) (N W) := fun W y hy => by
    refine ⟨?_, hA y⟩
    rw [← show W.1.subtype (opR μ (sub V W.1 (hst W.1 W.2)) f ⟨y, hy.1⟩) = opR μ V f y from op_sub _ hs hf _]
    exact (opR μ (sub V W.1 (hst W.1 W.2)) f ⟨y, hy.1⟩).2
  have : ∀ i, Module.Finite ℂ (N i) := fun i => Submodule.finiteDimensional_of_le inf_le_right
  have hind : iSupIndep fun i : (Finset.univ : Finset T) => N i := by
    have h1 : iSupIndep fun W : T => W.1 := hi.independent
    exact (h1.mono fun W => inf_le_left).comp Subtype.val_injective
  have hP : SymplecticTransfer.LB.fx V.π K = ⨆ i ∈ (Finset.univ : Finset T), N i :=
    (fx_eq hst hi hle).trans (le_antisymm
      (iSup₂_le fun W hW => le_iSup₂_of_le ⟨W, hW⟩ (Finset.mem_univ _) le_rfl)
      (iSup₂_le fun W _ => le_iSup₂_of_le W.1 W.2 le_rfl))
  rw [SimpleTraceFormula.trR, SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_eq_trace_restrict₂ (opR μ V f) (SymplecticTransfer.LB.fx V.π K) hA]
  refine (LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup (N := N) Finset.univ hind hN _ hP (fun x _ => hA x)).trans ?_
  exact Finset.sum_congr rfl fun W _ => (tr_piece (hst W.1 W.2) hs hfd hf hb (hN W)).symm
end tr
section compl
variable {H : Type} [Group H] [TopologicalSpace H] {V : Rp H}
theorem pl {A B : Submodule ℂ V.Y} (h : IsCompl A B) {a : V.Y} (ha : a ∈ A) : A.subtype (A.projectionOnto B h a) = a :=
  congrArg A.subtype (Submodule.projectionOnto_apply_left h ⟨a, ha⟩)
theorem pr {A B : Submodule ℂ V.Y} (h : IsCompl A B) {b : V.Y} (hb : b ∈ B) : A.projectionOnto B h b = 0 :=
  Submodule.projectionOnto_apply_right h ⟨b, hb⟩
theorem proj_eqv {A B : Submodule ℂ V.Y} (hA : IsStableSubmodule₁₀ V A) (hB : IsStableSubmodule₁₀ V B) (h : IsCompl A B) (g : H) (y : V.Y) :
    A.subtype (A.projectionOnto B h (V.π g y)) = V.π g (A.subtype (A.projectionOnto B h y)) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (show y ∈ A ⊔ B by rw [h.sup_eq_top]; trivial)
  simp only [map_add, pr h hb, pr h (hB g b hb), add_zero, pl h ha, pl h (hA g a ha)]
theorem irr_zero {X : Submodule ℂ V.Y} (hX : Irr V X) {φ : V.Y →ₗ[ℂ] V.Y} (hφ : ∀ g y, φ (V.π g y) = V.π g (φ y))
    {x0 : V.Y} (hx0 : x0 ∈ X) (h0 : x0 ≠ 0) (hz : φ x0 = 0) : ∀ y ∈ X, φ y = 0 := by
  rcases hX.2.2 _ inf_le_left (hX.2.1.ker hφ) with e | e
  · have : x0 ∈ X ⊓ LinearMap.ker φ := ⟨hx0, hz⟩
    rw [e] at this; exact absurd ((Submodule.mem_bot ℂ).1 this) h0
  · intro y hy; rw [← e] at hy; exact hy.2
theorem irr_inj {X : Submodule ℂ V.Y} (hX : Irr V X) {φ : V.Y →ₗ[ℂ] V.Y} (hφ : ∀ g y, φ (V.π g y) = V.π g (φ y))
    (hne : ∃ y ∈ X, φ y ≠ 0) : ∀ y ∈ X, φ y = 0 → y = 0 := by
  rcases hX.2.2 _ inf_le_left (hX.2.1.ker hφ) with e | e
  · intro y hy hz
    have : y ∈ X ⊓ LinearMap.ker φ := ⟨hy, hz⟩
    rw [e] at this; exact (Submodule.mem_bot ℂ).1 this
  · obtain ⟨y, hy, h⟩ := hne; rw [← e] at hy; exact absurd hy.2 h
theorem compl_erase {T : Finset (Submodule ℂ V.Y)} (hi : T.SupIndep id) {C : Submodule ℂ V.Y}
    (hc : IsCompl (T.sup id) C) {W : Submodule ℂ V.Y} (hW : W ∈ T) : IsCompl W ((T.erase W).sup id ⊔ C) := by
  have hle : (T.erase W).sup id ≤ T.sup id := Finset.sup_mono (Finset.erase_subset _ _)
  have hWle : W ≤ T.sup id := Finset.le_sup (f := id) hW
  have hd := hi (Finset.erase_subset W T) hW (Finset.notMem_erase W T)
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro y hyW hy
    obtain ⟨n, hn, c, hcC, rfl⟩ := Submodule.mem_sup.1 hy
    have hcM : c ∈ T.sup id := by
      have := sub_mem (hWle hyW) (hle hn)
      simpa using this
    have hc0 : c = 0 := (Submodule.disjoint_def.1 hc.disjoint) c hcM hcC
    subst hc0
    rw [add_zero] at hyW ⊢
    exact (Submodule.disjoint_def.1 hd) n hyW hn
  · rw [codisjoint_iff, ← sup_assoc]
    have : W ⊔ (T.erase W).sup id = T.sup id := by
      have := Finset.sup_insert (f := id) (b := W) (s := T.erase W)
      rw [Finset.insert_erase hW] at this; exact this.symm
    rw [this]; exact hc.sup_eq_top
theorem compl_le {T J : Finset (Submodule ℂ V.Y)} (hst : ∀ W ∈ T, IsStableSubmodule₁₀ V W) (hi : T.SupIndep id)
    {C : Submodule ℂ V.Y} (hC : IsStableSubmodule₁₀ V C) (hc : IsCompl (T.sup id) C) {X : Submodule ℂ V.Y} (hX : Irr V X)
    {x0 : V.Y} (hx0 : x0 ∈ X) (h0 : x0 ≠ 0) (hM : x0 ∈ T.sup id)
    (hJ : ∀ W ∈ T, ∀ φ : V.Y →ₗ[ℂ] V.Y, (∀ g y, φ (V.π g y) = V.π g (φ y)) → (∀ y, φ y ∈ W) →
      (∀ y ∈ X, φ y = 0 → y = 0) → W ∈ J) : X ≤ J.sup id := by
  have hsT : IsStableSubmodule₁₀ V (T.sup id) := IsStableSubmodule₁₀.stable_finset_sup hst
  let φC : V.Y →ₗ[ℂ] V.Y := C.subtype ∘ₗ C.projectionOnto (T.sup id) hc.symm
  have eC : ∀ g y, φC (V.π g y) = V.π g (φC y) := proj_eqv hC hsT hc.symm
  have zC : ∀ y ∈ X, φC y = 0 := irr_zero hX eC hx0 h0 (by
    change C.subtype (C.projectionOnto (T.sup id) hc.symm x0) = 0
    rw [pr hc.symm hM, map_zero])
  intro x hx
  obtain ⟨m, hm, c, hcC, rfl⟩ := Submodule.mem_sup.1 (show x ∈ T.sup id ⊔ C by rw [hc.sup_eq_top]; trivial)
  have hc0 : c = 0 := by
    have h1 := zC _ hx
    change C.subtype (C.projectionOnto (T.sup id) hc.symm (m + c)) = 0 at h1
    rwa [map_add, pr hc.symm hm, zero_add, pl hc.symm hcC] at h1
  subst hc0
  rw [add_zero] at hx ⊢
  have hm' := hm
  rw [Finset.sup_eq_iSup] at hm'
  obtain ⟨a, ha⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ m).1 hm'
  have key : ∀ W ∈ T, W ∉ J → (a W : V.Y) = 0 := fun W hW hWJ => by
    by_contra hne
    have hcW := compl_erase hi hc hW
    let φ : V.Y →ₗ[ℂ] V.Y := W.subtype ∘ₗ W.projectionOnto _ hcW
    have eφ : ∀ g y, φ (V.π g y) = V.π g (φ y) :=
      proj_eqv (hst W hW) ((IsStableSubmodule₁₀.stable_finset_sup fun W' h' => hst W' (Finset.mem_of_mem_erase h')).sup hC) hcW
    have hv : φ m = a W := by
      rw [← ha, map_sum, Finset.sum_eq_single W]
      · exact pl hcW (a W).2
      · intro W' h' hne'
        have : (a W' : V.Y) ∈ (T.erase W).sup id ⊔ C :=
          Submodule.mem_sup_left (Finset.le_sup (f := id) (Finset.mem_erase.2 ⟨hne', h'⟩) (a W').2)
        change W.subtype (W.projectionOnto _ hcW (a W')) = 0
        rw [pr hcW this, map_zero]
      · exact fun h => absurd hW h
    exact hWJ (hJ W hW φ eφ (fun y => (W.projectionOnto _ hcW y).2)
      (irr_inj hX eφ ⟨m, hx, by rw [hv]; exact hne⟩))
  rw [← ha]
  refine Submodule.sum_mem _ fun W hW => ?_
  by_cases hWJ : W ∈ J
  · exact Finset.le_sup (f := id) hWJ (a W).2
  · rw [key W hW hWJ]; exact zero_mem _
end compl
end QuaternionJacquetLanglands.LevelFixedVectors₃
end
end
section
open scoped Classical
open MeasureTheory
open AutomorphicComparison (Rp)
open SimpleTraceFormula (opR trR IsLocallyConstantCompactSupport₂ BiInv finiteRankTrace₃)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.LevelFixedVectors₃
section iso
variable {H : Type} [Group H]
theorem repIso_refl (ρ : Rp H) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ := ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
theorem repIso_symm₄ {ρ ρ' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun g y => e.injective (by simp [he])⟩
theorem repIso_trans₃ {ρ ρ' ρ'' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (h' : AutomorphicRepresentationsGL.IsIsomorphicRep ρ' ρ'') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun g y => by simp [he, he']⟩
theorem fixes_iso {ρ ρ' : Rp H} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') {K : Subgroup H} (hf : AutomorphicRepresentationsGL.Fixes ρ K) : AutomorphicRepresentationsGL.Fixes ρ' K := by
  obtain ⟨e, he⟩ := h
  obtain ⟨y, y0, hy⟩ := hf
  exact ⟨e y, fun z => y0 (e.injective (by simpa using z)), fun k hk => by rw [← he, hy k hk]⟩
end iso
section ind
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] {μ : Measure G} [SimpleTraceFormula.IsTwoSidedHaarMeasure μ]
theorem trace_eq_zero_of_not_fixes {ρ : Rp G} (hs : SymplecticTransfer.Smooth ρ.π) {K : Subgroup G} {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv K f)
    (h : ¬ AutomorphicRepresentationsGL.Fixes ρ K) : trR μ ρ f = 0 := by
  have : opR μ ρ f = 0 := LinearMap.ext fun y => by
    by_contra z
    exact h ⟨_, z, fun k hk => SimpleTraceFormula.SmoothConvolutionOperator.op_mem hs hf hb y k hk⟩
  rw [SimpleTraceFormula.trR, this, SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_zero]
theorem group_ind (hI : QuaternionJacquetLanglands.CharacterIndependenceAtLevel) (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) {K : Subgroup G} (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    {ι : Type} (I : Finset ι) (σ : ι → Rp G) (b : ι → ℂ) (ρ₀ : Rp G)
    (hσ : ∀ i ∈ I, (σ i).Good ∧ SymplecticTransfer.Admis (σ i).π) (hρ : ρ₀.Good ∧ SymplecticTransfer.Admis ρ₀.π ∧ AutomorphicRepresentationsGL.Fixes ρ₀ K)
    (h : ∀ f, IsLocallyConstantCompactSupport₂ f → BiInv K f → ∑ i ∈ I, b i * trR μ (σ i) f = 0) :
    ∑ i ∈ I.filter (fun i => AutomorphicRepresentationsGL.IsIsomorphicRep (σ i) ρ₀), b i = 0 := by
  let R : Option I → Rp G := fun o => o.elim ρ₀ (fun i => σ i.1)
  have hR : ∀ o, (R o).Good ∧ SymplecticTransfer.Admis (R o).π := by
    rintro (_ | i)
    exacts [⟨hρ.1, hρ.2.1⟩, hσ i.1 i.2]
  let P := {o : Option I // AutomorphicRepresentationsGL.Fixes (R o) K}
  let s : Setoid P := ⟨fun a b => AutomorphicRepresentationsGL.IsIsomorphicRep (R a.1) (R b.1),
    ⟨fun a => repIso_refl _, fun h => repIso_symm₄ h, fun h h' => repIso_trans₃ h h'⟩⟩
  let Q := Quotient s
  let _ : Fintype Q := Fintype.ofFinite Q
  let ρ' : Q → Rp G := fun q => R q.out.1
  let p0 : P := ⟨none, hρ.2.2⟩
  let c : Q → ℂ := fun q => ∑ i : I, if h : AutomorphicRepresentationsGL.Fixes (σ i.1) K then
    (if Quotient.mk s ⟨some i, h⟩ = q then b i.1 else 0) else 0
  have hsum : ∀ f, IsLocallyConstantCompactSupport₂ f → BiInv K f → ∑ q, c q * trR μ (ρ' q) f = 0 := fun f hf hb => by
    rw [← h f hf hb, ← Finset.sum_coe_sort I]
    simp only [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : AutomorphicRepresentationsGL.Fixes (σ i.1) K
    · simp only [dif_pos hx, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq (Finset.univ) (Quotient.mk s ⟨some i, hx⟩), if_pos (Finset.mem_univ _)]
      congr 1
      have e : AutomorphicRepresentationsGL.IsIsomorphicRep (ρ' (Quotient.mk s ⟨some i, hx⟩)) (σ i.1) :=
        Quotient.exact (s := s) (Quotient.out_eq (Quotient.mk s ⟨some i, hx⟩))
      exact SimpleTraceFormula.SmoothConvolutionOperator.tr_iso (hR _).1.1 e hf
    · simp only [dif_neg hx, zero_mul, Finset.sum_const_zero]
      rw [trace_eq_zero_of_not_fixes (hσ i.1 i.2).1.1 hf hb hx, mul_zero]
  have hc0 : c = 0 := hI G μ lg K Q ρ' c ho hc (fun q => ⟨(hR _).1, (hR _).2, q.out.2⟩)
    (fun k k' e => by
      rw [← Quotient.out_eq k, ← Quotient.out_eq k']
      exact Quotient.sound (s := s) e) hsum
  have h0 : c (Quotient.mk s p0) = 0 := congrFun hc0 _
  have h0' : (∑ i : I, if h : AutomorphicRepresentationsGL.Fixes (σ i.1) K then
      (if Quotient.mk s ⟨some i, h⟩ = Quotient.mk s p0 then b i.1 else 0) else 0) = 0 := h0
  rw [Finset.sum_filter, ← Finset.sum_coe_sort I]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0'
  by_cases hi : AutomorphicRepresentationsGL.IsIsomorphicRep (σ i.1) ρ₀
  · have hx : AutomorphicRepresentationsGL.Fixes (σ i.1) K := fixes_iso (repIso_symm₄ hi) hρ.2.2
    rw [if_pos hi, dif_pos hx, if_pos (Quotient.sound (s := s) hi)]
  · rw [if_neg hi]
    split_ifs with hx e
    · exact absurd (Quotient.exact (s := s) e) hi
    · rfl
    · rfl
end ind
section places
variable {P : Type} {G : P → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)] [∀ w, MeasurableSpace (G w)]
  [∀ w, SimpleTraceFormula.LG (G w)] (μ : ∀ w, Measure (G w)) [∀ w, SimpleTraceFormula.IsTwoSidedHaarMeasure (μ w)]
theorem sep_places (hI : QuaternionJacquetLanglands.CharacterIndependenceAtLevel) (lg : ∀ w, LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (G w)) (K : ∀ w, Subgroup (G w))
    (ho : ∀ w, IsOpen (K w : Set (G w))) (hc : ∀ w, IsCompact (K w : Set (G w))) {ι : Type} (T : Finset P)
    (I : Finset ι) (σ : ι → ∀ w, Rp (G w)) (ρ : ∀ w, Rp (G w)) (b : ι → ℂ)
    (hσ : ∀ i ∈ I, ∀ w ∈ T, (σ i w).Good ∧ SymplecticTransfer.Admis (σ i w).π)
    (hρ : ∀ w ∈ T, (ρ w).Good ∧ SymplecticTransfer.Admis (ρ w).π ∧ AutomorphicRepresentationsGL.Fixes (ρ w) (K w))
    (h : ∀ f : ∀ w, G w → ℂ, (∀ w ∈ T, IsLocallyConstantCompactSupport₂ (f w) ∧ BiInv (K w) (f w)) →
      ∑ i ∈ I, b i * ∏ w ∈ T, trR (μ w) (σ i w) (f w) = 0) :
    ∑ i ∈ I.filter (fun i => ∀ w ∈ T, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (ρ w)), b i = 0 := by
  induction T using Finset.induction_on generalizing I with
  | empty => simpa using h (fun _ _ => 0) (by simp)
  | insert w₀ T hw ih =>
    have step : ∀ f : ∀ w, G w → ℂ, (∀ w ∈ T, IsLocallyConstantCompactSupport₂ (f w) ∧ BiInv (K w) (f w)) →
        ∑ i ∈ I.filter (fun i => AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w₀) (ρ w₀)), b i * ∏ w ∈ T, trR (μ w) (σ i w) (f w) = 0 := by
      intro f hf
      refine group_ind (μ := μ w₀) hI (lg w₀) (ho w₀) (hc w₀) I (fun i => σ i w₀) _ (ρ w₀)
        (fun i hi => hσ i hi w₀ (Finset.mem_insert_self _ _)) (hρ w₀ (Finset.mem_insert_self _ _)) fun g hg hb => ?_
      have := h (Function.update f w₀ g) (fun w hw' => by
        rcases Finset.mem_insert.1 hw' with rfl | h'
        · simpa using ⟨hg, hb⟩
        · have : w ≠ w₀ := fun e => hw (e ▸ h')
          simpa [Function.update_of_ne this] using hf w h')
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.prod_insert hw, Function.update_self, mul_assoc, mul_comm (trR _ _ g)]
      congr 2
      exact Finset.prod_congr rfl fun w h' => by
        rw [Function.update_of_ne (show w ≠ w₀ from fun e => hw (e ▸ h'))]
    have := ih (I.filter (fun i => AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w₀) (ρ w₀)))
      (fun i hi w h' => hσ i (Finset.mem_of_mem_filter i hi) w (Finset.mem_insert_of_mem h'))
      (fun w h' => hρ w (Finset.mem_insert_of_mem h')) step
    rw [Finset.filter_filter] at this
    rw [← this]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
    simp
end places
section pow
theorem pow_cancel (hC : SimpleTraceFormula.WeylConeCharacterIndependence) (A B : Multiset ℂ) (hA : ∀ x ∈ A, x ≠ 0) (hB : ∀ x ∈ B, x ≠ 0) (ε : ℂ)
    (h : ∀ m : ℕ, 0 < m → (A.map (· ^ m)).sum = ε * (B.map (· ^ m)).sum) : (A.card : ℂ) = ε * B.card := by
  let s := (A + B).toFinset
  have sA : ∀ (f : ℂ → ℂ), (A.map f).sum = ∑ x ∈ s, (A.count x : ℂ) * f x := fun f => by
    rw [Finset.sum_multiset_map_count]
    refine (Finset.sum_subset (fun x hx => ?_) fun x _ hx => ?_).trans (Finset.sum_congr rfl fun x _ => by simp)
    · simp only [s, Multiset.mem_toFinset, Multiset.mem_add]; exact Or.inl (Multiset.mem_toFinset.1 hx)
    · rw [Multiset.count_eq_zero_of_notMem (fun z => hx (Multiset.mem_toFinset.2 z)), zero_smul]
  have sB : ∀ (f : ℂ → ℂ), (B.map f).sum = ∑ x ∈ s, (B.count x : ℂ) * f x := fun f => by
    rw [Finset.sum_multiset_map_count]
    refine (Finset.sum_subset (fun x hx => ?_) fun x _ hx => ?_).trans (Finset.sum_congr rfl fun x _ => by simp)
    · simp only [s, Multiset.mem_toFinset, Multiset.mem_add]; exact Or.inr (Multiset.mem_toFinset.1 hx)
    · rw [Multiset.count_eq_zero_of_notMem (fun z => hx (Multiset.mem_toFinset.2 z)), zero_smul]
  have hs0 : ∀ x ∈ s, x ≠ 0 := fun x hx => by
    rcases Multiset.mem_add.1 (Multiset.mem_toFinset.1 hx) with h | h
    exacts [hA x h, hB x h]
  let e : ℂ → Unit → Fin 2 → ℂ := fun x _ => ![x, x⁻¹]
  have einj : Function.Injective e := fun x y h => by simpa [e] using congrFun (congrFun h ()) 0
  let c : (Unit → Fin 2 → ℂ) → ℂ := fun α => (A.count (α () 0) : ℂ) - ε * B.count (α () 0)
  have key := hC Unit 2 (s.image e) c (fun α hα u i => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hα
    fin_cases i
    · exact hs0 x hx
    · exact inv_ne_zero (hs0 x hx)) (fun a ha => by
    have hlt : a () 1 < a () 0 := ha () (by decide)
    obtain ⟨m, hm, em⟩ : ∃ m : ℕ, 0 < m ∧ a () 0 - a () 1 = m :=
      ⟨(a () 0 - a () 1).toNat, by omega, by omega⟩
    rw [Finset.sum_image fun x _ y _ h => einj h]
    have hm' := h m hm
    rw [sA, sB, Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hm'
    rw [← hm']
    refine Finset.sum_congr rfl fun x hx => ?_
    have hp : ∏ u : Unit, ∏ i : Fin 2, e x u i ^ a u i = x ^ m := by
      have : x ^ (m : ℤ) = x ^ a () 0 * x⁻¹ ^ a () 1 := by
        rw [← em, zpow_sub₀ (hs0 x hx), inv_zpow, div_eq_mul_inv]
      rw [zpow_natCast] at this
      simp [e, Fin.prod_univ_two, this]
    rw [hp]
    simp only [c, e]
    simp
    ring)
  have cnt : ∀ x ∈ s, (A.count x : ℂ) = ε * B.count x := fun x hx => by
    have := key (e x) (Finset.mem_image_of_mem _ hx)
    simpa [c, e, sub_eq_zero] using this
  have cA : (A.card : ℂ) = ∑ x ∈ s, (A.count x : ℂ) := by
    simpa using sA (fun _ => 1)
  have cB : (B.card : ℂ) = ∑ x ∈ s, (B.count x : ℂ) := by
    simpa using sB (fun _ => 1)
  rw [cA, cB, Finset.mul_sum]
  exact Finset.sum_congr rfl cnt
end pow
end QuaternionJacquetLanglands.LevelFixedVectors₃
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.TensorProductTraces
open SimpleTraceFormula.SmoothConvolutionOperator
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {μ : Measure G} [IsTwoSidedHaarMeasure μ]
theorem bi_left {K : Subgroup G} {e h : G → ℂ} (he : BiInv K e) {k : G} (hk : k ∈ K) (x : G) :
    (∫ y, e y * h (y⁻¹ * (k * x)) ∂μ) = ∫ y, e y * h (y⁻¹ * x) ∂μ := by
  rw [← integral_mul_left_eq_self _ k]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change e (k * y) * h ((k * y)⁻¹ * (k * x)) = _
  rw [(he k hk y).1]
  simp [mul_assoc]
theorem bi_right {K : Subgroup G} {e h : G → ℂ} (he : BiInv K e) {k : G} (hk : k ∈ K) (x : G) :
    (∫ y, h y * e (y⁻¹ * (x * k)) ∂μ) = ∫ y, h y * e (y⁻¹ * x) ∂μ := by
  refine integral_congr_ae (.of_forall fun y => ?_)
  change h y * e (y⁻¹ * (x * k)) = _
  rw [← mul_assoc, (he k hk _).2]
end QuaternionJacquetLanglands.TensorProductTraces
namespace QuaternionJacquetLanglands
open SimpleTraceFormula.SmoothConvolutionOperator TensorProductTraces
theorem characterIndependenceAtLevel_holds : CharacterIndependenceAtLevel := fun G _ _ _ _ μ _ lg K ι _ ρ c ho hc hρ hn h => funext fun k₀ => by
  obtain ⟨y, hy0, hK⟩ := (hρ k₀).2.2
  have := fun k => SymplecticTransfer.LB.fd_adm (hρ k).2.1 ho
  obtain ⟨r, hr⟩ := dens_fam ρ (fun k => (hρ k).1.2) hn k₀ fun k => SymplecticTransfer.LB.fx (ρ k).π K
  have d := doubleCoset_locConstCompact (G := G) ho hc
  obtain ⟨f, hf, e⟩ := ex_left (μ := μ) d r
  have hf1 := IsLocallyConstantCompactSupport.cv (μ := μ) lg hf d
  obtain ⟨f2, hf2, bi, o⟩ : ∃ f2 : G → ℂ, IsLocallyConstantCompactSupport₂ f2 ∧ BiInv K f2 ∧ ∀ k, opR μ (ρ k) f2 =
      opR μ (ρ k) (doubleCosetIndicator₄ K 1) * ((ρ k).π.asAlgebraHom r * opR μ (ρ k) (doubleCosetIndicator₄ K 1)) * opR μ (ρ k) (doubleCosetIndicator₄ K 1) := by
    refine ⟨_, IsLocallyConstantCompactSupport.cv (μ := μ) lg d hf1, fun k hk x => ⟨bi_left (μ := μ)
      (h := fun g => ∫ z, f z * doubleCosetIndicator₄ K 1 (z⁻¹ * g) ∂μ) subgroupIndicator_biInvariant hk x, ?_⟩, fun k => ?_⟩
    · refine integral_congr_ae (.of_forall fun y => ?_)
      change _ * (∫ z, f z * doubleCosetIndicator₄ K 1 (z⁻¹ * (y⁻¹ * (x * k))) ∂μ) = _ * ∫ z, f z * doubleCosetIndicator₄ K 1 (z⁻¹ * (y⁻¹ * x)) ∂μ
      rw [← mul_assoc y⁻¹, bi_right subgroupIndicator_biInvariant hk]
    · have s := (hρ k).1.1
      rw [convolutionOperator_convolution lg s d hf1, convolutionOperator_convolution lg s hf d, e _ s]; simp only [mul_assoc]
  set V : ℂ := (μ.real (K : Set G) : ℂ) with hV
  have e' : ∀ k, trR μ (ρ k) f2 = if k = k₀ then V ^ 2 * trR μ (ρ k) (doubleCosetIndicator₄ K 1) else 0 := fun k => by
    have s := (hρ k).1.1
    have mem : ∀ y, opR μ (ρ k) (doubleCosetIndicator₄ K 1) y ∈ SymplecticTransfer.LB.fx (ρ k).π K := op_mem s d subgroupIndicator_biInvariant
    have o' : opR μ (ρ k) f2 = if k = k₀ then opR μ (ρ k) ((V ^ 2) • doubleCosetIndicator₄ K 1 + 0) else 0 := by
      rw [o]
      ext y
      have := hr k _ (mem (opR μ (ρ k) (doubleCosetIndicator₄ K 1) y))
      simp only [Module.End.mul_apply, this]
      split_ifs with hk
      · rw [op_lin s d isLocallyConstantCompactSupport_zero, op_zero s, add_zero, LinearMap.smul_apply,
          opR_dcf_eq_smul_of_fixed (μ := μ) s ho hc (mem (opR μ (ρ k) (doubleCosetIndicator₄ K 1) y))]
        have h2 : opR μ (ρ k) (doubleCosetIndicator₄ K 1) (opR μ (ρ k) (doubleCosetIndicator₄ K 1) y) = _ := opR_dcf_eq_smul_of_fixed (μ := μ) s ho hc (mem y)
        rw [h2, smul_smul, hV, pow_two]
      · simp
    rw [trR, o']
    split_ifs with hk
    · have z : trR μ (ρ k) 0 = 0 := by rw [trR, op_zero s]; exact SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_zero (V := (ρ k).Y)
      rw [← trR, tr_lin lg (hρ k).2.1 d isLocallyConstantCompactSupport_zero, z, add_zero]
    · exact SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_zero (V := (ρ k).Y)
  have := h f2 hf2 bi
  simp only [e', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, trR_dcf_eq_measureReal_mul_finrank (hρ _).2.1 ho hc] at this
  refine (mul_eq_zero.1 this).resolve_right (mul_ne_zero (pow_ne_zero _ (vol_ne ho hc))
    (mul_ne_zero (vol_ne ho hc) (Nat.cast_ne_zero.2 fun z => hy0 ?_)))
  have hK' : y ∈ SymplecticTransfer.LB.fx (ρ k₀).π K := hK
  rwa [Submodule.finrank_eq_zero.1 z] at hK'
end QuaternionJacquetLanglands
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR finiteRankTrace₃)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Fixes Iw)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.LevelFixedVectors₃
section v
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {μ : Measure (GLv (Fin 2) v)}
  [LG (GLv (Fin 2) v)] [IsTwoSidedHaarMeasure μ]
theorem lam_ex (hS : SatakeTransformFacts) (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GLv (Fin 2) v)) (hμ : μ.IsHaarMeasure) (h1 : μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1)
    {p : GLv (Fin 2) v → ℂ} (hp : IsSphericalTestFunction v p) (σ : Rp (GLv (Fin 2) v)) (hg : σ.Good) (ha : SymplecticTransfer.Admis σ.π) :
    ∃ l : ℂ, (∀ x, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), σ.π k x = x) → opR μ σ p x = l • x) ∧
      ∀ y, IsSphericalTestFunction v y → trR μ σ (cv μ y p) = l * trR μ σ y := by
  have hs := (hS F v μ hμ h1).2 p hp
  by_cases hf : σ.Sph
  · obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex hg hf
    obtain ⟨l, hl⟩ : ∃ l : ℂ, ∀ x, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), σ.π k x = x) → opR μ σ p x = l • x :=
      ⟨_, fun x hx => hs.2.2 σ α hg hα x hx⟩
    refine ⟨l, hl, fun y hy => ?_⟩
    have hcv : opR μ σ (cv μ y p) = opR μ σ y * opR μ σ p := SimpleTraceFormula.SmoothConvolutionOperator.convolutionOperator_convolution lg hg.1 hy.1 hp.1
    obtain ⟨U, hU, hx⟩ := ha.2 _ SymplecticTransfer.integralGLSubgroup_open
    have hPU : SymplecticTransfer.LB.fx σ.π (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) ≤ U := fun x h => hx x h
    have : FiniteDimensional ℂ (SymplecticTransfer.LB.fx σ.π (SymplecticTransfer.IntegralGLSubgroup v (Fin 2))) := Submodule.finiteDimensional_of_le hPU
    have hA : ∀ x, opR μ σ y x ∈ SymplecticTransfer.LB.fx σ.π (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) := SimpleTraceFormula.SmoothConvolutionOperator.op_mem hg.1 hy.1 hy.2
    have hB : ∀ x, (opR μ σ y * opR μ σ p) x ∈ SymplecticTransfer.LB.fx σ.π (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) := fun x => hA _
    have key : LinearMap.restrict (p := SymplecticTransfer.LB.fx σ.π (SymplecticTransfer.IntegralGLSubgroup v (Fin 2))) (q := SymplecticTransfer.LB.fx σ.π (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)))
        (opR μ σ y * opR μ σ p) (fun x _ => hB x) = l • LinearMap.restrict (p := SymplecticTransfer.LB.fx σ.π (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)))
        (q := SymplecticTransfer.LB.fx σ.π (SymplecticTransfer.IntegralGLSubgroup v (Fin 2))) (opR μ σ y) (fun x _ => hA x) := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      change opR μ σ y (opR μ σ p x) = l • opR μ σ y x
      rw [hl x x.2, map_smul]
    rw [SimpleTraceFormula.trR, SimpleTraceFormula.trR, hcv, SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_eq_trace_restrict₂ _ _ hB, SimpleTraceFormula.SmoothConvolutionOperator.finiteRankTrace_eq_trace_restrict₂ _ _ hA, key, map_smul, smul_eq_mul]
  · refine ⟨0, fun x hx => ?_, fun y hy => ?_⟩
    · by_cases x0 : x = 0
      · rw [x0, map_zero, smul_zero]
      · exact absurd ⟨x, x0, hx⟩ hf
    · rw [trace_eq_zero_of_not_fixes hg.1 (hs.2.1 y hy).1.1 (hs.2.1 y hy).1.2 hf, zero_mul]
theorem spherical_convolution_indicator_integralGL2 (h1 : μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1) {p : GLv (Fin 2) v → ℂ} (hp : IsSphericalTestFunction v p) :
    cv μ p (doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) 1) = p := by
  funext g
  have hm : MeasurableSet (SymplecticTransfer.IntegralGLSubgroup v (Fin 2) : Set (GLv (Fin 2) v)) := SymplecticTransfer.integralGLSubgroup_open.measurableSet
  have e : ∀ z, p (g * z) * doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) 1 ((g * z)⁻¹ * g) =
      (SymplecticTransfer.IntegralGLSubgroup v (Fin 2) : Set (GLv (Fin 2) v)).indicator (fun _ => p g) z := fun z => by
    have hz : (g * z)⁻¹ * g = z⁻¹ := by group
    rw [hz, SimpleTraceFormula.SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator]
    by_cases h : z ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2)
    · rw [Set.indicator_of_mem (show z⁻¹ ∈ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2) : Set _) from inv_mem h),
        Set.indicator_of_mem (show z ∈ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2) : Set _) from h), (hp.2 z h g).2]
      simp
    · rw [Set.indicator_of_notMem (show z⁻¹ ∉ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2) : Set _) from fun h' => h (by simpa using inv_mem h')),
        Set.indicator_of_notMem (show z ∉ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2) : Set _) from h), mul_zero]
  change ∫ z, p z * doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) 1 (z⁻¹ * g) ∂μ = p g
  rw [← integral_mul_left_eq_self _ g]
  simp only [e]
  rw [integral_indicator_const _ hm, Measure.real, h1]
  simp
theorem lam_nz (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (GLv (Fin 2) v)) (h1 : μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1) {p : GLv (Fin 2) v → ℂ} (hp : IsSphericalTestFunction v p)
    {ρ : Rp (GLv (Fin 2) v)} (hs : SymplecticTransfer.Smooth ρ.π) {l : ℂ}
    (hl : ∀ x, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ρ.π k x = x) → opR μ ρ p x = l • x) (h0 : opR μ ρ p ≠ 0) : l ≠ 0 := by
  intro z
  apply h0
  have hK : IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) (1 : GLv (Fin 2) v)) := SimpleTraceFormula.SmoothConvolutionOperator.doubleCoset_locConstCompact SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact
  have hc : opR μ ρ (cv μ p (doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) 1)) = opR μ ρ p * opR μ ρ (doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) 1) :=
    SimpleTraceFormula.SmoothConvolutionOperator.convolutionOperator_convolution lg hs hp.1 hK
  rw [spherical_convolution_indicator_integralGL2 h1 hp] at hc
  refine LinearMap.ext fun y => ?_
  rw [hc, Module.End.mul_apply, hl _ (SimpleTraceFormula.SmoothConvolutionOperator.op_mem hs hK SimpleTraceFormula.SmoothConvolutionOperator.subgroupIndicator_biInvariant y), z, zero_smul]
  simp
theorem lam_iso {σ σ' : Rp (GLv (Fin 2) v)} (hs : SymplecticTransfer.Smooth σ.π) (hs' : SymplecticTransfer.Smooth σ'.π) {p : GLv (Fin 2) v → ℂ}
    (hp : IsLocallyConstantCompactSupport₂ p) (h : AutomorphicRepresentationsGL.IsIsomorphicRep σ σ') (hf : Fixes σ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2))) {l l' : ℂ}
    (hl : ∀ x, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), σ.π k x = x) → opR μ σ p x = l • x)
    (hl' : ∀ x, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), σ'.π k x = x) → opR μ σ' p x = l' • x) : l = l' := by
  obtain ⟨x, x0, hx⟩ := hf
  obtain ⟨e, he⟩ := h
  have h1 := SimpleTraceFormula.SmoothConvolutionOperator.op_map (μ := μ) hs hs' hp (e : σ.Y →ₗ[ℂ] σ'.Y) he x
  rw [hl x hx, hl' _ (fun k hk => by
    have := he k x
    rw [hx k hk] at this
    exact this.symm)] at h1
  have h2 : (l - l') • e x = 0 := by
    rw [sub_smul, sub_eq_zero]
    simpa using h1
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact sub_eq_zero.1 h3
  · exact absurd (e.map_eq_zero_iff.1 h3) x0
end v
section u
variable {F : Type} [Field F] [NumberField F] (u : Pl F) (ν : Measure (GLv (Fin 2) u)) [LG (GLv (Fin 2) u)] [IsTwoSidedHaarMeasure ν]
def IwahoriTraceFactor (m : ℕ) : ℂ := ν.real (Iw u 2) * (SymplecticTransfer.qv u : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB 2 i * ((![(m : ℤ), 0] : Fin 2 → ℤ) i : ℂ))
theorem Dm_ne_zero_of_isOpen_isCompact_Iw (ho : IsOpen (Iw u 2 : Set (GLv (Fin 2) u))) (hc : IsCompact (Iw u 2 : Set (GLv (Fin 2) u))) (m : ℕ) :
    IwahoriTraceFactor u ν m ≠ 0 := by
  have hq : (SymplecticTransfer.qv u : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ u
  refine mul_ne_zero (SimpleTraceFormula.SmoothConvolutionOperator.vol_ne ho hc) ?_
  rw [Complex.cpow_def_of_ne_zero hq]
  exact Complex.exp_ne_zero _
theorem tr_u (hT : SimpleTraceFormula.IwahoriDoubleCosetTrace) (σ : Rp (GLv (Fin 2) u)) (hg : σ.Good) : ∃ M : Multiset ℂ, (∀ x ∈ M, x ≠ 0) ∧
    M.card = Module.finrank ℂ (Representation.invariants (σ.π.comp (Iw u 2).subtype)) ∧
    ∀ m : ℕ, 0 < m → trR ν σ (doubleCosetIndicator₄ (Iw u 2) (SymplecticTransfer.tμ 2 u ![(m : ℤ), 0])) = IwahoriTraceFactor u ν m * (M.map (· ^ m)).sum := by
  have hq : (SymplecticTransfer.qv u : ℂ) ≠ 0 := by exact_mod_cast SymplecticTransfer.residueCard_ne_zero₄ u
  obtain ⟨M, hz, hc, ht, -, -⟩ := hT F u 2 ν (by norm_num) σ hg
  refine ⟨M.map fun α => α 0, fun x hx => ?_, by rw [Multiset.card_map, hc], fun m hm => ?_⟩
  · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨z, hz', -⟩ := hz α hα
    rw [hz', Complex.cpow_def_of_ne_zero hq]
    exact Complex.exp_ne_zero _
  · have hs : StrictAnti (![(m : ℤ), 0] : Fin 2 → ℤ) := fun a b h => by
      fin_cases a <;> fin_cases b <;> simp_all
    rw [ht _ hs, IwahoriTraceFactor, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun α _ => ?_
    simp [Fin.prod_univ_two]
end u
end QuaternionJacquetLanglands.LevelFixedVectors₃
end
end
