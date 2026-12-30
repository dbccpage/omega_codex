import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.UnramifiedExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.SpectralExpansions
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
section
open scoped NumberField Classical ComplexConjugate
open NumberField IsDedekindDomain Filter Topology WithZero
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (IdeleGroup₃ FiniteAdeles₄ CP RP principalIdele₂ coE localIdeleEmbedding₂ IntegralFiniteAdeleUnits Uf uC)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.CMHeckeCharacter
open UnitaryTraceFormula.UnramifiedReciprocity
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem exists_mu' (hU : UnitaryLift.Unr E) {v₀ : Pl E} (hv : AutomorphyLiftingStatement.conjPlace E v₀ ≠ v₀) : ∃ μ : AutomorphicRepresentationsGL.Hecke E, IsSplittingCharacter μ ∧
    ∀ w, v₀ ≠ w → v₀ ≠ AutomorphyLiftingStatement.conjPlace E w → ∀ x : (Fv E w)ˣ, ‖x.val‖ = 1 → μ.loc w x = 1 := by
  obtain ⟨ε, h0, -, key, -⟩ := sep hv
  obtain ⟨κ, κU, κn, κr⟩ := ex_kap key (MonoidHom.comp (UnramifiedReciprocity.thH E) (principalIdele₂ E)) (fun q => norm_thetaCharacter _)
    fun q h => th_rat hU q (congrArg Units.val h)
  have κc := cont_of_open κ _ (isOpen_deepLevelSubgroup v₀ h0) κU
  let μ : AutomorphicRepresentationsGL.Hecke E := ⟨UnramifiedReciprocity.thH E * κ.comp (fI E), UnramifiedReciprocity.continuous_thetaCharacter.mul (κc.comp continuous_divIdeleConj), fun q => by
    show UnramifiedReciprocity.thH E _ * κ (fI E _) = 1
    rw [κr]
    exact mul_inv_cancel _⟩
  have μa : ∀ x, μ.χ x = UnramifiedReciprocity.thH E x * κ (fI E x) := fun _ => rfl
  refine ⟨μ, ⟨fun x => ?_, fun w h x => ?_, fun w h x m hx => ?_, fun i z => ?_⟩, fun w a b x hx => ?_⟩
  · rw [μa, Units.val_mul, norm_mul, norm_thetaCharacter, one_mul]
    exact κn _
  · have t1 : UnramifiedReciprocity.thH E (cI E (localIdeleEmbedding₂ w x)) = 1 := by
      rw [ideleConj_localIdele, thetaCharacter_localIdele, inertSign_localIdele_of_conj_ne (fun e => h (DefiniteUnitaryGroup.cPl_inj e)), map_one]
    have t2 : UnramifiedReciprocity.thH E (localIdeleEmbedding₂ w x) = 1 := by rw [thetaCharacter_localIdele, inertSign_localIdele_of_conj_ne h, map_one]
    rw [AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply, μa, μa, ← ideleConj_localIdele, fI_cI_eq_inv, t1, t2, map_inv, one_mul, one_mul]
  · rw [AutomorphicRepresentationsGL.Hecke.loc_apply, μa, κU _ (fI_jI_mem_UU_of_cPl_eq_self h0 hv h x), mul_one, thetaCharacter_localIdele, inertSign_localIdele_of_conj_eq h, log_of_norm x.ne_zero hx]
    simp
  · have e1 : κ (fI E ((1, Pi.mulSingle i z), 1)) = 1 := κU _ (fI_mem_UU_of_snd_eq_one rfl h0)
    rw [μa, e1, mul_one, UnramifiedReciprocity.thetaCharacter_apply, show prZ (1 : (FiniteAdeles₄ E)ˣ) = 1 from map_one (prH E), map_one, mul_one,
      Finset.prod_eq_single i (fun j _ e => by simp [Pi.mulSingle_eq_of_ne e]) (by simp)]
    simp [val_normDivSelf]
  · rw [AutomorphicRepresentationsGL.Hecke.loc_apply, μa, κU _ (fI_jI_mem_UU_of_norm_eq_one h0 a b x hx), mul_one, thetaCharacter_localIdele]
    by_cases h : AutomorphyLiftingStatement.conjPlace E w = w
    · rw [inertSign_localIdele_of_conj_eq h, (norm_one_iff x.ne_zero).1 hx, log_one, zpow_zero, map_one]
    · rw [inertSign_localIdele_of_conj_ne h, map_one]
end UnitaryTraceFormula.CMHeckeCharacter
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace BoxProductExpansion

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a b : ℕ}
variable {W : UnitaryTraceComparison.Half E} {μ : AutomorphicRepresentationsGL.Hecke E} {X : SpectralExpansionFamily E a} {Y : SpectralExpansionFamily E b}

def SpectralExpansionTerm (X : SpectralExpansionFamily E N) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E N) (i : X.ι) : ℂ := X.c i * X.tm W i τ

theorem finite_support_weightedTerm {X : SpectralExpansionFamily E N} (hX : Gd X W) (τ) : (Function.support (SpectralExpansionTerm X W τ)).Finite := hX.fin τ

theorem finsum_box_term_eq_sum_finsum {τ : ProductTestFunction₅ E (a + b)} {u T Ξ} [Fintype Ξ] {t1 : Ξ → ProductTestFunction₅ E a} {t2 : Ξ → ProductTestFunction₅ E b} (d : IsProductDecomposition₂ μ W τ u T Ξ t1 t2)
    (hX : Gd X W) (hY : Gd Y W) (s : Set (X.ι × Y.ι)) :
    ∑ᶠ p ∈ s, X.c p.1 * Y.c p.2 * (SpectralExpansionFamily.box μ X Y).tm W p τ = ∑ ξ, ∑ᶠ p ∈ s, SpectralExpansionTerm X W (t1 ξ) p.1 * SpectralExpansionTerm Y W (t2 ξ) p.2 := by
  have e : ∀ p : X.ι × Y.ι, X.c p.1 * Y.c p.2 * (SpectralExpansionFamily.box μ X Y).tm W p τ = ∑ ξ, SpectralExpansionTerm X W (t1 ξ) p.1 * SpectralExpansionTerm Y W (t2 ξ) p.2 := by
    intro p
    rw [d.2.2 X Y hX hY p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by simp only [SpectralExpansionTerm]; ring
  simp only [e]
  refine finsum_mem_sum_comm_of_finite_support s (fun ξ p => SpectralExpansionTerm X W (t1 ξ) p.1 * SpectralExpansionTerm Y W (t2 ξ) p.2) fun ξ => ?_
  refine ((finite_support_weightedTerm hX (t1 ξ)).prod (finite_support_weightedTerm hY (t2 ξ))).subset fun p hp => ?_
  exact ⟨left_ne_zero_of_mul hp, right_ne_zero_of_mul hp⟩

theorem val_box {τ : ProductTestFunction₅ E (a + b)} {u T Ξ} [Fintype Ξ] {t1 : Ξ → ProductTestFunction₅ E a} {t2 : Ξ → ProductTestFunction₅ E b} (d : IsProductDecomposition₂ μ W τ u T Ξ t1 t2)
    (hX : Gd X W) (hY : Gd Y W) : (SpectralExpansionFamily.box μ X Y).val W τ = ∑ ξ, X.val W (t1 ξ) * Y.val W (t2 ξ) := by
  have h := finsum_box_term_eq_sum_finsum d hX hY {p | True ∧ True}
  have e : {p : X.ι × Y.ι | True ∧ True} = Set.univ := by ext; simp
  calc (SpectralExpansionFamily.box μ X Y).val W τ = ∑ᶠ p ∈ {p : X.ι × Y.ι | True ∧ True}, X.c p.1 * Y.c p.2 * (SpectralExpansionFamily.box μ X Y).tm W p τ := by
        rw [e, finsum_mem_univ]; rfl
    _ = _ := h
    _ = _ := Finset.sum_congr rfl fun ξ _ => (fs_set (fun _ => True) (fun _ => True) _ _ (finite_support_weightedTerm hX _) (finite_support_weightedTerm hY _)).trans
        (by simp [SpectralExpansionFamily.val, SpectralExpansionTerm])

theorem part_pair {τ : ProductTestFunction₅ E (a + b)} {u T Ξ} [Fintype Ξ] {t1 : Ξ → ProductTestFunction₅ E a} {t2 : Ξ → ProductTestFunction₅ E b} (d : IsProductDecomposition₂ μ W τ u T Ξ t1 t2)
    (hX : Gd X W) (hY : Gd Y W) (S lA lB) :
    ∑ᶠ p ∈ {p : X.ι × Y.ι | X.In W S lA p.1 ∧ Y.In W S lB p.2}, X.c p.1 * Y.c p.2 * (SpectralExpansionFamily.box μ X Y).tm W p τ =
      ∑ ξ, X.part W S lA (t1 ξ) * Y.part W S lB (t2 ξ) := by
  rw [finsum_box_term_eq_sum_finsum d hX hY]
  exact Finset.sum_congr rfl fun ξ _ => fs_set _ _ _ _ (finite_support_weightedTerm hX _) (finite_support_weightedTerm hY _)

section sys
variable (W) in
def tg (S : Finset (Pl E)) (l : Pl E → Multiset ℂ) : Pl E → Option (Multiset ℂ) :=
  fun w => if w ∈ W.W ∧ w ∉ S then some (l w) else none
variable (W) in
def sg (X : SpectralExpansionFamily E N) (S : Finset (Pl E)) (i : X.ι) : Pl E → Option (Multiset ℂ) :=
  fun w => if w ∈ W.W ∧ w ∉ S then X.s i w else none

theorem in_iff {X : SpectralExpansionFamily E N} {S l i} : X.In W S l i ↔ sg W X S i = tg W S l := by
  constructor
  · intro h
    funext w
    by_cases c : w ∈ W.W ∧ w ∉ S
    · simp only [sg, tg, if_pos c]; exact h w c.1 c.2
    · simp only [sg, tg, if_neg c]
  · intro h w hw hS
    have := congrFun h w
    simpa only [sg, tg, if_pos (And.intro hw hS)] using this

theorem part_eq {X : SpectralExpansionFamily E N} {S l} (τ) : X.part W S l τ = ∑ᶠ i ∈ {i | sg W X S i = tg W S l}, SpectralExpansionTerm X W τ i := by
  have : {i | X.In W S l i} = {i | sg W X S i = tg W S l} := Set.ext fun i => in_iff
  unfold SpectralExpansionFamily.part
  rw [this]; rfl

theorem tg_congr_outside {S} {l l' : Pl E → Multiset ℂ} (h : ∀ w ∈ W.W, w ∉ S → l w = l' w) : tg W S l = tg W S l' := by
  funext w
  by_cases c : w ∈ W.W ∧ w ∉ S
  · simp only [tg, if_pos c, h w c.1 c.2]
  · simp only [tg, if_neg c]

def Qb (μ : AutomorphicRepresentationsGL.Hecke E) (a b : ℕ) (W : UnitaryTraceComparison.Half E) (S : Finset (Pl E)) (lam : Pl E → Multiset ℂ) (A B : Pl E → Option (Multiset ℂ)) : Prop :=
  ∀ w ∈ W.W, w ∉ S → ((A w).bind fun α => (B w).map fun β => twistedParameterSum μ a b w α β) = some (lam w)

theorem box_in {S lam p} : (SpectralExpansionFamily.box μ X Y).In W S lam p ↔ Qb μ a b W S lam (sg W X S p.1) (sg W Y S p.2) := by
  refine forall₂_congr fun w hw => imp_congr_right fun hS => ?_
  simp only [sg, if_pos (And.intro hw hS)]
  rfl

theorem sys_of {S lam i j} (hq : Qb μ a b W S lam (sg W X S i) (sg W Y S j)) : ∃ lA lB, sg W X S i = tg W S lA ∧
    sg W Y S j = tg W S lB ∧ ∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ a b w (lA w) (lB w) := by
  have key : ∀ w ∈ W.W, w ∉ S → ∃ α β, X.s i w = some α ∧ Y.s j w = some β ∧ lam w = twistedParameterSum μ a b w α β := by
    intro w hw hS
    have h := hq w hw hS
    simp only [sg, if_pos (And.intro hw hS)] at h
    cases h1 : X.s i w with
    | none => simp [h1] at h
    | some α =>
      cases h2 : Y.s j w with
      | none => simp [h1, h2] at h
      | some β =>
        simp only [h1, h2, Option.bind_some, Option.map_some, Option.some.injEq] at h
        exact ⟨α, β, rfl, rfl, h.symm⟩
  refine ⟨fun w => (X.s i w).getD 0, fun w => (Y.s j w).getD 0, ?_, ?_, fun w hw hS => ?_⟩
  · funext w
    by_cases c : w ∈ W.W ∧ w ∉ S
    · obtain ⟨α, β, h1, h2, h3⟩ := key w c.1 c.2
      simp [sg, tg, c, h1]
    · simp only [sg, tg, if_neg c]
  · funext w
    by_cases c : w ∈ W.W ∧ w ∉ S
    · obtain ⟨α, β, h1, h2, h3⟩ := key w c.1 c.2
      simp [sg, tg, c, h2]
    · simp only [sg, tg, if_neg c]
  · obtain ⟨α, β, h1, h2, h3⟩ := key w hw hS
    simp [h1, h2, h3]

theorem part_box {τ : ProductTestFunction₅ E (a + b)} {u T Ξ} [Fintype Ξ] {t1 : Ξ → ProductTestFunction₅ E a} {t2 : Ξ → ProductTestFunction₅ E b} (d : IsProductDecomposition₂ μ W τ u T Ξ t1 t2)
    (hX : Gd X W) (hY : Gd Y W) (S lam) : (SpectralExpansionFamily.box μ X Y).part W S lam τ = ∑ ξ,
      ∑ ab ∈ ((finite_support_weightedTerm hX (t1 ξ)).toFinset.image (sg W X S) ×ˢ (finite_support_weightedTerm hY (t2 ξ)).toFinset.image (sg W Y S)).filter
        (fun ab => Qb μ a b W S lam ab.1 ab.2),
      (∑ᶠ i ∈ {i | sg W X S i = ab.1}, SpectralExpansionTerm X W (t1 ξ) i) * ∑ᶠ j ∈ {j | sg W Y S j = ab.2}, SpectralExpansionTerm Y W (t2 ξ) j := by
  have hs : {p | (SpectralExpansionFamily.box μ X Y).In W S lam p} = {p : X.ι × Y.ι | Qb μ a b W S lam (sg W X S p.1) (sg W Y S p.2)} :=
    Set.ext fun p => box_in
  have := finsum_box_term_eq_sum_finsum d hX hY {p : X.ι × Y.ι | Qb μ a b W S lam (sg W X S p.1) (sg W Y S p.2)}
  unfold SpectralExpansionFamily.part
  rw [hs]
  refine this.trans (Finset.sum_congr rfl fun ξ _ => ?_)
  exact part_split (sg W X S) (sg W Y S) (Qb μ a b W S lam) _ _ _ _

theorem mem_t {S lam} {F1 : Finset X.ι} {F2 : Finset Y.ι} {ab : (Pl E → Option (Multiset ℂ)) × (Pl E → Option (Multiset ℂ))}
    (h : ab ∈ (F1.image (sg W X S) ×ˢ F2.image (sg W Y S)).filter (fun ab => Qb μ a b W S lam ab.1 ab.2)) :
    ∃ lA lB, ab = (tg W S lA, tg W S lB) ∧ ∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ a b w (lA w) (lB w) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
  obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
  obtain ⟨i, -, e1⟩ := Finset.mem_image.1 h3
  obtain ⟨j, -, e2⟩ := Finset.mem_image.1 h4
  rw [← e1, ← e2] at h2
  obtain ⟨lA, lB, f1, f2, f3⟩ := sys_of h2
  exact ⟨lA, lB, Prod.ext (e1.symm.trans f1) (e2.symm.trans f2), f3⟩

theorem box_nz {τ : ProductTestFunction₅ E (a + b)} {u T Ξ} [Fintype Ξ] {t1 : Ξ → ProductTestFunction₅ E a} {t2 : Ξ → ProductTestFunction₅ E b} (d : IsProductDecomposition₂ μ W τ u T Ξ t1 t2)
    (hX : Gd X W) (hY : Gd Y W) {S lam} (hne : (SpectralExpansionFamily.box μ X Y).part W S lam τ ≠ 0) : ∃ ξ lA lB,
    X.part W S lA (t1 ξ) ≠ 0 ∧ Y.part W S lB (t2 ξ) ≠ 0 ∧ ∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ a b w (lA w) (lB w) := by
  rw [part_box d hX hY] at hne
  obtain ⟨ξ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨ab, hab, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨lA, lB, rfl, h3⟩ := mem_t hab
  exact ⟨ξ, lA, lB, by rw [part_eq]; exact left_ne_zero_of_mul h2, by rw [part_eq]; exact right_ne_zero_of_mul h2, h3⟩

theorem exists_ne_zero_of_finsum_mem_ne_zero₂ {ι : Type} {s : Set ι} {g : ι → ℂ} (h : ∑ᶠ a ∈ s, g a ≠ 0) : ∃ a ∈ s, g a ≠ 0 := by
  by_contra c
  push Not at c
  exact h (by rw [finsum_mem_congr rfl c]; simp)

theorem box_part_eq_sum_mul_part {τ : ProductTestFunction₅ E (a + b)} {u T Ξ} [Fintype Ξ] {t1 : Ξ → ProductTestFunction₅ E a} {t2 : Ξ → ProductTestFunction₅ E b} (d : IsProductDecomposition₂ μ W τ u T Ξ t1 t2)
    (hX : Gd X W) (hY : Gd Y W) {S lam lA lB} (hl : ∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ a b w (lA w) (lB w))
    (uq : ∀ ξ lA' lB', X.part W S lA' (t1 ξ) ≠ 0 → Y.part W S lB' (t2 ξ) ≠ 0 →
      (∀ w ∈ W.W, w ∉ S → lam w = twistedParameterSum μ a b w (lA' w) (lB' w)) → ∀ w ∈ W.W, w ∉ S → lA' w = lA w ∧ lB' w = lB w) :
    (SpectralExpansionFamily.box μ X Y).part W S lam τ = ∑ ξ, X.part W S lA (t1 ξ) * Y.part W S lB (t2 ξ) := by
  rw [part_box d hX hY]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [part_eq, part_eq]
  refine Finset.sum_eq_single (tg W S lA, tg W S lB) (fun ab hab hn => ?_) (fun hn => ?_)
  · by_contra hz
    obtain ⟨lA', lB', rfl, h3⟩ := mem_t hab
    have h4 := uq ξ lA' lB' (by rw [part_eq]; exact left_ne_zero_of_mul hz) (by rw [part_eq]; exact right_ne_zero_of_mul hz) h3
    exact hn (Prod.ext (tg_congr_outside fun w hw hS => (h4 w hw hS).1) (tg_congr_outside fun w hw hS => (h4 w hw hS).2))
  · by_contra hz
    obtain ⟨i, hi, h1⟩ := exists_ne_zero_of_finsum_mem_ne_zero₂ (left_ne_zero_of_mul hz)
    obtain ⟨j, hj, h2⟩ := exists_ne_zero_of_finsum_mem_ne_zero₂ (right_ne_zero_of_mul hz)
    refine hn (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨i, (finite_support_weightedTerm hX _).mem_toFinset.2 h1, hi⟩,
      Finset.mem_image.2 ⟨j, (finite_support_weightedTerm hY _).mem_toFinset.2 h2, hj⟩⟩, fun w hw hS => ?_⟩)
    simp [tg, hw, hS, hl w hw hS]
end sys
end BoxProductExpansion
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace BoxProductExpansion

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N a b : ℕ}
variable {W : UnitaryTraceComparison.Half E} {R : Finset (Pl E)} {μ : AutomorphicRepresentationsGL.Hecke E}

theorem tau_fin (τ : ProductTestFunction₅ E N) : {w | τ.f w ≠ one w N}.Finite := Filter.eventually_cofinite.1 τ.ae

theorem gd_of_ok (ho : LocalOrbitalIntegralBasics) (h0 : HeckePreservesSpherical) (hs : SatakeSystemSeparation) {X : SpectralExpansionFamily E N} (hx : X.Ok W R) : Gd X W where
  lin i w hw := hx.lin i w hw
  un i := by
    filter_upwards [hx.ae i, R.finite_toSet.eventually_cofinite_notMem] with w h1 h2 hw
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 (h1 hw)
    exact (hx.sph i w hw h2 α hα).2.2.1
  fin τ := by
    refine ((hs ho h0 E N W R).1 X (R ∪ (tau_fin τ).toFinset) τ hx Finset.subset_union_left fun w _ hS => ?_).1
    by_contra c
    exact hS (Finset.mem_union_right _ ((tau_fin τ).mem_toFinset.2 c))

theorem finite_support_orbital_classes_of_separable {w : Pl E} (ho : LocalOrbitalIntegralBasics) {P : (Fv E w)[X]} (hP : P.Separable) {f : GLv (Fin N) w → ℂ} (hf : IsCompactConjugationInvariant f) :
    ({c : Quotient (cjK w N) | c.out.val.charpoly = P} ∩
      Function.support fun c : Quotient (cjK w N) => ((Kw w N).relIndex (T0s c.out) : ℂ) * f c.out).Finite := by
  refine ((ho E w N).2.2.2.2.2.2.2.2.1 P (tsupport f) hP hf.1.2).subset ?_
  rintro c ⟨h1, h2⟩
  have h3 : f c.out ≠ 0 := right_ne_zero_of_mul h2
  exact ⟨h1, c.out, subset_tsupport f h3, Quotient.out_eq c⟩

theorem orbitalSum_cl {w : Pl E} (ho : LocalOrbitalIntegralBasics) {P : (Fv E w)[X]} (hP : P.Separable) : IsLinearOnTestFunctions (N := N) (w := w) (SplitOrbitalIntegral P) := by
  intro f f' c hf hf'
  unfold SplitOrbitalIntegral
  have e : ∀ d : Quotient (cjK w N), ((Kw w N).relIndex (T0s d.out) : ℂ) * (c • f + f') d.out =
      c * (((Kw w N).relIndex (T0s d.out) : ℂ) * f d.out) + ((Kw w N).relIndex (T0s d.out) : ℂ) * f' d.out := by
    intro d; simp; ring
  rw [finsum_mem_congr rfl fun d _ => e d, finsum_mem_add_distrib' ?_ (finite_support_orbital_classes_of_separable ho hP hf'), mul_finsum_mem]
  refine (finite_support_orbital_classes_of_separable ho hP hf).subset ?_
  rintro d ⟨h1, h2⟩
  exact ⟨h1, right_ne_zero_of_mul h2⟩

def stX (N : ℕ) (l : Wt E N) : SpectralExpansionFamily E N :=
  ⟨{P : E[X] // IsUnitCircleSeparable N P}, fun P => cf l P.1 * StableOrbitalProduct N P.1, fun P w => SplitOrbitalIntegral (Pw w P.1), fun _ _ => none⟩

theorem st_val (l : Wt E N) (τ : ProductTestFunction₅ E N) : St W l τ = (stX N l).val W τ :=
  (finsum_set_coe_eq_finsum_mem (f := fun P => cf l P * StableOrbitalProduct N P * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w P) (τ.f w)) {P | IsUnitCircleSeparable N P}).symm

theorem stableBoxProduct_eq_box_val (l : Wt E a) (l' : Wt E b) (τ : ProductTestFunction₅ E (a + b)) :
    StableBoxProduct W μ l l' τ = (SpectralExpansionFamily.box μ (stX a l) (stX b l')).val W τ :=
  (finsum_set_coe_eq_finsum_mem (f := fun p : E[X] × E[X] => cf l p.1 * StableOrbitalProduct a p.1 * (cf l' p.2 * StableOrbitalProduct b p.2) *
    ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w p.1) fun x => SplitOrbitalIntegral (Pw w p.2) fun y => leviTransfer μ (τ.f w) x y) {p | IsUnitCircleSeparable a p.1 ∧ IsUnitCircleSeparable b p.2}).symm.trans
  (finsum_comp_equiv (Equiv.subtypeProdEquivProd (p := IsUnitCircleSeparable a) (q := IsUnitCircleSeparable b))
    (f := fun q => (SpectralExpansionFamily.box μ (stX a l) (stX b l')).c q * (SpectralExpansionFamily.box μ (stX a l) (stX b l')).tm W q τ))

theorem ep0 : IsUnitCircleSeparable 0 (1 : E[X]) :=
  ⟨Polynomial.monic_one, Polynomial.natDegree_one, Polynomial.separable_one, fun φ z h => by
    simp [Polynomial.IsRoot] at h⟩

def unitProductTestFunction (ho : LocalOrbitalIntegralBasics) (N : ℕ) : ProductTestFunction₅ E N :=
  ⟨fun w => one w N, fun w => (ho E w N).2.2.2.1, Filter.Eventually.of_forall fun _ => rfl⟩

theorem expansionFactorConditions_stX (hin : LocalInputs₃) (heu : OrbitalEulerProduct₂) (hU : UnitaryLift.Unr E) (l : Wt E N) : Gd (stX N l) W := by
  have ho : LocalOrbitalIntegralBasics := hin.2.2.1
  refine ⟨fun P w _ => orbitalSum_cl ho (P.2.2.2.1.map), fun P => ?_, fun τ => ?_⟩
  · have H := heu hin E hU N W (unitProductTestFunction ho N) 0 1 P.1 ep0 P.2.1 (by rw [one_mul]; exact P.2)
    refine H.2.2.1.mono fun w h _ => ?_
    have := h.1
    rw [one_mul] at this
    exact this
  · rcases isEmpty_or_nonempty {P : E[X] // IsUnitCircleSeparable N P} with hE | ⟨⟨P₀⟩⟩
    · exact Set.finite_empty.subset fun P _ => (hE.false P).elim
    · have F := (heu hin E hU N W τ 0 1 P₀.1 ep0 P₀.2.1 (by rw [one_mul]; exact P₀.2)).2.2.2.2
      refine (F.preimage Subtype.val_injective.injOn).subset fun P hP => ?_
      have hP' : cf l P.1 * StableOrbitalProduct N P.1 * ∏ᶠ w ∈ W.W, SplitOrbitalIntegral (Pw w P.1) (τ.f w) ≠ 0 := hP
      have s1 := right_ne_zero_of_mul (left_ne_zero_of_mul hP')
      have s2 := right_ne_zero_of_mul hP'
      have H := heu hin E hU N W τ 0 1 P.1 ep0 P.2.1 (by rw [one_mul]; exact P.2)
      simp only [one_mul] at H
      obtain ⟨-, h2, -, h4, -⟩ := H
      have e : KappaOrbitalProduct N 1 P.1 = StableOrbitalProduct N P.1 := by
        unfold KappaOrbitalProduct StableOrbitalProduct
        refine finprod_congr fun w => finprod_congr fun h => ?_
        rw [Polynomial.map_one, (h4 w h).1]
      rw [e] at h2
      have h3 : WeightedCompactClassCount W {γ | HasRationalCharpoly P.1 γ} (adelicKappa 1) τ ≠ 0 := by rw [h2]; exact mul_ne_zero s1 s2
      obtain ⟨c, hc, hn⟩ := exists_ne_zero_of_finsum_mem_ne_zero₂ h3
      exact ⟨P.2, c.out, hc, right_ne_zero_of_mul hn⟩

theorem dec_T (ho : LocalOrbitalIntegralBasics) (ht : TestFunctionTransfer) (hμ : UnrOff μ R) (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (a + b)) (u : Pl E) :
    ∃ T : Finset (Pl E), (∀ w ∈ T, w ∈ R ∨ τ.f w ≠ one w (a + b) ∨ w = u) ∧
      ∃ (Ξ : Type) (_ : Fintype Ξ) (t1 : Ξ → ProductTestFunction₅ E a) (t2 : Ξ → ProductTestFunction₅ E b), IsProductDecomposition₂ μ W τ u T Ξ t1 t2 := by
  refine ⟨(R ∪ (tau_fin τ).toFinset ∪ {u}).filter (· ∈ W.W), fun w hw => ?_, dec_ex ho ht μ W τ u _
    (fun w hw => (Finset.mem_filter.1 hw).2) (fun hu => Finset.mem_filter.2 ⟨by simp, hu⟩) fun w hw hT => ?_⟩
  · have := (Finset.mem_filter.1 hw).1
    simp only [Finset.mem_union, Finset.mem_singleton, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at this
    tauto
  · have h1 : w ∉ R ∪ (tau_fin τ).toFinset ∪ {u} := fun h => hT (Finset.mem_filter.2 ⟨h, hw⟩)
    have h2 : w ∉ R := fun h => h1 (by simp [h])
    refine ⟨?_, hμ w h2⟩
    by_contra c
    exact h1 (Finset.mem_union_left _ (Finset.mem_union_right _ ((tau_fin τ).mem_toFinset.2 c)))
end BoxProductExpansion
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula

theorem bOX : BoxProductProperties := by
  intro hin h0 hct ht hsep heu E _ _ _ hU a b W R μ X Y hμ hx hy
  have ho : LocalOrbitalIntegralBasics := hin.2.2.1
  have gX := BoxProductExpansion.gd_of_ok ho h0 hsep hx
  have gY := BoxProductExpansion.gd_of_ok ho h0 hsep hy
  refine ⟨BoxProductExpansion.spectralExpansionFamily_box_ok ho h0 ht hct hμ hx hy, ?_, ?_⟩
  · rintro l l' hl hl' τ ⟨u, hu, hreg⟩
    obtain ⟨T, -, Ξ, _, t1, t2, d⟩ := BoxProductExpansion.dec_T (a := a) (b := b) ho ht hμ W τ u
    rw [BoxProductExpansion.stableBoxProduct_eq_box_val, BoxProductExpansion.val_box d (BoxProductExpansion.expansionFactorConditions_stX hin heu hU l) (BoxProductExpansion.expansionFactorConditions_stX hin heu hU l'), BoxProductExpansion.val_box d gX gY]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← BoxProductExpansion.st_val, ← BoxProductExpansion.st_val]
    rw [hl _ ⟨u, hu, (d.2.1 hreg ξ).1⟩, hl' _ ⟨u, hu, (d.2.1 hreg ξ).2⟩]
  · intro S u lam τ hRS huS hG
    obtain ⟨T, hT, Ξ, _, t1, t2, d⟩ := BoxProductExpansion.dec_T (a := a) (b := b) ho ht hμ W τ u
    have hout : ∀ w ∈ W.W, w ∉ S → w ∉ T := fun w hw hS hwT => by
      rcases hT w hwT with h | h | h
      · exact hS (hRS h)
      · exact h (hG.2 w hw hS)
      · exact hS (h ▸ huS)
    have G1 : ∀ ξ, IsRegularUnitOutside W S u (t1 ξ) := fun ξ => ⟨(d.2.1 hG.1 ξ).1, fun w hw hS => (d.1 ξ w hw (hout w hw hS)).1⟩
    have G2 : ∀ ξ, IsRegularUnitOutside W S u (t2 ξ) := fun ξ => ⟨(d.2.1 hG.1 ξ).2, fun w hw hS => (d.1 ξ w hw (hout w hw hS)).2⟩
    constructor
    · intro hne
      obtain ⟨ξ, lA, lB, h1, h2, h3⟩ := BoxProductExpansion.box_nz d gX gY hne
      exact ⟨lA, lB, t1 ξ, t2 ξ, G1 ξ, G2 ξ, h1, h2, h3⟩
    · intro X' Y' lA lB hx' hy' hl uq eX eY
      have gX' := BoxProductExpansion.gd_of_ok ho h0 hsep hx'
      have gY' := BoxProductExpansion.gd_of_ok ho h0 hsep hy'
      rw [BoxProductExpansion.box_part_eq_sum_mul_part d gX gY hl fun ξ lA' lB' h1 h2 h3 => uq lA' lB' (t1 ξ) (t2 ξ) (G1 ξ) (G2 ξ) h1 h2 h3,
        BoxProductExpansion.part_pair d gX' gY' S lA lB]
      exact Finset.sum_congr rfl fun ξ _ => by rw [eX _ (G1 ξ), eY _ (G2 ξ)]
end UnitaryTraceFormula
end
end
