import Gln.Functoriality.TensorProducts.Statements.AnalyticLocalTheorem
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open UnitaryWhittaker.ArchimedeanZetaAssembly (IsEntireGluing)
namespace DualPoleOrder
variable {𝕜 : Type} [RCLike 𝕜] {C : CF 𝕜} (L : LF C)
theorem dprod {ι : Type} (M : Multiset ι) (f : ι → ℂ → ℂ) (h : ∀ a, Differentiable ℂ (f a)) :
    Differentiable ℂ fun s => (M.map fun a => f a s).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp only [Multiset.map_cons, Multiset.prod_cons]; exact (h a).mul ih
theorem differentiable_lProduct (M M' : Multiset (PP C)) : Differentiable ℂ (L.aa M M') :=
  dprod M _ fun p => dprod M' _ fun q => (L.ent _).comp (by fun_prop)
theorem differentiable_dualLProduct (M M' : Multiset (PP C)) : Differentiable ℂ (L.bb M M') := (differentiable_lProduct L _ _).comp (by fun_prop)
theorem lProduct_comm (M M' : Multiset (PP C)) : L.aa M M' = L.aa M' M := funext fun s => by
  simp only [LF.aa]
  rw [Multiset.prod_map_prod_map]
  simp only [add_comm, add_left_comm]
theorem bb_swap (M M' : Multiset (PP C)) : L.bb M M' = L.bb M' M := funext fun s => congrFun (lProduct_comm L _ _) _
theorem analyticOrderAt_comp_one_sub (f : ℂ → ℂ) (s₀ : ℂ) : analyticOrderAt (fun s => f (1 - s)) (1 - s₀) = analyticOrderAt f s₀ := by
  have := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun s : ℂ => 1 - s) (z₀ := 1 - s₀) (by fun_prop) (by
    rw [deriv_const_sub, deriv_id'']; simp)
  rw [sub_sub_cancel] at this
  exact this
theorem pol_dual (h1 : EntireOrderProperties) {Z Zd a b E : ℂ → ℂ} {κ s₀ : ℂ} {x : ℝ} {t : ℤ} {p p' : ℕ} (κ0 : κ ≠ 0) (da : Differentiable ℂ a)
    (db : Differentiable ℂ b) (hE : IsEntireGluing x (fun s => Z s * a s) (fun s => Zd (1 - s) * (κ * b s)) E)
    (hp : analyticOrderAt a s₀ = p) (hp' : analyticOrderAt b s₀ = p') (h : Pol s₀ t Z) : Pol (1 - s₀) (t + p' - p) Zd := by
  obtain ⟨q, hq, le⟩ := h1.2.2.1 s₀ t Z a E x p h da hE.1 (fun s hs => (hE.2.1 s).1 hs) hp
  refine ⟨x + 1, fun s => κ * b (1 - s), fun s => E (1 - s), p', q, (db.comp (by fun_prop)).const_mul κ, hE.1.comp (by fun_prop),
    fun s hs => ?_, ?_, (analyticOrderAt_comp_one_sub E s₀).trans hq, by omega⟩
  · have := (hE.2.1 (1 - s)).2 (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    simpa only [sub_sub_cancel] using this
  · rw [analyticOrderAt_comp_one_sub (fun s => κ * b s) s₀, show (fun s => κ * b s) = (fun _ => κ) * b from rfl,
      analyticOrderAt_mul analyticAt_const (db.analyticAt _), (AnalyticAt.analyticOrderAt_eq_zero analyticAt_const).2 κ0, zero_add, hp']
theorem rankinSelbergEqualRank_comm {n : ℕ} (s : ℂ) (W w : Fn 𝕜 n) (Θ) : EqualRankRankinSelbergIntegral s W w Θ = EqualRankRankinSelbergIntegral s w W Θ := by
  simp only [EqualRankRankinSelbergIntegral, mul_comm (W _)]
end DualPoleOrder
open DualPoleOrder in
theorem dualPoleOrder_implication_holds : DualSideImplication := by
  intro h1 hB hF 𝕜 _ C L b n m M M' W w s₀ t p p' tW tw hp hp' h
  cases h with
  | a W w h =>
    obtain ⟨κ, x, κ0, H⟩ := (hF 𝕜 C L b _ M M').1
    obtain ⟨E, hE⟩ := H W w tW tw
    exact .a _ _ (pol_dual h1 (Zd := (AdjacentRankRankinSelbergIntegral · (contragredientWhittaker W) (contragredientWhittaker w))) κ0 (differentiable_lProduct L _ _) (differentiable_dualLProduct L _ _) hE hp hp' h)
  | b W w Θ h =>
    cases b
    · obtain ⟨κ, x, κ0, H⟩ := (hF 𝕜 C L true _ M' M).2
      obtain ⟨E, hE⟩ := H w W Θ tw tW
      refine .b _ _ (SchwartzFourierTransform.ftS true Θ) ?_
      simp only [rankinSelbergEqualRank_comm _ W, rankinSelbergEqualRank_comm _ (contragredientWhittaker W), SchwartzFourierTransform.coe_schwartzFourierTransform] at h ⊢
      exact pol_dual h1 (Zd := (EqualRankRankinSelbergIntegral · (contragredientWhittaker w) (contragredientWhittaker W) (ft true Θ))) κ0 (differentiable_lProduct L _ _) (differentiable_dualLProduct L _ _) hE
        (lProduct_comm L M M' ▸ hp) (bb_swap L M M' ▸ hp') h
    · obtain ⟨κ, x, κ0, H⟩ := (hF 𝕜 C L true _ M M').2
      obtain ⟨E, hE⟩ := H W w Θ tW tw
      refine .b _ _ (SchwartzFourierTransform.ftS true Θ) ?_
      simp only [SchwartzFourierTransform.coe_schwartzFourierTransform]
      exact pol_dual h1 (Zd := (EqualRankRankinSelbergIntegral · (contragredientWhittaker W) (contragredientWhittaker w) (ft true Θ))) κ0 (differentiable_lProduct L _ _) (differentiable_dualLProduct L _ _) hE hp hp' h
  | a' W w h =>
    obtain ⟨κ, x, κ0, H⟩ := (hF 𝕜 C L (!b) _ M' M).1
    obtain ⟨E, hE⟩ := H w W tw (by rwa [Bool.not_not])
    exact .a' _ _ (pol_dual h1 (Zd := (AdjacentRankRankinSelbergIntegral · (contragredientWhittaker w) (contragredientWhittaker W))) κ0 (differentiable_lProduct L _ _) (differentiable_dualLProduct L _ _) hE
      (lProduct_comm L M M' ▸ hp) (bb_swap L M M' ▸ hp') h)
end FontaineMazurTheory.Z
