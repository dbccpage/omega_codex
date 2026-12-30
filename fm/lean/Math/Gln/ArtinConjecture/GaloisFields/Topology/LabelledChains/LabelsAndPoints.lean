import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.Eigenvalue
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ListCochains.PrismOperator
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
import Gln.ArtinConjecture.GaloisFields.Analysis.StokesOnSimplices.ClosedForms
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.LabelsAndPoints
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem ptγ_act (γ : GL (Fin N) K) : ptγ X γ = X.act γ (ptγ X 1) := by
  funext σ
  have h : hm (ptγ X 1 σ) = 1 := by
    simp only [ptγ]
    rw [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq] <;> simp [Matrix.IsHermitian]
  simp [Setup.act, h]
  rfl

theorem ptγ_cone (γ : GL (Fin N) K) : ptγ X γ ∈ X.cone := by
  rw [ptγ_act]
  refine ArtinGaloisProofs.StabilizerFiniteness.act_cone X γ fun σ => ?_
  have h : hm (ptγ X 1 σ) = 1 := by
    simp only [ptγ]
    rw [ArtinGaloisProofs.StabilizerFiniteness.hermitianMatrix_realCoords_eq] <;> simp [Matrix.IsHermitian]
  rw [h]; exact Matrix.PosDef.one

theorem ptγ_mul (g γ : GL (Fin N) K) : ptγ X (g * γ) = X.act g (ptγ X γ) := by
  rw [ptγ_act, ArtinGaloisProofs.StabilizerFiniteness.act_mul, ← ptγ_act]

def lbp (L : X.Z → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) (x : X.H) : X.H := ptγ X (L (x, QuotientGroup.mk a))

def fl {n : ℕ} (β : X.ValuedDifferentialForm n) (a : FiniteAdelicGeneralLinear₂ K N) (t : List X.H) : X.δ → ℂ :=
  if h : t.length = n + 1 then X.straightSimplexDeRhamMap β a (fun i => t.get (i.cast h.symm)) else 0

theorem fl_ofFn_eq_dRv {n : ℕ} (β : X.ValuedDifferentialForm n) (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 1) → X.H) :
    fl X β a (List.ofFn y) = X.straightSimplexDeRhamMap β a y := by
  simp [fl, -List.ofFn_succ]

theorem dot_int {n : ℕ} {dual : Bool} {β : X.ValuedDifferentialForm n} (hβ : X.Closed0 dual β) (a : FiniteAdelicGeneralLinear₂ K N) (y : Fin (n + 1) → X.H)
    (hy : ∀ i, y i ∈ X.cone) (v : X.δ → ℂ) :
    (∫ t in Setup.simp n, β (X.pt y t) a (fun i => y i.succ - y 0) ⬝ᵥ v) = X.straightSimplexDeRhamMap β a y ⬝ᵥ v := by
  let l : (X.δ → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun u => u ⬝ᵥ v, map_add' := fun u w => add_dotProduct u w v, map_smul' := fun r u => smul_dotProduct r u v }
  have hi : IntegrableOn (fun t => β (X.pt y t) a (fun i => y i.succ - y 0)) (Setup.simp n) :=
    ((ArtinGaloisProofs.DeRhamCocycleStokes.coef_smooth X (hβ.smooth a) _).continuousOn.comp (ArtinGaloisProofs.DeRhamCocycleStokes.pt_cont X y).continuousOn
      fun t ht => ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht).integrableOn_compact (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact n)
  exact l.integral_comp_comm hi

theorem fl_equivariant {n : ℕ} {β : X.ValuedDifferentialForm n} (hβ : X.Closed0 false β) (g : GL (Fin N) K) (a u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U)
    (t : List X.H) (ht : ∀ e ∈ t, e ∈ X.cone) :
    fl X β (iK K N g * a * u) (t.map (X.act g)) = X.ρ false g *ᵥ fl X β a t := by
  by_cases h : t.length = n + 1
  · simp only [fl, h, List.length_map, dite_true]
    rw [← ArtinGaloisProofs.CapProductCycle.dRv_eqv X β hβ.eqv hβ.lev g a u hu _ fun i => ht _ (List.get_mem _ _)]
    simp
  · simp [fl, h]

theorem dl_fl_eq_zero_of_closed {n : ℕ} {β : X.ValuedDifferentialForm n} (hβ : X.Closed0 false β) (a : FiniteAdelicGeneralLinear₂ K N) (t : List X.H)
    (hl : t.length = n + 2) (ht : ∀ e ∈ t, e ∈ X.cone) : dl (fl X β a) t = 0 := by
  obtain ⟨y, rfl⟩ : ∃ y : Fin (n + 2) → X.H, t = List.ofFn y :=
    ⟨fun i => t.get (i.cast hl.symm), List.ext_getElem (by simp [hl]) (by simp [-List.ofFn_succ])⟩
  rw [listCoboundary_ofFn (R := ℂ)]
  simp only [fl_ofFn_eq_dRv]
  exact ArtinGalois.Z.deRhamCochainIsCocycle_holds K N X false n β hβ a y fun i => ht _ (List.mem_ofFn.2 ⟨i, rfl⟩)

theorem lp_eqv {L : X.Z → GL (Fin N) K} (hL : IsLabelling₂ X L) (g : GL (Fin N) K) (a u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U)
    (x : X.H) (hx : x ∈ X.cone) : lbp X L (iK K N g * a * u) (X.act g x) = X.act g (lbp X L a x) := by
  unfold lbp
  rw [← ptγ_mul, ← hL.1 g (x, QuotientGroup.mk a) hx, QuotientGroup.mk_mul_of_mem _ hu]
  rfl

end ArtinGaloisProofs.LabelsAndPoints

open ArtinGaloisProofs.LabelsAndPoints in
theorem ArtinGalois.HeckeEigenStandardLevel.labelPointComparison_holds : ArtinGalois.HeckeEigenStandardLevel.LabelPointComparison := by
  unfold ArtinGalois.HeckeEigenStandardLevel.LabelPointComparison
  intro K _ _ N X L hL n z β hz hβ
  let G : FiniteAdelicGeneralLinear₂ K N → (Fin n → X.H) → X.δ → ℂ := fun a y => pr (lbp X L a) (fl X β a) (List.ofFn y)
  have key : ∀ a (y : Fin (n + 1) → X.H), (∀ i, y i ∈ X.cone) → ∑ i : Fin (n + 1), ((-1 : ℂ) ^ i.val) • G a (y ∘ i.succAbove) =
      X.straightSimplexDeRhamMap β a (lbp X L a ∘ y) - X.straightSimplexDeRhamMap β a y := by
    intro a y hy
    have h := htpy (lbp X L a) (List.ofFn y) (fl X β a)
    rw [listPrism_eq_zero (lbp X L a) (· ∈ X.cone) _ (dl (fl X β a))
      (List.forall_mem_ofFn_iff.2 fun i => ⟨hy i, ptγ_cone X _⟩)
      (fun t ht hm => dl_fl_eq_zero_of_closed X hβ a t (by simpa using ht) hm), zero_add, listCoboundary_ofFn (R := ℂ),
      List.map_ofFn, fl_ofFn_eq_dRv, fl_ofFn_eq_dRv] at h
    exact h
  have h0 : (z.sum fun c v => ∑ i : Fin (n + 1), (-1) ^ i.val * (G c.1 (c.2 ∘ i.succAbove) ⬝ᵥ v)) = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp [G, pr]
    · refine hz.2 G hn fun g a u hu y hy => ?_
      simp only [G, Bool.not_true]
      have h := listPrism_map (lbp X L a) (lbp X L (iK K N g * a * u)) (X.act g) (X.ρ false g).mulVecLin.toAddMonoidHom
        (· ∈ X.cone) (List.ofFn y) (fl X β a) (fl X β (iK K N g * a * u))
        (List.forall_mem_ofFn_iff.2 fun i => ⟨hy i, ptγ_cone X _, lp_eqv X hL g a u hu _ (hy i)⟩)
        (fl_equivariant X hβ g a u hu)
      rw [List.map_ofFn] at h
      exact h
  have e1 : ((chainLabels X L z).sum fun x v => dRγ X β x.1 x.2 ⬝ᵥ v) =
      z.sum fun c v => X.straightSimplexDeRhamMap β c.1 (lbp X L c.1 ∘ c.2) ⬝ᵥ v := by
    rw [chainLabels, Finsupp.sum_sum_index (fun x => by simp) (fun x u w => dotProduct_add _ u w)]
    refine Finsupp.sum_congr fun c _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
    simp [dRγ, lbp, Function.comp_def, -List.ofFn_succ]
  rw [e1, ← sub_eq_zero]
  unfold Setup.simplexChainIntegral
  rw [← Finsupp.sum_sub]
  refine Eq.trans (Finsupp.sum_congr fun c hc => ?_) h0
  rw [dot_int X hβ _ _ (hz.1 c hc), ← sub_dotProduct, ← key _ _ (hz.1 c hc), sum_dotProduct]
  simp [smul_dotProduct]
