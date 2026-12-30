import Gln.ArtinConjecture.GaloisFields.Topology.DeRhamTheorem.ClosedSystemDescent
import Gln.ArtinConjecture.GaloisFields.Topology.DeRhamTheorem.ScaleInvariantPrimitive
import Gln.ArtinConjecture.GaloisFields.Topology.LabelledChains.VertexAction
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.DeRhamInjectivity
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.WhitneyFormsOnLists ArtinGalois.DeRhamListComparison ArtinSoluble
open ArtinSoluble.Z.K (cob)

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N}

theorem dRγ_ofFn {n : ℕ} (η : X.ValuedDifferentialForm n) (s : Fin (n + 1) → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) :
    dRγ X η (List.ofFn s) a = ArtinGalois.StokesWedgeAlexanderWhitney.gI (η · a) (fun i => ptγ X (s i)) := by
  unfold dRγ
  rw [dif_pos (List.length_ofFn)]
  simp only [List.get_ofFn, Fin.cast_mk, Fin.eta]
  rfl

theorem dRγ_sub {n : ℕ} {η₁ η₂ : X.ValuedDifferentialForm n} (h₁ : ∀ a, ContDiffOn ℝ ∞ (η₁ · a) X.cone)
    (h₂ : ∀ a, ContDiffOn ℝ ∞ (η₂ · a) X.cone) (s : Fin (n + 1) → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) :
    dRγ X (η₁ - η₂) (List.ofFn s) a = dRγ X η₁ (List.ofFn s) a - dRγ X η₂ (List.ofFn s) a := by
  simp only [dRγ_ofFn, ArtinGalois.StokesWedgeAlexanderWhitney.gI, Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
  have hy := ArtinGaloisProofs.WhitneyFormSplit.hull_cone (X := X) (y := fun i => ptγ X (s i)) fun i => ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X _
  exact integral_sub (integrableOn_form_simplex (h₁ a).continuousOn hy) (integrableOn_form_simplex (h₂ a).continuousOn hy)

theorem sub_closed0 {n : ℕ} {η₁ η₂ : X.ValuedDifferentialForm n} (h₁ : X.Closed0 false η₁) (h₂ : X.Closed0 false η₂) :
    X.Closed0 false (η₁ - η₂) := by
  have e : η₁ - η₂ = η₁ + (-1 : ℂ) • η₂ := by
    funext x a
    ext v i
    simp [sub_eq_add_neg]
  rw [e]
  exact ArtinGaloisProofs.InvariantCochainAlgebra.closed0_add h₁ (ArtinGaloisProofs.InvariantCochainAlgebra.closed0_smul _ h₂)

theorem main {φ : GL (Fin N) K → X.H → FiniteAdelicGeneralLinear₂ K N → ℝ} (hP : EquivariantPartitionOfUnity₂ X φ) {n : ℕ} (ζ₁ ζ₂ : X.ValuedDifferentialForm n) (h₁ : X.Closed0 false ζ₁)
    (h₂ : X.Closed0 false ζ₂) (β : Coc X) (hβ : IsInvariantCochain X β) (h : dRγ X ζ₁ - dRγ X ζ₂ = cob β) : AreCohomologousForms X false ζ₁ ζ₂ := by
  have hw := sub_closed0 h₁ h₂
  have hd : ∀ (s : Fin (n + 1) → GL (Fin N) K) a,
      ArtinGalois.StokesWedgeAlexanderWhitney.gI ((ζ₁ - ζ₂) · a) (fun i => ptγ X (s i)) = ∑ j : Fin (n + 1), sg j.val • β (List.ofFn (s ∘ j.succAbove)) a :=
    fun s a => by
      rw [← dRγ_ofFn, dRγ_sub h₁.smooth h₂.smooth, ← Pi.sub_apply, ← Pi.sub_apply (dRγ X ζ₁), h,
        ArtinGaloisProofs.StokesLabels.cob_ofFn, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, ArtinGaloisProofs.StokesNonClosed.sign_smul]; rfl
  obtain _ | m := n
  · refine Or.inl fun a x hx => sub_eq_zero.1 ?_
    ext1 v
    rw [Subsingleton.elim v Fin.elim0]
    show (ζ₁ - ζ₂) x a Fin.elim0 = 0
    rw [const_of_closed (om := ((ζ₁ - ζ₂) · a)) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (ArtinGaloisProofs.DeRhamCocycleStokes.cone_convex X) (hw.smooth a)
      (hw.closed a) hx (ArtinGaloisProofs.HeckeTermCochains.ptγ_mem X 1)]
    have h0 := hd (fun _ => 1) a
    rw [simplexFormIntegral_degree_zero] at h0
    rw [h0]
    simp [hβ.nil]
  · let W : Sys X 0 (m + 1) := fun _ => ζ₁ - ζ₂
    let b : SequenceCochain X := fun s a => β (List.ofFn fun i : Fin (m + 1) => s i.val) a
    have hW : IsSmoothInvariantSystem X W :=
      ⟨fun _ a => hw.smooth a, fun g _ x hx a v => hw.eqv g x hx a v, fun _ u hu x hx a => hw.lev u hu x hx a⟩
    obtain ⟨η, hη, hdl, hdd⟩ := descent hP m 0 W b hW (fun _ x hx a => hw.closed a x hx)
      (fun t x hx a => by
        show ∑ j : Fin 2, sg j.val • (ζ₁ - ζ₂) x a = 0
        ext v i
        simp [Fin.sum_univ_two, sg])
      { loc := fun s s' e => by
          funext a
          simp only [b]
          rw [show (fun i : Fin (m + 1) => s i.val) = fun i => s' i.val from funext fun i => e _ (by have := i.isLt; omega)]
        eqv := fun g s a => by
          show β (List.ofFn fun i : Fin (m + 1) => g * s i.val) (iK K N g * a) = _
          rw [show (List.ofFn fun i : Fin (m + 1) => g * s i.val) = (List.ofFn fun i : Fin (m + 1) => s i.val).map (g * ·) by
            simp [List.map_ofFn, Function.comp_def]]
          exact hβ.left g _ a
        lev := fun u hu s a => hβ.right u hu _ a }
      (fun s a => by
        have e := hd (fun i => s (0 + i.val)) a
        show ArtinGalois.StokesWedgeAlexanderWhitney.gI ((ζ₁ - ζ₂) · a) (fun i => ptγ X (s (0 + i.val))) = _
        rw [e, dlc, show 0 + m + 1 + 1 = m + 1 + 1 by omega, Finset.sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e' : (fun i : Fin (m + 1 + 1) => s (0 + i.val)) ∘ j.succAbove = fun i : Fin (m + 1) => del j.val s i.val := by
          funext i
          by_cases hij : i.val < j.val
          · simp [del, hij, Fin.succAbove_of_castSucc_lt j i (by simpa [Fin.lt_def] using hij)]
          · simp [del, hij, Fin.succAbove_of_le_castSucc j i (by simpa [Fin.le_def] using hij)]
        rw [e'])
    have hc : ∀ g : GL (Fin N) K, ∀ x ∈ X.cone, ∀ a, η (fun _ => g) x a = η (fun _ => 1) x a := fun g x hx a => by
      have h0 := hdl ![1, g] x hx a
      have e1 : (![1, g] : Fin 2 → GL (Fin N) K) ∘ Fin.succAbove 0 = fun _ => g := by funext i; fin_cases i; simp
      have e2 : (![1, g] : Fin 2 → GL (Fin N) K) ∘ Fin.succAbove 1 = fun _ => 1 := by funext i; fin_cases i; rfl
      change ∑ j : Fin 2, sg j.val • η ((![1, g] : Fin 2 → GL (Fin N) K) ∘ j.succAbove) x a = 0 at h0
      simp only [Fin.sum_univ_two, e1, e2, sg, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul] at h0
      ext v i
      have h1 := congrArg (fun f => f v i) h0
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.coe_zero,
        Pi.zero_apply, Pi.add_apply, Pi.neg_apply, neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero] at h1
      exact h1
    obtain ⟨B, hB, hdB⟩ := slice hP hw (β₀ := η fun _ => 1) (hη.smooth _) (fun g x hx a v => by
        have e := hη.eqv g (fun _ => 1) x hx a v
        rwa [hc (g * 1) _ (ArtinGaloisProofs.StabilizerFiniteness.act_cone X g hx)] at e)
      (hη.lev _) (fun a x hx => hdd _ x hx a)
    refine Or.inr ⟨m, rfl, B, hB, fun a x hx v => ?_⟩
    rw [hdB a x hx]
    rfl

end ArtinGaloisProofs.DeRhamInjectivity

open ArtinGalois.Z ArtinGalois.WhitneyFormsOnLists in
theorem ArtinGalois.DeRhamListComparison.dRInjG_holds : ArtinGalois.DeRhamListComparison.DeRhamInjectiveAllDegrees := by
  unfold ArtinGalois.DeRhamListComparison.DeRhamInjectiveAllDegrees
  intro K _ _ N X hS ζ₁ ζ₂ h₁ h₂ β hβ h
  obtain ⟨φ, hP⟩ := ArtinGalois.WhitneyFormsOnLists.equivariantPartitionOfUnityExists_holds K N X hS
  exact ArtinGaloisProofs.DeRhamInjectivity.main hP ζ₁ ζ₂ h₁ h₂ β hβ h
