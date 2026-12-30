import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped NumberField TensorProduct Topology RestrictedProduct Classical
open NumberField IsDedekindDomain Filter Topology
open AdelicSymplecticBasics (Pl Fv)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace ThetaMeasures.AdelicNeighbourhoodBox
variable {E : Type} [Field E] [NumberField E]

def upd (S : Set (Pl E)) (hS : S.Finite) (c : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (d : ∀ w : S, Fv E w.1) : AutomorphicRepresentationsGL.FiniteAdeles₄ E :=
  RestrictedProduct.mk (fun w => if h : w ∈ S then d ⟨w, h⟩ else c w) (by
    filter_upwards [c.2, hS.compl_mem_cofinite] with w hc hw
    rw [dif_neg hw]
    exact hc)

theorem updateAdeleOnPlaces_apply (S : Set (Pl E)) (hS : S.Finite) (c : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (d : ∀ w : S, Fv E w.1) (w : Pl E) :
    upd S hS c d w = if h : w ∈ S then d ⟨w, h⟩ else c w := rfl

theorem continuous_updateAdeleOnPlaces (S : Set (Pl E)) (hS : S.Finite) (c : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : Continuous (upd S hS c) := by
  let T : Set (Pl E) := {w | c w ∈ w.adicCompletionIntegers E} \ S
  have hT : (Filter.cofinite : Filter (Pl E)) ≤ 𝓟 T :=
    Filter.le_principal_iff.2 (inter_mem c.2 hS.compl_mem_cofinite)
  let f : (∀ w : S, Fv E w.1) →
      Πʳ w : Pl E, [Fv E w, (w.adicCompletionIntegers E : Set (Fv E w))]_[𝓟 T] := fun d =>
    RestrictedProduct.mk (fun w => if h : w ∈ S then d ⟨w, h⟩ else c w) (by
      rw [Filter.eventually_principal]
      rintro w ⟨hc, hw⟩
      rw [dif_neg hw]
      exact hc)
  have hf : Continuous f := by
    rw [RestrictedProduct.continuous_rng_of_principal]
    refine continuous_pi fun w => ?_
    by_cases h : w ∈ S
    · simpa [f, h] using continuous_apply (⟨w, h⟩ : S)
    · simpa [f, h] using continuous_const
  exact (RestrictedProduct.continuous_inclusion hT).comp hf

theorem finiteAdele_nhds_contains_box (S : Set (Pl E)) (hS : S.Finite) (c : AutomorphicRepresentationsGL.FiniteAdeles₄ E) {N : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hN : N ∈ 𝓝 c) :
    ∃ U : ∀ w : Pl E, Set (Fv E w), (∀ w, U w ∈ 𝓝 (c w)) ∧
      ∀ y : AutomorphicRepresentationsGL.FiniteAdeles₄ E, (∀ w ∉ S, y w = c w) → (∀ w ∈ S, y w ∈ U w) → y ∈ N := by
  have h0 : upd S hS c (fun w => c w.1) = c := by
    ext w
    rw [updateAdeleOnPlaces_apply]
    split <;> rfl
  have hpre : upd S hS c ⁻¹' N ∈ 𝓝 (fun w : S => c w.1) :=
    (continuous_updateAdeleOnPlaces S hS c).continuousAt.preimage_mem_nhds (by rw [h0]; exact hN)
  rw [nhds_pi, Filter.mem_pi'] at hpre
  obtain ⟨I, t, ht, hsub⟩ := hpre
  refine ⟨fun w => if h : w ∈ S then t ⟨w, h⟩ else Set.univ, fun w => ?_, fun y h1 h2 => ?_⟩
  · by_cases h : w ∈ S
    · simpa [h] using ht ⟨w, h⟩
    · simp [h]
  · have e : upd S hS c (fun w => y w.1) = y := by
      ext w
      rw [updateAdeleOnPlaces_apply]
      split
      · rfl
      · rename_i hw
        exact congrArg _ (h1 w hw).symm
    rw [← e]
    exact hsub fun w _ => by simpa using h2 w.1 w.2

section alg
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [FiniteDimensional E 𝔅]
variable {ι : Type} [Fintype ι] (b : Module.Basis ι E 𝔅)

theorem basis_repr_map_ev (w : Pl E) (i : ι) (z : FiniteAdelicAlgebra E 𝔅) :
    (Algebra.TensorProduct.basis (Fv E w) b).repr (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id E 𝔅) z) i =
      ((Algebra.TensorProduct.basis (AutomorphicRepresentationsGL.FiniteAdeles₄ E) b).repr z i) w := by
  induction z using TensorProduct.induction_on with
  | zero => simp; rfl
  | tmul a m =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.basis_repr_tmul, Algebra.TensorProduct.basis_repr_tmul]
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, AlgHom.id_apply]
    show _ = DefiniteUnitaryGroup.ev w (a * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) _)
    rw [map_mul, AlgHom.commutes]
  | add x y hx hy => rw [map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply]; rfl

theorem adelicAlgebra_nhds_contains_box (S : Set (Pl E)) (hS : S.Finite) (c : FiniteAdelicAlgebra E 𝔅) {N : Set (FiniteAdelicAlgebra E 𝔅)} (hN : N ∈ 𝓝 c) :
    ∃ U : ∀ w : Pl E, Set (LocalisedAlgebra 𝔅 w),
      (∀ w, U w ∈ 𝓝 (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id E 𝔅) c)) ∧
      ∀ y : FiniteAdelicAlgebra E 𝔅, (∀ w ∉ S, Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id E 𝔅) y =
          Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id E 𝔅) c) →
        (∀ w ∈ S, Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id E 𝔅) y ∈ U w) → y ∈ N := by
  let b := Module.finBasis E 𝔅
  let B := Algebra.TensorProduct.basis (AutomorphicRepresentationsGL.FiniteAdeles₄ E) b
  haveI : IsModuleTopology (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (FiniteAdelicAlgebra E 𝔅) := ⟨rfl⟩
  haveI : ContinuousAdd (FiniteAdelicAlgebra E 𝔅) := IsModuleTopology.toContinuousAdd (AutomorphicRepresentationsGL.FiniteAdeles₄ E) _
  haveI : ContinuousSMul (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (FiniteAdelicAlgebra E 𝔅) := IsModuleTopology.toContinuousSMul (AutomorphicRepresentationsGL.FiniteAdeles₄ E) _
  have hs : Continuous (fun f : Fin (Module.finrank E 𝔅) → AutomorphicRepresentationsGL.FiniteAdeles₄ E => ∑ i, f i • B i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hc : (∑ i, B.repr c i • B i) = c := B.sum_repr c
  have hpre : (fun f : Fin (Module.finrank E 𝔅) → AutomorphicRepresentationsGL.FiniteAdeles₄ E => ∑ i, f i • B i) ⁻¹' N ∈
      𝓝 (fun i => B.repr c i) :=
    hs.continuousAt.preimage_mem_nhds (by simp only [hc]; exact hN)
  rw [nhds_pi, Filter.mem_pi'] at hpre
  obtain ⟨I, t, ht, hsub⟩ := hpre
  choose U hU hbox using fun i => finiteAdele_nhds_contains_box S hS (B.repr c i) (ht i)
  refine ⟨fun w => {z | ∀ i, (Algebra.TensorProduct.basis (Fv E w) b).repr z i ∈ U i w}, fun w => ?_, fun y h1 h2 => ?_⟩
  · haveI : IsModuleTopology (Fv E w) (LocalisedAlgebra 𝔅 w) := ⟨rfl⟩
    refine Filter.eventually_all.2 fun i => ?_
    have hci : Continuous fun z : LocalisedAlgebra 𝔅 w => (Algebra.TensorProduct.basis (Fv E w) b).repr z i :=
      IsModuleTopology.continuous_of_linearMap ((Algebra.TensorProduct.basis (Fv E w) b).coord i)
    refine hci.continuousAt.preimage_mem_nhds ?_
    simp only [basis_repr_map_ev]
    exact hU i w
  · rw [← B.sum_repr y]
    refine hsub (a := fun i => B.repr y i) fun i _ => hbox i _ (fun w hw => ?_) fun w hw => ?_
    · rw [← basis_repr_map_ev b w i y, ← basis_repr_map_ev b w i c, h1 w hw]
    · rw [← basis_repr_map_ev b w i y]
      exact h2 w hw i

variable [IsCMField E] [StarRing 𝔅] [StarModule E 𝔅]

theorem adelicGroup_nhds_one_contains_box (S : Set (Pl E)) (hS : S.Finite) (V : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) (hV : V ∈ 𝓝 1) :
    ∃ U : ∀ w : Pl E, Set (LocalisedAlgebra 𝔅 w)ˣ, (∀ w, U w ∈ 𝓝 1) ∧
      ∀ x : FiniteAdelicUnitaryGroup₃ E 𝔅, (∀ w ∉ S, prW w x.1 = 1) → (∀ w ∈ S, prW w x.1 ∈ U w) → x ∈ V := by
  have hind : IsInducing (fun x : FiniteAdelicUnitaryGroup₃ E 𝔅 => Units.embedProduct (FiniteAdelicAlgebra E 𝔅) x.1) :=
    Units.isInducing_embedProduct.comp IsInducing.subtypeVal
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
  obtain ⟨A, hA, B, hB, hAB⟩ := hW
  have hA' : A ∈ 𝓝 (1 : FiniteAdelicAlgebra E 𝔅) := by simpa using hA
  have hB' : MulOpposite.op ⁻¹' B ∈ 𝓝 (1 : FiniteAdelicAlgebra E 𝔅) :=
    MulOpposite.continuous_op.continuousAt.preimage_mem_nhds (by simpa using hB)
  obtain ⟨U, hU, hbox⟩ := adelicAlgebra_nhds_contains_box S hS (1 : FiniteAdelicAlgebra E 𝔅) (Filter.inter_mem hA' hB')
  refine ⟨fun w => {u | u.val ∈ U w ∧ u⁻¹.val ∈ U w}, fun w => ?_, fun x h1 h2 => ?_⟩
  · have h := hU w
    rw [map_one] at h
    refine Filter.inter_mem ?_ ?_
    · exact Units.continuous_val.continuousAt.preimage_mem_nhds (by simpa using h)
    · exact Units.continuous_coe_inv.continuousAt.preimage_mem_nhds (by simpa using h)
  · refine hWV (hAB ⟨?_, ?_⟩)
    · refine (hbox x.1.val (fun w hw => ?_) fun w hw => (h2 w hw).1).1
      rw [map_one]
      exact congrArg Units.val (h1 w hw)
    · refine (hbox x.1⁻¹.val (fun w hw => ?_) fun w hw => ?_).2
      · rw [map_one]
        have e : prW w x.1⁻¹ = 1 := by rw [map_inv, h1 w hw, inv_one]
        exact congrArg Units.val e
      · have e : (prW w x.1⁻¹).val = ((prW w x.1)⁻¹).val := by rw [map_inv]
        show (prW w x.1⁻¹).val ∈ U w
        exact e.symm ▸ (h2 w hw).2
end alg

theorem finite_over (p : ℕ) (hp : p ≠ 0) : {w : Pl E | (p : 𝓞 E) ∈ w.asIdeal}.Finite := by
  refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 E)}) ?_).subset fun w hw => ?_
  · simpa using hp
  · exact Ideal.dvd_span_singleton.2 hw

end ThetaMeasures.AdelicNeighbourhoodBox
