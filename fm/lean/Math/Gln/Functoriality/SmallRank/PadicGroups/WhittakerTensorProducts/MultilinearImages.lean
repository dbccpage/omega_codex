import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {X : Type} [AddCommGroup X] [Module ℂ X]
  {K : ι → Type} [∀ i, Group (K i)] (σ : ∀ i, Representation ℂ (K i) (V i))
  {G : Type} [Group G] (π : Representation ℂ G X) (T : MultilinearMap ℂ V X) (κ : ∀ i, K i →* G)
  (J : Subgroup G) (J' : ∀ i, Subgroup (K i))
def Eqv : Prop := ∀ (x : ∀ i, V i) i (k : K i) (y : V i),
  T (Function.update x i (σ i k y)) = π (κ i k) (T (Function.update x i y))
variable {σ π T κ J J'}
theorem multilinear_update_mem_coinvariantKernel (hT : Eqv σ π T κ) (hJ : ∀ i, ∀ k ∈ J' i, κ i k ∈ J) (x : ∀ i, V i) (i : ι) {y : V i}
    (hy : y ∈ cv (σ i) (J' i)) : T (Function.update x i y) ∈ cv π J := by
  have : cv (σ i) (J' i) ≤ (cv π J).comap (T.toLinearMap x i) := coinvariantsKer_le₂ fun a ha ξ => by
    simp only [Submodule.mem_comap, map_sub, MultilinearMap.toLinearMap_apply]
    rw [hT]; exact action_sub_mem_coinvariantsKer (hJ i a ha) _
  exact this hy
theorem multilinear_sub_mem_telescope (hT : Eqv σ π T κ) (hJ : ∀ i, ∀ k ∈ J' i, κ i k ∈ J) (x e : ∀ i, V i)
    (h : ∀ i, e i - x i ∈ cv (σ i) (J' i)) : T e - T x ∈ cv π J := by
  classical
  suffices H : ∀ S : Finset ι, T (S.piecewise e x) - T x ∈ cv π J by simpa using H Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.piecewise_insert]
    have hx : S.piecewise e x i = x i := Finset.piecewise_eq_of_notMem _ _ _ hi
    have e1 : T (Function.update (S.piecewise e x) i (e i)) - T (S.piecewise e x) =
        T (Function.update (S.piecewise e x) i (e i - x i)) := by
      rw [MultilinearMap.map_update_sub, ← hx, Function.update_eq_self]
    have := add_mem (multilinear_update_mem_coinvariantKernel hT hJ (S.piecewise e x) i (h i)) ih
    rwa [← e1, sub_add_sub_cancel] at this
theorem fix (hK : ∀ j ∈ J, ∃ k : ∀ i, K i, (∀ i, k i ∈ J' i) ∧ ∀ y, π j (T y) = T fun i => σ i (k i) (y i))
    {e : ∀ i, V i} (he : ∀ i, e i ∈ fx (σ i) (J' i)) : T e ∈ fx π J := fun j hj => by
  obtain ⟨k, hk, h⟩ := hK j hj
  rw [h]; congr 1; funext i; exact he i (k i) (hk i)
variable [TopologicalSpace G] [IsTopologicalGroup G] [∀ i, TopologicalSpace (K i)] [∀ i, IsTopologicalGroup (K i)]
theorem fixed_span (hs : Smooth π) (hJc : IsCompact (J : Set G)) (hsi : ∀ i, Smooth (σ i))
    (hJi : ∀ i, IsCompact (J' i : Set (K i))) (hT : Eqv σ π T κ) (hJ : ∀ i, ∀ k ∈ J' i, κ i k ∈ J)
    (hK : ∀ j ∈ J, ∃ k : ∀ i, K i, (∀ i, k i ∈ J' i) ∧ ∀ y, π j (T y) = T fun i => σ i (k i) (y i))
    {F : X} (hF : F ∈ Submodule.span ℂ (Set.range T)) (hFJ : F ∈ fx π J) :
    F ∈ Submodule.span ℂ (T '' {x | ∀ i, x i ∈ fx (σ i) (J' i)}) := by
  have key : ∀ x, ej hs hJc (T x) ∈ Submodule.span ℂ (T '' {x | ∀ i, x i ∈ fx (σ i) (J' i)}) := fun x => by
    choose e he1 he2 using fun i => mean (hsi i) (hJi i) (x i) (A := J' i) fun j hj => ⟨j, hj, rfl⟩
    rw [ej_eq_of_mem_fx_of_sub_mem_cv hs hJc (fix hK he1) (multilinear_sub_mem_telescope hT hJ x e he2)]
    exact Submodule.subset_span ⟨e, he1, rfl⟩
  have main : ∀ F ∈ Submodule.span ℂ (Set.range T),
      ej hs hJc F ∈ Submodule.span ℂ (T '' {x | ∀ i, x i ∈ fx (σ i) (J' i)}) := fun F hF => by
    induction hF using Submodule.span_induction with
    | mem y hy => obtain ⟨x, rfl⟩ := hy; exact key x
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  rw [← ej_eq_self_of_mem_fx hs hJc hFJ]; exact main F hF
theorem fd_span (S : ∀ i, Submodule ℂ (V i)) [∀ i, FiniteDimensional ℂ (S i)] :
    FiniteDimensional ℂ (Submodule.span ℂ (T '' {x | ∀ i, x i ∈ S i})) := by
  let T' : MultilinearMap ℂ (fun i => S i) X := T.compLinearMap fun i => (S i).subtype
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (PiTensorProduct.lift T')) ?_
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨PiTensorProduct.tprod ℂ fun i => ⟨x i, hx i⟩, by simp [T']⟩
theorem averaging_comm_equivariant_map {H V' W' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W'] [Module ℂ W'] {ρ : Representation ℂ H V'} {τ : Representation ℂ H W'} (hρ : Smooth ρ)
    (hτ : Smooth τ) {L : Subgroup H} (hL : IsCompact (L : Set H)) (A : V' →ₗ[ℂ] W')
    (hA : ∀ h x, A (ρ h x) = τ h (A x)) (x : V') : ej hτ hL (A x) = A (ej hρ hL x) := by
  refine ej_eq_of_mem_fx_of_sub_mem_cv hτ hL (fun a ha => by rw [← hA, ej_mem_fx hρ hL x a ha]) ?_
  have : cv ρ L ≤ (cv τ L).comap A := coinvariantsKer_le₂ fun a ha ξ => by
    simp only [Submodule.mem_comap, map_sub, hA]; exact action_sub_mem_coinvariantsKer ha _
  simpa [map_sub] using this (ej_sub_mem_cv hρ hL x)
end UnitaryLift.Fl
