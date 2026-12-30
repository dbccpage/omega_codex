import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TruncatedTaylorMap.GenericValues

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem genericValueAlgebra_linearDisjoint (hGv : GenericValuesStatement) (hLD : PlaceDivisorFirstStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Q P : Fin C.g → C.CurvePlace₂) (hP : C.IsIndependentGenericPoints (k0 K k Ω) P) (s : Finset (Fin C.g))
    (j : Fin C.g) (hj : j ∉ s) :
    (⨆ i ∈ s, GenericValueAlgebra hGv hp hU hC Q P hP i).LinearDisjoint (GenericValueAlgebra hGv hp hU hC Q P hP j) := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  set Bj := GenericValueAlgebra hGv hp hU hC Q P hP j with hBj
  set A := ⨆ i ∈ s, GenericValueAlgebra hGv hp hU hC Q P hP i with hA
  set Lj : IntermediateField K Ω := k0 K k Ω ⊔ ⨆ (i : Fin C.g) (_ : i ≠ j), C.ptF (k0 K k Ω) (P i) with hLj
  have hGpj : C.IsGenericPointOver Lj (P j) := hP j
  have hregj : ∀ f ∈ C.FunctionSubfieldOver Lj, f ∈ (P j).1 := (((hGv p K k Ω hp hU C hC Lj).2 (P j)).1).mp hGpj
  let Ls : Subalgebra (k0 K k Ω) Ω :=
    { carrier := Lj
      mul_mem' := fun ha hb => Lj.mul_mem ha hb
      add_mem' := fun ha hb => Lj.add_mem ha hb
      algebraMap_mem' := fun c => (le_sup_left : k0 K k Ω ≤ Lj) c.2 }
  have hAL : A ≤ Ls := by
    refine iSup₂_le fun i hi => ?_
    rintro _ ⟨f, hf, -, rfl⟩
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have h1 : C.vl (P i) f ∈ C.ptF (k0 K k Ω) (P i) :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨f, hf, mem_valuationSubring_genericPoint hGv hp hU hC P hP i f hf, rfl⟩)
    exact (le_sup_right : _ ≤ Lj) ((le_iSup₂ (f := fun (i : Fin C.g) (_ : i ≠ j) => C.ptF (k0 K k Ω) (P i)) i hij) h1)
  let bB := Module.Basis.ofVectorSpace (k0 K k Ω) Bj
  apply Subalgebra.LinearDisjoint.of_basis_right A Bj bB
  rw [linearIndependent_iff']
  intro t c hc κ hκ
  have hrep : ∀ x : Module.Basis.ofVectorSpaceIndex (k0 K k Ω) Bj,
      ∃ f ∈ C.FunctionSubfieldOver (k0 K k Ω), f ∈ (Q j).1 ∧ ((bB x : Bj) : Ω) = C.vl (P j) f := fun x => (bB x).2
  choose f hfFL hfQ hfv using hrep
  have hfunFieldLe : ∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω), g ∈ C.FunctionSubfieldOver Lj := fun g hg => functionsOver_le_of_le C le_sup_left hg
  have hcL : ∀ x, ((c x : A) : Ω) ∈ Lj := fun x => hAL (c x).2
  set h : C.F := ∑ x ∈ t, algebraMap Ω C.F (c x) * f x with hh
  have hhL : h ∈ C.FunctionSubfieldOver Lj := Subfield.sum_mem _ fun x _ =>
    (C.FunctionSubfieldOver Lj).mul_mem (Subfield.subset_closure (Or.inr ⟨_, hcL x, rfl⟩)) (hfunFieldLe _ (hfFL x))
  have hvh : C.vl (P j) h = 0 := by
    rw [hh, PlaceValueLinearity.value_sum₂ C hF (P j) _ _ (fun x _ => hregj _ ((C.FunctionSubfieldOver Lj).mul_mem
      (Subfield.subset_closure (Or.inr ⟨_, hcL x, rfl⟩)) (hfunFieldLe _ (hfFL x))))]
    have e : ∀ x ∈ t, C.vl (P j) (algebraMap Ω C.F (c x) * f x) = ((c x : A) : Ω) * ((bB x : Bj) : Ω) := by
      intro x _
      rw [PlaceValueLinearity.value_mul₃ C hF (P j) _ _ ((P j).2.1 _) (hregj _ (hfunFieldLe _ (hfFL x))),
        PlaceValueLinearity.value_algebraMap₃, hfv]
    rw [Finset.sum_congr rfl e]
    have hc' := hc
    simp only [Function.comp_apply, Subalgebra.coe_val] at hc'
    simpa [Algebra.smul_def] using hc'
  have hh0 : h = 0 := by
    obtain ⟨-, huniq, -⟩ := (hGv p K k Ω hp hU C hC Lj).2 (P j)
    have h0mem : (0 : Ω) ∈ C.ptF Lj (P j) := zero_mem _
    exact ((huniq hGpj 0 h0mem).1).unique ⟨hhL, hvh⟩ ⟨zero_mem _, by
      have := PlaceValueLinearity.value_algebraMap₃ C (P j) 0; rwa [map_zero] at this⟩
  set n := t.card
  let e := t.equivFin
  let a' : Fin n → Ω := fun m => ((c (e.symm m) : A) : Ω)
  let x' : Fin n → C.F := fun m => f (e.symm m)
  have hsum' : ∑ m, a' m • x' m = 0 := by
    rw [← hh0, hh]
    simp only [a', x', Algebra.smul_def]
    rw [← Finset.sum_coe_sort t]
    exact (Fintype.sum_equiv e.symm _ _ (fun m => rfl))
  have hpi : ∀ π : Ω →ₗ[k0 K k Ω] k0 K k Ω, π ((c κ : A) : Ω) = 0 := by
    intro π
    have h1 := hLD p K k Ω hp hU C hC (k0 K k Ω) π n a' x' (fun m => hfFL _) hsum'
    have hmem : ∀ m, ((π (a' m) : k0 K k Ω) : Ω) • x' m ∈ (P j).1 := by
      intro m
      rw [Algebra.smul_def]
      exact mul_mem ((P j).2.1 _) (hregj _ (hfunFieldLe _ (hfFL _)))
    have h2 : ∑ m, (fun m => π (a' m)) m • (⇑bB ∘ fun m => ((e.symm m : t) : _)) m = 0 := by
      simp only [Function.comp_apply]
      apply Subtype.ext
      have hv := congrArg (C.vl (P j)) h1
      rw [PlaceValueLinearity.value_sum₂ C hF (P j) _ _ (fun m _ => hmem m)] at hv
      have e2 : ∀ m, C.vl (P j) (((π (a' m) : k0 K k Ω) : Ω) • x' m) =
          ((π (a' m) : k0 K k Ω) : Ω) * ((bB (e.symm m) : Bj) : Ω) := by
        intro m
        rw [Algebra.smul_def, PlaceValueLinearity.value_mul₃ C hF (P j) _ _ ((P j).2.1 _) (hregj _ (hfunFieldLe _ (hfFL _))),
          PlaceValueLinearity.value_algebraMap₃, hfv]
      simp only [e2] at hv
      have h0v := PlaceValueLinearity.value_algebraMap₃ C (P j) 0
      rw [map_zero] at h0v
      rw [h0v] at hv
      simpa [Algebra.smul_def] using hv
    have hli := Fintype.linearIndependent_iff.mp (bB.linearIndependent.comp (fun m => ((e.symm m : t) : _))
      (Subtype.val_injective.comp e.symm.injective)) _ h2
    have h3 := hli (e ⟨κ, hκ⟩)
    simp only [a', Equiv.symm_apply_apply] at h3
    exact h3
  have := (Module.forall_dual_apply_eq_zero_iff (k0 K k Ω) ((c κ : A) : Ω)).mp hpi
  exact Subtype.ext this

end

end PadicSections.G
