import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.CochainTensorDecomposition
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TensorDecomposition.TwoHalves
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CuspSystemEveryDegree
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → Type} [∀ i, AddCommGroup (T i)] [∀ i, Module ℂ (T i)]
  {M : Type} [AddCommGroup M] [Module ℂ M]

abbrev op1 (M : Type) [AddCommGroup M] [Module ℂ M] (i : ι) (a : T i →ₗ[ℂ] T i) :
    (M ⊗[ℂ] (⨂[ℂ] j, T j)) →ₗ[ℂ] (M ⊗[ℂ] (⨂[ℂ] j, T j)) :=
  TensorProduct.map LinearMap.id (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i a))

theorem op1_mul (i : ι) (a b : T i →ₗ[ℂ] T i) : op1 M i (a * b) = op1 M i a ∘ₗ op1 M i b := by
  rw [op1, op1, op1, ← TensorProduct.map_comp, ← PiTensorProduct.map_comp]
  congr 2
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [Module.End.mul_eq_comp]
  · simp [Function.update_of_ne hj]

def stab (P : Submodule ℂ (M ⊗[ℂ] (⨂[ℂ] j, T j))) (i : ι) : Subalgebra ℂ (Module.End ℂ (T i)) where
  carrier := {a | ∀ y ∈ P, op1 M i a y ∈ P}
  mul_mem' := by
    intro a b ha hb y hy
    rw [op1_mul]
    exact ha _ (hb y hy)
  add_mem' := by
    intro a b ha hb y hy
    show op1 M i (a + b) y ∈ P
    rw [op1, PiTensorProduct.map_update_add, TensorProduct.map_add_right, LinearMap.add_apply]
    exact P.add_mem (ha y hy) (hb y hy)
  algebraMap_mem' := by
    intro c y hy
    have h : (algebraMap ℂ (Module.End ℂ (T i)) c) = c • (LinearMap.id : T i →ₗ[ℂ] T i) := by
      ext v; simp [Algebra.algebraMap_eq_smul_one]
    show op1 M i _ y ∈ P
    rw [h, op1, PiTensorProduct.map_update_smul, Function.update_eq_self, PiTensorProduct.map_id,
      TensorProduct.map_smul_right, TensorProduct.map_id]
    exact P.smul_mem c hy

theorem stab_map (P : Submodule ℂ (M ⊗[ℂ] (⨂[ℂ] j, T j))) (h : ∀ i (a : T i →ₗ[ℂ] T i), ∀ y ∈ P, op1 M i a y ∈ P)
    (f : ∀ i, T i →ₗ[ℂ] T i) : ∀ y ∈ P, TensorProduct.map LinearMap.id (PiTensorProduct.map f) y ∈ P := by
  have key : ∀ s : Finset ι, ∀ f : ∀ i, T i →ₗ[ℂ] T i, (∀ i ∉ s, f i = LinearMap.id) →
      ∀ y ∈ P, TensorProduct.map LinearMap.id (PiTensorProduct.map f) y ∈ P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f hf y hy
      obtain rfl : f = fun _ => LinearMap.id := funext fun i => hf i (Finset.notMem_empty i)
      rw [PiTensorProduct.map_id, TensorProduct.map_id]; exact hy
    | insert a s ha ih =>
      intro f hf y hy
      let g : ∀ i, T i →ₗ[ℂ] T i := Function.update f a LinearMap.id
      have hg : ∀ i ∉ s, g i = LinearMap.id := by
        intro i hi
        by_cases hia : i = a
        · subst hia; simp [g]
        · simp only [g, Function.update_of_ne hia]
          exact hf i (by simp [hia, hi])
      let u : ∀ i, T i →ₗ[ℂ] T i := Function.update (fun j => (LinearMap.id : T j →ₗ[ℂ] T j)) a (f a)
      have hfe : f = fun i => u i ∘ₗ g i := by
        funext i
        by_cases hia : i = a
        · subst hia; simp [g, u]
        · simp [g, u, Function.update_of_ne hia]
      have hc : TensorProduct.map (LinearMap.id : M →ₗ[ℂ] M) (PiTensorProduct.map fun i => u i ∘ₗ g i) =
          op1 M a (f a) ∘ₗ TensorProduct.map LinearMap.id (PiTensorProduct.map g) := by
        rw [op1, ← TensorProduct.map_comp, ← PiTensorProduct.map_comp, LinearMap.id_comp]
      rw [hfe, hc, LinearMap.comp_apply]
      exact h a (f a) _ (ih g hg y hy)
  exact key Finset.univ f (fun i hi => absurd (Finset.mem_univ i) hi)

theorem split (P : Submodule ℂ (M ⊗[ℂ] (⨂[ℂ] j, T j))) [∀ i, FiniteDimensional ℂ (T i)]
    (h : ∀ i (a : T i →ₗ[ℂ] T i), ∀ y ∈ P, op1 M i a y ∈ P) :
    ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module ℂ M') (j : M' →ₗ[ℂ] M)
      (e : M' ⊗[ℂ] (⨂[ℂ] j, T j) ≃ₗ[ℂ] P), ∀ z, (e z : M ⊗[ℂ] (⨂[ℂ] j, T j)) = TensorProduct.map j LinearMap.id z := by
  let M' : Submodule ℂ M :=
    { carrier := {m | ∀ t, m ⊗ₜ[ℂ] t ∈ P}
      add_mem' := fun {a b} ha hb t => by rw [TensorProduct.add_tmul]; exact P.add_mem (ha t) (hb t)
      zero_mem' := fun t => by rw [TensorProduct.zero_tmul]; exact P.zero_mem
      smul_mem' := fun c a ha t => by rw [← TensorProduct.smul_tmul']; exact P.smul_mem c (ha t) }
  let J : M' ⊗[ℂ] (⨂[ℂ] j, T j) →ₗ[ℂ] M ⊗[ℂ] (⨂[ℂ] j, T j) := TensorProduct.map M'.subtype LinearMap.id
  have hJ : Function.Injective J :=
    Module.Flat.rTensor_preserves_injective_linearMap M'.subtype M'.subtype_injective
  have hle : LinearMap.range J ≤ P := by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact P.zero_mem
    | tmul m t => exact m.2 t
    | add a b ha hb => rw [map_add]; exact P.add_mem ha hb
  have hge : P ≤ LinearMap.range J := by
    intro x hx
    let b : ∀ i, Module.Basis (Fin (Module.finrank ℂ (T i))) ℂ (T i) := fun i => Module.finBasis ℂ (T i)
    let Bs := Basis.piTensorProduct b
    let cd := fun p => (TensorProduct.rid ℂ M).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (Bs.coord p)
    have hrec : ∀ z : M ⊗[ℂ] (⨂[ℂ] j, T j), z = ∑ p, cd p z ⊗ₜ[ℂ] Bs p := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul m t =>
        conv_lhs => rw [← Bs.sum_repr t, TensorProduct.tmul_sum]
        simp [cd, TensorProduct.smul_tmul]
      | add a c ha hc =>
        conv_lhs => rw [ha, hc]
        simp [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    have hm : ∀ p, cd p x ∈ M' := by
      intro p
      show ∀ t, _ ∈ P
      intro t
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r v =>
        let f : ∀ i, T i →ₗ[ℂ] T i := fun i => ((b i).coord (p i)).smulRight (v i)
        have hf : ∀ q, PiTensorProduct.map f (Bs q) = (if q = p then (1 : ℂ) else 0) • PiTensorProduct.tprod ℂ v := by
          intro q
          rw [Basis.piTensorProduct_apply, PiTensorProduct.map_tprod]
          split_ifs with hq
          · subst hq
            rw [one_smul]; congr 1; funext i; simp [f]
          · obtain ⟨i, hi⟩ : ∃ i, q i ≠ p i := by
              by_contra hc; push Not at hc; exact hq (funext hc)
            rw [zero_smul]
            exact MultilinearMap.map_coord_zero _ i (by simp [f, Finsupp.single_apply, hi])
        have h2 := stab_map P h f x hx
        have h3 : TensorProduct.map LinearMap.id (PiTensorProduct.map f) x = cd p x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v := by
          conv_lhs => rw [hrec x]
          rw [map_sum, Finset.sum_eq_single p]
          · simp [hf]
          · intro q _ hq; simp [hf, hq]
          · simp
        rw [h3] at h2
        rw [TensorProduct.tmul_smul]
        exact P.smul_mem r h2
      | add a c ha hc => rw [TensorProduct.tmul_add]; exact P.add_mem ha hc
    exact ⟨∑ p, (⟨cd p x, hm p⟩ : M') ⊗ₜ[ℂ] Bs p, by simp only [J, map_sum, TensorProduct.map_tmul]; exact (hrec x).symm⟩
  exact ⟨M', inferInstance, inferInstance, M'.subtype,
    (LinearEquiv.ofInjective J hJ).trans (LinearEquiv.ofEq _ _ (le_antisymm hle hge)), fun z => rfl⟩

theorem op1_nat {M' : Type} [AddCommGroup M'] [Module ℂ M'] (j : M' →ₗ[ℂ] M) (i : ι) (a : T i →ₗ[ℂ] T i)
    (z : M' ⊗[ℂ] (⨂[ℂ] k, T k)) :
    op1 M i a (TensorProduct.map j LinearMap.id z) = TensorProduct.map j LinearMap.id (op1 M' i a z) := by
  simp only [op1]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m t => simp
  | add x y hx hy => simp [map_add, hx, hy]

theorem decomp [∀ i, FiniteDimensional ℂ (T i)]
    (hBu : ∀ i (B : Subalgebra ℂ (Module.End ℂ (T i))),
      (∀ W : Submodule ℂ (T i), (∀ a ∈ B, ∀ y ∈ W, a y ∈ W) → W = ⊥ ∨ W = ⊤) → B = ⊤)
    {H : Type} [AddCommGroup H] [Module ℂ H] (X : Submodule ℂ H) (G : X →ₗ[ℂ] M ⊗[ℂ] (⨂[ℂ] j, T j))
    (hG : Function.Injective G) (Ok : ∀ i, (H → H) → (T i →ₗ[ℂ] T i) → Prop)
    (key : ∀ i F a, Ok i F a → ∀ x : X, ∃ hmem : F x ∈ X, G ⟨_, hmem⟩ = op1 M i a (G x))
    (irr : ∀ i, ∀ W : Submodule ℂ (T i), (∀ F a, Ok i F a → ∀ y ∈ W, a y ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module ℂ M') (e : X ≃ₗ[ℂ] M' ⊗[ℂ] (⨂[ℂ] j, T j)),
      ∀ i F a, Ok i F a → ∀ y, F (e.symm y : H) = (e.symm (op1 M' i a y) : H) := by
  have hall : ∀ i (a : T i →ₗ[ℂ] T i), ∀ y ∈ LinearMap.range G, op1 M i a y ∈ LinearMap.range G := by
    intro i a
    show a ∈ stab (LinearMap.range G) i
    rw [hBu i (stab (LinearMap.range G) i) fun W hW => irr i W fun F a ha y hy => hW a (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨hmem, h⟩ := key i F a ha x
      exact ⟨⟨_, hmem⟩, h⟩) y hy]
    trivial
  obtain ⟨M', _, _, j, e, he⟩ := split (LinearMap.range G) hall
  let eT : X ≃ₗ[ℂ] M' ⊗[ℂ] (⨂[ℂ] j, T j) := (LinearEquiv.ofInjective G hG).trans e.symm
  have hj : ∀ z, G (eT.symm z) = TensorProduct.map j LinearMap.id z := fun z => by
    rw [← he z]
    exact congrArg Subtype.val ((LinearEquiv.ofInjective G hG).apply_symm_apply (e z))
  refine ⟨M', inferInstance, inferInstance, eT, fun i F a ha y => ?_⟩
  obtain ⟨hmem, h⟩ := key i F a ha (eT.symm y)
  exact congrArg Subtype.val (hG ((h.trans (congrArg (op1 M i a) (hj y))).trans
    ((op1_nat j i a y).trans (hj _).symm)) : (⟨_, hmem⟩ : X) = _)

end
end ArtinGaloisProofs.CuspSystemEveryDegree
