import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CochainDecomposition.CommutingPlaces
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped TensorProduct Classical
noncomputable section
namespace ArtinGaloisProofs.IsotypicCochainTensor
variable {ι : Type} [Fintype ι] {G σ : ι → Type} [∀ i, Group (G i)] [∀ i, AddCommGroup (σ i)] [∀ i, Module ℂ (σ i)]
  {π : ∀ i, Representation ℂ (G i) (σ i)} {V : Type} [AddCommGroup V] [Module ℂ V]

def MultilinearIntertwiners (π : ∀ i, Representation ℂ (G i) (σ i)) (ρ : ∀ i, Representation ℂ (G i) V) (C : Set (Module.End ℂ V)) :
    Submodule ℂ (MultilinearMap ℂ σ V) where
  carrier := {φ | (∀ i g x, φ (Function.update x i (π i g (x i))) = ρ i g (φ x)) ∧ ∀ c ∈ C, ∀ x, c (φ x) = 0}
  add_mem' {p q} hp hq := ⟨fun i g x => by simp [hp.1 i g x, hq.1 i g x], fun c hc x => by simp [hp.2 c hc x, hq.2 c hc x]⟩
  zero_mem' := ⟨fun i g x => by simp, fun c hc x => by simp⟩
  smul_mem' r p hp := ⟨fun i g x => by simp [hp.1 i g x], fun c hc x => by simp [hp.2 c hc x]⟩

variable {ρ : ∀ i, Representation ℂ (G i) V} {C : Set (Module.End ℂ V)}

theorem multilinearIntertwiner_update_asAlgebraHom (φ : MultilinearIntertwiners π ρ C) (i : ι) (a : MonoidAlgebra ℂ (G i)) (x : ∀ i, σ i) :
    φ.1 (Function.update x i ((π i).asAlgebraHom a (x i))) = (ρ i).asAlgebraHom a (φ.1 x) := by
  have := intertwiner_asAlgebraHom (π := π i) (ρ := ρ i) (φ.1.toLinearMap x i) (fun g v => by
    have := φ.2.1 i g (Function.update x i v)
    simpa using this) a (x i)
  simpa using this

theorem multilinearIntertwiner_eq_zero (hg : ∀ i, Good (π i)) (φ : MultilinearIntertwiners π ρ C) (z : ∀ i, σ i) (hz : ∀ i, z i ≠ 0) (h0 : φ.1 z = 0) : φ = 0 := by
  suffices ∀ (T : Finset ι) x, (∀ i ∉ T, x i = z i) → φ.1 x = 0 from
    Subtype.ext (MultilinearMap.ext fun x => this Finset.univ x fun i hi => absurd (Finset.mem_univ i) hi)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun x hx => by rwa [funext fun i => hx i (Finset.notMem_empty i)]
  | insert a T ha ih =>
    intro x hx
    have := kill (hg a) (ρ := ρ a) (φ.1.toLinearMap x a) (fun g v => by
      have := φ.2.1 a g (Function.update x a v)
      simpa using this) (hz a) (ih (Function.update x a (z a)) fun i hi => by
        by_cases e : i = a
        · subst e; simp
        · rw [Function.update_of_ne e]; exact hx i fun h => (Finset.mem_insert.1 h).elim e hi) (x a)
    simpa using this

variable (U : ∀ i, Subgroup (G i))

def big (π : ∀ i, Representation ℂ (G i) (σ i)) (ρ : ∀ i, Representation ℂ (G i) V) (C : Set (Module.End ℂ V))
    (W : ∀ i, Submodule ℂ (σ i)) : (MultilinearIntertwiners π ρ C) ⊗[ℂ] (⨂[ℂ] i, W i) →ₗ[ℂ] V :=
  TensorProduct.lift
    { toFun := fun φ => PiTensorProduct.lift (φ.1.compLinearMap fun i => (W i).subtype)
      map_add' := fun p q => by ext x; simp
      map_smul' := fun r p => by ext x; simp }

theorem big_tmul (W : ∀ i, Submodule ℂ (σ i)) (φ : MultilinearIntertwiners π ρ C) (x : ∀ i, W i) :
    big π ρ C W (φ ⊗ₜ PiTensorProduct.tprod ℂ x) = φ.1 fun i => (x i : σ i) := by simp [big]

theorem big_inj (hg : ∀ i, Good (π i)) (W : ∀ i, Submodule ℂ (σ i)) : Function.Injective (big π ρ C W) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := fun i => Module.Basis.ofVectorSpace ℂ (W i)
  let bb := Basis.piTensorProduct b
  obtain ⟨d, rfl⟩ := TensorProduct.eq_repr_basis_right bb t
  have e0 : ∑ p ∈ d.support, (d p).1 (fun i => (b i (p i) : σ i)) = 0 := by
    rw [Finsupp.sum, map_sum] at ht
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) ht
    rw [show bb p = ⨂ₜ[ℂ] i, b i (p i) from Basis.piTensorProduct_apply b p, big_tmul]
  suffices d = 0 by simp [this]
  refine Finsupp.ext fun q => ?_
  by_contra hq
  have key : ∀ T : Finset ι, ∑ p ∈ d.support with (∀ i ∈ T, p i = q i), (d p).1 (fun i => (b i (p i) : σ i)) = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using e0
    | insert a T ha ih =>
      obtain ⟨r, hr⟩ := dens_ext (hg a) ((W a).subtype.comp ((b a).constr ℂ fun j => if j = q a then b a j else 0))
        (d.support.image fun p => b a (p a))
      have := congrArg ((ρ a).asAlgebraHom r) ih
      rw [map_sum, map_zero] at this
      refine Eq.trans ?_ this
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hT : ∀ i ∈ T, p i = q i
      · rw [if_pos hT, ← multilinearIntertwiner_update_asAlgebraHom (d p) a r, hr _ (Finset.mem_image_of_mem _ hp)]
        by_cases hpa : p a = q a
        · rw [if_pos (fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ hpa) (hT i))]
          simp [hpa]
          rw [← hpa]
          exact congrArg _ (Function.update_eq_self a _).symm
        · rw [if_neg fun h => hpa (h a (Finset.mem_insert_self _ _))]
          refine ((d p).1.map_coord_zero a ?_).symm
          simp [hpa]
      · rw [if_neg hT, if_neg fun h => hT fun i hi => h i (Finset.mem_insert_of_mem hi)]
  have := key Finset.univ
  rw [Finset.sum_eq_single q (fun p hp ne => absurd (funext fun i => (show ∀ i ∈ (Finset.univ : Finset ι), p i = q i from (Finset.mem_filter.1 hp).2) i (Finset.mem_univ i)) ne)
    (fun h => absurd (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hq, fun _ _ => rfl⟩) h)] at this
  exact hq (multilinearIntertwiner_eq_zero hg _ _ (fun i h => (b i).ne_zero (q i) (Subtype.ext h)) this)

theorem main (hg : ∀ i, Good (π i)) (hI : ∀ i, Iso (π i) (ρ i))
    (hcm : ∀ i j, i ≠ j → ∀ g h, Commute (ρ i g) (ρ j h)) (hC : ∀ c ∈ C, ∀ i g, Commute c (ρ i g))
    (W : ∀ i, Submodule ℂ (σ i)) (hW : ∀ i x, x ∈ W i ↔ ∀ u ∈ U i, π i u x = x)
    (X : Submodule ℂ V) (hX : ∀ y, y ∈ X ↔ (∀ i, ∀ u ∈ U i, ρ i u y = y) ∧ ∀ c ∈ C, c y = 0) :
    ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module ℂ M') (e : X ≃ₗ[ℂ] M' ⊗[ℂ] (⨂[ℂ] i, W i)),
      ∀ (i : ι) (a : MonoidAlgebra ℂ (G i)) (T : W i →ₗ[ℂ] W i), (∀ x, (T x : σ i) = (π i).asAlgebraHom a x) →
        ∀ y y' : X, (y' : V) = (ρ i).asAlgebraHom a y →
          e y' = TensorProduct.map LinearMap.id (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i T)) (e y) := by
  have hmem : ∀ t, big π ρ C W t ∈ X := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [map_add]; exact X.add_mem hp hq
    | tmul φ x =>
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r x =>
        rw [TensorProduct.tmul_smul, map_smul, big_tmul]
        refine X.smul_mem r ((hX _).2 ⟨fun i u hu => ?_, fun c hc => φ.2.2 c hc _⟩)
        rw [← φ.2.1 i u, (hW i _).1 (x i).2 u hu, Function.update_eq_self]
      | add p q hp hq => rw [TensorProduct.tmul_add, map_add]; exact X.add_mem hp hq
  let Φ := (big π ρ C W).codRestrict X hmem
  have hsurj : Function.Surjective Φ := fun y => by
    have h1 := surj hg U Finset.univ V ρ C (fun i _ => hI i) (fun i _ j _ => hcm i j) (fun c hc i _ => hC c hc i) y.1
      (fun i _ => ((hX y).1 y.2).1 i) ((hX y).1 y.2).2
    have h2 : Submodule.span ℂ (Vals π U Finset.univ ρ C) ≤ LinearMap.range (big π ρ C W) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨φ, hφ, hφC, x, hx, rfl⟩
      let e : (∀ i, σ i) → ∀ i : ↥(Finset.univ : Finset ι), σ i := fun z i => z i
      have eu : ∀ (z : ∀ i, σ i) i v, e (Function.update z i v) = Function.update (e z) ⟨i, Finset.mem_univ i⟩ v := fun z i v => by
        funext j
        by_cases h : j = ⟨i, Finset.mem_univ i⟩
        · subst h; simp [e]
        · rw [Function.update_of_ne h]
          exact Function.update_of_ne (fun k => h (Subtype.ext k)) _ _
      let φ' : MultilinearIntertwiners π ρ C := ⟨MultilinearMap.mk' (fun z => φ (e z)) (fun z i p q => by simp [eu]) (fun z i c p => by simp [eu]),
        fun i g z => (congrArg φ (eu z i _)).trans (hφ ⟨i, Finset.mem_univ i⟩ g (e z)), fun c hc z => hφC c hc (e z)⟩
      exact ⟨φ' ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun i => (⟨x ⟨i, Finset.mem_univ i⟩, (hW i _).2 (mem_fixedVectors_iff₅.1 (hx ⟨i, Finset.mem_univ i⟩))⟩ : W i),
        (big_tmul _ _ _).trans rfl⟩
    obtain ⟨t, ht⟩ := h2 h1
    exact ⟨t, Subtype.ext ht⟩
  let E := LinearEquiv.ofBijective Φ ⟨fun p q h => big_inj hg W (congrArg Subtype.val h), hsurj⟩
  refine ⟨MultilinearIntertwiners π ρ C, inferInstance, inferInstance, E.symm, fun i a T hT y y' h => ?_⟩
  have key : ∀ t, (ρ i).asAlgebraHom a (big π ρ C W t) = big π ρ C W
      (TensorProduct.map LinearMap.id (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i T)) t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul φ x =>
      induction x using PiTensorProduct.induction_on with
      | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
      | smul_tprod r x =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, map_smul, TensorProduct.tmul_smul, PiTensorProduct.map_tprod, big_tmul]
        rw [← multilinearIntertwiner_update_asAlgebraHom φ i a, ← hT]
        congr 2
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
  obtain ⟨t, rfl⟩ := E.surjective y
  rw [E.symm_apply_apply, LinearEquiv.symm_apply_eq]
  exact Subtype.ext (h.trans (key t))

end ArtinGaloisProofs.IsotypicCochainTensor
