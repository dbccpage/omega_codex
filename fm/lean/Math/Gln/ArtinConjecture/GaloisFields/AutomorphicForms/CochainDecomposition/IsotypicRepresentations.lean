import Gln.Functoriality.SmallRank.PadicGroups.GenericIrreducibility.DensityAndComplements
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
open scoped TensorProduct Classical
noncomputable section
namespace ArtinGaloisProofs.IsotypicCochainTensor
variable {G σ V : Type} [Group G] [AddCommGroup σ] [Module ℂ σ] [AddCommGroup V] [Module ℂ V]

def Good (π : Representation ℂ G σ) : Prop :=
  (Nontrivial σ ∧ ∀ W : Submodule ℂ σ, (∀ g, ∀ x ∈ W, π g x ∈ W) → W = ⊥ ∨ W = ⊤) ∧
  ∀ T : Module.End ℂ σ, (∀ h x, T (π h x) = π h (T x)) → ∃ c : ℂ, ∀ x, T x = c • x

def Intertwiners₃ (π : Representation ℂ G σ) (ρ : Representation ℂ G V) : Submodule ℂ (σ →ₗ[ℂ] V) where
  carrier := {f | ∀ g x, f (π g x) = ρ g (f x)}
  add_mem' {f f'} hf hf' g x := by simp [hf g x, hf' g x]
  zero_mem' g x := by simp
  smul_mem' c f hf g x := by simp [hf g x]

def Iso (π : Representation ℂ G σ) (ρ : Representation ℂ G V) : Prop :=
  ⊤ ≤ ⨆ f : Intertwiners₃ π ρ, LinearMap.range (f : σ →ₗ[ℂ] V)

variable {π : Representation ℂ G σ} {ρ : Representation ℂ G V}

theorem intertwiner_asAlgebraHom (f : σ →ₗ[ℂ] V) (hf : ∀ g x, f (π g x) = ρ g (f x)) (a : MonoidAlgebra ℂ G) (x : σ) :
    f (π.asAlgebraHom a x) = ρ.asAlgebraHom a (f x) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g c => simp [Representation.asAlgebraHom_single, hf]

theorem comm_alg (c : Module.End ℂ V) (hc : ∀ g, Commute c (ρ g)) (a : MonoidAlgebra ℂ G) (x : V) :
    c (ρ.asAlgebraHom a x) = ρ.asAlgebraHom a (c x) :=
  intertwiner_asAlgebraHom (π := ρ) c (fun g x => LinearMap.congr_fun (hc g) x) a x

theorem dens_ext (h : Good π) {W : Submodule ℂ σ} (f : W →ₗ[ℂ] σ) (s : Finset W) :
    ∃ a : MonoidAlgebra ℂ G, ∀ x ∈ s, π.asAlgebraHom a (x : σ) = f x := by
  obtain ⟨A, hA⟩ := f.exists_extend
  obtain ⟨r, hr, e⟩ := SymplecticTransfer.GenericIrreducibility.dens π h.1.1 h.1.2 h.2 A (s.image Subtype.val)
  have hr' : r ∈ LinearMap.range π.asAlgebraHom.toLinearMap := by
    refine Submodule.span_le.2 ?_ hr
    rintro _ ⟨g, rfl⟩
    exact ⟨MonoidAlgebra.single g 1, by simp [Representation.asAlgebraHom_single]⟩
  obtain ⟨a, rfl⟩ := hr'
  refine ⟨a, fun x hx => ?_⟩
  rw [← LinearMap.congr_fun hA x]
  exact (e _ (Finset.mem_image_of_mem _ hx)).symm

theorem kill (h : Good π) (f : σ →ₗ[ℂ] V) (hf : ∀ g x, f (π g x) = ρ g (f x)) {x0 : σ} (hx : x0 ≠ 0) (h0 : f x0 = 0)
    (x : σ) : f x = 0 := by
  rcases h.1.2 (LinearMap.ker f) (fun g x hx => by simp_all [LinearMap.mem_ker]) with e | e
  · exact absurd ((Submodule.eq_bot_iff _).1 e x0 h0) hx
  · exact LinearMap.mem_ker.1 (e ▸ Submodule.mem_top)

def evL (π : Representation ℂ G σ) (ρ : Representation ℂ G V) : (Intertwiners₃ π ρ) ⊗[ℂ] σ →ₗ[ℂ] V :=
  TensorProduct.lift (Intertwiners₃ π ρ).subtype

theorem intertwinerEval_tmul (f : Intertwiners₃ π ρ) (x : σ) : evL π ρ (f ⊗ₜ x) = f.1 x := rfl

theorem intertwinerEval_injective (h : Good π) : Function.Injective (evL π ρ) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let b := Module.Basis.ofVectorSpace ℂ σ
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b t
  have hc : c = 0 := by
    refine Finsupp.ext fun j => ?_
    by_contra hj
    obtain ⟨a, ha⟩ := dens_ext h (W := ⊤) ((b.constr ℂ fun i => if i = j then b i else 0).comp (Submodule.subtype _))
      (c.support.image fun i => ⟨b i, Submodule.mem_top⟩)
    have e : ∀ i ∈ c.support, π.asAlgebraHom a (b i) = if i = j then b i else 0 := fun i hi => by
      have := ha ⟨b i, Submodule.mem_top⟩ (Finset.mem_image.2 ⟨i, hi, rfl⟩)
      simpa using this
    have z := congrArg (ρ.asAlgebraHom a) ht
    rw [Finsupp.sum, map_sum, map_sum, map_zero, Finset.sum_eq_single j] at z
    · rw [intertwinerEval_tmul, ← intertwiner_asAlgebraHom _ (c j).2, e j (Finsupp.mem_support_iff.2 hj), if_pos rfl] at z
      exact hj (Subtype.ext (LinearMap.ext fun x => kill h _ (c j).2 (b.ne_zero j) z x))
    · intro i hi ne
      rw [intertwinerEval_tmul, ← intertwiner_asAlgebraHom _ (c i).2, e i hi, if_neg ne, map_zero]
    · intro hn
      exact absurd (Finsupp.notMem_support_iff.1 hn) hj
  simp [hc]

theorem intertwinerEval_surjective (h : Iso π ρ) : Function.Surjective (evL π ρ) := fun y => by
  have : (⊤ : Submodule ℂ V) ≤ LinearMap.range (evL π ρ) :=
    h.trans (iSup_le fun f => by rintro _ ⟨x, rfl⟩; exact ⟨f ⊗ₜ x, rfl⟩)
  exact this (Submodule.mem_top : y ∈ (⊤ : Submodule ℂ V))

def post (c : Module.End ℂ V) (hc : ∀ g, Commute c (ρ g)) : Module.End ℂ (Intertwiners₃ π ρ) where
  toFun f := ⟨c.comp f.1, fun g x => (congrArg c (f.2 g x)).trans (LinearMap.congr_fun (hc g) (f.1 x))⟩
  map_add' f f' := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' r f := Subtype.ext (LinearMap.comp_smul _ _ _)

theorem intertwinerEval_post_rTensor (c : Module.End ℂ V) (hc : ∀ g, Commute c (ρ g)) (t : (Intertwiners₃ π ρ) ⊗[ℂ] σ) :
    evL π ρ ((post c hc).rTensor σ t) = c (evL π ρ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f x => rfl
  | add a b ha hb => simp [ha, hb]

def SubgroupFixedVectors₄ (π : Representation ℂ G σ) (U : Subgroup G) : Submodule ℂ σ := ⨅ u : U, LinearMap.ker (π u.1 - 1)

theorem mem_fixedVectors_iff₅ {U : Subgroup G} {x : σ} : x ∈ SubgroupFixedVectors₄ π U ↔ ∀ u ∈ U, π u x = x := by
  simp [SubgroupFixedVectors₄, Submodule.mem_iInf, sub_eq_zero]

theorem split (h : Good π) (hI : Iso π ρ) (U : Subgroup G) (C : Set (Module.End ℂ V))
    (hC : ∀ c ∈ C, ∀ g, Commute c (ρ g)) {y : V} (hy : ∀ u ∈ U, ρ u y = y) (hy' : ∀ c ∈ C, c y = 0) :
    y ∈ Submodule.span ℂ {z | ∃ f : Intertwiners₃ π ρ, (∀ c ∈ C, c.comp f.1 = 0) ∧ ∃ x ∈ SubgroupFixedVectors₄ π U, f.1 x = z} := by
  obtain ⟨t, rfl⟩ := intertwinerEval_surjective hI y
  obtain ⟨c₀, hc₀⟩ := TensorProduct.eq_repr_basis_left (Module.Basis.ofVectorSpace ℂ (Intertwiners₃ π ρ)) t
  have hfix : ∀ k, c₀ k ∈ SubgroupFixedVectors₄ π U := fun k => mem_fixedVectors_iff₅.2 fun u hu => by
    have e : (π u - 1 : Module.End ℂ σ).lTensor (Intertwiners₃ π ρ) t = 0 := intertwinerEval_injective h (by
      rw [map_zero, LinearMap.lTensor_sub]
      change evL π ρ ((π u).lTensor (Intertwiners₃ π ρ) t - (LinearMap.id (R := ℂ) (M := σ)).lTensor (Intertwiners₃ π ρ) t) = 0
      rw [map_sub, LinearMap.lTensor_id]
      have : ∀ t, evL π ρ ((π u).lTensor (Intertwiners₃ π ρ) t) = ρ u (evL π ρ t) := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul f x => exact f.2 u x
        | add a b ha hb => simp [ha, hb]
      rw [this, hy u hu, LinearMap.id_apply, sub_self])
    rw [← hc₀, Finsupp.sum, map_sum] at e
    simp only [LinearMap.lTensor_tmul] at e
    have := TensorProduct.sum_tmul_basis_left_eq_zero (Module.Basis.ofVectorSpace ℂ (Intertwiners₃ π ρ))
      (c₀.mapRange (fun x => (π u - 1 : Module.End ℂ σ) x) (map_zero _)) (by
        rw [Finsupp.sum_mapRange_index (by simp)]; exact e)
    have := DFunLike.congr_fun this k
    simpa [sub_eq_zero] using this
  let b := Module.Basis.ofVectorSpace ℂ (SubgroupFixedVectors₄ π U)
  have ht : t ∈ LinearMap.range ((SubgroupFixedVectors₄ π U).subtype.lTensor (Intertwiners₃ π ρ)) :=
    hc₀ ▸ Submodule.sum_mem _ fun k _ => ⟨_ ⊗ₜ (⟨c₀ k, hfix k⟩ : SubgroupFixedVectors₄ π U), rfl⟩
  obtain ⟨t', rfl⟩ := ht
  obtain ⟨d, rfl⟩ := TensorProduct.eq_repr_basis_right b t'
  rw [Finsupp.sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨d j, fun c hc => ?_, _, (b j).2, rfl⟩
  have e : (post c (hC c hc)).rTensor (SubgroupFixedVectors₄ π U) (d.sum fun i m => m ⊗ₜ b i) = 0 := by
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := Intertwiners₃ π ρ) (SubgroupFixedVectors₄ π U).subtype Subtype.val_injective (intertwinerEval_injective h ?_)
    rw [map_zero, map_zero, ← LinearMap.comp_apply (LinearMap.lTensor _ _), LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, intertwinerEval_post_rTensor]
    exact hy' c hc
  rw [Finsupp.sum, map_sum] at e
  simp only [LinearMap.rTensor_tmul] at e
  have := TensorProduct.sum_tmul_basis_right_eq_zero b (d.mapRange (post c (hC c hc)) (map_zero _)) (by
    rw [Finsupp.sum_mapRange_index (by simp)]; exact e)
  exact congrArg Subtype.val (DFunLike.congr_fun this j)

end ArtinGaloisProofs.IsotypicCochainTensor
