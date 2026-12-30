import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Coefficients
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.ProjectiveChains
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Ind ArtinAllFields.Zeta

variable {p N q : ℕ} {K A W : Type} [Field K] [NumberField K] [CommRing A] [AddCommGroup W] [Module A W]
  {T : Set (Pl K)} {π : Submodule A (GA K N → W)} {Hs : Subgroup (GA K N)} {ψ : Hs →* Aˣ}

variable (q W) in
def upV : W →ₛₗ[algebraMap A (Cyc A q)] Cyc A q ⊗[A] W where
  toFun w := (1 : Cyc A q) ⊗ₜ[A] w
  map_add' := TensorProduct.tmul_add _
  map_smul' a w := (TensorProduct.tmul_smul a _ w).trans (algebraMap_smul (Cyc A q) a _).symm

variable (q) in
abbrev extPi (π : Submodule A (GA K N → W)) : Submodule (Cyc A q) (GA K N → Cyc A q ⊗[A] W) :=
  .span _ ((fun (f : GA K N → W) a => (1 : Cyc A q) ⊗ₜ[A] f a) '' π)

variable (q) in
theorem isIndAt_ext [NeZero q] (hi : IsIndAt T π Hs ψ) :
    IsIndAt T (extPi q π) Hs ((Units.map (algebraMap A (Cyc A q) : A →* Cyc A q)).comp ψ) where
  sat := hi.sat
  off h e := by rw [MonoidHom.comp_apply, hi.off h e, map_one]
  mem f := by
    constructor
    · intro m
      have le : extPi q π ≤ indMod (Cyc A q ⊗[A] W) ((Units.map (algebraMap A (Cyc A q) : A →* Cyc A q)).comp ψ) :=
        Submodule.span_le.2 (Set.image_subset_iff.2 fun g m => ind_map (fun h => rfl) (upV q W) ((hi.mem g).1 m))
      exact le m
    · intro hf
      have b := MonoidAlgebra.basis (Multiplicative (ZMod q)) A
      obtain ⟨c, k⟩ : ∃ c : _ → Cyc A q ⊗[A] W →ₗ[A] W, ∀ z, ∑ i, b i ⊗ₜ c i z = z := ⟨fun i => TensorProduct.lift (LinearMap.lsmul A W ∘ₗ b.coord i), fun z => by
        induction z with
        | zero => simp
        | add x y a b => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, a, b]
        | tmul x y => simp [TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]⟩
      rw [show f = ∑ i, b i • fun a => (1 : Cyc A q) ⊗ₜ[A] c i (f a) from funext fun a => by simp [TensorProduct.smul_tmul', k]]
      refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun a => c i (f a), (hi.mem _).2 ?_, rfl⟩)
      obtain ⟨C, cC, s⟩ := hf.cpt
      refine ⟨fun a h => ?_, hf.lc.comp (c i), C, cC, fun a nz => s a fun z => nz (by simp [z])⟩
      rw [hf.eqv a h, MonoidHom.comp_apply, Units.smul_def, Units.coe_map, MonoidHom.coe_coe, algebraMap_smul, map_smul,
        ← Units.smul_def]

end ArtinAllFieldsProofs.FineGroupModule
