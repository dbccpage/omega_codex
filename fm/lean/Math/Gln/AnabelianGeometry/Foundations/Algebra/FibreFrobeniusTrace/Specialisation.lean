import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsFib

open Polynomial

variable {A0 R : Type} [CommRing A0] [CommRing R] (η : A0 →+* R) (F : A0[X])

def fibreSpecialization : AdjoinRoot F →+* AdjoinRoot (F.map η) := AdjoinRoot.map η F (F.map η) dvd_rfl

theorem fibreSpecialization_of (c : A0) : fibreSpecialization η F (AdjoinRoot.of F c) = algebraMap R _ (η c) := by
  simp [fibreSpecialization, AdjoinRoot.algebraMap_eq]

theorem fibreSpecialization_root : fibreSpecialization η F (AdjoinRoot.root F) = AdjoinRoot.root (F.map η) := by
  simp [fibreSpecialization]

variable (σ : AdjoinRoot F →+* AdjoinRoot F)
  (hσ : ∀ c, fibreSpecialization η F (σ (AdjoinRoot.of F c)) = fibreSpecialization η F (AdjoinRoot.of F c))

include hσ in
theorem aeval_fibreSpecialization_map_root_eq_zero : aeval (fibreSpecialization η F (σ (AdjoinRoot.root F))) (F.map η) = 0 := by
  rw [aeval_def, eval₂_map]
  have e : (algebraMap R (AdjoinRoot (F.map η))).comp η =
      ((fibreSpecialization η F).comp σ).comp (AdjoinRoot.of F) := by
    ext c
    simp only [RingHom.comp_apply, hσ c, fibreSpecialization_of]
  rw [e, ← RingHom.comp_apply (fibreSpecialization η F) σ, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]

def phi : AdjoinRoot (F.map η) →ₐ[R] AdjoinRoot (F.map η) :=
  AdjoinRoot.liftAlgHom (F.map η) (Algebra.ofId R _) (fibreSpecialization η F (σ (AdjoinRoot.root F)))
    (by have := aeval_fibreSpecialization_map_root_eq_zero η F σ hσ; rwa [aeval_def] at this)

theorem phi_pi (a : AdjoinRoot F) : phi η F σ hσ (fibreSpecialization η F a) = fibreSpecialization η F (σ a) := by
  have : ((phi η F σ hσ : _ →ₐ[R] _) : _ →+* _).comp (fibreSpecialization η F) = (fibreSpecialization η F).comp σ := by
    ext c
    · simp only [RingHom.comp_apply, fibreSpecialization_of, RingHom.coe_coe, AlgHom.commutes, hσ c]
    · simp only [RingHom.comp_apply, fibreSpecialization_root, RingHom.coe_coe]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
  exact congrArg (fun f => f a) this

theorem phi_surj (y0 : A0) (hy0 : ∃ r, fibreSpecialization η F (AdjoinRoot.of F y0) = algebraMap R _ r)
    (hcl : ∀ a, a ∈ Subring.closure (Set.range σ ∪ {AdjoinRoot.of F y0})) :
    Function.Surjective (phi η F σ hσ) := by
  have hpi : ∀ a, fibreSpecialization η F a ∈ (phi η F σ hσ).range := by
    intro a
    have ha := hcl a
    induction ha using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩ | hx
      · exact ⟨fibreSpecialization η F b, phi_pi η F σ hσ b⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        obtain ⟨r, hr⟩ := hy0
        refine ⟨algebraMap R _ r, ?_⟩
        change (phi η F σ hσ) (algebraMap R _ r) = _
        rw [AlgHom.commutes, hr]
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | one => rw [map_one]; exact Subalgebra.one_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | neg x _ hx => rw [map_neg]; exact Subalgebra.neg_mem _ hx
    | mul x y _ _ hx hy => rw [map_mul]; exact Subalgebra.mul_mem _ hx hy
  have htop : (phi η F σ hσ).range = ⊤ := by
    rw [eq_top_iff, ← AdjoinRoot.adjoinRoot_eq_top, Algebra.adjoin_le_iff,
      Set.singleton_subset_iff, ← fibreSpecialization_root]
    exact hpi _
  intro b
  have : b ∈ (phi η F σ hσ).range := htop ▸ Algebra.mem_top
  exact this

end FibPtsFib
end G
end PadicSections
