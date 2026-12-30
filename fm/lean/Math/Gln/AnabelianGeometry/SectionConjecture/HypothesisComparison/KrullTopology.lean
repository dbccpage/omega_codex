import Mathlib

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂

variable {H F E B E' : Type} [Group H] [Field F] [Field E] [Algebra F E] [Field B] [Field E'] [Algebra B E']

theorem continuous_of_isOpen_stabilizer [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →* (E ≃ₐ[F] E))
    (h : ∀ x, IsOpen {g | φ g x = x}) : Continuous φ := by
  refine continuous_of_continuousAt_one φ fun s hs => ?_
  rw [map_one] at hs
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff F E s).1 hs
  let b := Module.finBasis F L
  have ho : IsOpen (⋂ i, {g | φ g (b i) = b i}) := isOpen_iInter_of_finite fun i => h _
  refine Filter.mem_map.2 (Filter.mem_of_superset (ho.mem_nhds (by simp)) fun g hg => hs ?_)
  have : (φ g).toLinearMap ∘ₗ L.val.toLinearMap = L.val.toLinearMap := b.ext fun i => Set.mem_iInter.1 hg i
  exact (L.mem_fixingSubgroup_iff _).2 fun x hx => LinearMap.congr_fun this ⟨x, hx⟩

theorem isOpen_stabilizer [TopologicalSpace H] [Algebra.IsAlgebraic F E] {φ : H →* (E ≃ₐ[F] E)} (h : Continuous φ) (x : E) :
    IsOpen {g | φ g x = x} := (stabilizer_isOpen_of_isIntegral (K := F) x).preimage h

def conj (e : E ≃+* E') (g : E ≃ₐ[F] E) (h : ∀ b, g (e.symm (algebraMap B E' b)) = e.symm (algebraMap B E' b)) : E' ≃ₐ[B] E' :=
  { (e.symm.trans g.toRingEquiv).trans e with commutes' b := by simp [h] }

@[simp] theorem conj_apply (e : E ≃+* E') (g : E ≃ₐ[F] E) (h : ∀ b, g (e.symm (algebraMap B E' b)) = e.symm (algebraMap B E' b))
    (x : E') : conj e g h x = e (g (e.symm x)) := rfl

def conjHom (e : E ≃+* E') (φ : H →* (E ≃ₐ[F] E))
    (h : ∀ g b, φ g (e.symm (algebraMap B E' b)) = e.symm (algebraMap B E' b)) : H →* (E' ≃ₐ[B] E') where
  toFun g := conj e (φ g) (h g)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

@[simp] theorem conjHom_apply (e : E ≃+* E') (φ : H →* (E ≃ₐ[F] E))
    (h : ∀ g b, φ g (e.symm (algebraMap B E' b)) = e.symm (algebraMap B E' b)) (g : H) (x : E') :
    conjHom e φ h g x = e (φ g (e.symm x)) := rfl

theorem continuous_conjHom [TopologicalSpace H] [IsTopologicalGroup H] [Algebra.IsAlgebraic F E] (e : E ≃+* E')
    {φ : H →* (E ≃ₐ[F] E)} (h : ∀ g b, φ g (e.symm (algebraMap B E' b)) = e.symm (algebraMap B E' b)) (hφ : Continuous φ) :
    Continuous (conjHom e φ h) :=
  continuous_of_isOpen_stabilizer _ fun x => by
    simpa only [conjHom_apply, ← e.eq_symm_apply] using isOpen_stabilizer hφ (e.symm x)

end SectionsAndComplements.FunctionField₂
