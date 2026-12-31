import Mathlib
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HeckeOperatorsOnCochains

variable {K : Type} [Field K] {H0 H1 A0 A1 P : Type}
  [AddCommGroup H0] [Module K H0] [AddCommGroup H1] [Module K H1]
  [AddCommGroup A0] [Module K A0] [AddCommGroup A1] [Module K A1]
  [AddCommGroup P] [Module K P]

theorem exists_left_inverse_on_submodule (e0 : H0 →ₗ[K] A0) (G0 : Submodule K H0) (hinj : Set.InjOn e0 G0) :
    ∃ g : A0 →ₗ[K] G0, ∀ x (hx : x ∈ G0), g (e0 x) = ⟨x, hx⟩ := by
  have hk : LinearMap.ker (e0.comp G0.subtype) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (fun a b h => Subtype.ext (hinj a.2 b.2 h))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (e0.comp G0.subtype) hk
  exact ⟨g, fun x hx => LinearMap.congr_fun hg ⟨x, hx⟩⟩

theorem assemble (e0 : H0 →ₗ[K] A0) (e1 : H1 →ₗ[K] A1) (κ : A1 →ₗ[K] P ⊗[K] A0)
    (G0 : Submodule K H0) (G1 : Submodule K H1) (C0 : Submodule K A0) (C1 : Submodule K A1)
    (he0i : Set.InjOn e0 G0) (he0s : e0 '' (G0 : Set H0) = (C0 : Set A0))
    (he1i : Set.InjOn e1 G1) (he1m : e1 '' (G1 : Set H1) ⊆ (C1 : Set A1))
    (hκi : Set.InjOn κ C1) (hκr : ∀ ω ∈ C1, κ ω ∈ LinearMap.range (LinearMap.lTensor P C0.subtype)) :
    ∃ ι : H1 →ₗ[K] P ⊗[K] H0, Set.InjOn ι G1 ∧
      (∀ x ∈ G1, ι x ∈ LinearMap.range (LinearMap.lTensor P G0.subtype)) ∧
      ∀ (Q : P →ₗ[K] P) (T : H1 →ₗ[K] H1) (T' : H0 →ₗ[K] H0) (T1 : A1 →ₗ[K] A1) (T0 : A0 →ₗ[K] A0),
        (∀ x ∈ G1, e1 (T x) = T1 (e1 x)) → (∀ x ∈ G0, T' x ∈ G0 ∧ e0 (T' x) = T0 (e0 x)) →
        (∀ ω ∈ C1, κ (T1 ω) = TensorProduct.map Q T0 (κ ω)) →
        ∀ x ∈ G1, ι (T x) = TensorProduct.map Q T' (ι x) := by
  obtain ⟨g, hg⟩ := exists_left_inverse_on_submodule e0 G0 he0i
  set r : A0 →ₗ[K] H0 := G0.subtype.comp g with hrdef
  have hr : ∀ x ∈ G0, r (e0 x) = x := fun x hx => by simp [hrdef, hg x hx]
  have hC : ∀ c ∈ C0, ∃ x ∈ G0, e0 x = c := by
    intro c hc
    have : c ∈ e0 '' (G0 : Set H0) := by rw [he0s]; exact hc
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨x, hx, rfl⟩
  have hm : ∀ x ∈ G1, e1 x ∈ C1 := fun x hx => he1m ⟨x, hx, rfl⟩
  refine ⟨(LinearMap.lTensor P r).comp (κ.comp e1), ?_, ?_, ?_⟩
  · intro x1 hx1 x2 hx2 h
    obtain ⟨y1, hy1⟩ := hκr _ (hm x1 hx1)
    obtain ⟨y2, hy2⟩ := hκr _ (hm x2 hx2)
    simp only [LinearMap.comp_apply] at h
    rw [← hy1, ← hy2, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply] at h
    have hinj : Function.Injective (r.comp C0.subtype) := by
      intro c1 c2 hc
      obtain ⟨z1, hz1, hz1'⟩ := hC c1 c1.2
      obtain ⟨z2, hz2, hz2'⟩ := hC c2 c2.2
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at hc
      rw [← hz1', ← hz2', hr z1 hz1, hr z2 hz2] at hc
      apply Subtype.ext
      rw [← hz1', ← hz2', hc]
    have hy := Module.Flat.lTensor_preserves_injective_linearMap (M := P) _ hinj h
    subst hy
    exact he1i hx1 hx2 (hκi (hm x1 hx1) (hm x2 hx2) (hy1.symm.trans hy2))
  · intro x _
    refine ⟨LinearMap.lTensor P g (κ (e1 x)), ?_⟩
    rw [← LinearMap.lTensor_comp_apply]
    rfl
  · intro Q T T' T1 T0 hT hT' hκT x hx
    obtain ⟨y, hy⟩ := hκr _ (hm x hx)
    simp only [LinearMap.comp_apply]
    rw [hT x hx, hκT _ (hm x hx), ← hy]
    clear hy
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul p c =>
      obtain ⟨z, hz, hz'⟩ := hC c c.2
      simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul, Submodule.subtype_apply]
      rw [← hz', ← (hT' z hz).2, hr _ (hT' z hz).1, hr z hz]
    | add a b ha hb => simp only [map_add, ha, hb]

end ArtinGaloisProofs.HeckeOperatorsOnCochains
