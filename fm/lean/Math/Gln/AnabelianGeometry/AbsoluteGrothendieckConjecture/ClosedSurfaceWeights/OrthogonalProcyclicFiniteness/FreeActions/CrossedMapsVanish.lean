import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.FreeActions.EquivariantMap
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.FreeActions.ProductFunctions

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
noncomputable section
open TensorProduct

variable (p : ℕ) [Fact p.Prime]

section
variable (F : Type) {X : Type} [Group F] [TopologicalSpace X] [MulAction F X]

def invariantLocallyConstant : Submodule (ZMod p) (LocallyConstant X (ZMod p)) where
  carrier := {f | ∀ (g : F) (x : X), f (g • x) = f x}
  add_mem' := by
    intro a b ha hb g x
    simp [ha g x, hb g x]
  zero_mem' := by intro g x; simp
  smul_mem' := by
    intro c a ha g x
    simp [ha g x]
end

section
variable {F X : Type} [Group F] [TopologicalSpace F] [TopologicalSpace X] [MulAction F X]

def tensorInvariantsMul (π : C(X, F)) :
    LocallyConstant F (ZMod p) ⊗[ZMod p] invariantLocallyConstant p F (X := X) →ₗ[ZMod p]
      LocallyConstant X (ZMod p) :=
  TensorProduct.lift ((LinearMap.mul (ZMod p) (LocallyConstant X (ZMod p)) ∘ₗ
    LocallyConstant.comapₗ (ZMod p) π).compl₂ (invariantLocallyConstant p F).subtype)

theorem fr_T_tmul (π : C(X, F)) (h : LocallyConstant F (ZMod p)) (f : invariantLocallyConstant p F (X := X))
    (x : X) : tensorInvariantsMul p π (h ⊗ₜ f) x = h (π x) * (f : LocallyConstant X (ZMod p)) x := by
  simp [tensorInvariantsMul]

theorem fr_T_comap [IsTopologicalGroup F] [ContinuousConstSMul F X] (π : C(X, F))
    (hπ : ∀ (g : F) (x : X), π (g • x) = g * π x) (g : F) (h : LocallyConstant F (ZMod p))
    (f : invariantLocallyConstant p F (X := X)) :
    (tensorInvariantsMul p π (h ⊗ₜ f)).comap ⟨fun x => g • x, continuous_const_smul g⟩ =
      tensorInvariantsMul p π ((h.comap ⟨fun a => g • a, continuous_const_smul g⟩) ⊗ₜ f) := by
  ext x
  simp only [LocallyConstant.coe_comap, Function.comp_apply, fr_T_tmul]
  show h (π (g • x)) * (f : LocallyConstant X (ZMod p)) (g • x) =
    h (g • π x) * (f : LocallyConstant X (ZMod p)) x
  rw [hπ, f.2 g x, smul_eq_mul]

theorem fr_T_surj [IsTopologicalGroup F] [CompactSpace F] [CompactSpace X] [ContinuousSMul F X]
    (π : C(X, F)) (hπ : ∀ (g : F) (x : X), π (g • x) = g * π x) :
    Function.Surjective (tensorInvariantsMul p π) := by
  intro φ
  let ψ : LocallyConstant (F × X) (ZMod p) :=
    φ.comap ⟨fun q : F × X => q.1 • q.2, continuous_smul⟩
  obtain ⟨n, a, b, hab⟩ := locallyConstant_prod_eq_sum_mul ψ
  let sc : C(X, X) := ⟨fun x => (π x)⁻¹ • x, π.continuous.inv.smul continuous_id⟩
  have hsc : ∀ (g : F) x, sc (g • x) = sc x := by
    intro g x
    show (π (g • x))⁻¹ • g • x = (π x)⁻¹ • x
    rw [hπ, mul_inv_rev, mul_smul, inv_smul_smul]
  let b' : Fin n → invariantLocallyConstant p F (X := X) := fun i => ⟨(b i).comap sc, fun g x => by
    simp only [LocallyConstant.coe_comap, Function.comp_apply, hsc]⟩
  refine ⟨∑ i, a i ⊗ₜ b' i, ?_⟩
  ext x
  rw [map_sum]
  have hx : φ x = ψ (π x, sc x) := by
    show φ x = φ (π x • (π x)⁻¹ • x)
    rw [smul_inv_smul]
  rw [hx, hab]
  rw [← LocallyConstant.evalₗ_apply (ZMod p), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LocallyConstant.evalₗ_apply, fr_T_tmul]
  rfl
end

theorem crossedMapsCoboundaryOfFree_holds : crossedMapsCoboundaryOfFree p := by
  intro F _ _ _ _ _ _ hV0 X _ _ _ _ _ _ hfree u hu
  classical
  obtain ⟨π0, hπc, hπ⟩ := existsEquivariantMapOfFree_holds F X hfree
  let π : C(X, F) := ⟨π0, hπc⟩
  let I := invariantLocallyConstant p F (X := X)
  let T := tensorInvariantsMul p π
  have hT : ∀ h (f : I) x, T (h ⊗ₜ f) x = h (π0 x) * (f : LocallyConstant X (ZMod p)) x :=
    fun h f x => fr_T_tmul p π h f x
  let sg : F → C(X, X) := fun g => ⟨fun x => g • x, continuous_const_smul g⟩
  let sgF : F → C(F, F) := fun g => ⟨fun a => g • a, continuous_const_smul g⟩
  have hcom : ∀ (g : F) h (f : I),
      (T (h ⊗ₜ f)).comap (sg g) = T ((h.comap (sgF g)) ⊗ₜ f) :=
    fun g h f => fr_T_comap p π hπ g h f
  have surj : Function.Surjective T := fr_T_surj p π hπ
  let 𝒞 := Module.Free.chooseBasis (ZMod p) I
  have inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    let E := TensorProduct.equivFinsuppOfBasisRight (M := LocallyConstant F (ZMod p)) 𝒞
    have htb : t = (E t).sum fun i m => m ⊗ₜ 𝒞 i := by
      rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply, LinearEquiv.symm_apply_apply]
    set b := E t
    rw [htb] at ht ⊢
    have hev : ∀ x, ∑ i ∈ b.support, b i (π0 x) * (𝒞 i : LocallyConstant X (ZMod p)) x = 0 := by
      intro x
      have := congrArg (fun φ => φ x) ht
      simp only [Finsupp.sum, map_sum] at this
      rw [← LocallyConstant.evalₗ_apply (ZMod p), map_sum] at this
      simpa [LocallyConstant.evalₗ_apply, hT] using this
    have hb0 : ∀ a : F, ∀ i, b i a = 0 := by
      intro a
      obtain ⟨c, hcdef⟩ : ∃ c : _ →₀ ZMod p, c = b.mapRange (LocallyConstant.evalₗ (ZMod p) a) (map_zero _) := ⟨_, rfl⟩
      have hc : Finsupp.linearCombination (ZMod p) 𝒞 c = 0 := by
        apply Subtype.ext
        ext z
        rw [Finsupp.linearCombination_apply, hcdef, Finsupp.sum_mapRange_index (fun i => zero_smul (ZMod p) (𝒞 i))]
        simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero]
        rw [← LocallyConstant.evalₗ_apply (ZMod p), map_sum]
        have h2 := hev ((a * (π0 z)⁻¹) • z)
        have hpz : π0 ((a * (π0 z)⁻¹) • z) = a := by rw [hπ, inv_mul_cancel_right]
        rw [hpz] at h2
        simp only [LocallyConstant.evalₗ_apply, LocallyConstant.coe_smul, Pi.smul_apply,
          smul_eq_mul, LocallyConstant.coe_zero, Pi.zero_apply]
        rw [← h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(𝒞 i).2 (a * (π0 z)⁻¹) z]
      have hc0 : c = 0 := 𝒞.linearIndependent (hc.trans (map_zero _).symm)
      intro i
      have := DFunLike.congr_fun hc0 i
      rw [hcdef, Finsupp.mapRange_apply, LocallyConstant.evalₗ_apply] at this
      exact this
    have hb : b = 0 := by
      ext i a
      exact hb0 a i
    rw [hb]
    simp
  let Te := LinearEquiv.ofBijective T ⟨inj, surj⟩
  let uf : I → F → zmodMeasure p F := fun f g => (u g) ∘ₗ T ∘ₗ (TensorProduct.mk (ZMod p) _ I).flip f
  have huf : ∀ f g h, uf f g h = u g (T (h ⊗ₜ f)) := fun _ _ _ => rfl
  have hact : ∀ {Y : Type} [TopologicalSpace Y] [MulAction F Y] [ContinuousConstSMul F Y]
      (g : F) (μ : zmodMeasure p Y) (φ : LocallyConstant Y (ZMod p)),
      zmodMeasureAction p g μ φ = μ (φ.comap ⟨fun y => g • y, continuous_const_smul g⟩) :=
    by intros; rfl
  have ufCr : ∀ f, isZModMeasureCrossedMap p (uf f) := by
    intro f
    refine ⟨fun g h => ?_, fun φ => hu.2 (T (φ ⊗ₜ f))⟩
    apply LinearMap.ext
    intro φ
    rw [LinearMap.add_apply, huf, huf, hu.1 g h, LinearMap.add_apply, hact, hact, huf, hcom]
  choose μf hμf using fun f => hV0 (uf f) (ufCr f)
  let Φ : I →ₗ[ZMod p] zmodMeasure p F := 𝒞.constr (ZMod p) (fun i => μf (𝒞 i))
  have hΦ : ∀ f g, uf f g = Φ f - zmodMeasureAction p g (Φ f) := by
    intro f g
    have key : (TensorProduct.mk (ZMod p) _ I).flip.compr₂ ((u g) ∘ₗ T) =
        Φ - (LinearMap.lcomp (ZMod p) (ZMod p) (LocallyConstant.comapₗ (ZMod p) (sgF g))) ∘ₗ Φ := by
      apply 𝒞.ext
      intro i
      rw [LinearMap.sub_apply, LinearMap.comp_apply, Module.Basis.constr_basis]
      have := hμf (𝒞 i) g
      exact this
    exact congrArg (fun L => L f) key
  let μ : zmodMeasure p X := TensorProduct.lift Φ.flip ∘ₗ Te.symm.toLinearMap
  have hμT : ∀ s, μ (T s) = TensorProduct.lift Φ.flip s := by
    intro s
    show TensorProduct.lift Φ.flip (Te.symm (Te s)) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨μ, fun g => ?_⟩
  apply LinearMap.ext
  intro φ
  obtain ⟨t, rfl⟩ := surj φ
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul h f =>
    rw [LinearMap.sub_apply, hact, hcom, hμT, hμT, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      LinearMap.flip_apply, LinearMap.flip_apply, ← huf, hΦ f g, LinearMap.sub_apply, hact]
  | add t1 t2 h1 h2 => rw [map_add, map_add, map_add, h1, h2]

theorem crossedMapsCoboundarySurfaceGroup_holds : crossedMapsCoboundarySurfaceGroup p := by
  intro hV0 F _ _ _ _ _ _ g a b hP hS X _ _ _ _ _ _ hfree u hu
  exact crossedMapsCoboundaryOfFree_holds p F (hV0 F g a b hP hS) X hfree u hu

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.FreeActionCrossedMaps
