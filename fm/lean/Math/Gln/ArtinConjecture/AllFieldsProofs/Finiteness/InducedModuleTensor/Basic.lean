import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.InducedTensorTrivial
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh
open scoped TensorProduct Topology

theorem isSmooth_tensor_trivial {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] {V : Rep.{0} R G} (hV : IsSmoothRep V)
    (A : Type) [AddCommGroup A] [Module R A] : IsSmoothRep (V ⊗ Rep.trivial R G A) := by
  intro z
  refine TensorProduct.induction_on (motive := fun z : TensorProduct R V A =>
    ∀ᶠ g in 𝓝 (1 : G), TensorProduct.map (V.ρ g) (Representation.trivial R G A g) z = z) z
    (.of_forall fun _ => map_zero _) (fun v a => ?_) fun x y hx hy => ?_
  · filter_upwards [hV v] with g hg
    rw [TensorProduct.map_tmul, hg, Representation.trivial_apply]
  · filter_upwards [hx, hy] with g a b
    rw [map_add, a, b]

theorem bij_of {R A M P X Y : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (Φ : TensorProduct R M A →ₗ[R] P) (e1 : M ≃ₗ[R] X) (e2 : P ≃ₗ[R] Y) (L : TensorProduct R X A ≃ₗ[R] Y)
    (h : ∀ m a, e2 (Φ (m ⊗ₜ a)) = L (e1 m ⊗ₜ a)) : Function.Bijective Φ := by
  have : Φ = ((LinearEquiv.rTensor A e1 ≪≫ₗ L ≪≫ₗ e2.symm : TensorProduct R M A ≃ₗ[R] P) : TensorProduct R M A →ₗ[R] P) :=
    TensorProduct.ext' fun m a => by
      rw [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul, ← h,
        LinearEquiv.symm_apply_apply]
  rw [this]
  exact LinearEquiv.bijective _

theorem lc_tensor {C ι : Type} [TopologicalSpace C] {e : ι → C → ℤ}
    (b : ∀ (R W : Type) [CommRing R] [AddCommGroup W] [Module R W],
      ∃ E : (ι →₀ W) ≃ₗ[R] LocallyConstant C W, ∀ k w c, E (.single k w) c = e k c • w)
    (R V A : Type) [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup A] [Module R A] :
    ∃ L : TensorProduct R (LocallyConstant C V) A ≃ₗ[R] LocallyConstant C (TensorProduct R V A),
      ∀ u a c, L (u ⊗ₜ a) c = u c ⊗ₜ a := by
  obtain ⟨E1, h1⟩ := b R V
  obtain ⟨E2, h2⟩ := b R (TensorProduct R V A)
  refine ⟨LinearEquiv.rTensor A E1.symm ≪≫ₗ TensorProduct.finsuppLeft R R V A ι ≪≫ₗ E2, fun u a c => ?_⟩
  obtain ⟨x, rfl⟩ := E1.surjective u
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, LocallyConstant.add_apply] at hx hy ⊢
    rw [hx, hy]
  | single k w =>
    simp only [LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul, LinearEquiv.symm_apply_apply,
      TensorProduct.finsuppLeft_apply_tmul, h1]
    rw [Finsupp.sum_single_index (by rw [TensorProduct.zero_tmul, Finsupp.single_zero]), h2]
    exact (map_zsmul ((TensorProduct.mk R V A).flip a) (e k c) w).symm

section
variable {R G H : Type} [CommRing R] [Group G] [Group H] [TopologicalSpace G] [IsTopologicalGroup G]
  (𝔅 : Set (G × H × R)) (V : Rep.{0} R H) (A : Type) [AddCommGroup A] [Module R A]

omit [IsTopologicalGroup G] in
theorem tmul_mem (f : indSub 𝔅 V) (a : A) :
    (fun g => (f.1 g ⊗ₜ[R] a : TensorProduct R V A)) ∈ indSub 𝔅 (V ⊗ Rep.trivial R H A) := by
  obtain ⟨h1, h2, C, hC, h3⟩ := f.2
  refine ⟨fun b hb g => ?_, h2.mono fun x hx g => by simp only [hx g], C, hC,
    fun g hg => by simp only [h3 g hg, TensorProduct.zero_tmul]⟩
  show b.2.2 • TensorProduct.map (V.ρ b.2.1) (Representation.trivial R H A b.2.1) (f.1 (g * b.1) ⊗ₜ[R] a) = f.1 g ⊗ₜ[R] a
  rw [TensorProduct.map_tmul, Representation.trivial_apply, TensorProduct.smul_tmul', h1 b hb g]

def inducedTensorMap : TensorProduct R (indSub 𝔅 V) A →ₗ[R] indSub 𝔅 (V ⊗ Rep.trivial R H A) :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun a => ⟨_, tmul_mem 𝔅 V A f a⟩
          map_add' := fun _ _ => Subtype.ext (funext fun _ => TensorProduct.tmul_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (funext fun _ => TensorProduct.tmul_smul _ _ _) }
      map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (funext fun _ => TensorProduct.add_tmul _ _ _)
      map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (funext fun _ => (TensorProduct.smul_tmul' _ _ _).symm) }

omit [IsTopologicalGroup G] in
theorem inducedTensorMap_tmul (f : indSub 𝔅 V) (a : A) (g : G) : (inducedTensorMap 𝔅 V A (f ⊗ₜ a)).1 g = f.1 g ⊗ₜ a := by
  rw [inducedTensorMap, TensorProduct.lift.tmul]; rfl

theorem inducedTensorMap_equivariant (g : G) (z : TensorProduct R (indSub 𝔅 V) A) :
    inducedTensorMap 𝔅 V A (TensorProduct.map (indRho 𝔅 V g) (Representation.trivial R G A g) z) =
      indRho 𝔅 (V ⊗ Rep.trivial R H A) g (inducedTensorMap 𝔅 V A z) := by
  refine TensorProduct.induction_on (motive := fun z => inducedTensorMap 𝔅 V A (TensorProduct.map (indRho 𝔅 V g) (Representation.trivial R G A g) z) =
      indRho 𝔅 (V ⊗ Rep.trivial R H A) g (inducedTensorMap 𝔅 V A z)) z (by simp only [map_zero]) (fun f a => ?_)
    fun x y hx hy => by simp only [map_add, hx, hy]
  rw [TensorProduct.map_tmul, Representation.trivial_apply]
  refine Subtype.ext (funext fun x => ?_)
  rw [inducedTensorMap_tmul]
  show (indRho 𝔅 V g f).1 x ⊗ₜ[R] a = (inducedTensorMap 𝔅 V A (f ⊗ₜ a)).1 (g⁻¹ * x)
  rw [inducedTensorMap_tmul]
  rfl

theorem exists_iso (hb : Function.Bijective (inducedTensorMap 𝔅 V A)) :
    ∃ e : (ind 𝔅).obj V ⊗ Rep.trivial R G A ≅ (ind 𝔅).obj (V ⊗ Rep.trivial R H A),
      ∀ (f : (ind 𝔅).obj V) (a : A) (g : G), (e.hom.hom (f ⊗ₜ[R] a)).1 g = f.1 g ⊗ₜ[R] a :=
  ⟨Rep.mkIso (.mk (LinearEquiv.ofBijective (inducedTensorMap 𝔅 V A) hb) fun g => LinearMap.ext fun z => inducedTensorMap_equivariant 𝔅 V A g z),
    fun f a g => by rw [Rep.mkIso_hom_hom]; exact inducedTensorMap_tmul 𝔅 V A f a g⟩
end
end ArtinAllFieldsProofs.InducedTensorTrivial
