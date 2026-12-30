import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.SchwartzFunctions
noncomputable section
open scoped Classical TensorProduct
open Function Filter Topology
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
variable {k G H X M : Type} [CommRing k] [Group G] [Group H] [TopologicalSpace X] [AddCommGroup M] [Module k M] {O : Set X}

variable (k O M) in
def SchwartzSubmodule₂ : Submodule k (X → M) where
  carrier := {f | IsLocallyConstant f ∧ HasCompactSupport f ∧ ∀ x ∉ O, f x = 0}
  zero_mem' := ⟨.const _, .zero, fun _ _ => rfl⟩
  add_mem' f g := ⟨f.1.add g.1, f.2.1.add g.2.1, by simp +contextual [f.2.2, g.2.2]⟩
  smul_mem' r _ f := ⟨f.1.comp (r • ·), f.2.1.comp_left (g := (r • ·)) (smul_zero r), by simp +contextual [f.2.2]⟩

instance {p : ℕ} [Fact p.Prime] [Mean p M] : MeanClosed p (SchwartzSubmodule₂ k M O : Set (X → M)) := ⟨fun v h =>
  ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => (eventually_all.2 fun i => (h i).1.eventually_eq x).mono fun y e => by simp [e],
    (h 0).2.1.mono fun _ ne e => ne (mean_eq_zero (A := M) 0 e), fun x n => mean_eq_zero (A := M) 0 ((h 0).2.2 x n)⟩⟩

def mkAct (a : G → X → X) (one : ∀ x, a 1 x = x) (mul : ∀ γ δ x, a (γ * δ) x = a γ (a δ x)) (c : ∀ γ, Continuous (a γ)) : G →* X ≃ₜ X :=
  .mk' (fun γ => ⟨⟨a γ, a γ⁻¹, fun _ => by simp [← mul, one], fun _ => by simp [← mul, one]⟩, c _, c _⟩) fun _ _ => Homeomorph.ext (mul _ _)

theorem act_symm (a : G →* X ≃ₜ X) (γ) : (a γ).symm = a γ⁻¹ := (map_inv a γ).symm

def funRep (a : G →* X ≃ₜ X) (ρ : Representation k G M) : Representation k G (X → M) where
  toFun γ := .pi fun x => ρ γ ∘ₗ .proj ((a γ).symm x)
  map_one' := by simp only [map_one]; rfl
  map_mul' _ _ := by simp only [map_mul]; rfl

theorem funRep_apply (a : G →* X ≃ₜ X) (ρ : Representation k G M) (γ f x) : funRep a ρ γ f x = ρ γ (f ((a γ).symm x)) := rfl

def scRep (a : G →* X ≃ₜ X) (ρ : Representation k G M) (O : Set X) (h : ∀ γ, Set.MapsTo (a γ) O O := by exact fun _ _ _ => trivial) : Representation k G (SchwartzSubmodule₂ k M O) :=
  (funRep a ρ).subrepresentation _ fun γ _ m => ⟨(m.1.comp_continuous (a γ).symm.continuous).comp (ρ γ),
    (m.2.1.comp_homeomorph (a γ).symm).comp_left (ρ γ).map_zero, fun x n => by rw [funRep_apply, m.2.2 _ fun k => n (by simpa using h γ k), map_zero]⟩

@[simp] theorem scRep_apply (a : G →* X ≃ₜ X) (ρ : Representation k G M) (h γ f x) : (scRep a ρ O h γ f).1 x = ρ γ (f.1 ((a γ).symm x)) := rfl

variable {p : ℕ} [Fact p.Prime]

theorem scRep_mean [Mean p M] {a : G →* X ≃ₜ X} {ρ : Representation k G M} {h γ} (m : IsMean p (ρ γ)) : IsMean p (scRep a ρ O h γ) :=
  fun _ => Subtype.ext (funext fun _ => m _)

def biadditiveToBilinear (p : ℕ) {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module (ZMod p) A] [Module (ZMod p) B] [Module (ZMod p) C]
    (f : A → B → C) (l : ∀ a a' b, f (a + a') b = f a b + f a' b) (r : ∀ a b b', f a (b + b') = f a b + f a b') : A →ₗ[ZMod p] B →ₗ[ZMod p] C :=
  .mk₂ _ f l (fun c a b => ZMod.map_smul (AddMonoidHom.mk' (f · b) (l · · b)) c a) r fun c a => ZMod.map_smul (AddMonoidHom.mk' (f a) (r a)) c

variable [Module (ZMod p) M]

instance (priority := high) SchwartzSubmodule₂.zmod : Module (ZMod p) (SchwartzSubmodule₂ k M O) := AddSubgroupClass.instZModModule

variable (p k M O) in
def scMul : SchwartzSubmodule₂ (ZMod p) (ZMod p) O →ₗ[ZMod p] M →ₗ[ZMod p] SchwartzSubmodule₂ k M O :=
  biadditiveToBilinear p (fun f m => ⟨fun x => f.1 x • m, f.2.1.comp (· • m), f.2.2.1.comp_left (g := (· • m)) (zero_smul _ m), by simp +contextual [f.2.2.2]⟩)
    (fun _ _ _ => Subtype.ext (funext fun _ => add_smul _ _ _)) fun _ _ _ => Subtype.ext (funext fun _ => smul_add _ _ _)

@[simp] theorem scMul_apply (f m x) : (scMul k M O p f m).1 x = f.1 x • m := rfl

theorem scMul_mean [Mean p M] : IsMean₂ p fun f m => scMul k M O p f m := fun _ _ => Subtype.ext (funext fun _ => IsMean₂.smul _ _)

theorem scMul_tensor [T2Space X] : IsTensorProduct (scMul k M O p) := by
  refine ⟨(injective_iff_map_eq_zero (TensorProduct.lift (scMul k M O p))).2 fun z e => ?_, fun ⟨h, l, c, o⟩ => ?_⟩
  · let b := Module.Basis.ofVectorSpace (ZMod p) M
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b z
    refine Finset.sum_eq_zero fun i m => ?_
    suffices c i = 0 by simp [this]
    ext x
    refine linearIndependent_iff'.1 b.linearIndependent c.support (fun i => (c i).1 x) ?_ i m
    simpa [Finsupp.sum] using congrArg (·.1 x) e
  · have := ((OrientedSphereDiagram.finite_range l c).diff (t := {0})).fintype
    have m (g : ↥(Set.range h \ {0})) := OrientedSphereDiagram.indicator_mem_schwartz (k := ZMod p) (OrientedSphereDiagram.isCompact_fiber l c g.2.2) (l _)
    refine ⟨∑ g, ⟨_, (m g).1, (m g).2, fun x n => Set.indicator_of_notMem (s := h ⁻¹' {g.1}) (a := x) (fun e => g.2.2 (Eq.trans (.symm e) (o x n))) _⟩ ⊗ₜ g.1, ?_⟩
    ext x
    simp only [map_sum, TensorProduct.lift.tmul, Submodule.coe_sum, Finset.sum_apply, scMul_apply]
    by_cases z : h x = 0
    · exact (Finset.sum_eq_zero fun g _ => by simp [z, Ne.symm g.2.2]).trans z.symm
    · rw [Fintype.sum_eq_single ⟨_, ⟨x, rfl⟩, z⟩ fun g ne => by simp [show h x ≠ g from fun e => ne (Subtype.ext e.symm)]]
      simp

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
