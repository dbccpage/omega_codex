import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.SchwartzFunctions.SchwartzModule
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

variable {G : Type} [Group G] [TopologicalSpace G] {O V M : Type} [CommRing O] [AddCommGroup V] [Module O V]
  [AddCommGroup M] [Module O M]

def SchwartzLifting.tensorCoeffAction (J : Subgroup G) (σ : Representation O J V) (j : J) : V ⊗[O] M →ₗ[O] V ⊗[O] M :=
  TensorProduct.map (σ j) LinearMap.id

def SchwartzLifting.ellTensorId (ell : V →ₗ[O] O) : V ⊗[O] M →ₗ[O] M :=
  (TensorProduct.lid O M).toLinearMap ∘ₗ TensorProduct.map ell LinearMap.id

variable (M) in
def SchwartzLifting.A (J : Subgroup G) (σ : Representation O J V) : Submodule O (G → V ⊗[O] M) where
  carrier := {F | HasCompactSupport F ∧ ∀ g (j : J), F (g * j) = SchwartzLifting.tensorCoeffAction J σ j⁻¹ (F g)}
  zero_mem' := ⟨HasCompactSupport.zero, fun _ _ => (map_zero _).symm⟩
  add_mem' {F F'} hF hF' := ⟨hF.1.add hF'.1, fun g j => by simp only [Pi.add_apply, hF.2 g j, hF'.2 g j, map_add]⟩
  smul_mem' c F hF := ⟨hF.1.mono (Function.support_const_smul_subset c F),
    fun g j => by simp only [Pi.smul_apply, hF.2 g j, map_smul]⟩

theorem SchwartzLifting.stable [IsTopologicalGroup G] (J : Subgroup G) (σ : Representation O J V) {Γ : Type} [Group Γ] (ι : Γ →* G)
    (γ : Γ) : ∀ F ∈ SchwartzLifting.A M J σ, LinearMap.funLeft O (V ⊗[O] M) (fun x => (ι γ)⁻¹ * x) F ∈ SchwartzLifting.A M J σ := by
  rintro F ⟨hF1, hF2⟩
  refine ⟨hF1.comp_homeomorph (Homeomorph.mulLeft (ι γ)⁻¹), fun g j => ?_⟩
  simp only [LinearMap.funLeft_apply, ← mul_assoc]
  exact hF2 _ j

variable (M) in
def SchwartzLifting.leftTranslationRep₄ [IsTopologicalGroup G] (J : Subgroup G) (σ : Representation O J V) {Γ : Type} [Group Γ] (ι : Γ →* G) :
    Representation O Γ (SchwartzLifting.A M J σ) where
  toFun γ := (LinearMap.funLeft O (V ⊗[O] M) (fun x => (ι γ)⁻¹ * x)).restrict (SchwartzLifting.stable J σ ι γ)
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun x => by
    simp [LinearMap.restrict_apply, LinearMap.funLeft_apply])
  map_mul' a b := LinearMap.ext fun f => Subtype.ext (funext fun x => by
    simp [LinearMap.restrict_apply, LinearMap.funLeft_apply, mul_assoc])

def SchwartzLifting.e (N J : Subgroup G) (t : G) (l : ℕ) (ell : V →ₗ[O] O) (F : G → V ⊗[O] M) : G → M := fun g =>
  ∑ᶠ c : N ⧸ J.subgroupOf N, SchwartzLifting.ellTensorId ell (F (g * t ^ l * ((Quotient.out c : N) : G)))

open Classical in
def SchwartzLifting.s (J : Subgroup G) (σ : Representation O J V) (v : V) (t : G) (l : ℕ) (Ω : Set G) (φ : G → M) :
    G → V ⊗[O] M := fun x =>
  if h : ∃ ω ∈ Ω, ∃ j ∈ J, x = ω * t ^ l * j then
    SchwartzLifting.tensorCoeffAction J σ (⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩ : J)⁻¹ (v ⊗ₜ[O] φ h.choose)
  else 0

structure SchwartzLifting.IwahoriGroupHypotheses (N J Jm J0 : Subgroup G) (t : G) : Prop where
  closedN : IsClosed (N : Set G)
  compactJ : IsCompact (J : Set G)
  openJ : IsOpen (J : Set G)
  prod : ∀ j ∈ J, ∃ a ∈ Jm, ∃ b ∈ J0, ∃ n ∈ J ⊓ N, j = a * b * n
  normN : ∀ n, n ∈ N ↔ t * n * t⁻¹ ∈ N
  normJ0 : ∀ a ∈ J0, ∀ n ∈ N, a * n * a⁻¹ ∈ N
  commJ0 : ∀ a ∈ J0, t * a = a * t
  conj_Jm_tendsto_one : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ l in Filter.atTop, ∀ x ∈ Jm, t ^ l * x * (t ^ l)⁻¹ ∈ U
  contrN : ∀ C : Set G, C ⊆ N → IsCompact C → ∀ U ∈ 𝓝 (1 : G), ∀ᶠ l in Filter.atTop, ∀ c ∈ C, (t ^ l)⁻¹ * c * t ^ l ∈ U

structure SchwartzLifting.IwahoriModuleHypotheses (p : ℕ) (N J Jm J0 : Subgroup G) (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J)
    (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O) : Prop where
  cont : ∀ n : ℕ, IsOpen {j : J | ∀ x : V, ∃ y : V, σ j x - x = ((p : O) ^ n) • y}
  vectorFixed : ∀ a : Jm, σ (Subgroup.inclusion hJm a) v = v
  functional_invariant : ∀ n : J, (n : G) ∈ N → ell ∘ₗ σ n = ell
  functional_apply_eq_one : ell v = 1
  vector_character : ∀ a : J0, σ (Subgroup.inclusion hJ0 a)⁻¹ v = ((lam a : Oˣ) : O) • v
  functional_character : ∀ a : J0, ell ∘ₗ σ (Subgroup.inclusion hJ0 a)⁻¹ = ((lam a : Oˣ) : O) • ell

structure SchwartzLifting.Hyp (p : ℕ) (N J Jm J0 : Subgroup G) (t : G) (σ : Representation O J V) (hJm : Jm ≤ J) (hJ0 : J0 ≤ J)
    (lam : J0 →* Oˣ) (v : V) (ell : V →ₗ[O] O) : Prop extends SchwartzLifting.IwahoriGroupHypotheses N J Jm J0 t, SchwartzLifting.IwahoriModuleHypotheses p N J Jm J0 σ hJm hJ0 lam v ell

end ArtinAllFieldsProofs.P3_11
