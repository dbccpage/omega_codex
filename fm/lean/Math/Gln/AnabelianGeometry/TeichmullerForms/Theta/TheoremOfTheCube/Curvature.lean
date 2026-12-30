import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.SeparationOfVariables
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Cube
open Filter MeasureTheory Module Nil Topology

def cube {U : Type} [Add U] (P : U → Qbar) (x y z : U) : Qbar :=
  P (x + y + z) * P x * P y * P z / (P (x + y) * P (x + z) * P (y + z))

theorem cube_swap {U : Type} [AddCommGroup U] (P : U → Qbar) (x y z : U) : cube P x y z = cube P y x z := by
  simp only [cube, add_comm x y]
  ring

theorem cube_rotate {U : Type} [AddCommGroup U] (P : U → Qbar) (x y z : U) : cube P x y z = cube P z x y := by
  rw [cube, cube, add_rotate z, add_comm z, add_comm z]
  ring

theorem eventually_cube_ne_zero {U : Type} [AddCommGroup U] {P : U → Qbar} (h : ∀ᶠ y in conull U, P y ≠ 0) :
    ∀ᶠ z in conull ((U × U) × U), cube P z.1.1 z.1.2 z.2 ≠ 0 := by
  simp only [cube, div_ne_zero_iff, mul_ne_zero_iff, eventually_and]
  have k (φ : (U × U) × U → U) (h₁ h₂) : ∀ᶠ z in conull _, P (φ z) ≠ 0 := (tendsto_conull φ h₁ h₂).eventually h
  and_intros <;> refine k _ (fun a => ?_) (by intros; simp <;> abel)
  exacts [⟨(0, a), by simp⟩, ⟨((a, 0), 0), rfl⟩, ⟨((0, a), 0), rfl⟩, ⟨(0, a), rfl⟩, ⟨((a, 0), 0), by simp⟩,
    ⟨(0, a), by simp⟩, ⟨(0, a), by simp⟩]

variable {p : ℕ} [Fact p.Prime] {U V : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] U] [FiniteDimensional ℚ_[p] V]
  {Λ : Embedding → Submodule ℚ (Dual ℚ_[p] U)} {Λ' : Embedding → Submodule ℚ (Dual ℚ_[p] V)}
  {ω η : Embedding → Curvature p U} {f g P : U → Qbar}

variable (Λ ω f) in
structure IsSection : Prop where
  isFraction : IsFraction p f
  limit : ∀ᵐ σ, ∃ G, IsNilsequence (ω σ) G ∧ (∀ a, HasBase (Λ σ) (ω σ) fun y => G (y + a)) ∧ HasLimit σ f G

variable (Λ ω f) in
structure HasCurvature : Prop where
  isFraction : IsFraction p f
  exists_mul : ∃ η D, (∀ᶠ y in conull U, D y ≠ 0) ∧ IsSection Λ η D ∧ IsSection Λ (ω + η) fun y => f y * D y

namespace IsSection

theorem const (c : Qbar) : IsSection Λ 0 fun _ => c :=
  ⟨isFraction_const p c, .of_forall fun σ =>
    ⟨_, isNilsequence_const (σ c), fun _ => hasBase_const _ _, by simp [HasLimit]⟩⟩

omit [FiniteDimensional ℚ_[p] U] in
theorem congr (hf : IsSection Λ ω f) (hg : IsFraction p g) (h : ∀ᶠ y in conull U, f y = g y) (h' : ω = η) :
    IsSection Λ η g :=
  h' ▸ ⟨hg, hf.limit.mono fun _ ⟨G, h₁, h₂, h₃⟩ => ⟨G, h₁, h₂, Tendsto.congr' (h.mono fun _ h => by simp [h]) h₃⟩⟩

omit [FiniteDimensional ℚ_[p] U] in
theorem add (hf : IsSection Λ ω f) (hg : IsSection Λ ω g) : IsSection Λ ω fun y => f y + g y :=
  ⟨hf.1.add hg.1, (hf.2.and hg.2).mono fun _ ⟨⟨_, h₁, h₂, h₃⟩, _, k₁, k₂, k₃⟩ =>
    ⟨_, h₁.add k₁, fun a => (h₂ a).add (k₂ a), by simpa [HasLimit, add_sub_add_comm] using Tendsto.add h₃ k₃⟩⟩

omit [FiniteDimensional ℚ_[p] U] in
theorem mul (hf : IsSection Λ ω f) (hg : IsSection Λ η g) : IsSection Λ (ω + η) fun y => f y * g y :=
  ⟨hf.1.mul hg.1, (hf.2.and hg.2).mono fun _ ⟨⟨_, h₁, h₂, h₃⟩, _, k₁, k₂, k₃⟩ =>
    ⟨_, h₁.mul k₁, fun a => (h₂ a).mul (k₂ a) (h₁.bounded.comp _) (k₁.bounded.comp _), by
      have := ((Tendsto.mul h₃ k₃).add (h₁.bounded.mul_tendsto k₃)).add (k₁.bounded.mul_tendsto h₃)
      simp only [mul_zero, add_zero] at this
      exact this.congr fun y => by simp only [map_mul]; ring⟩⟩

theorem translate (hf : IsSection Λ ω f) (a : U) : IsSection Λ ω fun y => f (y + a) :=
  ⟨hf.1.translate a, hf.2.mono fun _ ⟨_, h₁, h₂, h₃⟩ =>
    ⟨_, h₁.translate a, fun b => by simpa only [add_assoc] using h₂ (b + a), Tendsto.comp h₃ (tendsto_add_conull a)⟩⟩

theorem comp (hf : IsSection Λ ω f) (φ : V →ₗ[ℚ_[p]] U) (hφ : Function.Surjective φ)
    (hΛ : ∀ σ, ∀ ξ ∈ Λ σ, ξ ∘ₗ φ ∈ Λ' σ) : IsSection Λ' (fun σ => Nil.pull φ (ω σ)) fun y => f (φ y) :=
  ⟨hf.1.comp φ, hf.2.mono fun σ ⟨_, h₁, h₂, h₃⟩ => ⟨_, h₁.comp φ,
    fun a => by simpa only [map_add] using ((h₂ (φ a)).comp φ).mono (Submodule.map_le_iff_le_comap.2 (hΛ σ)),
    Tendsto.comp h₃ (tendsto_conull φ hφ)⟩⟩

theorem hasCurvature (hf : IsSection Λ ω f) : HasCurvature Λ ω f := ⟨hf.1, 0, _, by simp, .const 1, hf.mul (.const 1)⟩

end IsSection

namespace HasCurvature

theorem const (c : Qbar) : HasCurvature Λ 0 fun _ => c := (IsSection.const c).hasCurvature

omit [FiniteDimensional ℚ_[p] U] in
theorem of_eq (hf : HasCurvature Λ ω f) (h : ∀ σ, ω σ = η σ) : HasCurvature Λ η f := funext h ▸ hf

omit [FiniteDimensional ℚ_[p] U] in
theorem congr (hf : HasCurvature Λ ω f) (hg : IsFraction p g) (h : ∀ᶠ y in conull U, f y = g y) :
    HasCurvature Λ ω g :=
  let ⟨_, _, h₀, h₁, h₂⟩ := hf.2; ⟨hg, _, _, h₀, h₁, h₂.congr (hg.mul h₁.1) (h.mono fun _ h => by rw [h]) rfl⟩

omit [FiniteDimensional ℚ_[p] U] in
theorem add (hf : HasCurvature Λ ω f) (hg : HasCurvature Λ ω g) : HasCurvature Λ ω fun y => f y + g y := by
  obtain ⟨hf, η, D, h₀, h₁, h₂⟩ := hf
  obtain ⟨hg, η', D', k₀, k₁, k₂⟩ := hg
  exact ⟨hf.add hg, _, _, by simp [h₀, k₀], h₁.mul k₁, ((h₂.mul k₁).add (add_right_comm ω η' η ▸ k₂.mul h₁)).congr
    ((hf.add hg).mul (h₁.1.mul k₁.1)) (.of_forall fun _ => by ring) (add_assoc ..)⟩

omit [FiniteDimensional ℚ_[p] U] in
theorem mul (hf : HasCurvature Λ ω f) (hg : HasCurvature Λ η g) : HasCurvature Λ (ω + η) fun y => f y * g y := by
  obtain ⟨hf, _, D, h₀, h₁, h₂⟩ := hf
  obtain ⟨hg, _, D', k₀, k₁, k₂⟩ := hg
  exact ⟨hf.mul hg, _, _, by simp [h₀, k₀], h₁.mul k₁,
    (h₂.mul k₂).congr ((hf.mul hg).mul (h₁.1.mul k₁.1)) (.of_forall fun _ => by ring) (add_add_add_comm ..)⟩

theorem inv (hf : HasCurvature Λ ω f) : HasCurvature Λ (-ω) fun y => (f y)⁻¹ := by
  obtain ⟨hf, _, D, h₀, h₁, h₂⟩ := hf
  obtain h | h := hf.eq_zero_or_ne_zero
  · exact IsSection.hasCurvature ⟨hf.inv, .of_forall fun σ => ⟨_, isNilsequence_zero _, fun _ => hasBase_zero _ _,
      tendsto_nhds_of_eventually_eq (by simpa using h)⟩⟩
  · exact ⟨hf.inv, _, _, by simp [h₀, h], h₂, h₁.congr (hf.inv.mul h₂.1) (h.mono fun _ h => by simp [h]) (by simp)⟩

theorem div (hf : HasCurvature Λ ω f) (hg : HasCurvature Λ η g) : HasCurvature Λ (ω - η) fun y => f y / g y := by
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using hf.mul hg.inv

theorem translate (hf : HasCurvature Λ ω f) (a : U) : HasCurvature Λ ω fun y => f (y + a) :=
  let ⟨_, _, h₀, h₁, h₂⟩ := hf.2
  ⟨hf.1.translate a, _, _, (tendsto_add_conull a).eventually h₀, h₁.translate a, h₂.translate a⟩

theorem comp (hf : HasCurvature Λ ω f) (φ : V →ₗ[ℚ_[p]] U) (hφ : Function.Surjective φ)
    (hΛ : ∀ σ, ∀ ξ ∈ Λ σ, ξ ∘ₗ φ ∈ Λ' σ) : HasCurvature Λ' (fun σ => Nil.pull φ (ω σ)) fun y => f (φ y) :=
  let ⟨_, _, h₀, h₁, h₂⟩ := hf.2
  ⟨hf.1.comp φ, _, _, (tendsto_conull φ hφ).eventually h₀, h₁.comp φ hφ hΛ,
    by simpa only [Pi.add_def, map_add] using h₂.comp φ hφ hΛ⟩

theorem comp_top (hf : HasCurvature Λ ω f) (φ : V →ₗ[ℚ_[p]] U) (s : U → V) (h : ∀ y, φ (s y) = y := by simp) :
    HasCurvature ⊤ (fun σ => Nil.pull φ (ω σ)) fun y => f (φ y) :=
  hf.comp φ (fun y => ⟨s y, h y⟩) fun _ _ _ => trivial

theorem ae_exists_ratio (hf : HasCurvature Λ 0 f) : ∃ D, IsFraction p D ∧ (∀ᶠ y in conull U, D y ≠ 0) ∧
    ∀ᵐ σ, ∃ η F G, (IsNilsequence η F ∧ HasBase (Λ σ) η F) ∧ (IsNilsequence η G ∧ HasBase (Λ σ) η G) ∧
      HasLimit σ D G ∧ Tendsto (fun y => σ (f y) * G y - F y) (conull U) (𝓝 0) := by
  obtain ⟨hf, η, D, h₀, h₁, h₂⟩ := hf
  refine ⟨D, h₁.1, h₀, ?_⟩
  rw [zero_add] at h₂
  filter_upwards [h₁.2, h₂.2, hf.ae_boundedInDensity] with σ ⟨G, g₁, g₂, g₃⟩ ⟨F, f₁, f₂, f₃⟩ hb
  refine ⟨_, F, G, ⟨f₁, by simpa using f₂ 0⟩, ⟨g₁, by simpa using g₂ 0⟩, g₃, ?_⟩
  simpa [mul_sub] using Tendsto.sub f₃ (hb.tendsto_mul g₃)

theorem ae_isRatioAt (hf : HasCurvature Λ 0 f) : ∀ᵐ σ, IsRatioAt p σ f := by
  obtain ⟨D, hD, h₀, h⟩ := hf.ae_exists_ratio
  filter_upwards [h, hD.ae_limit_ne_zero h₀.frequently] with σ ⟨η, F, G, hF, hG, h₁, h₂⟩ h
  exact ⟨η, F, G, hF.1, hG.1, Function.ne_iff.2 (h G h₁).exists, h₂⟩

theorem hasAdditionTheorem (hf : HasCurvature Λ 0 f) : HasAdditionTheorem f :=
  hf.1.hasAdditionTheorem hf.ae_isRatioAt.frequently

theorem mem_ratios {Λ} {f : U × V → Qbar} (hf : HasCurvature (p := p) Λ 0 f) {A B}
    (h₁ : ∀ a b, (fun x => f (x + a, b)) ∈ A) (h₂ : ∀ a b, (fun y => f (a, y + b)) ∈ B) : f ∈ ratios (tensor A B) :=
  mem_ratios_of_slices hf.1 hf.hasAdditionTheorem (fun a b => fst_mem_tensor (h₁ a b)) fun a b => snd_mem_tensor (h₂ a b)

variable (hP : HasCurvature Λ ω P)
include hP

theorem cube₁ (a b : U) : HasCurvature Λ 0 fun x => cube P x a b :=
  ((((((hP.translate b).translate a).mul hP).mul (const _)).mul (const _)).div
    (((hP.translate a).mul (hP.translate b)).mul (const _))).of_eq (by simp)

theorem cube₂ (b : U) : HasCurvature (p := p) ⊤ 0 fun z : U × U => cube P z.1 z.2 b :=
  letI x := LinearMap.fst ℚ_[p] U U
  letI y := LinearMap.snd ℚ_[p] U U
  have h := hP.translate b
  (((((h.comp_top (x + y) (·, 0) add_zero).mul (hP.comp_top x (·, 0) fun _ => rfl)).mul
    (hP.comp_top y (0, ·) fun _ => rfl)).mul (const (P b))).div (((hP.comp_top (x + y) (·, 0) add_zero).mul
    (h.comp_top x (·, 0) fun _ => rfl)).mul (h.comp_top y (0, ·) fun _ => rfl))).of_eq (by simp)

theorem cube₃ : HasCurvature (p := p) ⊤ 0 fun z : (U × U) × U => cube P z.1.1 z.1.2 z.2 := by
  let x := LinearMap.fst ℚ_[p] U U ∘ₗ .fst _ _ U
  let y := LinearMap.snd ℚ_[p] U U ∘ₗ .fst _ _ U
  let z := LinearMap.snd ℚ_[p] (U × U) U
  have hx (φ h) := hP.comp_top φ (fun a => ((a, (0 : U)), (0 : U))) h
  have hy (φ h) := hP.comp_top φ (fun a => (((0 : U), a), (0 : U))) h
  refine (((((hx (x + y + z) ?_).mul (hx x ?_)).mul (hy y ?_)).mul (hP.comp_top z (0, ·) ?_)).div
    (((hx (x + y) ?_).mul (hx (x + z) ?_)).mul (hy (y + z) ?_))).of_eq fun σ => ?main
  case main =>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Nil.pull, cross_add_left, cross_add_right]
    abel
  all_goals simp [x, y, z]

theorem cube_mem_ratios {A : Subalgebra Qbar (U → Qbar)} (hA : ∀ a b c, (fun x => cube P (x + c) a b) ∈ A) :
    (fun z => cube P z.1.1 z.1.2 z.2) ∈ ratios (tensor (tensor A A) A) := by
  refine ratios_ratios_le (mem_ratios_of_slices hP.cube₃.1 hP.cube₃.hasAdditionTheorem (fun a b => ?_)
    fun a b => le_ratios (mem_of_eq (snd_mem_tensor (hA a.1 a.2 b)) fun _ => cube_rotate ..))
  exact comp_mem_ratios (((hP.cube₂ b).translate a).mem_ratios (A := A) (B := A) (by simp [add_assoc, hA])
    fun c d => by simp [cube_swap P (c + a.1), add_assoc, hA]) tendsto_fst_conull fun _ => fst_mem_tensor

end HasCurvature

variable (Λ) in
def flat : Subalgebra Qbar (U → Qbar) where
  carrier := {f | HasCurvature Λ 0 f}
  add_mem' := HasCurvature.add
  mul_mem' hf hg := (HasCurvature.mul hf hg).of_eq (by simp)
  algebraMap_mem' := HasCurvature.const

end MainClauses.AnabelianReciprocity.Forms.Theta.Cube
