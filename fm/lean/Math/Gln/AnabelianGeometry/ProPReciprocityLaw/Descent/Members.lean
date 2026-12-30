import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.CrossedHoms

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology Function Module

variable {p : ℕ} [Fact p.Prime] {P P' : Type} [Group P] [TopologicalSpace P] [Group P']
  [TopologicalSpace P'] {t s r : Character p P} {t' : Character p P'} {α β : MulAut P}
  {f : P → PadicAlgCl p}

theorem mem_cohomology : f ∈ cohomology t ↔ Continuous f ∧ (∀ x, t x ≠ 1 → f x = 0) ∧
    (∀ x, t x = 1 → ∀ y, t y = 1 → f (x * y) = f x + f y) ∧ ∀ γ x, f (γ * x * γ⁻¹) = t γ * f x :=
  and_assoc.trans (and_congr_right' and_assoc)

theorem comp_mem_cohomology {F : Type} [FunLike F P' P] [MonoidHomClass F P' P] (φ : F)
    (hφ : Continuous φ) (h : ∀ x, t (φ x) = t' x) (hf : f ∈ cohomology t) : f ∘ φ ∈ cohomology t' := by
  obtain ⟨cont, zero, add, conj⟩ := mem_cohomology.1 hf
  refine mem_cohomology.2 ⟨cont.comp hφ, ?_, ?_, ?_⟩ <;> simp +contextual [← h, zero, add, conj]

def memberClass (t : Character p P) (x : P) : Member t := LinearMap.proj x ∘ₗ (cohomology t).subtype

@[simp] theorem memberClass_apply (x : P) (f : cohomology t) : memberClass t x f = f.1 x := rfl

theorem span_memberClass (t : Character p P) [FiniteDimensional (PadicAlgCl p) (cohomology t)] :
    Submodule.span (PadicAlgCl p) (Set.range (memberClass t)) = ⊤ := by
  refine Submodule.span_eq_top_of_ne_zero fun f hf => ?_
  obtain ⟨x, hx⟩ := ne_iff.1 (Subtype.coe_ne_coe.2 hf)
  exact ⟨_, ⟨x, rfl⟩, hx⟩

@[simp] theorem coe_pullback (hα : Continuous α) (h : ∀ x, t (α x) = s x) (f : cohomology t) :
    (pullback t s α f).1 = f.1 ∘ α := by
  rw [pullback, dite_eq_left fun _ => comp_mem_cohomology α hα h]
  rfl

theorem pullback_apply (hα : Continuous α) (h : ∀ x, t (α x) = s x) (f : cohomology t) (x : P) :
    (pullback t s α f).1 x = f.1 (α x) := congrFun (coe_pullback hα h f) x

@[simp] theorem pullback_one : pullback t t 1 = .id :=
  LinearMap.ext fun f => Subtype.ext (coe_pullback (α := 1) continuous_id (fun _ => rfl) f)

theorem pullback_mul (hα : Continuous α) (hβ : Continuous β) (h : ∀ x, t (α x) = s x)
    (h' : ∀ x, s (β x) = r x) : pullback t r (α * β) = pullback s r β ∘ₗ pullback t s α := by
  ext f x
  rw [pullback_apply (α := α * β) (hα.comp hβ) fun x => (h _).trans (h' x), LinearMap.comp_apply,
    pullback_apply hβ h', pullback_apply hα h, MulAut.mul_apply]

structure FixesCharacter (t : Character p P) (α : MulAut P) : Prop where
  continuous : Continuous α
  apply_eq : ∀ x, t (α x) = t x

namespace FixesCharacter

theorem one : FixesCharacter t 1 := ⟨continuous_id, fun _ => rfl⟩

theorem mul (hα : FixesCharacter t α) (hβ : FixesCharacter t β) : FixesCharacter t (α * β) :=
  ⟨hα.1.comp hβ.1, fun x => (hα.2 _).trans (hβ.2 x)⟩

theorem inv [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (hα : FixesCharacter t α) : FixesCharacter t α⁻¹ :=
  ⟨continuous_mulAut_inv hα.1, fun x => by rw [← hα.2, MulAut.apply_inv_self]⟩

theorem conj [IsTopologicalGroup P] (γ : P) : FixesCharacter t (MulAut.conj γ) :=
  ⟨IsTopologicalGroup.continuous_conj γ, by simp⟩

theorem coe_pullback (hα : FixesCharacter t α) (f : cohomology t) : (pullback t t α f).1 = f.1 ∘ α :=
  ProP.coe_pullback hα.1 hα.2 f

end FixesCharacter

@[simp] theorem memberAction_apply (m : Member t) (f : cohomology t) :
    memberAction t α m f = m (pullback t t α f) := rfl

@[simp] theorem memberAction_memberClass (hα : FixesCharacter t α) (x : P) :
    memberAction t α (memberClass t x) = memberClass t (α x) :=
  LinearMap.ext fun f => pullback_apply hα.1 hα.2 f x

@[simp] theorem memberAction_one : memberAction t 1 = 1 := by ext; simp

theorem memberAction_mul (hα : FixesCharacter t α) (hβ : FixesCharacter t β) :
    memberAction t (α * β) = memberAction t α * memberAction t β := by
  ext
  simp [pullback_mul hα.1 hβ.1 hα.2 hβ.2]

theorem memberAction_eq_smul_iff (hα : FixesCharacter t α) (hβ : FixesCharacter t β) {c : PadicAlgCl p} :
    memberAction t β = c • memberAction t α ↔ ∀ f ∈ cohomology t, ∀ x, f (β x) = c * f (α x) := by
  refine ⟨fun h f hf x => ?_, fun h => ?_⟩
  · simpa [hα, hβ] using LinearMap.congr_fun₂ h (memberClass t x) ⟨f, hf⟩
  have : pullback t t β = c • pullback t t α := by
    ext f x
    simpa [hα.coe_pullback, hβ.coe_pullback] using h f f.2 x
  ext
  simp [this]

@[simp] theorem memberAction_conj [IsTopologicalGroup P] (γ : P) :
    memberAction t (MulAut.conj γ) = (t γ).val • 1 := by
  rw [← memberAction_one, memberAction_eq_smul_iff .one (.conj γ)]
  exact fun f hf => hf.2 γ

section profinite
variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]

variable (t) in
def characterStabilizer : Subgroup (MulAut P) where
  carrier := {α | FixesCharacter t α}
  one_mem' := .one
  mul_mem' := .mul
  inv_mem' := .inv

@[simp] theorem mem_characterStabilizer : α ∈ characterStabilizer t ↔ FixesCharacter t α := Iff.rfl

variable (t) in
@[simps] def memberRepresentation : characterStabilizer t →* End (PadicAlgCl p) (Member t) where
  toFun α := memberAction t α
  map_one' := memberAction_one
  map_mul' α β := memberAction_mul α.2 β.2

theorem isUnit_memberAction (hα : FixesCharacter t α) : IsUnit (memberAction t α) :=
  (Group.isUnit (⟨α, hα⟩ : characterStabilizer t)).map (memberRepresentation t)

end profinite

section transport
variable (e : P ≃ₜ* P') (h : ∀ x, t' (e x) = t x) {β' : MulAut P'}

def cohomologyEquiv : cohomology t' ≃ₗ[PadicAlgCl p] cohomology t where
  toFun f := ⟨f.1 ∘ e, comp_mem_cohomology e e.continuous h f.2⟩
  invFun f := ⟨f.1 ∘ e.symm, comp_mem_cohomology e.symm e.symm.continuous (by simp [← h]) f.2⟩
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coe_cohomologyEquiv (f : cohomology t') : (cohomologyEquiv e h f).1 = f.1 ∘ e := rfl

@[simp] theorem coe_cohomologyEquiv_symm (f : cohomology t) :
    ((cohomologyEquiv e h).symm f).1 = f.1 ∘ e.symm := rfl

def memberEquiv : Member t ≃ₗ[PadicAlgCl p] Member t' := (cohomologyEquiv e h).dualMap

@[simp] theorem memberEquiv_apply (m : Member t) (f : cohomology t') :
    memberEquiv e h m f = m (cohomologyEquiv e h f) := rfl

@[simp] theorem memberEquiv_memberClass (x : P) :
    memberEquiv e h (memberClass t x) = memberClass t' (e x) := rfl

theorem memberEquiv_memberAction (hβ : ∀ x, β' (e x) = e (β x)) (m : Member t) :
    memberEquiv e h (memberAction t β m) = memberAction t' β' (memberEquiv e h m) := by
  have : (∀ f ∈ cohomology t, f ∘ β ∈ cohomology t) ↔ ∀ f ∈ cohomology t', f ∘ β' ∈ cohomology t' := by
    refine ⟨fun H f hf => ?_, fun H f hf => ?_⟩
    · simpa [comp_def, ← hβ] using ((cohomologyEquiv e h).symm ⟨_, H _ (cohomologyEquiv e h ⟨f, hf⟩).2⟩).2
    · simpa [comp_def, hβ] using (cohomologyEquiv e h ⟨_, H _ ((cohomologyEquiv e h).symm ⟨f, hf⟩).2⟩).2
  refine LinearMap.ext fun f => congrArg m
    (?_ : pullback t t β (cohomologyEquiv e h f) = cohomologyEquiv e h (pullback t' t' β' f))
  by_cases H : ∀ f ∈ cohomology t, f ∘ β ∈ cohomology t
  · rw [pullback, pullback, dite_eq_left H, dite_eq_left (this.1 H)]
    exact Subtype.ext (funext fun x => congrArg f.1 (hβ x).symm)
  · rw [pullback, pullback, dite_eq_right H, dite_eq_right (this.not.1 H)]
    rfl

theorem memberEquiv_conj (hβ : ∀ x, β' (e x) = e (β x)) :
    (memberEquiv e h).conj (memberAction t β) = memberAction t' β' :=
  LinearMap.ext fun m => by simp [memberEquiv_memberAction e h hβ]

end transport

variable {G G' : Type} {l l₁ : Filter G} {l' : Filter G'} {Φ Ψ Θ : G → MulAut P} {Φ' Ψ' : G → MulAut P'}

theorem AgreeProjectively.exists_ne_zero (H : AgreeProjectively t l Φ Ψ) :
    ∀ᶠ σ in l, ∃ c ≠ 0, ∀ f ∈ cohomology t, ∀ x, f (Ψ σ x) = c * f (Φ σ x) := by
  filter_upwards [H] with σ ⟨c, hc⟩
  obtain rfl | ne := eq_or_ne c 0
  · refine ⟨1, one_ne_zero, fun f hf => ?_⟩
    have : ∀ x, f x = 0 := (Ψ σ).surjective.forall.2 (by simpa using hc f hf)
    simp [this]
  · exact ⟨c, ne, hc⟩

theorem agreeProjectively_iff (hΦ : ∀ᶠ σ in l, FixesCharacter t (Φ σ))
    (hΨ : ∀ᶠ σ in l, FixesCharacter t (Ψ σ)) : AgreeProjectively t l Φ Ψ ↔
      ∀ᶠ σ in l, ∃ c : PadicAlgCl p, memberAction t (Ψ σ) = c • memberAction t (Φ σ) :=
  eventually_congr ((hΦ.and hΨ).mono fun _ h =>
    exists_congr fun _ => (memberAction_eq_smul_iff h.1 h.2).symm)

namespace AgreeProjectively

theorem of_inner (h : ∀ᶠ σ in l, ∃ γ, Ψ σ = MulAut.conj γ * Φ σ) : AgreeProjectively t l Φ Ψ :=
  h.mono fun σ ⟨γ, e⟩ => ⟨t γ, fun f hf x => by rw [e]; exact hf.2 γ _⟩

theorem of_eventuallyEq (h : Φ =ᶠ[l] Ψ) : AgreeProjectively t l Φ Ψ :=
  h.mono fun σ e => ⟨1, by simp [e]⟩

protected theorem rfl : AgreeProjectively t l Φ Φ := of_eventuallyEq .rfl

theorem symm (H : AgreeProjectively t l Φ Ψ) : AgreeProjectively t l Ψ Φ :=
  H.exists_ne_zero.mono fun σ ⟨c, ne, h⟩ => ⟨c⁻¹, fun f hf x => by rw [h f hf, inv_mul_cancel_left₀ ne]⟩

theorem trans (H : AgreeProjectively t l Φ Ψ) (H' : AgreeProjectively t l Ψ Θ) :
    AgreeProjectively t l Φ Θ := by
  filter_upwards [H, H'] with σ ⟨c, h⟩ ⟨c', h'⟩
  exact ⟨c' * c, fun f hf x => by rw [h' f hf, h f hf, mul_assoc]⟩

theorem mono (H : AgreeProjectively t l Φ Ψ) (le : l₁ ≤ l) : AgreeProjectively t l₁ Φ Ψ := le H

theorem comp (H : AgreeProjectively t l Φ Ψ) {u : G' → G} (hu : Tendsto u l' l) :
    AgreeProjectively t l' (Φ ∘ u) (Ψ ∘ u) := hu H

theorem transport (H : AgreeProjectively t l Φ Ψ) (e : P ≃ₜ* P') (h : ∀ x, t' (e x) = t x)
    (hΦ : ∀ᶠ σ in l, ∀ x, Φ' σ (e x) = e (Φ σ x)) (hΨ : ∀ᶠ σ in l, ∀ x, Ψ' σ (e x) = e (Ψ σ x)) :
    AgreeProjectively t' l Φ' Ψ' := by
  filter_upwards [H, hΦ, hΨ] with σ ⟨c, hc⟩ hΦ hΨ
  refine ⟨c, fun f hf => e.surjective.forall.2 fun x => ?_⟩
  rw [hΦ, hΨ]
  exact hc _ (comp_mem_cohomology e e.continuous h hf) x

end AgreeProjectively

namespace ActsIrreducibly

theorem mono (H : ActsIrreducibly t l Φ) (le : l ≤ l₁) : ActsIrreducibly t l₁ Φ := fun S hS => H S (le hS)

theorem congr (H : ActsIrreducibly t l Φ) (h : ∀ᶠ σ in l, memberAction t (Φ σ) = memberAction t (Ψ σ)) :
    ActsIrreducibly t l Ψ := fun _ hS =>
  eq_top_mono (Submodule.span_mono (Set.image_subset_iff.2 fun σ hσ => ⟨σ, hσ.1, .symm hσ.2⟩))
    (H _ (inter_mem hS h))

theorem transport (H : ActsIrreducibly t l Φ) (e : P ≃ₜ* P') (h : ∀ x, t' (e x) = t x)
    (hΦ : ∀ σ x, Φ' σ (e x) = e (Φ σ x)) : ActsIrreducibly t' l Φ' := fun S hS => by
  simp only [← memberEquiv_conj e h (hΦ _)]
  rw [← Set.image_image (memberEquiv e h).conj, Submodule.span_image_linearEquiv, H S hS]
  simp

end ActsIrreducibly
end MainClauses.AnabelianReciprocity.ProP
