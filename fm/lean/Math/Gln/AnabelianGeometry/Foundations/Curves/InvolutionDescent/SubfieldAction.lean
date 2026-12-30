import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.RestrictionToIntersection

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace RestrictedSubfieldAction

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def restrictAut₂ (𝒯 : T2 K k) (hT1 : ∀ (g : 𝒯.Pg) (c : k), 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T (𝒯.d g c))
    (W : IntermediateField k 𝒯.T) (hW : ∀ g ∈ 𝒯.d.ker, ∀ w ∈ W, 𝒯.ρ g w ∈ W) (g : 𝒯.d.ker) : W ≃ₐ[k] W where
  toFun w := ⟨𝒯.ρ g w, hW g g.2 w w.2⟩
  invFun w := ⟨𝒯.ρ g⁻¹ w, hW _ (inv_mem g.2) w w.2⟩
  left_inv w := by
    apply Subtype.ext
    change 𝒯.ρ (g : 𝒯.Pg)⁻¹ (𝒯.ρ g w) = w
    have h : 𝒯.ρ ((g : 𝒯.Pg)⁻¹ * g) (w : 𝒯.T) = w := by rw [inv_mul_cancel, map_one]; rfl
    rw [map_mul] at h
    exact h
  right_inv w := by
    apply Subtype.ext
    change 𝒯.ρ (g : 𝒯.Pg) (𝒯.ρ (g : 𝒯.Pg)⁻¹ w) = w
    have h : 𝒯.ρ ((g : 𝒯.Pg) * (g : 𝒯.Pg)⁻¹) (w : 𝒯.T) = w := by rw [mul_inv_cancel, map_one]; rfl
    rw [map_mul] at h
    exact h
  map_mul' x y := by apply Subtype.ext; exact map_mul (𝒯.ρ g) (x : 𝒯.T) y
  map_add' x y := by apply Subtype.ext; exact map_add (𝒯.ρ g) (x : 𝒯.T) y
  commutes' c := by
    apply Subtype.ext
    change 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T c
    rw [hT1, show 𝒯.d g = 1 from g.2]; rfl

def restrictActionHom (𝒯 : T2 K k) (hT1 : ∀ (g : 𝒯.Pg) (c : k), 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T (𝒯.d g c))
    (W : IntermediateField k 𝒯.T) (hW : ∀ g ∈ 𝒯.d.ker, ∀ w ∈ W, 𝒯.ρ g w ∈ W) : 𝒯.d.ker →* (W ≃ₐ[k] W) where
  toFun g := restrictAut₂ 𝒯 hT1 W hW g
  map_one' := by ext w; change 𝒯.ρ 1 (w : 𝒯.T) = w; rw [map_one]; rfl
  map_mul' g h := by ext w; change 𝒯.ρ ((g : 𝒯.Pg) * h) (w : 𝒯.T) = 𝒯.ρ g (𝒯.ρ h w); rw [map_mul]; rfl

theorem restrictActionHom_apply (𝒯 : T2 K k) hT1 (W : IntermediateField k 𝒯.T) hW (g : 𝒯.d.ker) (w : W) :
    ((restrictActionHom 𝒯 hT1 W hW g w : W) : 𝒯.T) = 𝒯.ρ g w := rfl

theorem finite_range (𝒯 : T2 K k) hT1 (W : IntermediateField k 𝒯.T) hW (N : Subgroup 𝒯.Pg) [N.Normal]
    (hidx : N.relIndex 𝒯.d.ker ≠ 0)
    (hNW : ∀ g ∈ N, ∀ w ∈ W, 𝒯.ρ g w = w) : Finite (restrictActionHom 𝒯 hT1 W hW).range := by
  have hfi : (N.subgroupOf 𝒯.d.ker).FiniteIndex := ⟨hidx⟩
  have hle : N.subgroupOf 𝒯.d.ker ≤ (restrictActionHom 𝒯 hT1 W hW).ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    ext w
    exact hNW g (Subgroup.mem_subgroupOf.1 hg) w w.2
  let q := QuotientGroup.lift (N.subgroupOf 𝒯.d.ker) (restrictActionHom 𝒯 hT1 W hW).rangeRestrict
    (fun g hg => by
      have := hle hg
      rw [MonoidHom.mem_ker] at this ⊢
      exact Subtype.ext this)
  refine Finite.of_surjective q ?_
  rintro ⟨x, g, rfl⟩
  exact ⟨QuotientGroup.mk g, rfl⟩

theorem mem_fixed (𝒯 : T2 K k) hT1 (W : IntermediateField k 𝒯.T) hW (w : W) :
    w ∈ IntermediateField.fixedField (restrictActionHom 𝒯 hT1 W hW).range ↔ ∀ g ∈ 𝒯.d.ker, 𝒯.ρ g w = w := by
  constructor
  · intro h g hg
    have := h ⟨restrictActionHom 𝒯 hT1 W hW ⟨g, hg⟩, ⟨g, hg⟩, rfl⟩
    exact congrArg Subtype.val this
  · rintro h ⟨_, g, rfl⟩
    exact Subtype.ext (h g g.2)

theorem keyZ (𝒯 : T2 K k) hT1 (E Z : IntermediateField k 𝒯.T) (hZE : Z ≤ E) hWE hWZ (g₁ g₂ : 𝒯.d.ker)
    (h : restrictActionHom 𝒯 hT1 E hWE g₁ = restrictActionHom 𝒯 hT1 E hWE g₂) : restrictActionHom 𝒯 hT1 Z hWZ g₁ = restrictActionHom 𝒯 hT1 Z hWZ g₂ := by
  ext z
  have h2 := congrArg (fun φ : E ≃ₐ[k] E => ((φ ⟨z, hZE z.2⟩ : E) : 𝒯.T)) h
  exact h2

theorem keyE (𝒯 : T2 K k) hT1 (E Z : IntermediateField k 𝒯.T) hWE hWZ
    (hinj : ∀ g : 𝒯.d.ker, (∀ z ∈ Z, 𝒯.ρ g z = z) → ∀ x ∈ E, 𝒯.ρ g x = x) (g₁ g₂ : 𝒯.d.ker)
    (h : restrictActionHom 𝒯 hT1 Z hWZ g₁ = restrictActionHom 𝒯 hT1 Z hWZ g₂) : restrictActionHom 𝒯 hT1 E hWE g₁ = restrictActionHom 𝒯 hT1 E hWE g₂ := by
  have hinv : ∀ (a : 𝒯.Pg) (x : 𝒯.T), 𝒯.ρ a⁻¹ (𝒯.ρ a x) = x := fun a x => by
    have h3 : 𝒯.ρ (a⁻¹ * a) x = x := by rw [inv_mul_cancel, map_one]; rfl
    rw [map_mul] at h3
    exact h3
  have h1 : ∀ z ∈ Z, 𝒯.ρ (g₁⁻¹ * g₂) z = z := by
    intro z hz
    have h2 : 𝒯.ρ g₁ z = 𝒯.ρ g₂ z := congrArg (fun φ : Z ≃ₐ[k] Z => ((φ ⟨z, hz⟩ : Z) : 𝒯.T)) h
    change 𝒯.ρ ((g₁ : 𝒯.Pg)⁻¹ * g₂) z = z
    rw [map_mul]
    change 𝒯.ρ (g₁ : 𝒯.Pg)⁻¹ (𝒯.ρ g₂ z) = z
    rw [← h2, hinv]
  ext x
  change 𝒯.ρ g₁ (x : 𝒯.T) = 𝒯.ρ g₂ x
  have h5 := hinj (g₁⁻¹ * g₂) h1 x x.2
  change 𝒯.ρ ((g₁ : 𝒯.Pg)⁻¹ * g₂) x = x at h5
  rw [map_mul] at h5
  change 𝒯.ρ (g₁ : 𝒯.Pg)⁻¹ (𝒯.ρ g₂ x) = x at h5
  have h6 := congrArg (𝒯.ρ g₁) h5
  have h7 : 𝒯.ρ (g₁ : 𝒯.Pg) (𝒯.ρ (g₁ : 𝒯.Pg)⁻¹ (𝒯.ρ g₂ x)) = 𝒯.ρ g₂ x := by
    have h8 := hinv ((g₁ : 𝒯.Pg)⁻¹) (𝒯.ρ g₂ x)
    rwa [inv_inv] at h8
  rw [h7] at h6
  exact h6.symm

theorem sum_eq {M : Type} [AddCommMonoid M] (𝒯 : T2 K k) hT1 (E Z : IntermediateField k 𝒯.T) (hZE : Z ≤ E) hWE hWZ
    (hinj : ∀ g : 𝒯.d.ker, (∀ z ∈ Z, 𝒯.ρ g z = z) → ∀ x ∈ E, 𝒯.ρ g x = x)
    [Fintype (restrictActionHom 𝒯 hT1 E hWE).range] [Fintype (restrictActionHom 𝒯 hT1 Z hWZ).range]
    (f : (E ≃ₐ[k] E) → M) (f' : (Z ≃ₐ[k] Z) → M) (hff : ∀ g, f' (restrictActionHom 𝒯 hT1 Z hWZ g) = f (restrictActionHom 𝒯 hT1 E hWE g)) :
    ∑ δ : (restrictActionHom 𝒯 hT1 Z hWZ).range, f' δ = ∑ γ : (restrictActionHom 𝒯 hT1 E hWE).range, f γ := by
  let e : (restrictActionHom 𝒯 hT1 Z hWZ).range → (restrictActionHom 𝒯 hT1 E hWE).range :=
    fun δ => ⟨restrictActionHom 𝒯 hT1 E hWE (Classical.choose δ.2), ⟨_, rfl⟩⟩
  have he : ∀ δ : (restrictActionHom 𝒯 hT1 Z hWZ).range, restrictActionHom 𝒯 hT1 Z hWZ (Classical.choose δ.2) = δ :=
    fun δ => Classical.choose_spec δ.2
  refine Fintype.sum_bijective e ⟨?_, ?_⟩ _ _ (fun δ => ?_)
  · intro δ₁ δ₂ h
    have h7 : restrictActionHom 𝒯 hT1 E hWE (Classical.choose δ₁.2) = restrictActionHom 𝒯 hT1 E hWE (Classical.choose δ₂.2) :=
      congrArg Subtype.val h
    apply Subtype.ext
    rw [← he δ₁, ← he δ₂]
    exact keyZ 𝒯 hT1 E Z hZE hWE hWZ _ _ h7
  · rintro ⟨_, g, rfl⟩
    refine ⟨⟨restrictActionHom 𝒯 hT1 Z hWZ g, g, rfl⟩, Subtype.ext ?_⟩
    exact keyE 𝒯 hT1 E Z hWE hWZ hinj _ _ (he ⟨restrictActionHom 𝒯 hT1 Z hWZ g, g, rfl⟩)
  · have h9 := hff (Classical.choose δ.2)
    rw [he δ] at h9
    exact h9

end RestrictedSubfieldAction

end PadicSections.G.Mv



