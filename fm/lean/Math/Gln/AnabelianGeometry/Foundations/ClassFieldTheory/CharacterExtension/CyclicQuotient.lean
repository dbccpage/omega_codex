import Mathlib

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

section
variable {G A : Type} [Group G] [CommGroup A] (H : Subgroup G) [H.Normal] (et1 : H →* A) (σ : G)
  (c : A)

omit [H.Normal] in
private theorem pow_sub_mem_of_inv_pow_mul_mem {g : G} {k k0 : ℕ} (hk0 : (σ ^ k0)⁻¹ * g ∈ H)
    (hk : (σ ^ k)⁻¹ * g ∈ H) (hle : k0 ≤ k) : σ ^ (k - k0) ∈ H := by
  have : σ ^ (k - k0) = ((σ ^ k0)⁻¹ * g) * ((σ ^ k)⁻¹ * g)⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc g, mul_inv_cancel, one_mul, ← pow_sub_mul_pow σ hle]
    group
  rw [this]; exact H.mul_mem hk0 (H.inv_mem hk)

def cyclicExtendCharacterFun (hgen : ∀ g : G, ∃ k : ℕ, (σ ^ k)⁻¹ * g ∈ H) (g : G) : A :=
  c ^ Nat.find (hgen g) * et1 ⟨(σ ^ Nat.find (hgen g))⁻¹ * g, Nat.find_spec (hgen g)⟩

theorem cyclicExtendCharacterFun_eq (hgen : ∀ g : G, ∃ k : ℕ, (σ ^ k)⁻¹ * g ∈ H)
    (hc : ∀ (j : ℕ) (hj : σ ^ j ∈ H), et1 ⟨σ ^ j, hj⟩ = c ^ j)
    (g : G) (k : ℕ) (hk : (σ ^ k)⁻¹ * g ∈ H) :
    cyclicExtendCharacterFun H et1 σ c hgen g = c ^ k * et1 ⟨(σ ^ k)⁻¹ * g, hk⟩ := by
  unfold cyclicExtendCharacterFun
  set k0 := Nat.find (hgen g)
  have hle : k0 ≤ k := Nat.find_min' (hgen g) hk
  have hm := pow_sub_mem_of_inv_pow_mul_mem H σ (Nat.find_spec (hgen g)) hk hle
  have hsplit : (⟨(σ ^ k0)⁻¹ * g, Nat.find_spec (hgen g)⟩ : H) =
      ⟨σ ^ (k - k0), hm⟩ * ⟨(σ ^ k)⁻¹ * g, hk⟩ := by
    apply Subtype.ext
    show (σ ^ k0)⁻¹ * g = σ ^ (k - k0) * ((σ ^ k)⁻¹ * g)
    rw [← mul_assoc, ← pow_sub_mul_pow σ hle]
    group
  rw [hsplit, map_mul, hc, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]

theorem exists_monoidHom_extension_of_conj_invariant (hgen : ∀ g : G, ∃ k : ℕ, (σ ^ k)⁻¹ * g ∈ H)
    (hinv : ∀ (g h : G) (hh : h ∈ H) (hg : g * h * g⁻¹ ∈ H), et1 ⟨g * h * g⁻¹, hg⟩ = et1 ⟨h, hh⟩)
    (hc : ∀ (j : ℕ) (hj : σ ^ j ∈ H), et1 ⟨σ ^ j, hj⟩ = c ^ j) :
    ∃ et : G →* A, (∀ h : H, et h = et1 h) ∧ et σ = c := by
  have hF := cyclicExtendCharacterFun_eq H et1 σ c hgen hc
  let et : G →* A :=
    { toFun := cyclicExtendCharacterFun H et1 σ c hgen
      map_one' := by
        have h0 : (σ ^ 0)⁻¹ * (1 : G) ∈ H := by simp [H.one_mem]
        rw [hF 1 0 h0, pow_zero, one_mul]
        have : (⟨(σ ^ 0)⁻¹ * (1 : G), h0⟩ : H) = 1 := Subtype.ext (by simp)
        rw [this, map_one]
      map_mul' := by
        intro g g'
        obtain ⟨k, hk⟩ := hgen g
        obtain ⟨k', hk'⟩ := hgen g'
        have hcj : (σ ^ k')⁻¹ * ((σ ^ k)⁻¹ * g) * (σ ^ k')⁻¹⁻¹ ∈ H :=
          ‹H.Normal›.conj_mem _ hk _
        have hkk : (σ ^ (k + k'))⁻¹ * (g * g') ∈ H := by
          have : (σ ^ (k + k'))⁻¹ * (g * g') =
              ((σ ^ k')⁻¹ * ((σ ^ k)⁻¹ * g) * (σ ^ k')⁻¹⁻¹) * ((σ ^ k')⁻¹ * g') := by
            rw [pow_add]; group
          rw [this]; exact H.mul_mem hcj hk'
        rw [hF _ _ hkk, hF _ _ hk, hF _ _ hk']
        have hsplit : (⟨(σ ^ (k + k'))⁻¹ * (g * g'), hkk⟩ : H) =
            ⟨_, hcj⟩ * ⟨(σ ^ k')⁻¹ * g', hk'⟩ := by
          apply Subtype.ext
          show (σ ^ (k + k'))⁻¹ * (g * g') =
            ((σ ^ k')⁻¹ * ((σ ^ k)⁻¹ * g) * (σ ^ k')⁻¹⁻¹) * ((σ ^ k')⁻¹ * g')
          rw [pow_add]; group
        rw [hsplit, map_mul, hinv _ _ hk hcj, pow_add]
        ac_rfl }
  refine ⟨et, fun h => ?_, ?_⟩
  · have h0 : (σ ^ 0)⁻¹ * (h : G) ∈ H := by simp
    show cyclicExtendCharacterFun H et1 σ c hgen h = _
    rw [hF _ 0 h0, pow_zero, one_mul]
    congr 1; apply Subtype.ext; simp
  · have h1 : (σ ^ 1)⁻¹ * σ ∈ H := by simp [H.one_mem]
    show cyclicExtendCharacterFun H et1 σ c hgen σ = _
    rw [hF _ 1 h1, pow_one]
    have : (⟨(σ ^ 1)⁻¹ * σ, h1⟩ : H) = 1 := Subtype.ext (by simp)
    rw [this, map_one, mul_one]

end

end FunctionFieldLFunctionRoots
end G
end PadicSections
