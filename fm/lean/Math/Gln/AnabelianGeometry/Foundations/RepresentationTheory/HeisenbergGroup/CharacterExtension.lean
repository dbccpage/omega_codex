import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.HeisenbergGroup.Scalars

noncomputable section

namespace PadicSections.G.HeisenbergCharacterExtension
open PadicSections.G.ThetaVarieties PadicSections.G.HeisenbergRepresentation PadicSections.G.HeisenbergCommutatorScalar

variable {k G V : Type} [Field k] [AddCommGroup G] [AddCommGroup V] [Module k V]
  {e : G → G → kˣ} {T : G → V ≃ₗ[k] V}

theorem nontriv [Finite G] [FiniteDimensional k V] (hy : Hy e T) : Nontrivial V := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  rw [← hy.dim] at h0
  exact Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero fun h => by rw [h] at h0; simp at h0)

theorem eq_zero_of_forall_pairing_eq_one [Nontrivial V] (hy : Hy e T) (b : G) (h : ∀ a, e a b = 1) : b = 0 := by
  refine hy.nd b fun a => ?_
  have := e_skew hy a b
  rw [h a, one_mul] at this
  exact this

theorem conj (hy : Hy e T) (a b : G) (v : V) :
    T a (T b ((T a).symm v)) = (e a b : k) • T b v := by
  rw [hy.cm]; simp

theorem conj' (hy : Hy e T) (a b : G) (v : V) :
    (T a).symm (T b (T a v)) = (e b a : k) • T b v := by
  rw [hy.cm b a, map_smul]; simp

def chi [Nontrivial V] (hy : Hy e T) (b : G) : Multiplicative G →* kˣ where
  toFun a := e a.toAdd b
  map_one' := e_zero_left hy b
  map_mul' x y := e_mul_left hy x.toAdd y.toAdd b

theorem chi_apply [Nontrivial V] (hy : Hy e T) (b : G) (a : G) :
    chi hy b (Multiplicative.ofAdd a) = e a b := rfl

theorem chi_injective [Nontrivial V] (hy : Hy e T) : Function.Injective (chi hy) := by
  intro b b' h
  have h1 : ∀ a, e a (b - b') = 1 := by
    intro a
    have := congrArg (fun φ : Multiplicative G →* kˣ => φ (Multiplicative.ofAdd a)) h
    simp only [chi_apply] at this
    have h2 := e_mul_right hy a (b - b') b'
    rw [sub_add_cancel, this] at h2
    exact (mul_eq_right.mp h2.symm)
  exact sub_eq_zero.mp (eq_zero_of_forall_pairing_eq_one hy _ h1)

theorem enough [Finite G] (hy : Hy e T) [IsAlgClosed k] :
    HasEnoughRootsOfUnity k (Monoid.exponent (Multiplicative G)) := by
  have : NeZero ((Nat.card G : ℕ) : k) := ⟨hy.card⟩
  have : NeZero (Nat.card (Multiplicative G)) := ⟨Nat.card_pos.ne'⟩
  have : HasEnoughRootsOfUnity k (Nat.card (Multiplicative G)) := by
    rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative G ≃ G)]; infer_instance
  exact HasEnoughRootsOfUnity.of_dvd k (Group.exponent_dvd_nat_card)

theorem chi_surjective [Finite G] [Nontrivial V] [IsAlgClosed k] (hy : Hy e T) :
    Function.Surjective (chi hy) := by
  have := enough hy
  have : Finite (Multiplicative G →* kˣ) := by
    apply Nat.finite_of_card_ne_zero
    rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos.ne'
  refine ((chi_injective hy).bijective_of_nat_card_le ?_).2
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
    Nat.card_congr (Multiplicative.toAdd : Multiplicative G ≃ G)]

theorem ext_W [Finite G] [Nontrivial V] [IsAlgClosed k] (hy : Hy e T) (W : AddSubgroup G)
    (ψ : G → kˣ) (hψ : ∀ a ∈ W, ∀ a' ∈ W, ψ (a + a') = ψ a * ψ a') :
    ∃ b, ∀ a ∈ W, e a b = ψ a := by
  have := enough hy
  let W' : Subgroup (Multiplicative G) := AddSubgroup.toSubgroup W
  have h0 : ψ 0 = 1 := by
    have := hψ 0 W.zero_mem 0 W.zero_mem
    rw [add_zero] at this
    exact (mul_eq_left.mp this.symm)
  let ψ' : W' →* kˣ :=
    { toFun := fun x => ψ x.1.toAdd
      map_one' := h0
      map_mul' := fun x y => hψ _ x.2 _ y.2 }
  obtain ⟨φ, hφ⟩ := MonoidHom.domRestrict_surjective (M := k) W' ψ'
  obtain ⟨b, rfl⟩ := chi_surjective hy φ
  refine ⟨b, fun a ha => ?_⟩
  have := congrArg (fun f : W' →* kˣ => f ⟨Multiplicative.ofAdd a, ha⟩) hφ
  simpa [ψ', chi_apply] using this

end PadicSections.G.HeisenbergCharacterExtension
