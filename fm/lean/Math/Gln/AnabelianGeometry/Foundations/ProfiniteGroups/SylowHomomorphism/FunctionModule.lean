import Mathlib

namespace PadicSections.G.QuotientFunctionModule

def leftTranslationRep₅ (Q R : Type) [Group Q] [CommRing R] : Q →* ((Q → R) ≃ₗ[R] (Q → R)) where
  toFun g :=
    { toFun := fun f δ => f (g⁻¹ * δ)
      invFun := fun f δ => f (g * δ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => by funext δ; simp
      right_inv := fun f => by funext δ; simp }
  map_one' := by ext f δ; simp
  map_mul' := fun g h => by ext f δ; simp [mul_assoc]

theorem leftTranslationRep_apply₂ {Q R : Type} [Group Q] [CommRing R] (g : Q) (f : Q → R) (δ : Q) :
    leftTranslationRep₅ Q R g f δ = f (g⁻¹ * δ) := rfl

theorem leftTranslationRep_single {Q R : Type} [Group Q] [CommRing R] [DecidableEq Q] (g : Q) (b : R) :
    leftTranslationRep₅ Q R g (Pi.single 1 b) = Pi.single g b := by
  funext δ
  rw [leftTranslationRep_apply₂, Pi.single_apply, Pi.single_apply]
  congr 1
  exact propext (inv_mul_eq_one.trans eq_comm)

theorem indep {Q : Type} [Group Q] [Finite Q] [DecidableEq Q] {r : ℕ} [Fact r.Prime]
    (ga₀ : Q) (b : ZMod r) (hb : b ≠ 0) :
    LinearIndependent (ZMod r) fun ga : Q => leftTranslationRep₅ Q (ZMod r) ga (leftTranslationRep₅ Q (ZMod r) ga₀ (Pi.single 1 b)) := by
  have e : (fun ga : Q => leftTranslationRep₅ Q (ZMod r) ga (leftTranslationRep₅ Q (ZMod r) ga₀ (Pi.single 1 b))) =
      (fun _ : Q => Units.mk0 b hb) • ((Pi.basisFun (ZMod r) Q) ∘ fun ga => ga * ga₀) := by
    funext ga
    rw [← LinearEquiv.mul_apply, ← map_mul, leftTranslationRep_single]
    funext δ
    simp [Pi.single_apply, Units.smul_def]
  rw [e]
  exact ((Pi.basisFun (ZMod r) Q).linearIndependent.comp _ (mul_left_injective ga₀)).units_smul _

variable {G : Type} [Group G] (N : Subgroup G) {r : ℕ} (be : G → ZMod r)

theorem map_one_eq_zero_of_additive_on (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y) : be 1 = 0 := by
  have := hbe 1 N.one_mem 1 N.one_mem
  rw [mul_one] at this
  exact (add_eq_left.mp this.symm)

theorem map_conj_eq_of_additive_on (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y) (u m : G) (hu : u ∈ N)
    (hm : m ∈ N) : be (m⁻¹ * u * m) = be u := by
  have h1 := hbe (m⁻¹ * u) (N.mul_mem (N.inv_mem hm) hu) m hm
  have h2 := hbe m⁻¹ (N.inv_mem hm) u hu
  have h3 := hbe m⁻¹ (N.inv_mem hm) m hm
  rw [inv_mul_cancel, map_one_eq_zero_of_additive_on N be hbe] at h3
  rw [h1, h2]
  calc be m⁻¹ + be u + be m = (be m⁻¹ + be m) + be u := by ring
    _ = be u := by rw [← h3, zero_add]

theorem wd [N.Normal] (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y) (c c' : G) (hc : c⁻¹ * c' ∈ N)
    (n : G) (hn : n ∈ N) : be (c'⁻¹ * n * c') = be (c⁻¹ * n * c) := by
  have hcn : c⁻¹ * n * c ∈ N := by
    have := (inferInstance : N.Normal).conj_mem n hn c⁻¹
    simpa using this
  have e : c'⁻¹ * n * c' = (c⁻¹ * c')⁻¹ * (c⁻¹ * n * c) * (c⁻¹ * c') := by group
  rw [e, map_conj_eq_of_additive_on N be hbe _ _ hcn hc]

noncomputable def qF (n : G) : G ⧸ N → ZMod r := fun δ => be ((Quotient.out δ)⁻¹ * n * δ.out)

theorem qF_mk_eq_conj [N.Normal] (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y) (c n : G) (hn : n ∈ N) :
    qF N be n (c : G ⧸ N) = be (c⁻¹ * n * c) := by
  apply wd N be hbe
  · exact QuotientGroup.eq.mp (QuotientGroup.out_eq' (c : G ⧸ N)).symm
  · exact hn

end PadicSections.G.QuotientFunctionModule
