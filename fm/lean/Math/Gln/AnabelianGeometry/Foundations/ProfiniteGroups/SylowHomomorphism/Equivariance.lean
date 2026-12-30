import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.FunctionModule
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.ProRElements

namespace PadicSections.G.QuotientFunctionModule

open PadicSections.G

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal] {r : ℕ} (be : G → ZMod r)
  (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)

theorem cm (c a : G) (ha : a ∈ N) : c⁻¹ * a * c ∈ N := by
  have := (inferInstance : N.Normal).conj_mem a ha c⁻¹
  simpa using this

include hbe in
theorem qF_mul_eq_add (a b : G) (ha : a ∈ N) (hb : b ∈ N) :
    qF N be (a * b) = qF N be a + qF N be b := by
  funext δ
  simp only [qF, Pi.add_apply]
  have e : (Quotient.out δ)⁻¹ * (a * b) * δ.out =
      ((Quotient.out δ)⁻¹ * a * δ.out) * ((Quotient.out δ)⁻¹ * b * δ.out) := by group
  rw [e]
  exact hbe _ (cm N _ _ ha) _ (cm N _ _ hb)

include hbe in
theorem conjCharacterFunction_one : qF N be 1 = 0 := by
  funext δ
  simp [qF, map_one_eq_zero_of_additive_on N be hbe]

include hbe in
theorem qF_pow_eq_nsmul (a : G) (ha : a ∈ N) (k : ℕ) : qF N be (a ^ k) = k • qF N be a := by
  induction k with
  | zero => simp [conjCharacterFunction_one N be hbe]
  | succ k ih => rw [pow_succ, qF_mul_eq_add N be hbe _ _ (N.pow_mem ha k) ha, ih, succ_nsmul]

noncomputable def qHom : N →* Multiplicative (G ⧸ N → ZMod r) where
  toFun n := Multiplicative.ofAdd (qF N be n)
  map_one' := by
    show Multiplicative.ofAdd (qF N be 1) = 1
    rw [conjCharacterFunction_one N be hbe]; rfl
  map_mul' a b := by
    show Multiplicative.ofAdd (qF N be ((a : G) * b)) = _
    rw [qF_mul_eq_add N be hbe _ _ a.2 b.2]; rfl

theorem qHom_apply (n : N) : Multiplicative.toAdd (qHom N be hbe n) = qF N be n := rfl

include hbe in
theorem conjCharacterFunction_conj (c x : G) (hx : x ∈ N) :
    qF N be (c * x * c⁻¹) = leftTranslationRep₅ (G ⧸ N) (ZMod r) (c : G ⧸ N) (qF N be x) := by
  have h : c * x * c⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem x hx c
  funext δ
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective δ
  rw [leftTranslationRep_apply₂, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, qF_mk_eq_conj N be hbe _ _ h,
    qF_mk_eq_conj N be hbe _ _ hx]
  congr 1; group

theorem equiv (g : G) (n : N) (h : g * (n : G) * g⁻¹ ∈ N) :
    Multiplicative.toAdd (qHom N be hbe ⟨_, h⟩) =
      leftTranslationRep₅ (G ⧸ N) (ZMod r) (g : G ⧸ N) (Multiplicative.toAdd (qHom N be hbe n)) :=
  conjCharacterFunction_conj N be hbe g n n.2

include hbe in
theorem qSingle [DecidableEq (G ⧸ N)] (x₀ : G) (hx : x₀ ∈ N)
    (hoff : ∀ ga : G, ga ∉ N → be (ga * x₀ * ga⁻¹) = 0) :
    qF N be x₀ = Pi.single 1 (be x₀) := by
  funext δ
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective δ
  rw [qF_mk_eq_conj N be hbe c x₀ hx, Pi.single_apply]
  by_cases hc : c ∈ N
  · have : (c : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff c).mpr hc
    rw [if_pos this, map_conj_eq_of_additive_on N be hbe x₀ c hx hc]
  · have : (c : G ⧸ N) ≠ 1 := fun h => hc ((QuotientGroup.eq_one_iff c).mp h)
    rw [if_neg this]
    have := hoff c⁻¹ (fun h => hc (by simpa using N.inv_mem h))
    simpa using this

end PadicSections.G.QuotientFunctionModule
