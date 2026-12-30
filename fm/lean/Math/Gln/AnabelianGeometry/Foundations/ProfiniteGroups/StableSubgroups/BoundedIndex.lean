import Mathlib

namespace PadicSections
namespace G

open Pointwise

private theorem cgStabFin_code {G : Type} [Group G] (m : ℕ) (N : Subgroup G) [N.Normal]
    (hi : N.index ≠ 0) (hm : N.index ≤ m) :
    ∃ f : G → Fin m, ∃ T : Fin m → Fin m → Fin m,
      (∀ g h, f (g * h) = T (f g) (f h)) ∧ (∀ g h h', T (f g) (f h) = T (f g) (f h') → f h = f h') ∧
      (∀ g, g ∈ N ↔ f g = f 1) := by
  have : Finite (G ⧸ N) := Nat.finite_of_card_ne_zero hi
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  have hc : Fintype.card (G ⧸ N) ≤ m := by rw [← Nat.card_eq_fintype_card]; exact hm
  let e : G ⧸ N ↪ Fin m := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hc)
  have hinv : Function.LeftInverse (Function.invFun e) e := Function.leftInverse_invFun e.injective
  refine ⟨fun g => e (g : G ⧸ N), fun a b => e (Function.invFun e a * Function.invFun e b),
    ?_, ?_, ?_⟩
  · intro g h; simp only [hinv _, QuotientGroup.mk_mul]
  · intro g h h' hh
    simp only [hinv _] at hh
    have := e.injective hh
    rw [mul_right_inj] at this
    show e (h : G ⧸ N) = e (h' : G ⧸ N)
    rw [this]
  · intro g
    constructor
    · intro hg
      show e (g : G ⧸ N) = e ((1 : G) : G ⧸ N)
      rw [(QuotientGroup.eq_one_iff g).mpr hg, QuotientGroup.mk_one]
    · intro hg
      have := e.injective hg
      exact (QuotientGroup.eq_one_iff g).mp (by simpa using this)

theorem cgStabFin_finite {G : Type} [Group G] (X : Set G) (hX : X.Finite) (m : ℕ)
    (S : Set (Subgroup G)) (hS : ∀ N ∈ S, N.Normal ∧ N.index ≠ 0 ∧ N.index ≤ m)
    (hgen : ∀ N ∈ S, ∀ N' ∈ S, Subgroup.closure X ⊔ (N ⊓ N') = ⊤) : S.Finite := by
  have : Finite X := hX.to_subtype
  have hc : ∀ N : S, ∃ f : G → Fin m, ∃ T : Fin m → Fin m → Fin m,
      (∀ g h, f (g * h) = T (f g) (f h)) ∧ (∀ g h h', T (f g) (f h) = T (f g) (f h') → f h = f h') ∧
      (∀ g, g ∈ N.1 ↔ f g = f 1) := fun N => by
    haveI := (hS N.1 N.2).1
    exact cgStabFin_code m N.1 (hS N.1 N.2).2.1 (hS N.1 N.2).2.2
  choose f T hmul hcan hmem using hc
  let code : S → (Fin m → Fin m → Fin m) × Fin m × (X → Fin m) × (X → Fin m) :=
    fun N => (T N, f N 1, fun x => f N x.1, fun x => f N x.1⁻¹)
  have hinj : Function.Injective code := by
    intro N N' hNN
    simp only [code, Prod.mk.injEq] at hNN
    obtain ⟨hT, h1, hX1, hX2⟩ := hNN
    have hcl : ∀ c ∈ Subgroup.closure X, f N c = f N' c := by
      intro c hc
      rw [← Subgroup.mem_toSubmonoid, Subgroup.closure_toSubmonoid] at hc
      induction hc using Submonoid.closure_induction with
      | mem x hx =>
        rcases hx with hx | hx
        · exact congrFun hX1 ⟨x, hx⟩
        · have := congrFun hX2 ⟨x⁻¹, hx⟩
          simpa using this
      | one => exact h1
      | mul a b _ _ ha hb => rw [hmul, hmul, ha, hb, hT]
    have hall : ∀ g, f N g = f N' g := by
      intro g
      have hg : g ∈ (↑(Subgroup.closure X ⊔ (N.1 ⊓ N'.1)) : Set G) := by
        rw [hgen N.1 N.2 N'.1 N'.2]; exact Subgroup.mem_top g
      haveI := (hS N.1 N.2).1
      haveI := (hS N'.1 N'.2).1
      rw [Subgroup.mul_normal] at hg
      obtain ⟨c, hc, n, hn, rfl⟩ := hg
      have hn1 : f N n = f N 1 := (hmem N n).mp (Subgroup.mem_inf.mp hn).1
      have hn2 : f N' n = f N' 1 := (hmem N' n).mp (Subgroup.mem_inf.mp hn).2
      rw [hmul, hmul, hn1, hn2, hcl c hc, h1, hT]
    apply Subtype.ext
    ext g
    rw [hmem N g, hmem N' g, hall g, hall 1]
  have : Finite S := Finite.of_injective code hinj
  exact Set.toFinite S

end G
end PadicSections
