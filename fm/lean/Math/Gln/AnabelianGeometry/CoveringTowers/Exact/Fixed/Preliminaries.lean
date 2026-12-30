import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Fixed

variable {p : ℕ} [Fact p.Prime]

section Snake

variable {X H : Type*} [AddCommGroup X] [AddCommGroup H]

def HasFiniteCoinvariants (f : H → H) : Prop := ∃ F : Set H, F.Finite ∧ ∀ s, ∃ t, s - (f t - t) ∈ F

theorem infinite_image_fixed (π : X →+ H) (f : X →+ X) {A : Set H} (hA : A.Infinite) {F : Set X}
    (hF : F.Finite) (h : ∀ s ∈ A, ∃ x, π x = s ∧ f x - x ∈ F) : (π '' {x | f x = x}).Infinite := by
  refine fun hfin => hA ((hfin.image2 (fun s y => s + π (Function.invFun (fun x => f x - x) y)) hF).subset ?_)
  intro s hs
  obtain ⟨x, rfl, hx⟩ := h s hs
  refine ⟨_, ⟨x - Function.invFun (fun x => f x - x) (f x - x), ?_, rfl⟩, _, hx, by simp⟩
  exact (map_sub f _ _).trans
    (sub_eq_sub_iff_sub_eq_sub.1 (Function.invFun_eq (f := fun x => f x - x) ⟨x, rfl⟩).symm)

end Snake

variable {Δ : Type} [Group Δ]

def regular : Representation (ZMod p) Δ (Δ → ZMod p) where
  toFun d := LinearMap.funLeft _ _ (d⁻¹ * ·)
  map_one' := LinearMap.ext fun _ => funext fun _ => by simp
  map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => by simp [mul_assoc]

@[simp]
theorem regular_apply (d : Δ) (v : Δ → ZMod p) (x : Δ) : regular d v x = v (d⁻¹ * x) := rfl

structure IsTrivialQuotient (A : Submodule (ZMod p) (Δ → ZMod p))
    (l : Module.Dual (ZMod p) (Δ → ZMod p)) : Prop where
  stable : ∀ d, ∀ v ∈ A, regular d v ∈ A
  invariant : ∀ d, ∀ v ∈ A, l (regular d v) = l v
  exists_eq_one : ∃ v ∈ A, l v = 1

variable {A : Submodule (ZMod p) (Δ → ZMod p)}

theorem IsTrivialQuotient.stable_ker {l : Module.Dual (ZMod p) (Δ → ZMod p)} (h : IsTrivialQuotient A l)
    (d : Δ) : ∀ v ∈ A ⊓ LinearMap.ker l, regular d v ∈ A ⊓ LinearMap.ker l :=
  fun v hv => ⟨h.stable d v hv.1, (h.invariant d v hv.1).trans hv.2⟩

variable [Finite Δ]

theorem exists_isTrivialQuotient (hΔ : IsPGroup p Δ) (hA : ∀ d, ∀ v ∈ A, regular d v ∈ A) (h : A ≠ ⊥) :
    ∃ l, IsTrivialQuotient A l := by
  let r := (regular.subrepresentation A hA).dual
  let _ : MulAction Δ (Module.Dual (ZMod p) A) := .compHom _ r
  have : Finite (Module.Dual (ZMod p) A) := DFunLike.finite _
  have := Submodule.nontrivial_iff_ne_bot.2 h
  obtain ⟨f, hf, hne⟩ := hΔ.exists_fixed_point_of_prime_dvd_card_of_fixed_point (Module.Dual (ZMod p) A)
    (by rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
        exact dvd_pow_self _ Module.finrank_pos.ne') (a := 0) fun d => map_zero (r d)
  obtain ⟨v, hv⟩ := LinearMap.surjective hne.symm 1
  obtain ⟨l, rfl⟩ := LinearMap.exists_extend f
  exact ⟨l, hA, fun d v hv => inv_inv d ▸ LinearMap.congr_fun (hf d⁻¹) ⟨v, hv⟩, v, v.2, hv⟩

theorem regular_induction (hΔ : IsPGroup p Δ) {P : Submodule (ZMod p) (Δ → ZMod p) → Prop} (bot : P ⊥)
    (step : ∀ A l, IsTrivialQuotient A l → P (A ⊓ LinearMap.ker l) → P A)
    (hA : ∀ d, ∀ v ∈ A, regular d v ∈ A) : P A := by
  induction A using WellFoundedLT.induction with | _ A ih
  obtain rfl | h := eq_or_ne A ⊥
  · exact bot
  obtain ⟨l, hl⟩ := exists_isTrivialQuotient hΔ hA h
  obtain ⟨v, hv, h1⟩ := hl.exists_eq_one
  exact step A l hl (ih _ (inf_lt_left.2 fun h => one_ne_zero (h1.symm.trans (h hv))) hl.stable_ker)

end MainClauses.AnabelianReciprocity.Tower.Exact.Fixed
