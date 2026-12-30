import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.SurfaceType
open Layers.Cusps

variable {g n : ℕ}

theorem surfaceWord_eq_prod {Q : Type} [CommGroup Q] (a b : Fin g → Q) (c : Fin n → Q) :
    surfaceWord a b c = ∏ i, c i := by
  simp [surfaceWord, List.prod_ofFn]

theorem card_characters {G : Type} [Group G] [TopologicalSpace G] {a b : Fin g → G} {c : Fin n → G}
    (h : IsSurfacePresentation a b c) (p : (Fin n → ℤˣ) → Prop) :
    Nat.card {f : G →* ℤˣ // IsLocallyConstant f ∧ p (f ∘ c)} =
      2 ^ (g + g) * Nat.card {z : Fin n → ℤˣ // ∏ i, z i = 1 ∧ p z} := by
  have hw (f : G →* ℤˣ) : surfaceWord (f ∘ a) (f ∘ b) (f ∘ c) = 1 := by
    rw [← map_surfaceWord, h.1, map_one]
  let e (f : {f : G →* ℤˣ // IsLocallyConstant f ∧ p (f ∘ c)}) :
      (Fin g → ℤˣ) × (Fin g → ℤˣ) × {z : Fin n → ℤˣ // ∏ i, z i = 1 ∧ p z} :=
    (f.1 ∘ a, f.1 ∘ b, ⟨f.1 ∘ c, (surfaceWord_eq_prod _ _ _).symm.trans (hw f), f.2.2⟩)
  rw [Nat.card_eq_of_bijective e ⟨fun f f' hf => ?_, fun ⟨x, y, z, hz, hp⟩ => ?_⟩]
  · rw [Nat.card_prod, Nat.card_prod]
    simp [pow_add, mul_assoc]
  · exact Subtype.ext ((h.2 _ _ _ _ (hw f')).unique
      ⟨f.2.1, congrArg (·.1) hf, congrArg (·.2.1) hf, congrArg (·.2.2.1) hf⟩ ⟨f'.2.1, rfl, rfl, rfl⟩)
  · obtain ⟨f, hf, rfl, rfl, rfl⟩ := (h.2 _ x y z ((surfaceWord_eq_prod _ _ _).trans hz)).exists
    exact ⟨⟨f, hf, hp⟩, rfl⟩

variable {K : Type} [Field K] {X : Extension K}

theorem card_of_punctured (h : X.HasType g (n + 1)) :
    Nat.card {f : X.Δ →* ℤˣ // IsLocallyConstant f} = 2 ^ (g + g + n) := by
  obtain ⟨a, b, c, h, -⟩ := h
  have := card_characters h fun _ => True
  simp only [and_true] at this
  let e : {z : Fin (n + 1) → ℤˣ // ∏ i, z i = 1} ≃ (Fin n → ℤˣ) :=
    { toFun z := Fin.tail z.1
      invFun z := ⟨Fin.cons (∏ i, z i)⁻¹ z, by rw [Fin.prod_cons, inv_mul_cancel]⟩
      left_inv z := Subtype.ext <| funext <| Fin.cases
        (inv_eq_of_mul_eq_one_left ((Fin.prod_univ_succ _).symm.trans z.2)) fun _ => rfl
      right_inv _ := rfl }
  rw [this, Nat.card_congr e]
  simp [pow_add]

theorem card_unramified (h : X.HasType g n) : Nat.card {f : X.Δ →* ℤˣ //
    IsLocallyConstant f ∧ ∀ x : X.Δ, x.1 ∈ X.cuspidal → f x = 1} = 2 ^ (g + g) := by
  obtain ⟨a, b, c, h, hc⟩ := h
  have hcard := card_characters h (· = 1)
  have : Unique {z : Fin n → ℤˣ // ∏ i, z i = 1 ∧ z = 1} :=
    ⟨⟨1, by simp, rfl⟩, fun z => Subtype.ext z.2.2⟩
  rw [Nat.card_unique (α := {z : Fin n → ℤˣ // _}), mul_one] at hcard
  refine (Nat.card_congr (.subtypeEquivRight fun f => and_congr_right fun hf => ?_)).trans hcard
  rw [Extension.cuspidal, hc]
  refine ⟨fun h => funext fun i => h _ ⟨_, ⟨i, 1, rfl⟩, by simpa using mem_closure_zpowers _⟩, ?_⟩
  rintro h x ⟨_, ⟨i, d, rfl⟩, hx⟩
  obtain ⟨y, hy, e⟩ := closure_zpowers_le (H := f.ker.map X.Δ.subtype)
    (X.isClosed_Δ.isClosedMap_subtype_val _ (hf.isClosed_fiber 1))
    ⟨d * c i * d⁻¹, f.normal_ker.conj_mem _ (congrFun h i) d, rfl⟩ hx
  exact Subtype.ext e ▸ hy

theorem cuspGroups_nonempty_iff (h : X.HasType g n) : X.cuspGroups.Nonempty ↔ 0 < n := by
  obtain ⟨a, b, c, -, hc⟩ := h
  rw [hc]
  exact ⟨fun ⟨_, i, _⟩ => i.pos, fun h => ⟨_, ⟨0, h⟩, 1, rfl⟩⟩

end Complements.SurfaceType

open Complements.SurfaceType in
theorem Extension.HasType.unique {K : Type} [Field K] {X : Extension K} {g n g' n' : ℕ}
    (h : X.HasType g n) (h' : X.HasType g' n') : g = g' ∧ n = n' := by
  have hg := Nat.pow_right_injective le_rfl ((card_unramified h).symm.trans (card_unramified h'))
  have hn := (cuspGroups_nonempty_iff h).symm.trans (cuspGroups_nonempty_iff h')
  match n, n' with
  | 0, _ | _, 0 => omega
  | _ + 1, _ + 1 =>
    have := Nat.pow_right_injective le_rfl ((card_of_punctured h).symm.trans (card_of_punctured h'))
    omega

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
