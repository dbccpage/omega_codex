import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Exact
open Module

variable {V E A : Type} [Field A] (ends : E × Bool → V)

def IsLevel (ψ : V → ℚ) (e : E) : Prop := ψ (ends (e, false)) = ψ (ends (e, true))

def Connects (T : Set E) : Prop := ∀ ψ, (∀ e ∈ T, IsLevel ends ψ e) → ∀ v w, ψ v = ψ w

def IsForest (T : Set E) : Prop := ∀ e ∈ T, ∃ ψ, ∀ e' ∈ T, IsLevel ends ψ e' ↔ e' ≠ e

def IsBridge (e : E) : Prop := ∃ ψ, ∀ e', IsLevel ends ψ e' ↔ e' ≠ e

def HasNoLeaf (r : E → A) : Prop := ∀ b, r b.1 ≠ 0 → ∃ b' ≠ b, ends b' = ends b ∧ r b'.1 ≠ 0

theorem isForest_bridges : IsForest ends {e | IsBridge ends e} :=
  fun _ ⟨ψ, h⟩ => ⟨ψ, fun e' _ => h e'⟩

variable {ends} {T : Set E}

theorem Connects.erase (h : Connects ends T) {e : E}
    (he : ¬ ∃ ψ, ∀ e' ∈ T, IsLevel ends ψ e' ↔ e' ≠ e) : Connects ends (T \ {e}) := by
  refine fun ψ hψ => h ψ fun e₁ h₁ => by_contra fun hn => he ⟨ψ, fun e' h' => ?_⟩
  obtain rfl : e₁ = e := by_contra fun hne => hn (hψ _ ⟨h₁, hne⟩)
  exact ⟨fun hl hne => hn (hne ▸ hl), fun hne => hψ _ ⟨h', hne⟩⟩

variable [Finite E]

theorem Connects.exists_tree (h : Connects ends T) :
    ∃ T' ⊆ T, Connects ends T' ∧ IsForest ends T' := by
  obtain ⟨T', hle, hT'⟩ := exists_minimal_le_of_wellFoundedLT (Connects ends) T h
  exact ⟨T', hle, hT'.1, fun e he => by_contra fun hn =>
    (hT'.2 (hT'.1.erase hn) (fun _ h => h.1) he).2 rfl⟩

theorem finrank_functions (A X : Type) [Field A] [Finite X] : finrank A (X → A) = Nat.card X := by
  have := Fintype.ofFinite X
  simp

variable [Finite V]

theorem Connects.card_le (h : Connects ends T) : Nat.card V ≤ T.ncard + 1 := by
  obtain _ | ⟨⟨v⟩⟩ := isEmpty_or_nonempty V
  · simp
  let d (s : Bool) := LinearMap.funLeft ℚ ℚ fun e : T => ends (e, s)
  have : Function.Injective ((d false - d true).prod (LinearMap.proj v)) :=
    (injective_iff_map_eq_zero _).2 fun ψ hψ => funext fun w =>
      (h ψ (fun e he => sub_eq_zero.1 (congrFun (congrArg Prod.fst hψ) ⟨e, he⟩)) w v).trans
        (congrArg Prod.snd hψ)
  simpa [finrank_functions] using LinearMap.finrank_le_finrank_of_injective this

theorem IsForest.ncard_lt (h : IsForest ends T) {Z : Set V} (hZ : Z.Nonempty)
    (hT : ∀ e ∈ T, ∀ s, ends (e, s) ∈ Z) : T.ncard < Z.ncard := by
  classical
  let d (s : Bool) := LinearMap.funLeft ℚ ℚ fun e : T => (⟨_, hT e e.2 s⟩ : Z)
  have hr : LinearMap.range (d false - d true) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun ℚ T).span_eq, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    obtain ⟨ψ, hψ⟩ := h e e.2
    have hne : ψ (ends (e, false)) - ψ (ends (e, true)) ≠ 0 :=
      fun h0 => (hψ e e.2).1 (sub_eq_zero.1 h0) rfl
    refine ⟨fun z => ψ z / (ψ (ends (e, false)) - ψ (ends (e, true))), funext fun e' => ?_⟩
    obtain rfl | he := eq_or_ne e' e
    · simp [d, ← sub_div, hne]
    · have : ψ _ = ψ _ := (hψ e' e'.2).2 (Subtype.coe_injective.ne he)
      simp [d, he, this]
  have := hZ.to_subtype
  have hk : finrank ℚ (LinearMap.ker (d false - d true)) ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero, ← Ne, Submodule.ne_bot_iff]
    exact ⟨1, funext fun _ => sub_self (1 : ℚ), one_ne_zero⟩
  have := (d false - d true).finrank_range_add_finrank_ker
  rw [hr, finrank_top, finrank_functions, finrank_functions, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq] at this
  omega

theorem IsForest.exists_leaf (h : IsForest ends T) {Z : Set V} {X : Set E} {b₀ : E × Bool}
    (hZ : ∀ e ≠ b₀.1, ends (e, false) ∈ Z ↔ ends (e, true) ∈ Z) (h₀ : ends b₀ ∈ Z) (hX : b₀.1 ∈ X)
    (hT : ∀ b, ends b ∈ Z → b.1 ∈ X → b.1 ∈ T) :
    ∃ b, ends b ∈ Z ∧ b.1 ∈ X ∧ ∀ b' ≠ b, ends b' = ends b → b'.1 ∉ X := by
  classical
  have := Fintype.ofFinite E
  by_contra! hn
  let F : Finset (E × Bool) := {b | ends b ∈ Z ∧ b.1 ∈ X}
  let T' : Finset E := {e | ∀ s, (e, s) ∈ F}
  have hF b : b ∈ F ↔ ends b ∈ Z ∧ b.1 ∈ X := by simp [F]
  have hT' e : e ∈ T' ↔ ∀ s, (e, s) ∈ F := Finset.mem_filter_univ e
  have hsub e (he : e ∈ T') : e ∈ T := ((hF _).1 ((hT' e).1 he true)).elim (hT (e, true))
  have h₁ : T'.card < (F.image ends).card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
    exact IsForest.ncard_lt (ends := ends)
      (fun e he => (h e (hsub e he)).imp fun ψ hψ e' he' => hψ e' (hsub e' he'))
      ⟨_, Finset.mem_image_of_mem _ ((hF b₀).2 ⟨h₀, hX⟩)⟩
      fun e he s => Finset.mem_image_of_mem _ ((hT' e).1 he s)
  have h₂ : 2 * (F.image ends).card ≤ F.card := Finset.mul_card_image_le_card _ _ fun v hv => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨b', hne, he, hx⟩ := ((hF b).1 hb).elim (hn b)
    exact Finset.one_lt_card.2 ⟨b', by simp [hF, he, hx, ((hF b).1 hb).1], b, by simp [hb], hne⟩
  have h₃ : F.erase b₀ ⊆ T' ×ˢ Finset.univ := by
    obtain ⟨e₀, s₀⟩ := b₀
    rintro ⟨e, s⟩
    have := hZ e
    simp only [Finset.mem_erase, Finset.mem_product, hT', hF, Bool.forall_bool, Finset.mem_univ]
    clear * - this h₀
    cases s <;> cases s₀ <;> grind
  have := Finset.pred_card_le_card_erase.trans (Finset.card_le_card h₃)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at this
  omega

theorem HasNoLeaf.eq_zero {r : E → A} (hr : HasNoLeaf ends r) (h : IsForest ends T) (Z : Set V)
    (b₀ : E × Bool) (hZ : ∀ e ≠ b₀.1, ends (e, false) ∈ Z ↔ ends (e, true) ∈ Z) (h₀ : ends b₀ ∈ Z)
    (hT : ∀ b, ends b ∈ Z → b.1 ∉ T → r b.1 = 0) : r b₀.1 = 0 := by
  by_contra hne
  obtain ⟨b, -, hb, hleaf⟩ := h.exists_leaf (X := {e | r e ≠ 0}) hZ h₀ hne
    fun b hb hx => by_contra fun hn => hx (hT b hb hn)
  obtain ⟨b', h₁, h₂, h₃⟩ := hr b hb
  exact hleaf b' h₁ h₂ h₃

variable {R : Submodule A (E → A)} (hR : ∀ r ∈ R, HasNoLeaf ends r)
include hR

theorem IsForest.injective (h : IsForest ends T) :
    Function.Injective (LinearMap.funLeft A A ((↑) : ↥Tᶜ → E) ∘ₗ R.subtype) :=
  (injective_iff_map_eq_zero _).2 fun r hr => Subtype.ext <| funext fun e =>
    (hR r r.2).eq_zero h Set.univ (e, true) (by simp) trivial fun b _ hb => congrFun hr ⟨b.1, hb⟩

theorem finrank_le_of_hasNoLeaf (hc : Connects ends Set.univ) :
    finrank A R + Nat.card V ≤ Nat.card E + 1 := by
  obtain ⟨T, -, hT, hf⟩ := hc.exists_tree
  have h₁ := LinearMap.finrank_le_finrank_of_injective (hf.injective hR)
  rw [finrank_functions, Nat.card_coe_set_eq] at h₁
  have := hT.card_le
  have := T.ncard_add_ncard_compl
  omega

theorem exists_eq_off_tree (hd : Nat.card E + 1 ≤ finrank A R + Nat.card V) (hT : Connects ends T)
    (hf : IsForest ends T) (a : E → A) : ∃ r ∈ R, ∀ e ∉ T, r e = a e := by
  have hi := hf.injective hR
  obtain ⟨r, hr⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((LinearMap.finrank_le_finrank_of_injective hi).antisymm (by
      rw [finrank_functions, Nat.card_coe_set_eq]
      have := hT.card_le
      have := T.ncard_add_ncard_compl
      omega))).1 hi fun e => a e
  exact ⟨r, r.2, fun e he => congrFun hr ⟨e, he⟩⟩

theorem isBridge_iff_of_hasNoLeaf (hc : Connects ends Set.univ)
    (hd : Nat.card E + 1 ≤ finrank A R + Nat.card V) (e : E) :
    IsBridge ends e ↔ ∀ r ∈ R, r e = 0 := by
  classical
  refine ⟨fun ⟨ψ, hψ⟩ r hr => ?_, fun h => by_contra fun hn => ?_⟩
  · obtain ⟨T, -, hT, hf⟩ := hc.exists_tree
    have hne : ψ (ends (e, false)) ≠ ψ (ends (e, true)) := fun h => (hψ e).1 h rfl
    have he : e ∈ T := by_contra fun hn =>
      hne (hT ψ (fun e' h' => (hψ e').2 (ne_of_mem_of_not_mem h' hn)) _ _)
    have side s r (hr : r ∈ R) (h : ∀ e' ∉ T, ψ (ends (e', false)) = ψ (ends (e, s)) → r e' = 0) :
        r e = 0 := by
      refine (hR r hr).eq_zero hf {v | ψ v = ψ (ends (e, s))} (e, s)
        (fun e' h' => Eq.congr_left ((hψ e').2 h')) rfl ?_
      rintro ⟨e', _ | _⟩ hb hn
      exacts [h e' hn hb, h e' hn (Eq.trans ((hψ e').2 (ne_of_mem_of_not_mem he hn).symm) hb)]
    obtain ⟨r', hr', h'⟩ := exists_eq_off_tree hR hd hT hf
      fun e' => if ψ (ends (e', false)) = ψ (ends (e, false)) then 0 else r e'
    have h₁ := side false r' hr' fun e' hn h => by simp [h' e' hn, h]
    simpa [h₁] using side true _ (R.sub_mem hr hr') fun e' hn h => by simp [h' e' hn, h, hne.symm]
  · obtain ⟨T, hle, hT, hf⟩ :=
      (hc.erase (e := e) fun ⟨ψ, h⟩ => hn ⟨ψ, fun e' => h e' trivial⟩).exists_tree
    obtain ⟨r, hr, h₁⟩ := exists_eq_off_tree hR hd hT hf 1
    exact one_ne_zero ((h₁ e fun he => (hle he).2 rfl).symm.trans (h r hr))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Exact
