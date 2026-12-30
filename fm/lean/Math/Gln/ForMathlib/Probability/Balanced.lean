import Gln.ForMathlib.Compatibility02.Lemmas

open Function

namespace Discrete

variable {α β γ δ : Type} {f f' : α → β}

def IsBalanced (f : α → β) : Prop := ∃ (γ : Type) (r : α → γ), Bijective fun a => (f a, r a)

theorem isBalanced_fst : IsBalanced (Prod.fst : α × β → α) := ⟨_, Prod.snd, bijective_id⟩

theorem isBalanced_snd : IsBalanced (Prod.snd : α × β → β) := ⟨_, Prod.fst, Prod.swap_bijective⟩

namespace IsBalanced

theorem of_bijective (hf : Bijective f) : IsBalanced f :=
  ⟨Unit, fun _ => (), (Equiv.prodPUnit β).symm.bijective.comp hf⟩

theorem comp {g : β → γ} : IsBalanced g → IsBalanced f → IsBalanced (g ∘ f) :=
  fun ⟨_, _, hg⟩
    ⟨_, _, hf⟩ => ⟨_, _, (Equiv.prodAssoc ..).bijective.comp ((hg.prodMap bijective_id).comp hf)⟩

theorem prodMap {g : γ → δ} : IsBalanced f → IsBalanced g → IsBalanced (Prod.map f g) :=
  fun ⟨_, _, hf⟩ ⟨_, _, hg⟩ => ⟨_, _, (Equiv.prodProdProdComm ..).bijective.comp (hf.prodMap hg)⟩

theorem piMap {σ : Type} {α β : σ → Type} {f : ∀ i, α i → β i} (hf : ∀ i, IsBalanced (f i)) :
    IsBalanced (Pi.map f) := by
  choose γ r bijective using hf
  exact ⟨_, _, (Equiv.arrowProdEquivProdArrow ..).bijective.comp (.piMap bijective)⟩

theorem surjective [Nonempty α] : IsBalanced f → Surjective f := fun ⟨_, r, hf⟩ =>
  have := Nonempty.map r ‹_›
  Prod.fst_surjective.comp hf.2

theorem card_mul (hf : IsBalanced f) (p : β → Prop) :
    Nat.card {a // p (f a)} * Nat.card β = Nat.card {b // p b} * Nat.card α := by
  obtain ⟨γ, r, bijective⟩ := hf
  let e := Equiv.ofBijective _ bijective
  have part : {a // p (f a)} ≃ {b // p b} × γ :=
    (e.subtypeEquiv fun _ => .rfl).trans Equiv.prodSubtypeFstEquivSubtypeProd
  rw [Nat.card_congr part, Nat.card_congr e, Nat.card_prod, Nat.card_prod, mul_assoc,
    mul_comm (Nat.card γ)]

theorem of_surjective_addMonoidHom [AddGroup α] [AddGroup β] (f : α →+ β) (hf : Surjective f) :
    IsBalanced f :=
  ⟨_, _, ((Equiv.sigmaFiberEquiv f).symm.trans
    (.sigmaEquivProdOfEquiv (f.fiberEquivKerOfSurjective hf))).bijective⟩

variable [Finite α] [Nonempty α]

theorem card_fibre (hf : IsBalanced f) (b : β) :
    Nat.card {a // f a = b} = Nat.card α / Nat.card β := by
  have := Finite.of_surjective f hf.surjective
  have := Nonempty.intro b
  exact Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' (by simpa using hf.card_mul (· = b))

theorem exists_perm (hf : IsBalanced f) (hf' : IsBalanced f') : ∃ e : Equiv.Perm α, f ∘ e = f' :=
  ⟨_, funext (Equiv.ofFiberEquiv_map fun b =>
    (Finite.card_eq.1 ((hf'.card_fibre b).trans (hf.card_fibre b).symm)).some)⟩

theorem of_comp {g : β → γ} (h : IsBalanced (g ∘ f)) (hf : IsBalanced f) : IsBalanced g := by
  have := Finite.of_surjective f hf.surjective
  have fibre (c) : Nat.card {b // g b = c} = Nat.card α / Nat.card γ * Nat.card β / Nat.card α :=
    Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' (by rw [← h.card_fibre c, ← hf.card_mul]; rfl)
  exact ⟨_, _, ((Equiv.sigmaFiberEquiv g).symm.trans
    (.sigmaEquivProdOfEquiv fun c => Finite.equivFinOfCardEq (fibre c))).bijective⟩

end IsBalanced

theorem isBalanced_id : IsBalanced (id : α → α) := .of_bijective bijective_id

theorem isBalanced_swap : IsBalanced (Prod.swap : α × β → β × α) :=
  .of_bijective Prod.swap_bijective

theorem isBalanced_restrict {σ τ : Type} {α : σ → Type} {i : τ → σ} (hi : Injective i) :
    IsBalanced fun (a : ∀ s, α s) t => a (i t) := by
  classical
  exact (IsBalanced.of_bijective
    (Equiv.piCongrLeft (fun s : Set.range i => α s) (.ofInjective i hi)).symm.bijective).comp
    ⟨_, _, (Equiv.piEquivPiSubtypeProd (· ∈ Set.range i) α).bijective⟩

theorem isBalanced_eval {σ : Type} {α : σ → Type} (s : σ) : IsBalanced fun a : ∀ s, α s => a s := by
  classical exact ⟨_, _, (Equiv.piSplitAt s α).bijective⟩

end Discrete
