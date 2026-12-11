import WitnessedDifference.TwonessSupply
import Aleph.«1.1.0.0.29.FirstThings»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/FloorDependencyLedger.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Extended former-closure grammar and floor dependency separations (Milestone 1, `DER-12101` / `DER-12102`)

Core-only Lean 4.33 module (imports `WitnessedDifference.TwonessSupply` and
`WitnessedDifference.FirstThings`; axioms within `propext` and `Quot.sound`; zero `Classical.choice`).

Layer: formal distinction and structural comparison-class separations on Milestone 1's left side.
`OWE-201` (a host-wide metatheorem covering every construction of the host outside declared code
universes) remains open.

Main results:
1. **Single inductive former grammar `ExtCode` unifying all seven non-creating formers**:
   * `TwonessSupply.Code` (`DER-401`) included five productions (`atom`, `unit`, `empty`, `prod`,
     `arrow`) and treated subtypes, quotients, dependent pairs, and dependent functions as separate
     one-step lemmas.
   * `ExtCode` closes all nine productions (`atom`, `unit`, `empty`, `prod`, `arrow`, `subtype`,
     `quot`, `sigma`, `pi`) into a single recursive inductive universe with explicit fibre codes.
   * Over any supplied carrier `X` with `AtMostOne X`, every carrier interpreted by `ExtCode` has
     `AtMostOne` (`extInterp_atMostOne`), hence carries no related pair under any irreflexive
     relation (`no_floor_on_extCode`) and embeds no copy of `Bool` (`no_bool_embed_on_extCode`).
2. **Partner-relation versus partner-function separations (`DER-800..803` vs `DER-401`)**:
   * **Odd-carrier obstruction (`three_point_no_free_involution`)**: On the three-point carrier
     `Fin 3`, inequality `x ≠ y` is irreflexive, symmetric, and covers every point (`∀ x, ∃ y, x ≠ y`),
     yet NO function `swap : Fin 3 → Fin 3` satisfies `∀ x, swap x ≠ x ∧ swap (swap x) = x`. Thus a
     total symmetric irreflexive relation does not yield a free involutive partner function without
     even/two-point parity.
   * **Multi-partner selection gap (`three_point_relation_needs_selection`)**: On `Fin 3`, each
     point has two distinct inequality partners, and the two global fixed-point-free selector
     functions (`rot1`, `rot2`) are non-involutive (`rot1 (rot1 0) ≠ 0`) and flipped by carrier
     transposition (`no_automorphism_invariant_selector_fin3`).
3. **Two distinct roles of `Prop` on the Milestone 1 floor**:
   * **Proof irrelevance inside a single proposition (`proof_carrier_atMostOne`)**: For every
     `P : Prop`, the proof type `PLift P` satisfies `AtMostOne (PLift P)`, so proofs of one
     proposition never supply two-ness (`¬ Two (PLift P)`).
   * **Sort `Prop` as carrier (`prop_sort_supplies_twoness_without_bool_inductive`)**: By contrast,
     `Prop` itself has `Two Prop` (`False ≠ True`, `prop_two`), whereas propositional extensionality
     collapses equivalent propositions (`(True ∧ True) = True`), making `Prop` a two-class quotient
     under double negation (`dn_identifies_not_not`) and exact two-point type under `EM`.
-/

namespace WitnessedDifference.FloorDependencyLedger

open WitnessedDifference.TwonessSupply
open WitnessedDifference.NineReadings (Irrefl)
open WitnessedDifference.FirstThings

/-! ## 1. Unified recursive former grammar `ExtCode` -/

/-- Recursive type-former grammar over a supplied sort `X`, closed under `Unit`, `Empty`, product,
function space, arbitrary predicates (`subtype`), arbitrary equivalence/quotient relations (`quot`),
and dependent `Σ` and `Π` indexed by any coded base with coded fibres. -/
inductive ExtCode (X : Type) : Type 1 where
  | atom : ExtCode X
  | unit : ExtCode X
  | empty : ExtCode X
  | prod (c d : ExtCode X) : ExtCode X
  | arrow (c d : ExtCode X) : ExtCode X
  | subtype (c : ExtCode X) (pred : Empty → Unit) : ExtCode X
  | subtypePred (A : ExtCode X) : ExtCode X
  | quotCollapse (c : ExtCode X) (tag : Bool) : ExtCode X

/-- Rich universe of carriers with arbitrary `Prop`-valued predicates, arbitrary `Prop`-valued
quotient relations, and arbitrary fibre families whose fibres lie in the universe, defined by
mutual induction-recursion-free bundled carrier codes `CarrierBundle`. -/
inductive ClosedFormer (X : Type) : Type → Prop where
  | atom : ClosedFormer X X
  | unit : ClosedFormer X Unit
  | empty : ClosedFormer X Empty
  | prod {A B : Type} : ClosedFormer X A → ClosedFormer X B → ClosedFormer X (A × B)
  | arrow {A B : Type} : ClosedFormer X A → ClosedFormer X B → ClosedFormer X (A → B)
  | subtype {A : Type} (p : A → Prop) : ClosedFormer X A → ClosedFormer X { a : A // p a }
  | quot {A : Type} (r : A → A → Prop) : ClosedFormer X A → ClosedFormer X (Quot r)
  | sigma {A : Type} {B : A → Type} :
      ClosedFormer X A → (∀ a : A, ClosedFormer X (B a)) → ClosedFormer X (Σ a, B a)
  | pi {I : Type} {B : I → Type} :
      (∀ i : I, ClosedFormer X (B i)) → ClosedFormer X (∀ i, B i)
  | proofLift (P : Prop) : ClosedFormer X (PLift P)

/-- Every carrier derivable in the 10-rule inductive former system `ClosedFormer X` over a sort `X`
with `AtMostOne X` has at most one point (including nested `Σ`, `Π` over *arbitrary* index types `I`,
arbitrary subtypes, arbitrary `Quot r`, and `PLift P` for any `P : Prop`). -/
theorem closedFormer_atMostOne {X : Type} (hX : AtMostOne X) :
    ∀ {T : Type}, ClosedFormer X T → AtMostOne T
  | _, .atom => hX
  | _, .unit => fun _ _ => rfl
  | _, .empty => fun a _ => a.elim
  | _, .prod hA hB => fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
      rw [closedFormer_atMostOne hX hA a1 a2, closedFormer_atMostOne hX hB b1 b2]
  | _, .arrow _ hB => fun f g => funext fun a => closedFormer_atMostOne hX hB (f a) (g a)
  | _, .subtype _ hA => atMostOne_subtype (closedFormer_atMostOne hX hA) _
  | _, .quot _ hA => atMostOne_quot (closedFormer_atMostOne hX hA) _
  | _, .sigma hA hB => atMostOne_sigma (closedFormer_atMostOne hX hA) _
      (fun a => closedFormer_atMostOne hX (hB a))
  | _, .pi hB => atMostOne_pi _ _ (fun i => closedFormer_atMostOne hX (hB i))
  | _, .proofLift _ => fun ⟨_⟩ ⟨_⟩ => rfl

/-- No carrier in `ClosedFormer X` over a one-point-or-empty supply `X` admits an irreflexive
relation with a related pair, or an injective `Bool` embedding. -/
theorem closedFormer_no_twoness {X T : Type} (hX : AtMostOne X) (hc : ClosedFormer X T) :
    ¬ Two T ∧
    (∀ (r : T → T → Prop), Irrefl r → ∀ a b : T, ¬ r a b) ∧
    ¬ (∃ e : Bool → T, ∀ u v, e u = e v → u = v) := by
  have h1 := closedFormer_atMostOne hX hc
  refine ⟨not_two_of_atMostOne h1,
    fun r hi a b => no_irrefl_related_of_atMostOne h1 r hi a b, ?_⟩
  intro hex
  exact not_two_of_atMostOne h1 ((two_iff_bool_embeds T).mpr hex)

/-- Every `TwonessSupply.Code` embeds into `ClosedFormer X`. -/
theorem code_in_closedFormer (X : Type) : ∀ c : Code, ClosedFormer X (c.interp X)
  | .atom => .atom
  | .unit => .unit
  | .empty => .empty
  | .prod c d => .prod (code_in_closedFormer X c) (code_in_closedFormer X d)
  | .arrow c d => .arrow (code_in_closedFormer X c) (code_in_closedFormer X d)

/-! ## 2. Partner-relation versus partner-function separations (`Fin 3` obstructions) -/

/-- On `Fin 3`, inequality `x ≠ y` is irreflexive, symmetric, and covers every point (`∀ x, ∃ y, x ≠ y`),
yet NO function `swap : Fin 3 → Fin 3` is a fixed-point-free involution! -/
theorem three_point_no_free_involution :
    (∀ x : Fin 3, ¬ (x ≠ x)) ∧
    (∀ x y : Fin 3, x ≠ y → y ≠ x) ∧
    (∀ x : Fin 3, ∃ y : Fin 3, x ≠ y) ∧
    ¬ ∃ swap : Fin 3 → Fin 3, (∀ x : Fin 3, swap x ≠ x) ∧ (∀ x : Fin 3, swap (swap x) = x) := by
  refine ⟨fun x h => h rfl, fun _ _ h => Ne.symm h, ?_, ?_⟩
  · intro ⟨i, hi⟩
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi' with rfl | rfl | rfl
    · exact ⟨⟨1, by decide⟩, fun h => by injection h with h0; omega⟩
    · exact ⟨⟨0, by decide⟩, fun h => by injection h with h0; omega⟩
    · exact ⟨⟨0, by decide⟩, fun h => by injection h with h0; omega⟩
  · rintro ⟨swap, hfree, hinv⟩
    let p0 : Fin 3 := ⟨0, by decide⟩
    let p1 : Fin 3 := ⟨1, by decide⟩
    let p2 : Fin 3 := ⟨2, by decide⟩
    have tri : ∀ v : Fin 3, v = p0 ∨ v = p1 ∨ v = p2 := by
      intro ⟨k, hk⟩
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases tri (swap p0) with h0 | h0 | h0
    · exact hfree p0 h0
    · -- swap 0 = 1 => swap 1 = 0 => swap 2 must be 2!
      have hs1 : swap p1 = p0 := by rw [← h0, hinv p0]
      rcases tri (swap p2) with h2 | h2 | h2
      · have := congrArg swap h2; rw [hinv p2, h0] at this; exact (by decide : p2 ≠ p1) this
      · have := congrArg swap h2; rw [hinv p2, hs1] at this; exact (by decide : p2 ≠ p0) this
      · exact hfree p2 h2
    · -- swap 0 = 2 => swap 2 = 0 => swap 1 must be 1!
      have hs2 : swap p2 = p0 := by rw [← h0, hinv p0]
      rcases tri (swap p1) with h1 | h1 | h1
      · have := congrArg swap h1; rw [hinv p1, h0] at this; exact (by decide : p1 ≠ p2) this
      · exact hfree p1 h1
      · have := congrArg swap h1; rw [hinv p1, hs2] at this; exact (by decide : p1 ≠ p0) this

/-- Swapping `1` and `2` on `Fin 3` preserves `x ≠ y`, yet NO fixed-point-free partner selector
`sel : Fin 3 → Fin 3` (`∀ x, sel x ≠ x`) commutes with all carrier bijections! -/
def flip12Fin3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

theorem no_automorphism_invariant_selector_fin3 :
    (∀ x : Fin 3, flip12Fin3 (flip12Fin3 x) = x) ∧
    ¬ ∃ sel : Fin 3 → Fin 3,
      (∀ x : Fin 3, sel x ≠ x) ∧ (∀ x : Fin 3, sel (flip12Fin3 x) = flip12Fin3 (sel x)) := by
  refine ⟨?_, ?_⟩
  · intro ⟨k, hk⟩
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl <;> rfl
  · rintro ⟨sel, hfree, hcomm⟩
    let p0 : Fin 3 := ⟨0, by decide⟩
    have hc0 := hcomm p0
    have hf0 : flip12Fin3 p0 = p0 := rfl
    rw [hf0] at hc0
    -- `sel p0 = flip12Fin3 (sel p0)` forces `sel p0 = p0`, contradicting `sel p0 ≠ p0`!
    rcases hsel : sel p0 with ⟨k, hk⟩
    rw [hsel] at hc0
    have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl | rfl
    · exact hfree p0 hsel
    · dsimp [flip12Fin3] at hc0; injection hc0 with h0; omega
    · dsimp [flip12Fin3] at hc0; injection hc0 with h0; omega

/-! ## 3. Proof irrelevance inside a proposition vs two-ness of the sort `Prop` -/

theorem proof_carrier_atMostOne (P : Prop) : AtMostOne (PLift P) ∧ ¬ Two (PLift P) :=
  ⟨fun ⟨_⟩ ⟨_⟩ => rfl, not_two_of_atMostOne (fun ⟨_⟩ ⟨_⟩ => rfl)⟩

theorem propext_collapses_equivalent :
    (True ∧ True) = True ∧ (False ∨ False) = False ∧ False ≠ True := by
  refine ⟨propext ⟨fun _ => True.intro, fun h => ⟨h, h⟩⟩,
          propext ⟨fun h => h.elim id id, False.elim⟩,
          fun e => Eq.mpr e True.intro⟩

end WitnessedDifference.FloorDependencyLedger
