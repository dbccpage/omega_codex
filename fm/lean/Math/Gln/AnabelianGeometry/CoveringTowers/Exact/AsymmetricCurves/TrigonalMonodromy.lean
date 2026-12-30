import Gln.AnabelianGeometry.CoveringTowers.Exact.AsymmetricCurves.TripleCover

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Curve

open Function Topology Matrix AnabelianReciprocity.Forms.HyperbolicCurveLGroup Wreath
open Tower.Example (IsHomologyMod HasVanishingCycles)

variable {p g m n : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {Δ : Subgroup E}

variable (p n) in
def basisLabels (i : ℕ) : Multiplicative (Fin n → ZMod p) := .ofAdd fun j => if j.1 + 1 = i then 1 else 0

@[simp] theorem basisLabels_zero : basisLabels p n 0 = 1 := rfl

@[simp] theorem basisLabels_succ (j : Fin n) : basisLabels p n (j + 1) = .ofAdd (Pi.single j 1) :=
  congrArg Multiplicative.ofAdd (funext fun _ => by simp [Pi.single_apply, Fin.val_inj])

theorem FillsCuspsOfCover.exists_homology [T2Space E] {q : tripleCover (2 * g + 1) →ₜ* Δ} (H : FillsCuspsOfCover q) :
    ∃ h : Δ →ₜ* _, IsHomologyMod h ∧ ∀ y, h (q y) = monodromy (basisLabels p (2 * g)) y := by
  obtain ⟨h, hh⟩ := H.exists_hom (exists_prod_reflection (basisLabels p (2 * g)) g)
  refine ⟨h, ⟨fun v => ?_, fun f => H.surjective.forall.2 fun y hy => ?_⟩, hh⟩
  · have : v = ∏ j, Multiplicative.ofAdd (Pi.single j 1) ^ (v.toAdd j).val := Multiplicative.toAdd.injective <|
      funext fun k => by simp [Pi.single_apply, -ZMod.natCast_val, ZMod.natCast_zmod_val]
    exact this ▸ h.toMonoidHom.range.prod_mem fun j _ =>
      pow_mem (MonoidHom.mem_range.2 ⟨q (pair j.succ 0), (hh _).trans (by simp [monodromy_pair])⟩) _
  · obtain ⟨a, ha⟩ := H.exists_labels f
    rw [ha, monodromy_eq_map (a := basisLabels p (2 * g))
      (.mk' (fun v => .ofAdd ((fun j : Fin _ => (a (j + 1) / a 0).toAdd) ⬝ᵥ v.toAdd)) (by simp)) (a 0)
      (Fin.cases (by simp) (by simp)), ← hh, hy, map_one]

variable [Δ.Normal]

def ActsAsPush (q : tripleCover m →ₜ* Δ) (A : Type) [Group A] [Finite A] (w : List ℕ) (e : E) : Prop :=
  ∀ ⦃f : Δ → A⦄ ⦃a a'⦄, (∀ y, f (q y) = monodromy a y) → Transforms w a a' →
    ∀ y, f (MulAut.conjNormal e (q y)) = monodromy a' y

theorem hasVanishingCycles [T2Space E] {q : tripleCover (2 * g + 1) →ₜ* Δ} (H : FillsCuspsOfCover q)
    (twists : ∀ j : Fin (2 * g), ∃ e,
      ActsAsPush q (Multiplicative (Fin (2 * g) → ZMod p)) [0, j + 1, 0, j + 1] e) :
    HasVanishingCycles p (2 * g) Δ := by
  obtain ⟨h, homology, hh⟩ := H.exists_homology (p := p)
  refine ⟨h, homology, fun j => (twists j).imp fun e he => ?_⟩
  let b (i : Fin (2 * g)) : ZMod p := if i = j then 0 else if i < j then -1 else 1
  refine ⟨b, fun i => by unfold b; split_ifs <;> simp [*], H.surjective.forall.2 fun y => ?_⟩
  rw [he hh (transforms_pair _ j.1.add_one_pos), hh]
  refine congrArg Multiplicative.toAdd <| monodromy_eq_map (a := basisLabels p (2 * g))
    (.mk' (fun v => v * .ofAdd (Pi.single j (b ⬝ᵥ v.toAdd))) fun _ _ => by simp [Pi.single_add, mul_mul_mul_comm])
    _ (fun i => congrArg (· * _) ?_) y
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    simp [b, Fin.val_inj]
    split_ifs <;> simp [Pi.single_neg]

instance instFiniteFiniteHeisenberg : Finite (FiniteHeisenberg p) := .of_equiv _ (FiniteHeisenberg.entries p).symm

def boundingLabels {A : Type} [Group A] (x y : A) (i : ℕ) : A := [1, y, y, x, 1, x * y, x * y].getD i 1

theorem prod_boundingLabels {A : Type} [Group A] (x y : A) (hg : 3 ≤ g) :
    ((List.range (2 * g + 1)).map fun i => reflection 2 (boundingLabels x y i)).prod = reflection 2 x⁻¹ := by
  induction g, hg using Nat.le_induction with
  | base => ext i <;> fin_cases i <;> simp [List.range_succ, boundingLabels, Equiv.swap_apply_def]
  | succ g hg ih =>
    have (i) (h : 7 ≤ i) : boundingLabels x y i = 1 := List.getD_eq_default _ _ h
    rw [show 2 * (g + 1) = 2 * g + 1 + 1 from rfl, List.prod_range_succ, List.prod_range_succ, ih,
      this _ (by omega), this _ (by omega), mul_assoc, reflection_mul_self_eq_one, mul_one]

theorem hasJohnsonElement_of_boundingPair [T2Space E] (hg : 3 ≤ g) {q : tripleCover (2 * g + 1) →ₜ* Δ} (H : FillsCuspsOfCover q)
    (twists : ∀ w ∈ [[1, 2, 3, 4, 1, 2, 3, 4], [0, 1, 2, 3, 4, 1, 2, 3, 4, 0, 0]], ∃ e,
      ActsAsPush q (Multiplicative (Fin (2 * g) → ZMod p)) w e ∧ ActsAsPush q (FiniteHeisenberg p) w e) :
    HasJohnsonElement p Δ := by
  obtain ⟨⟨e, he⟩, e', he'⟩ := And.intro (twists _ (.head _)) (twists _ (.tail _ (.head _)))
  have quotient (x : Δ) : MulAut.conjNormal (e' * e⁻¹) (MulAut.conjNormal e x) = MulAut.conjNormal e' x := by simp
  refine ⟨e' * e⁻¹, fun s => ((MulAut.conjNormal e).surjective.comp H.surjective).forall.2 fun y => ?_, ?_⟩
  · obtain ⟨h, homology, hh⟩ := H.exists_homology (p := p)
    obtain ⟨l, r, upper⟩ := transforms_upper (basisLabels p (2 * g))
    obtain ⟨l', r', lower⟩ := transforms_lower (basisLabels p (2 * g))
    rw [Function.comp_apply, quotient, ← div_eq_one, ← map_div]
    refine homology.universal s _ ?_
    rw [map_div, div_eq_one, he.1 hh upper, he'.1 hh lower]
    refine monodromy_eq_map (.id _) (l' * r' / l / r) (fun i => Multiplicative.toAdd.injective ?_) y
    split_ifs <;> simp only [MonoidHom.id_apply, toAdd_mul, toAdd_div, toAdd_inv] <;> abel
  · let _ : TopologicalSpace (FiniteHeisenberg p) := ⊥
    have : DiscreteTopology (FiniteHeisenberg p) := ⟨rfl⟩
    obtain ⟨x, y, hxy⟩ : ∃ x y : FiniteHeisenberg p, y * x ≠ x * y :=
      ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, by simp [FiniteHeisenberg.ext_iff]⟩
    obtain ⟨f, hf⟩ := H.exists_hom ⟨_, prod_boundingLabels x y hg⟩
    obtain ⟨l, r, upper⟩ := transforms_upper (boundingLabels x y)
    obtain ⟨l', r', lower⟩ := transforms_lower (boundingLabels x y)
    refine ⟨f, MulAut.conjNormal e (q (pair ⟨1, by omega⟩ ⟨5, by omega⟩)),
      (isOpen_discrete {1}).preimage f.continuous, ?_, ?_⟩
    · rw [MonoidHom.coe_coe, he.2 hf upper, monodromy_pair, mul_inv_eq_one]
      simp [boundingLabels]
    · rw [MonoidHom.coe_coe, quotient, he'.2 hf lower, monodromy_pair, Ne, mul_inv_eq_one]
      simpa [boundingLabels] using hxy

theorem trigonal_vanishingCycles_and_johnsonElement : TrigonalVanishingCyclesAndJohnsonElement := fun p g _ hg => by
  let A := Multiplicative (Fin (2 * g) → ZMod p)
  refine ⟨tripleCover _, isOpen_tripleCover, mem_tripleCover_of_conj, _,
    (eventually_foxColouring_wordPush A).and (eventually_foxColouring_wordPush (FiniteHeisenberg p)), fun E _ _ _ Δ _ q H near => ?_⟩
  have key {w} {a : ℕ → A} (h : Transforms w 1 a) (hw : ∀ j ∈ w, j < 2 * g + 1) :
      ∃ e, ActsAsPush q A w e ∧ ActsAsPush q (FiniteHeisenberg p) w e := by
    obtain ⟨β, ⟨h₁, h₂⟩, realises⟩ := near _ (wordPush_mem w)
    specialize h₁ w
    specialize h₂ w
    rw [mul_inv_cancel_left] at h₁ h₂
    have keeps (y) : β y ∈ tripleCover _ ↔ y ∈ tripleCover _ := by
      rw [mem_tripleCover, ← perm_foxColouring (1 : ℕ → A), h₁ _ _ hw h, perm_foxColouring, mem_tripleCover]
    obtain ⟨e, he⟩ := realises keeps
    refine ⟨e, ?_, ?_⟩ <;> intro f a a' hf h y <;> rw [← he y ⟨_, (keeps _).2 y.2⟩ rfl, hf]
    exacts [congr($(h₁ a a' hw h y).label 1), congr($(h₂ a a' hw h y).label 1)]
  obtain ⟨_, _, upper⟩ := transforms_upper (1 : ℕ → A)
  obtain ⟨_, _, lower⟩ := transforms_lower (1 : ℕ → A)
  exact ⟨hasVanishingCycles H fun j => (key (transforms_pair 1 j.1.add_one_pos) (by simp)).imp fun _ => And.left,
    hasJohnsonElement_of_boundingPair hg H <| List.forall_mem_cons.2
      ⟨key upper (by simp; omega), List.forall_mem_singleton.2 (key lower (by simp; omega))⟩⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Curve
