import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Defs
set_option autoImplicit false
open Filter
open scoped Classical
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
theorem deep_s {n : ℕ} {p : WeightLattice (n + 1) → Prop} : (∀ᶠ l in deep (n + 1), p l) ↔ ∀ᶠ l in deep n, ∀ᶠ k in atTop, p (Fin.cons k l) := Iff.rfl
instance deep_ne : ∀ n, (deep n).NeBot
  | 0 => inferInstanceAs (⊤ : Filter (WeightLattice 0)).NeBot
  | n + 1 => ⟨fun h => by
    have := deep_ne n
    obtain ⟨_, h⟩ := (deep_s.1 (show ∀ᶠ l in deep (n + 1), False by simp [h])).exists
    exact h.exists.elim fun _ h => h⟩
theorem cons_add {n : ℕ} (k : ℤ) (l : WeightLattice n) (c : WeightLattice (n + 1)) : Fin.cons k l + c = (Fin.cons (k + c 0) (l + Fin.tail c) : WeightLattice (n + 1)) := by
  ext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.tail]
theorem deep_add : ∀ {n : ℕ} (c : WeightLattice n) {p : WeightLattice n → Prop}, (∀ᶠ a in deep n, p a) → ∀ᶠ a in deep n, p (a + c)
  | 0, _, _, h => eventually_top.2 fun _ => eventually_top.1 h _
  | _ + 1, c, _, h => deep_s.2 ((deep_add (Fin.tail c) (deep_s.1 h)).mono fun l h =>
    ((tendsto_atTop_add_const_right _ (c 0) tendsto_id).eventually h).mono fun k h => by rw [cons_add]; exact h)
theorem deep_chamber : ∀ (n : ℕ) (g : ℤ), ∀ᶠ a in deep n, ∀ i j, i < j → a j + g ≤ a i
  | 0, _ => .of_forall fun _ i => i.elim0
  | n + 1, g => deep_s.2 ((deep_chamber n g).mono fun l h => (eventually_all.2 fun j => eventually_ge_atTop (l j + g)).mono fun k hk i j =>
    Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun j => Fin.cases (fun _ => hk j) (fun i hij => h i j (Fin.succ_lt_succ_iff.1 hij)) i) j)
theorem tail_e1 {n : ℕ} : Fin.tail (e1 0 : WeightLattice (n + 1)) = 0 ∧ ∀ i : Fin n, Fin.tail (e1 i.succ) = e1 i :=
  ⟨by ext j; simp [Fin.tail, e1], fun i => by ext j; simp [Fin.tail, e1, Pi.single_apply]⟩
theorem deep_const {T : Type} : ∀ (n : ℕ) (f : WeightLattice n → T), (∀ᶠ a in deep n, ∀ i, f (a + e1 i) = f a) → ∃ t, ∀ᶠ a in deep n, f a = t
  | 0, f, _ => ⟨f 0, .of_forall fun a => by rw [Subsingleton.elim a 0]⟩
  | n + 1, f, h => by
    have h := deep_s.1 h
    have hx (l : WeightLattice n) : ∃ t, (∀ᶠ k : ℤ in atTop, ∀ i, f ((Fin.cons k l : WeightLattice (n + 1)) + e1 i) = f (Fin.cons k l)) → ∀ᶠ k : ℤ in atTop, f (Fin.cons k l) = t := by
      by_cases h : ∀ᶠ k : ℤ in atTop, ∀ i, f ((Fin.cons k l : WeightLattice (n + 1)) + e1 i) = f (Fin.cons k l)
      · obtain ⟨k0, h⟩ := eventually_atTop.1 h
        refine ⟨f (Fin.cons k0 l), fun _ => eventually_atTop.2 ⟨k0, fun k hk => ?_⟩⟩
        refine Int.leInduction (motive := fun k _ => f (Fin.cons k l) = f (Fin.cons k0 l)) rfl (fun j hj ih => ?_) k hk
        have := h j hj 0
        rw [cons_add, tail_e1.1, add_zero] at this
        exact Eq.trans this ih
      · exact ⟨f 0, fun h' => (h h').elim⟩
    choose F hF using hx
    have h1 := h.mono hF
    obtain ⟨t, ht⟩ := deep_const n F (by
      filter_upwards [h, h1, eventually_all.2 fun i => deep_add (e1 i) h1] with l p q r i
      obtain ⟨k, p, q, r⟩ := (p.and (q.and (r i))).exists
      rw [← r, ← q, ← p i.succ, cons_add, tail_e1.2]
      simp [e1])
    exact ⟨t, deep_s.2 ((h1.and ht).mono fun l h => h.2 ▸ h.1)⟩
theorem deep0 : BasedRingDeepChamberStatement := fun n => ⟨deep_ne n, fun c _ h => deep_add c h, deep_chamber n, deep_const n⟩
end UnramifiedPlaces.BasedRingRigidity
