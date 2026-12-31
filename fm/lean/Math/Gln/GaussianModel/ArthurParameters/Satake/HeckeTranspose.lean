import Gln.GaussianModel.ArthurParameters.Satake.Defs
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.LatticeCount

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
variable {ι F F' : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι} [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F'] {q : ℕ} {g : ι → ℂˣ}

inductive Rises : List ι → C.Weyl → Prop
  | nil : Rises [] 1
  | step {l w} (i) : (w • C.simple i).Pos → Rises l w → Rises (l ++ [i]) (w * C.s i)

theorem fin_step (w : C.Weyl) (i) : fin (w * C.s i) = fin w * Node.refl (.inl i : C.Node) ∧ ((fin w • Node.aff (.inl i : C.Node)).Pos ↔ (w • C.simple i).Pos) :=
  ⟨by ext1 <;> simp [fin, Node.aff], by simp [fin, Node.aff, AffRoot.Pos]⟩

theorem rises (w : C.Weyl) : Rises (reduced w) w := by
  obtain ⟨e, len⟩ : ((reduced w).map C.s).prod = w ∧ (reduced w).length = (fin w).length := Classical.epsilon_spec (p := fun l : List ι => (l.map C.s).prod = w ∧ l.length = (fin w).length) <| by
    induction w using Weyl.pos_induction with
    | one => exact ⟨[], by simp⟩
    | step w i p ih => obtain ⟨l, e, k⟩ := ih; exact ⟨l ++ [i], by simp [e], by rw [(fin_step w i).1, AffWeyl.length_up ((fin_step w i).2.2 p)]; simpa⟩
  have key (l : List ι) : (fin (l.map C.s).prod).length < l.length ∨ (fin (l.map C.s).prod).length = l.length ∧ Rises l (l.map C.s).prod := by
    induction l using List.reverseRecOn with
    | nil => simpa using .nil
    | append_singleton l i ih =>
      simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, List.length_append, List.length_singleton, (fin_step ..).1]
      by_cases p : (fin (l.map C.s).prod • Node.aff (.inl i : C.Node)).Pos
      exacts [by rw [AffWeyl.length_up p]; exact ih.imp (by omega) (.imp (by omega) (.step i ((fin_step ..).2.1 p))), .inl (by have := AffWeyl.length_down p; omega)]
  simpa [e, len] using key (reduced w)

theorem keeps_around {B : C.Node → Module.End ℂ F} {B' : C.Node → Module.End ℂ F'} (R : F → F' → Prop) (sub : ∀ a a' b b', R a a' → R b b' → R (a - b) (a' - b'))
    (step : ∀ s a a', R a a' → R (B s a) (B' s a')) {f f'} (h : R f f') (u : List C.Node) : R (around B ((u.map B).prod f)) (around B' ((u.map B').prod f')) := by
  have h : R ((u.map B).prod f) ((u.map B').prod f') := by induction u; exacts [h, step _ _ _ ‹_›]
  generalize (u.map B).prod f = f at h; generalize (u.map B').prod f' = f' at h
  have zero : R 0 0 := by simpa using sub _ _ _ _ h h
  simp only [around, LinearMap.sum_apply]
  have key (l : List ι) : R ((l.map fun i => B (.inl i) - 1).prod f) ((l.map fun i => B' (.inl i) - 1).prod f') := by induction l; exacts [h, sub _ _ _ _ (step _ _ _ ‹_›) ‹_›]
  exact Finset.sum_hom_rel zero fun w _ _ r => by simpa using sub _ _ _ _ (key (reduced w)) (sub _ _ _ _ zero r)

def depth (y : C.AffWeyl) : ℤ := -∑ α ∈ positive C, ((y⁻¹ • (⟨α, 0⟩ : C.AffRoot)).level + if (y⁻¹ • (⟨α, 0⟩ : C.AffRoot)).root.Pos then 1 else 0)

theorem depth_up {y : C.AffWeyl} {s : C.Node} (p : (y • s.aff).root.Pos) : depth (y * s.refl) = depth y + 1 := by
  have key (a : C.AffRoot) (ne : a.root ≠ -s.aff.root) : (s.refl • a).level + (if (s.refl • a).root.Pos then 1 else 0) =
      a.level + (if a.root.Pos then 1 else 0) - if a.root = s.aff.root then 1 else 0 := by
    by_cases e : a.root = s.aff.root
    · rw [AffRoot.refl_level]; obtain i | θ := s <;> simp [e, Node.aff]; simp [θ.2.pos]; ring
    have up (k) := s.smul_pos ⟨a.root, k⟩; have down (k) := s.smul_pos (-⟨a.root, k⟩)
    simp only [AffRoot.smul_neg, AffRoot.neg_pos] at down
    have up := (up (if a.root.Pos then 0 else 1) · fun z => e (congrArg AffRoot.root z :))
    have down := (down (if a.root.Pos then -1 else 0) · fun z => ne (neg_eq_iff_eq_neg.1 (congrArg AffRoot.root z)))
    simp only [AffRoot.Pos, AffRoot.refl_level, AffRoot.smul_root] at up down ⊢; grind
  simp only [depth, _root_.mul_inv_rev, AffRoot.refl_inv, mul_smul]
  rw [Finset.sum_congr rfl fun α m => key _ fun e => by simp [positive, show α = _ from inv_smul_eq_iff.1 e, show (y.lin • s.aff.root).Pos from p] at m]
  simp [inv_smul_eq_iff, positive, show (y.lin • s.aff.root).Pos from p, -Finset.sum_boole]; ring

theorem depth_eq (y : C.AffWeyl) : depth y = depth (fin y.lin) + 2 * ∑ i, y.shift i := by
  have : ∑ α ∈ positive C, α.wt ⬝ᵥ y.shift = 2 * ∑ i, y.shift i := by rw [← sum_dotProduct, positive, C.sum_pos_roots, Finset.mul_sum]; rfl
  simp [depth, fin, Finset.sum_add_distrib, this, -Finset.sum_boole]

theorem periodic_apply (s : C.Node) (φ y) : periodic q s φ y = if (y • s.aff).root.Pos then φ y + q * φ (y * s.refl) else q * φ y + φ (y * s.refl) := by
  simp only [periodic, LinearMap.pi_apply]; split_ifs <;> rfl

theorem around_periodic (ne : (q : ℂ) ≠ 0) (φ : C.AffWeyl → ℂ) :
    (q : ℂ) ^ depth (1 : C.AffWeyl) * around (periodic q) φ 1 = ∑ w : C.Weyl, (q : ℂ) ^ depth (fin w) * φ (fin w) := by
  rw [around, LinearMap.sum_apply, Finset.sum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun w m => ?_
  have h := rises w; clear m; generalize reduced w = l at h
  induction h generalizing φ with
  | nil => simp
  | @step l w i p _ ih =>
    have p : (fin w • Node.aff (.inl i : C.Node)).root.Pos := p
    rw [(fin_step ..).1, depth_up p, List.map_append, List.prod_append, Module.End.mul_apply, ih]; simp [periodic_apply, p, zpow_add_one₀ ne, mul_assoc, -AffRoot.smul_root]

theorem around_reverse (ne : (q : ℂ) ≠ 0) (u : List C.Node) : around (periodic q) ((u.map (periodic q)).prod (shiftCharacter q g)) (1 : C.AffWeyl) =
    around (periodic q) ((u.reverse.map (periodic q)).prod (shiftCharacter q g⁻¹)) (1 : C.AffWeyl) := by
  let P (g) (φ : C.AffWeyl → ℂ) := ∀ ν y, φ (⟨ν, 1⟩ * y) = shiftCharacter q g (⟨ν, 1⟩ : C.AffWeyl) * φ y
  have base (g) : P g (shiftCharacter q g) := fun ν y => by simp [shiftCharacter, ← Finset.prod_mul_distrib, zpow_add₀ (div_ne_zero (g _).ne_zero ne)]
  have step {g φ} (s) (h : P g φ) : P g (periodic q s φ) := fun ν y => by simp [periodic_apply, mul_assoc, h ν]; split_ifs <;> ring
  have symm {φ ψ} (s : C.Node) (p : P g φ) (r : P g⁻¹ ψ) : around (periodic q) (periodic q s φ * ψ) 1 = around (periodic q) (φ * periodic q s ψ) 1 := by
    refine mul_left_cancel₀ (zpow_ne_zero (depth (1 : C.AffWeyl)) ne) ?_
    rw [around_periodic ne, around_periodic ne, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← self_eq_neg, ← Finset.sum_neg_distrib]
    have inv {φ ψ} (p : P g φ) (r : P g⁻¹ ψ) (y : C.AffWeyl) : (q : ℂ) ^ depth (fin y.lin) * (φ * ψ) (fin y.lin) = (q : ℂ) ^ depth y * (φ y * ψ y) := by
      have e : ⟨y.shift, 1⟩ * fin y.lin = y := by ext1 <;> simp [fin]
      have : (q : ℂ) ^ (2 * ∑ i, y.shift i) * (shiftCharacter q g (⟨y.shift, 1⟩ : C.AffWeyl) * shiftCharacter q g⁻¹ (⟨y.shift, 1⟩ : C.AffWeyl)) = 1 := by
        simp only [shiftCharacter]; induction (Finset.univ : Finset ι) using Finset.induction with
        | empty => simp
        | insert i S no ih => rw [← ih]; simp [no, mul_add, two_mul, zpow_add₀ ne, div_zpow]; field_simp
      rw [depth_eq y, zpow_add₀ ne, show φ y = _ from e ▸ p y.shift (fin y.lin), show ψ y = _ from e ▸ r y.shift (fin y.lin), Pi.mul_apply]
      linear_combination -(q : ℂ) ^ depth (fin y.lin) * (φ (fin y.lin) * ψ (fin y.lin)) * this
    refine Fintype.sum_equiv (.mulRight s.refl.lin) _ _ fun w => ?_
    rw [show Equiv.mulRight s.refl.lin w = (fin w * s.refl).lin from rfl, inv (step s p) r, inv p (step s r)]; generalize fin w = y
    have flip : ((y * s.refl) • s.aff).root.Pos ↔ ¬(y • s.aff).root.Pos := by simp [mul_smul]
    by_cases h : (y • s.aff).root.Pos
    · simp [periodic_apply, flip, h, depth_up h, zpow_add_one₀ ne, mul_assoc, -AffRoot.smul_root]; ring
    · have := depth_up (flip.2 h); rw [mul_assoc, AffRoot.refl_mul_self, mul_one] at this
      simp [periodic_apply, flip, h, this, zpow_add_one₀ ne, mul_assoc, -AffRoot.smul_root]; ring
  have key (ψ) (r : P g⁻¹ ψ) : around (periodic q) ((u.map (periodic q)).prod (shiftCharacter q g) * ψ) 1 = around (periodic q) (shiftCharacter q g * (u.reverse.map (periodic q)).prod ψ) 1 := by
    have all (u : List C.Node) : P g ((u.map (periodic q)).prod (shiftCharacter q g)) := by induction u; exacts [base g, step _ ‹_›]
    induction u generalizing ψ with
    | nil => rfl
    | cons s u ih => simpa using (symm s (all u) r).trans (ih _ (step s r))
  have := congr((q : ℂ) ^ depth (1 : C.AffWeyl) * $(key _ (base _)))
  refine mul_left_cancel₀ (zpow_ne_zero (depth (1 : C.AffWeyl)) ne) ?_
  simpa only [around_periodic ne, Pi.mul_apply, show ∀ g (w : C.Weyl), shiftCharacter q g (fin w) = 1 by simp [shiftCharacter, fin], mul_one, one_mul] using this

theorem IsForm.adjoint {B : C.Node → Module.End ℂ F} {f} (h : IsForm q g B f) (pos : 0 < q) (I : F → F →ₗ[ℂ] ℂ) (conj : ∀ a b, star (I a b) = I b a) (one : I f f = 1)
    (symm : ∀ s a b, I a (B s b) = I (B s a) b) : IsForm q (star g)⁻¹ B f := ⟨h.fixed, fun u => by
  have left (a) : I f (around B a) = (∑ w : C.Weyl, (q : ℂ) ^ (reduced w).length) * I f a := by
    rw [around, LinearMap.sum_apply, map_sum, Finset.sum_mul]; congr! 1 with w
    have k (i : ι) (a : F) : I f (B (.inl i) a) = (1 + q) * I f a := by rw [symm, ← conj, h.fixed, ← conj a f]; simp
    clear symm; induction reduced w <;> simp [*]; ring
  have rev (a b) : I a ((u.map B).prod b) = I ((u.reverse.map B).prod a) b := by induction u generalizing a <;> simp [*]
  have val (u) := congr(I f $(h.eigen u)); simp only [left, map_smul, one, smul_eq_mul, mul_one] at val
  rw [h.eigen, around_reverse (g := (star g)⁻¹) (by simpa using pos.ne'), inv_inv, ← keeps_around (B := periodic q) (B' := periodic q) (f := shiftCharacter q g) (fun a b : C.AffWeyl → ℂ => ∀ y, star (a y) = b y)
    (fun _ _ _ _ p r y => by simp [← p, ← r]) (fun s a b p y => by simp [periodic_apply, ← p, apply_ite (starRingEnd ℂ)]) (f' := shiftCharacter q (star g)) (by simp [shiftCharacter]) u.reverse 1,
    ← val, ← val, star_mul', conj, rev]; simp⟩

end ArthurParameters.Satake
