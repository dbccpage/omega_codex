import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.ProductDecomposition
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open B
section
variable {Q R : Type} [Group Q] [CommRing R] (G : ℕ → Ideal R)
def differencesGainSteps : ℕ → ℕ → (Q → R) → Prop
  | 0, k, u => ∀ y, u y ∈ G k
  | n + 1, k, u => (∀ y, u y ∈ G k) ∧ ∀ x, differencesGainSteps n (k + 1) (IteratedDifference₂ [x] u)
variable {G}
theorem mem_of_differencesGainSteps {n k} {u : Q → R} (h : differencesGainSteps G n k u) (y) : u y ∈ G k := by
  cases n
  exacts [h y, h.1 y]
theorem differencesGainSteps_of_succ : ∀ {n k} {u : Q → R}, differencesGainSteps G (n + 1) k u → differencesGainSteps G n k u
  | 0, _, _, h => h.1
  | _ + 1, _, _, h => ⟨h.1, fun x => differencesGainSteps_of_succ (h.2 x)⟩
theorem differencesGainSteps_of_le (an : Antitone G) : ∀ {n k} {u : Q → R}, differencesGainSteps G n (k + 1) u → differencesGainSteps G n k u
  | 0, k, _, h => fun y => an k.le_succ (h y)
  | _ + 1, k, _, h => ⟨fun y => an k.le_succ (h.1 y), fun x => differencesGainSteps_of_le an (h.2 x)⟩
theorem differencesGainSteps_add : ∀ {n k} {u v : Q → R}, differencesGainSteps G n k u → differencesGainSteps G n k v → differencesGainSteps G n k (u + v)
  | 0, _, _, _, h, g => fun y => add_mem (h y) (g y)
  | _ + 1, _, _, _, h, g => ⟨fun y => add_mem (h.1 y) (g.1 y), fun x => by rw [iteratedDifference_add₄]; exact differencesGainSteps_add (h.2 x) (g.2 x)⟩
theorem differencesGainSteps_zero : ∀ {n k}, differencesGainSteps G n k (0 : Q → R)
  | 0, _ => fun _ => zero_mem _
  | _ + 1, _ => ⟨fun _ => zero_mem _, fun x => by rw [iteratedDifference_zero₅]; exact differencesGainSteps_zero⟩
theorem differencesGainSteps_mul (an : Antitone G) (mu : ∀ a b, G a * G b ≤ G (a + b)) : ∀ {n k j} {u v : Q → R}, differencesGainSteps G n k u → differencesGainSteps G n j v → differencesGainSteps G n (k + j) (u * v)
  | 0, _, _, _, _, h, g => fun y => mu _ _ (Ideal.mul_mem_mul (h y) (g y))
  | n + 1, k, j, u, v, h, g => ⟨fun y => mu _ _ (Ideal.mul_mem_mul (h.1 y) (g.1 y)), fun x => by
    rw [show IteratedDifference₂ [x] (u * v) = IteratedDifference₂ [x] u * (IteratedDifference₂ [x] v + v) + u * IteratedDifference₂ [x] v from funext fun y => by simp only [IteratedDifference₂, Pi.mul_apply, Pi.add_apply]; ring]
    refine differencesGainSteps_add ?_ (differencesGainSteps_mul (j := j + 1) an mu (differencesGainSteps_of_succ h) (g.2 x))
    rw [add_right_comm]
    exact differencesGainSteps_mul an mu (h.2 x) (differencesGainSteps_add (differencesGainSteps_of_le an (g.2 x)) (differencesGainSteps_of_succ g))⟩
theorem iteratedDifference_mem_of_differencesGainSteps (l : List Q) : ∀ {k} {u : Q → R}, differencesGainSteps G l.length k u → ∀ y, IteratedDifference₂ l u y ∈ G (k + l.length) := by
  induction l using List.reverseRecOn with
  | nil => exact fun h => h
  | append_singleton l x ih =>
    intro k u h
    rw [List.length_append, List.length_singleton] at h ⊢
    rw [dl_append, ← add_assoc, add_right_comm]
    exact ih (h.2 x)
end
section
variable {Q A : Type} [Group Q] [AddCommGroup A]
def differenceDegreeBelow (c : ℕ) (f : Q → A) : Prop := ∀ l : List Q, l.length = c → IteratedDifference₂ l f = 0
theorem differenceDegreeBelow_iteratedDifference_singleton {c} {f : Q → A} (h : differenceDegreeBelow (c + 1) f) (x) : differenceDegreeBelow c (IteratedDifference₂ [x] f) := fun l e => by
  rw [← dl_append]; exact h _ (by simp [e])
theorem differenceDegreeBelow_mono {c c'} {f : Q → A} (h : differenceDegreeBelow c f) (e : c ≤ c') : differenceDegreeBelow c' f := fun l e' => by
  rw [← l.take_append_drop (c' - c), dl_append, h _ (by simp; omega), iteratedDifference_zero₅]
theorem iteratedDifference_addMonoidHom_comp₂ {B : Type} [AddCommGroup B] (H : A →+ B) (l : List Q) (f : Q → A) : IteratedDifference₂ l (H ∘ f) = H ∘ IteratedDifference₂ l f := by
  induction l with
  | nil => rfl
  | cons x l ih => funext y; simp [IteratedDifference₂, ih]
variable {R : Type} [CommRing R] {G : ℕ → Ideal R}
theorem differencesGainSteps_comp_ofAdd (an : Antitone G) (mu : ∀ a b, G a * G b ≤ G (a + b)) (g0 : G 0 = ⊤) (E : Multiplicative A →* R) (c : ℕ) (hE : ∀ a, E a - 1 ∈ G c) :
    ∀ n j k, j + k = c → ∀ f : Q → A, differenceDegreeBelow j f → differencesGainSteps G n k (fun y => E (.ofAdd (f y)) - 1) ∧ differencesGainSteps G n 0 (fun y => E (.ofAdd (f y)))
  | 0, _, _, e, _, _ => ⟨fun _ => an (by omega) (hE _), fun _ => g0 ▸ trivial⟩
  | n + 1, j, k, e, f, h => by
    have : ∀ x, differencesGainSteps G n (k + 1) (IteratedDifference₂ [x] fun y => E (.ofAdd (f y))) := fun x => by
      cases j with
      | zero =>
        obtain rfl : f = 0 := h [] rfl
        convert differencesGainSteps_zero
        funext y
        simp [IteratedDifference₂]
      | succ j =>
        convert differencesGainSteps_mul an mu (differencesGainSteps_comp_ofAdd an mu g0 E c hE n j (k + 1) (by omega) _ (differenceDegreeBelow_iteratedDifference_singleton h x)).1 (differencesGainSteps_comp_ofAdd an mu g0 E c hE n (j + 1) k e f h).2
        funext y
        simp [IteratedDifference₂, sub_mul, ← map_mul]
    refine ⟨⟨fun _ => an (by omega) (hE _), fun x => ?_⟩, fun _ => g0 ▸ trivial, fun x => ?_⟩
    · convert this x using 1
      funext y
      simp [IteratedDifference₂]
    · have := this x
      clear e
      induction k with
      | zero => exact this
      | succ k ih => exact ih (fun x => differencesGainSteps_of_le an (by apply_assumption)) (differencesGainSteps_of_le an this)
end
theorem span_image_pow_eq_bot_of_pow_eq_zero {R ι : Type} [CommRing R] (t : ι → R) (q : ℕ) (h : ∀ i, t i ^ q = 0) (s : Finset ι) : Ideal.span (t '' s) ^ (s.card * q + 1) = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Finset.card_insert_of_notMem hi, show (s.card + 1) * q + 1 = q + (s.card * q + 1) by ring, eq_bot_iff]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans ?_
    rw [ih, Ideal.span_singleton_pow, h]
    simp
theorem differenceDegreeBelow_of_factorsThrough {Q : Type} [Group Q] (p : ℕ) [Fact p.Prime] (m n c : ℕ) (φ : Q → Fin n → ZMod (p ^ m)) (d : differenceDegreeBelow c φ) (f : Q → ZMod p) (h : f.FactorsThrough φ) :
    differenceDegreeBelow ((c + 1) * (n * p ^ m + 1)) f := fun l e => by
  let R := MonoidAlgebra (ZMod p) (Multiplicative (Fin n → ZMod (p ^ m)))
  let E : _ →* R := MonoidAlgebra.of _ _
  have : CharP R p := charP_of_injective_algebraMap (algebraMap (ZMod p) R).injective p
  let t : Fin n → R := fun i => E (.ofAdd (Pi.single i 1)) - 1
  let J := Ideal.span (t '' (Finset.univ : Finset (Fin n)))
  have J0 : J ^ (n * p ^ m + 1) = ⊥ := by
    have := span_image_pow_eq_bot_of_pow_eq_zero t (p ^ m) (fun i => by
      rw [sub_pow_char_pow, ← map_pow, ← ofAdd_nsmul, ← Pi.single_nsmul, nsmul_one, ZMod.natCast_self, Pi.single_zero, ofAdd_zero, map_one, one_pow, sub_self]) .univ
    rwa [Finset.card_fin] at this
  have ad : ∀ a b, E a - 1 ∈ J → E b - 1 ∈ J → E (a * b) - 1 ∈ J := fun a b u v => by
    rw [show E (a * b) - 1 = E b * (E a - 1) + (E b - 1) by rw [map_mul]; ring]
    exact add_mem (J.mul_mem_left _ u) v
  have hE : ∀ a, E (.ofAdd a) - 1 ∈ J := fun a => by
    induction a using Pi.single_induction with
    | zero => simp
    | add a b u v => exact ad _ _ u v
    | single i a =>
      obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, Pi.single_add]
        exact ad _ _ ih (Ideal.subset_span ⟨i, by simp, rfl⟩)
  have := iteratedDifference_mem_of_differencesGainSteps l (differencesGainSteps_comp_ofAdd (G := fun a => J ^ ((a + c) / (c + 1))) (fun a b u => Ideal.pow_le_pow_right (Nat.div_le_div_right (by omega)))
    (fun a b => by
      rw [← pow_add]
      refine Ideal.pow_le_pow_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul c.succ_pos).2 ?_))
      have := Nat.lt_mul_div_succ (a + c) c.succ_pos
      have := Nat.lt_mul_div_succ (b + c) c.succ_pos
      simp only [Nat.succ_eq_add_one] at *
      nlinarith)
    (by simp [Nat.div_eq_of_lt]) E c (fun a => Ideal.pow_le_pow_right (n := 1) (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul c.succ_pos).2 (by omega))) (by rw [pow_one]; exact hE a))
    l.length c 0 rfl φ d).2
  simp only [e, zero_add, Nat.mul_add_div c.succ_pos, Nat.div_eq_of_lt c.lt_succ_self, add_zero, J0, Ideal.mem_bot] at this
  let H : R →ₗ[ZMod p] ZMod p := (MonoidAlgebra.basis _ _).constr (ZMod p) fun a => Function.extend φ f 0 a.toAdd
  have w : f = H.toAddMonoidHom ∘ fun y => E (.ofAdd (φ y)) := funext fun y =>
    (h.extend_apply 0 y).symm.trans 
      ((MonoidAlgebra.basis _ (ZMod p)).constr_basis (ZMod p) (fun a => Function.extend φ f 0 (Multiplicative.toAdd a)) (Multiplicative.ofAdd (φ y))).symm
  rw [w, iteratedDifference_addMonoidHom_comp₂]
  funext y
  simp [this y]
end ProPGrothendieck.SurfaceGroupOuterActions.C
