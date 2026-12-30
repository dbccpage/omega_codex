import Gln.GaussianModel.Ramanujan.Stability.Triangle

namespace GaussianCohomology.Cut
open CategoryTheory Limits RamanujanBound ZeroObject

variable {D B : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [AddCommGroup B] {P P' : D → Prop} {μ : D → B} {E F : D}

def AddOn (P : D → Prop) (μ : D → B) : Prop := ∀ ⦃E F G⦄, IsExt E F G → P E → P G → μ F = μ E + μ G

structure ExtClosed (P : D → Prop) : Prop where
  zero {E : D} : IsZero E → P E
  ext {E F G : D} : IsExt E F G → P E → P G → P F

theorem ExtClosed.iso (c : ExtClosed P) (e : E ≅ F) (p : P E) : P F := c.ext ((IsExt.id_zero E (isZero_zero D)).iso₂ e) p (c.zero (isZero_zero D))

namespace AddOn
variable (a : AddOn P μ) (c : ExtClosed P)
include a c

theorem zero (z : IsZero E) : μ E = 0 := by simpa using a (.id_zero E z) (c.zero z) (c.zero z)

theorem iso (e : E ≅ F) (p : P E) : μ F = μ E := by
  rw [a ((IsExt.id_zero E (isZero_zero D)).iso₂ e) p (c.zero (isZero_zero D)), a.zero c (isZero_zero D), add_zero]

theorem shift_one (p : P E) (p' : P (E⟦(1 : ℤ)⟧)) : μ (E⟦(1 : ℤ)⟧) = -μ E :=
  eq_neg_of_add_eq_zero_right ((a (IsExt.id_zero E (isZero_zero D)).rot p p').symm.trans (a.zero c (isZero_zero D)))

theorem shift_succ {n : ℤ} (p : P (E⟦n⟧)) (p' : P (E⟦n + 1⟧)) : μ (E⟦n + 1⟧) = -μ (E⟦n⟧) :=
  have e := (shiftFunctorAdd D n 1).app E
  (a.iso c e p').symm.trans (a.shift_one c p (c.iso e p'))

theorem step [IsTriangulated D] (c' : ExtClosed P') (le : ∀ {E}, P E → P' E) (res : ∀ E, P' E → ∃ F L, IsExt F L E ∧ P F ∧ P L)
    (ker : ∀ {F L E}, IsExt F L E → P' F → P L → P' E → P F) : ∃ ν : D → B, AddOn P' ν ∧ ∀ E, P E → ν E = μ E := by
  choose! F L t f l using res
  have key {F' L' E} (t' : IsExt F' L' E) (f' : P F') (l' : P L') (e : P' E) : μ (L E) - μ (F E) = μ L' - μ F' := by
    obtain ⟨_, g, t'⟩ := t'
    obtain ⟨_, h, t⟩ := (t E e).rot
    obtain ⟨W, _, w⟩ := IsTri.cocone (g ≫ h)
    obtain ⟨_, _, o, -⟩ := t'.octahedral_cocone t w
    rw [sub_eq_sub_iff_add_eq_add, add_comm, ← a o.isExt f' (l E e), a w.isExt.of_rot (f E e) l', add_comm]
  refine ⟨fun E => μ (L E) - μ (F E), fun A E C s p p' => ?_, fun E p => ?_⟩
  · have e := c'.ext s p p'
    obtain ⟨_, h, s⟩ := s
    obtain ⟨_, g, t⟩ := t E e
    obtain ⟨W, _, w⟩ := IsTri.cocone (g ≫ h)
    obtain ⟨_, _, o, -⟩ := t.octahedral_cocone s w
    have q := ker w.isExt (c'.ext o.isExt (le (f E e)) p) (l E e) p'
    simp only [key o.isExt (f E e) q p, key w.isExt q (l E e) p']; abel
  · simp only [key (.zero_id (isZero_zero D) E) (c.zero (isZero_zero D)) p (le p), a.zero c (isZero_zero D), sub_zero]

theorem shifts (h : ∀ E, P' E → ∃ m : ℕ, ∀ n ≥ m, P (E⟦(n : ℤ)⟧)) (s : ∀ E, P E → ∀ n : ℕ, P (E⟦(n : ℤ)⟧)) :
    ∃ ν : D → B, AddOn P' ν ∧ ∀ E, P E → ν E = μ E := by
  have const E m (h : ∀ n ≥ m, P (E⟦((n : ℕ) : ℤ)⟧)) n (l : m ≤ n) : (-1 : ℤ) ^ n • μ (E⟦(n : ℤ)⟧) = (-1 : ℤ) ^ m • μ (E⟦(m : ℤ)⟧) := by
    induction n, l using Nat.le_induction with
    | base => rfl
    | succ n l ih => rw [← ih, Nat.cast_succ, a.shift_succ c (h n l) (h (n + 1) (by omega))]; simp [pow_succ]
  have (E : D) : ∃ v : B, ∀ m : ℕ, (∀ n ≥ m, P (E⟦((n : ℕ) : ℤ)⟧)) → v = (-1 : ℤ) ^ m • μ (E⟦(m : ℤ)⟧) := by
    by_cases e : ∃ m : ℕ, ∀ n ≥ m, P (E⟦((n : ℕ) : ℤ)⟧)
    · obtain ⟨m, e⟩ := e
      exact ⟨_, fun n e' => (const E m e (m + n) (by omega)).symm.trans (const E n e' _ (by omega))⟩
    · exact ⟨0, fun m z => (e ⟨m, z⟩).elim⟩
  choose ν v using this
  refine ⟨ν, fun E F G t e g => ?_, fun E p => ?_⟩
  · obtain ⟨m, e⟩ := h E e
    obtain ⟨n, g⟩ := h G g
    rw [v E (m + n) fun _ _ => e _ (by omega), v G (m + n) fun _ _ => g _ (by omega),
      v F (m + n) fun _ _ => c.ext (t.shift _) (e _ (by omega)) (g _ (by omega)), a (t.shift _) (e _ (by omega)) (g _ (by omega)), smul_add]
  · rw [v E 0 fun n _ => s E p n, pow_zero, one_smul]
    exact a.iso c ((shiftFunctorZero D ℤ).app E).symm p

end AddOn

theorem AddOn.union {P : ℕ → D → Prop} (a : AddOn (P 0) μ) (c : ∀ m, ExtClosed (P m)) (le : Monotone P)
    (step : ∀ m (μ : D → B), AddOn (P m) μ → ∃ ν : D → B, AddOn (P (m + 1)) ν ∧ ∀ E, P m E → ν E = μ E) :
    ∃ ν : D → B, AddOn (fun E => ∃ m, P m E) ν ∧ ∀ E, P 0 E → ν E = μ E := by
  choose! next add eq using step
  let ν (m : ℕ) : D → B := m.rec μ next
  have add m : AddOn (P m) (ν m) := by induction m with | zero => exact a | succ m ih => exact add m _ ih
  have const {m E} (p : P m E) n (l : m ≤ n) : ν n E = ν m E := by
    induction n, l using Nat.le_induction with
    | base => rfl
    | succ n l ih => exact (eq n _ (add n) E (le l E p)).trans ih
  have (E : D) : ∃ v, ∀ m, P m E → v = ν m E := by
    by_cases e : ∃ m, P m E
    · exact e.elim fun m e => ⟨_, fun n e' => (const e (m + n) (by omega)).symm.trans (const e' _ (by omega))⟩
    · exact ⟨0, fun m z => (e ⟨m, z⟩).elim⟩
  choose v h using this
  refine ⟨v, fun E F G t ⟨m, e⟩ ⟨n, g⟩ => ?_, (h · 0)⟩
  replace e := le (m.le_add_right n) E e
  replace g := le (n.le_add_left m) G g
  rw [h E _ e, h G _ g, h F _ ((c _).ext t e g), add _ t e g]

end GaussianCohomology.Cut
