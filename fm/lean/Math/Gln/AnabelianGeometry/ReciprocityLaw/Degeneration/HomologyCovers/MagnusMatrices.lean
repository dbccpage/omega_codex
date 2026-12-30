import Gln.AnabelianGeometry.ReciprocityLaw.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.MagnusChains

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Magnus

variable {k : Type} [Field k] {d g m n : ℕ} {f f' : ℕ → k}
  {M N : Matrix (Fin (d + 1)) (Fin (d + 1)) k}

def HasSymbol (n : ℕ) (f : ℕ → k) (M : Matrix (Fin (d + 1)) (Fin (d + 1)) k) : Prop :=
  ∀ i j : Fin (d + 1), (j.1 < i + n → M i j = 0) ∧ (j.1 = i + n → M i j = f i)

namespace HasSymbol

theorem congr (h : HasSymbol n f M) (hn : n = m) (hf : ∀ j, f j = f' j) (hM : M = N) :
    HasSymbol m f' N := hn ▸ funext hf ▸ hM ▸ h

theorem zero : HasSymbol (k := k) (d := d) n 0 0 := fun _ _ => by simp

theorem one : HasSymbol (k := k) (d := d) 0 1 1 := fun i j =>
  ⟨fun _ => Matrix.one_apply_ne (by omega), fun h => by simp [Matrix.one_apply, Fin.ext_iff, h]⟩

theorem add (h : HasSymbol n f M) (h' : HasSymbol n f' N) : HasSymbol n (f + f') (M + N) :=
  fun i j => ⟨fun e => by simp [(h i j).1 e, (h' i j).1 e],
    fun e => by simp [(h i j).2 e, (h' i j).2 e]⟩

theorem sub (h : HasSymbol n f M) (h' : HasSymbol n f' N) : HasSymbol n (f - f') (M - N) :=
  fun i j => ⟨fun e => by simp [(h i j).1 e, (h' i j).1 e],
    fun e => by simp [(h i j).2 e, (h' i j).2 e]⟩

theorem mul (h : HasSymbol m f M) (h' : HasSymbol n f' N) :
    HasSymbol (m + n) (fun i => f i * f' (i + m)) (M * N) := by
  intro i j
  have key (s : Fin (d + 1)) (e : s.1 < i + m ∨ j.1 < s + n) : M i s * N s j = 0 :=
    mul_eq_zero.2 (e.imp (h i s).1 (h' s j).1)
  rw [Matrix.mul_apply]
  refine ⟨fun e => Finset.sum_eq_zero fun s _ => key s (by omega), fun e => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin (d + 1), s.1 = i + m := ⟨⟨i + m, by omega⟩, rfl⟩
  rw [Fintype.sum_eq_single s fun t _ => key t (by omega), (h i s).2 hs, (h' s j).2 (by omega), hs]

theorem pow (h : HasSymbol 1 f M) (n : ℕ) :
    HasSymbol n (fun i => ∏ j ∈ Finset.range n, f (i + j)) (M ^ n) := by
  induction n with
  | zero => exact one
  | succ n ih => simpa only [Finset.prod_range_succ, pow_succ] using ih.mul h

theorem of_lt (h : HasSymbol n f M) (hmn : m < n) : HasSymbol m 0 M := fun i j =>
  ⟨fun _ => (h i j).1 (by omega), fun _ => (h i j).1 (by omega)⟩

theorem exists_succ (h : HasSymbol n 0 M) : ∃ f, HasSymbol (n + 1) f M :=
  ⟨fun i => M (.ofNat _ i) (.ofNat _ (i + (n + 1))), fun i j =>
    ⟨fun e => (Nat.lt_succ_iff_lt_or_eq.1 e).elim (h i j).1 (h i j).2, fun e => by simp [← e]⟩⟩

theorem eq_zero (h : HasSymbol n f M) (hn : d < n) : M = 0 :=
  Matrix.ext fun i j => (h i j).1 (by omega)

theorem isUnit (h : HasSymbol 0 1 M) : IsUnit M := by
  simp [M.isUnit_iff_isUnit_det, M.det_of_isUpperTriangular fun i j => (h i j).1,
    fun i => (h i i).2 rfl]

end HasSymbol

variable [Finite k]

variable (k d) in
def unitriangular : Subgroup (GL (Fin (d + 1)) k) :=
  let T : Submonoid (GL (Fin (d + 1)) k) :=
    { carrier := {U | HasSymbol 0 1 U.1}
      one_mem' := HasSymbol.one
      mul_mem' := fun h h' => (HasSymbol.mul h h').congr rfl (by simp) rfl }
  { T with inv_mem' := fun {U} h =>
      Submonoid.powers_le.2 h (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers U))) }

theorem hasSymbol_coe (U : unitriangular k d) : HasSymbol 0 1 U.1.1 := U.2

def Differ (n : ℕ) (f : ℕ → k) (U V : unitriangular k d) : Prop := HasSymbol n f (U.1.1 - V.1.1)

variable {U V U' V' W : unitriangular k d}

theorem exists_differ (hn : 0 < n) (f : ℕ → k) (V : unitriangular k d) : ∃ U, Differ n f U V := by
  obtain ⟨M, h⟩ : ∃ M, HasSymbol (d := d) n f M :=
    ⟨.of fun i j => if j.1 = i + n then f i else 0,
      fun i j => ⟨fun e => by simp [e.ne], fun e => by simp [e]⟩⟩
  have hU : HasSymbol 0 1 (M + V.1.1) := by simpa using (h.of_lt hn).add (hasSymbol_coe V)
  exact ⟨⟨hU.isUnit.unit, hU⟩, by simpa [Differ] using h⟩

theorem exists_superdiagonal (U : unitriangular k d) : ∃ f, Differ 1 f U 1 :=
  HasSymbol.exists_succ (by simpa using (hasSymbol_coe U).sub .one)

namespace Differ

theorem refl (U : unitriangular k d) : Differ n 0 U U := by simpa [Differ] using .zero

theorem trans (h : Differ n f U V) (h' : Differ n f' V W) : Differ n (f + f') U W := by
  simpa [Differ] using h.add h'

theorem mul (h : Differ n f U' U) (h' : Differ n f' V' V) : Differ n (f + f') (U' * V') (U * V) :=
  ((HasSymbol.mul h (hasSymbol_coe V')).add
    (((hasSymbol_coe U).mul h').congr (zero_add n) (fun _ => rfl) rfl)).congr rfl (by simp)
    (by simp [sub_mul, mul_sub])

theorem inv (h : Differ n f U V) : Differ n (-f) U⁻¹ V⁻¹ := by
  simpa [Differ, mul_assoc] using HasSymbol.zero.sub (((refl U⁻¹).mul h).mul (refl V⁻¹))

theorem prod {f : Fin g → ℕ → k} {U V : Fin g → unitriangular k d}
    (h : ∀ i, Differ n (f i) (U i) (V i)) :
    Differ n (∑ i, f i) (List.ofFn U).prod (List.ofFn V).prod := by
  induction g with
  | zero => simpa using refl 1
  | succ g ih => simpa [Fin.sum_univ_succ] using (h 0).mul (ih fun i => h i.succ)

theorem commutator {u v u' v' : ℕ → k} (hU : Differ 1 u U 1) (hV : Differ 1 v V 1)
    (hU' : Differ 1 u' U' 1) (hV' : Differ 1 v' V' 1) (h : Differ n f U' U) (h' : Differ n f' V' V) :
    Differ (n + 1)
      (fun j => (f j * v' (j + n) - f' j * u' (j + n)) + (u j * f' (j + 1) - v j * f (j + 1)))
      (U' * V' * U'⁻¹ * V'⁻¹) (U * V * U⁻¹ * V⁻¹) := by
  have key (U V : unitriangular k d) :
      (U * V * U⁻¹ * V⁻¹).1.1 = 1 + (U.1.1 * V.1.1 - V.1.1 * U.1.1) * (V * U)⁻¹.1.1 := by
    simp [sub_mul, mul_assoc, -Matrix.coe_units_inv]
  have left := (HasSymbol.mul h hV').sub (.mul h' hU')
  have right := (HasSymbol.mul hU h').sub (.mul hV h)
  have error := ((HasSymbol.mul hU hV).sub (.mul hV hU)).mul (h'.mul h).inv
  rw [add_comm 1 n] at right
  refine (((left.add right).mul (hasSymbol_coe (V' * U')⁻¹)).add (error.of_lt (by omega))).congr rfl
    (by simp) ?_
  simp only [key, OneMemClass.coe_one, Units.val_one]
  noncomm_ring

end Differ

def relator {G : Type} [Group G] (A : Fin g ⊕ Fin g → G) : G :=
  surfaceWord (A ∘ .inl) (A ∘ .inr) Fin.elim0

theorem differ_relator {A A' : Fin g ⊕ Fin g → unitriangular k d} {l l' z : ℕ → Fin g ⊕ Fin g → k}
    (hA : ∀ s, Differ 1 (l · s) (A s) 1) (hA' : ∀ s, Differ 1 (l' · s) (A' s) 1)
    (h : ∀ s, Differ n (z · s) (A' s) (A s)) :
    Differ (n + 1) (fun j => cup (z j) (l' (j + n)) + cup (l j) (z (j + 1)))
      (relator A') (relator A) :=
  (Differ.prod fun i => (hA (.inl i)).commutator (hA (.inr i)) (hA' _) (hA' _) (h _) (h _)).congr rfl
    (by simp [cup_apply, Finset.sum_add_distrib]) (by simp [relator, surfaceWord])

theorem exists_solution {l : ℕ → Fin g ⊕ Fin g → k} (h0 : ∀ j, l j ≠ 0)
    (hl : ∀ j, cup (l j) (l (j + 1)) = 0) (d : ℕ) :
    ∃ A : Fin g ⊕ Fin g → unitriangular k d, (∀ s, Differ 1 (l · s) (A s) 1) ∧ relator A = 1 := by
  suffices H : ∀ n, ∃ A : Fin g ⊕ Fin g → unitriangular k d,
      (∀ s, Differ 1 (l · s) (A s) 1) ∧ Differ (n + 2) 0 (relator A) 1 by
    obtain ⟨A, hA, h⟩ := H d
    exact ⟨A, hA, Subtype.ext (Units.ext (sub_eq_zero.1 (h.eq_zero (by omega))))⟩
  intro n
  induction n with
  | zero =>
    choose A hA using fun s => exists_differ (d := d) one_pos (l · s) 1
    exact ⟨A, hA, (differ_relator (A := 1) (l := 0) (fun _ => .refl 1) hA hA).congr rfl
      (by simp [hl]) (by simp [relator, surfaceWord])⟩
  | succ n ih =>
    obtain ⟨A, hA, h⟩ := ih
    obtain ⟨e, he⟩ := h.exists_succ
    obtain ⟨z, hz⟩ : ∃ z : ℕ → Fin g ⊕ Fin g → k,
        ∀ j, cup (l j) (z (j + 1)) = -e j - cup (z j) (l (j + (n + 2))) := by
      choose u hu using fun j => cup_surjective (h0 j)
      exact ⟨Nat.rec 0 fun j z => u j (-e j - cup z (l (j + (n + 2)))), fun j => hu j _⟩
    choose A' h using fun s => exists_differ (n := n + 2) (by omega) (z · s) (A s)
    have hA' (s) : Differ 1 (l · s) (A' s) 1 := by
      simpa using Differ.trans ((h s).of_lt (by omega)) (hA s)
    exact ⟨A', hA', ((differ_relator hA hA' h).trans he).congr rfl (by simp [hz]) rfl⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Magnus
