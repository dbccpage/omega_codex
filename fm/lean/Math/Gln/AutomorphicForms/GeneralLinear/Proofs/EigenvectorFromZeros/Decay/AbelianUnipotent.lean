import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.PrescribedWhittakerWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

section pure
variable {R : Type} [CommRing R] {n : ℕ} {ι : Type}

structure Pos (n : ℕ) (ι : Type) where
  r : ι → Fin n
  c : ι → Fin n
  nil : ∀ i j, c i ≠ r j

def E (p : Pos n ι) (x : ι → R) : Matrix (Fin n) (Fin n) R :=
  of fun a b => if h : ∃ i, p.r i = a ∧ p.c i = b then x h.choose else 0

theorem E_mul (p : Pos n ι) (x y : ι → R) : E p x * E p y = 0 := by
  ext a b
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [E, of_apply]
  split_ifs with h1 h2
  · exact absurd (h1.choose_spec.2.trans h2.choose_spec.1.symm) (p.nil _ _)
  all_goals simp

theorem E_add (p : Pos n ι) (x y : ι → R) : E p (x + y) = E p x + E p y := by
  ext a b; simp only [E, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp

theorem E_map {R' : Type} [CommRing R'] (f : R →+* R') (p : Pos n ι) (x : ι → R) : (E p x).map f = E p (f ∘ x) := by
  ext a b; simp only [E, of_apply, map_apply, Function.comp]; split_ifs <;> simp

def V (p : Pos n ι) (x : ι → R) : GL (Fin n) R :=
  ⟨1 + E p x, 1 - E p x, by simp [add_mul, mul_sub, E_mul], by simp [mul_add, sub_mul, E_mul]⟩

theorem V_add (p : Pos n ι) (x y : ι → R) : V p (x + y) = V p x * V p y := by
  apply Units.ext
  show 1 + E p (x + y) = (1 + E p x) * (1 + E p y)
  rw [E_add, add_mul, mul_add, mul_add, E_mul]; simp only [mul_one, one_mul, add_zero]; abel

theorem V_map {R' : Type} [CommRing R'] (f : R →+* R') (p : Pos n ι) (x : ι → R) :
    GeneralLinearGroup.map f (V p x) = V p (f ∘ x) := by
  apply Units.ext
  show (1 + E p x).map f = 1 + E p (f ∘ x)
  rw [Matrix.map_add _ (map_add f), Matrix.map_one _ (map_zero f) (map_one f), E_map]

theorem V_conj (p : Pos n ι) (x : ι → R) (g : GL (Fin n) R) : (g⁻¹ * V p x * g).val - 1 = g.inv * E p x * g.val := by
  show g.inv * (1 + E p x) * g.val - 1 = _
  rw [mul_add, add_mul, mul_one, g.inv_val]; simp

theorem diagonal_conj_abelianUnipotent (p : Pos n ι) (x : ι → R) (t : Fin n → Rˣ) :
    (dg t)⁻¹ * V p x * dg t = V p fun i => ((t (p.r i))⁻¹ : Rˣ).val * x i * (t (p.c i)).val := by
  apply Units.ext
  have := V_conj p x (dg t)
  rw [sub_eq_iff_eq_add'] at this
  rw [this]
  show 1 + (diagonal fun i => ((t i)⁻¹ : Rˣ).val) * E p x * (diagonal fun i => (t i).val) = 1 + E p _
  congr 1
  ext a b
  rw [mul_diagonal, diagonal_mul]
  simp only [E, of_apply]
  split_ifs with h
  · rw [h.choose_spec.1, h.choose_spec.2]
  · simp

theorem V_cont [TopologicalSpace R] [IsTopologicalRing R] (p : Pos n ι) : Continuous (V (R := R) p) := by
  have h : Continuous (E (R := R) p) := by
    refine continuous_matrix fun a b => ?_
    simp only [E, of_apply]
    split_ifs with h
    · exact continuous_apply _
    · exact continuous_const
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · show Continuous fun x => 1 + E p x
    exact continuous_const.add h
  · show Continuous fun x => 1 - E p x
    exact continuous_const.sub h

theorem E_entry (p : Pos n ι) (a b : Fin n) : (∃ i, p.r i = a ∧ p.c i = b ∧ ∀ x : ι → R, E p x a b = x i) ∨ ∀ x : ι → R, E p x a b = 0 := by
  by_cases h : ∃ i, p.r i = a ∧ p.c i = b
  · exact Or.inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2, fun x => by simp only [E, of_apply, dif_pos h]⟩
  · exact Or.inr fun x => by simp only [E, of_apply, dif_neg h]

variable {m : ℕ}
def posB (m i : ℕ) : Pos (m + 1) (Blk m i) where
  r p := p.1.1.castSucc
  c p := p.1.2.castSucc
  nil p q h := by
    have := congrArg Fin.val h
    simp only [Fin.val_castSucc] at this
    have h1 := p.2.2; have h2 := q.2.1; omega
def posR (m : ℕ) : Pos (m + 1) (Fin m) where
  r _ := Fin.last m
  c b := b.castSucc
  nil b _ h := (Fin.castSucc_lt_last b).ne h

theorem E_of (p : Pos n ι) (x : ι → R) (i : ι) (hi : ∀ j, p.r j = p.r i → p.c j = p.c i → j = i) {a b : Fin n} (ha : p.r i = a)
    (hb : p.c i = b) : E p x a b = x i := by
  subst ha hb
  have h : ∃ j, p.r j = p.r i ∧ p.c j = p.c i := ⟨i, rfl, rfl⟩
  simp only [E, of_apply, dif_pos h]
  rw [hi _ h.choose_spec.1 h.choose_spec.2]

theorem E_no (p : Pos n ι) (x : ι → R) {a b : Fin n} (h : ¬∃ i, p.r i = a ∧ p.c i = b) : E p x a b = 0 := by
  simp only [E, of_apply, dif_neg h]

theorem up_uni (hm : ReductionTheory.St_mat) {i : ℕ} (x : Blk m i → R) : up m.le_succ (uni x) = V (posB m i) x := by
  apply Units.ext
  ext a b
  rw [((hm R (m + 1)).up m m.le_succ (uni x)).2.2.2.2 a b]
  show _ = (1 + E (posB m i) x) a b
  rw [Matrix.add_apply]
  by_cases e : a.val < m ∧ b.val < m
  · rw [dif_pos e]
    show (1 + blk x) _ _ = _
    rw [Matrix.add_apply, one_apply, one_apply]
    congr 1
    · simp only [Fin.ext_iff]
    · simp only [blk, of_apply]
      by_cases h : a.val < i ∧ i ≤ b.val
      · rw [dif_pos h]
        refine (E_of _ x ⟨(⟨a, e.1⟩, ⟨b, e.2⟩), h⟩ ?_ (Fin.ext rfl) (Fin.ext rfl)).symm
        intro j h1 h2
        apply Subtype.ext; apply Prod.ext
        · exact Fin.castSucc_injective _ h1
        · exact Fin.castSucc_injective _ h2
      · rw [dif_neg h, E_no]
        rintro ⟨j, h1, h2⟩
        apply h
        rw [← h1, ← h2]; exact j.2
  · rw [dif_neg e, E_no, add_zero, one_apply]
    rintro ⟨j, h1, h2⟩
    apply e
    rw [← h1, ← h2]; exact ⟨j.1.1.2, j.1.2.2⟩

theorem row_eq (x : Fin m → R) : row x = V (posR m) x := by
  apply Units.ext
  ext a b
  show ((1 - blk _ : Matrix (Fin (m + 1)) (Fin (m + 1)) R))ᵀ a b = (1 + E (posR m) x) a b
  rw [transpose_apply, Matrix.sub_apply, Matrix.add_apply, one_apply, one_apply]
  simp only [blk, of_apply]
  by_cases h : b.val < m ∧ a = Fin.last m
  · have h' : b.val < m ∧ m ≤ a.val := ⟨h.1, by rw [h.2]; simp⟩
    have e1 : E (posR m) x a b = x ⟨b, h.1⟩ := E_of (posR m) x ⟨b, h.1⟩ (fun j _ h2 => Fin.castSucc_injective _ h2) h.2.symm (Fin.ext rfl)
    rw [dif_pos h', e1]
    have : a.val = m := by rw [h.2]; simp
    simp [this, eq_comm]
  · rw [E_no]
    · have : ¬ (b.val < m ∧ m ≤ a.val) := fun h' => h ⟨h'.1, Fin.ext (by have := a.2; simp; omega)⟩
      rw [dif_neg this]; simp [eq_comm]
    · rintro ⟨j, h1, h2⟩
      exact h ⟨by rw [← h2]; exact j.2, h1.symm⟩

end pure
end GeneralLinearForms.Proofs₂.EigenvectorDecay
