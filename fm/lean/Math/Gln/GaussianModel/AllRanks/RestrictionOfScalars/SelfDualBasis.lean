import Gln.GaussianModel.AllRanks.RestrictionOfScalars.NumberFieldDatum
import Mathlib.FieldTheory.PrimitiveElement

namespace Grand.Restrict
open Module

theorem exists_signs {V : Type} [AddCommGroup V] [Module ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (s : ∀ x y, B x y = B y x) (d : ℕ) (v : ℕ → V)
    (a : ∀ i j, i + j + 1 < d → B (v i) (v j) = 0) (b : ∀ i j, i + j + 1 = d → B (v i) (v j) = 1) :
    ∃ w : Fin d → V, (∀ i, ∃ e : ℤˣ, B (w i) (w i) = (e : ℤ)) ∧ (∀ i j, i ≠ j → B (w i) (w j) = 0) ∧
      ∀ x, (∀ i < d, B x (v i) = 0) → ∀ i, B x (w i) = 0 := by
  induction d using Nat.twoStepInduction generalizing v with
  | zero => exact ⟨Fin.elim0, by simp, by simp, by simp⟩
  | one => exact ⟨fun _ => v 0, fun _ => ⟨1, by simp [b 0 0]⟩, fun i j h => (h (Subsingleton.elim ..)).elim, fun x h _ => h 0 one_pos⟩
  | more d ih _ =>
    have uu := a 0 0 (by omega)
    have uz := b 0 (d + 1) (by omega)
    have zu := b (d + 1) 0 (by omega)
    have key (i j) (p : i < d) (q : j < d) (x y : ℚ) : B (v (i + 1) - x • v 0) (v (j + 1) - y • v 0) = B (v (i + 1)) (v (j + 1)) := by
      simp [uu, a 0 (j + 1) (by omega), a (i + 1) 0 (by omega)]
    obtain ⟨w, p, q, r⟩ := ih (fun i => v (i + 1) - B (v (d + 1)) (v (i + 1)) • v 0)
      (fun i j h => (key i j (by omega) (by omega) ..).trans (a _ _ (by omega))) fun i j h => (key i j (by omega) (by omega) ..).trans (b _ _ (by omega))
    have uw := r (v 0) fun i h => by simp [uu, a 0 (i + 1) (by omega)]
    have zw := r (v (d + 1)) fun i _ => by simp [zu]
    let t (e : ℚ) := v (d + 1) + ((e - B (v (d + 1)) (v (d + 1))) / 2) • v 0
    have tt (e f) : B (t e) (t f) = (e + f) / 2 := by simp [t, uu, uz, zu]; ring
    have tw (e i) : B (t e) (w i) = 0 := by simp [t, uw, zw]
    have wt (e i) : B (w i) (t e) = 0 := (s ..).trans (tw e i)
    refine ⟨Fin.cons (t 1) (Fin.cons (t (-1)) w), Fin.cases ⟨1, by simp [tt]⟩ (Fin.cases ⟨-1, by simp [tt]⟩ (by simpa using p)), fun i j => ?_, fun x h => ?_⟩
    · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) i <;> refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) j <;> simp [tt, tw, wt]
      exact q i j
    · have xt (e) : B x (t e) = 0 := by simp [t, h 0 (by omega), h (d + 1) (by omega)]
      exact Fin.cases (xt _) (Fin.cases (xt _) (r x fun i l => by simp [h 0 (by omega), h (i + 1) (by omega)]))

variable (F : Type) [Field F] [NumberField F]

structure Frame where
  basis : Basis (Fin (finrank ℚ F)) ℚ F
  sign : Fin (finrank ℚ F) → ℤˣ
  form : F →ₗ[ℚ] ℚ
  basis_zero : basis ⟨0, finrank_pos⟩ = 1
  form_one : form 1 = 1
  form_mul (a b) : form (basis a * basis b) = if a = b then ((sign a : ℤ) : ℚ) else 0

theorem nonempty_frame : Nonempty (Frame F) := by
  let P := Field.powerBasisOfFiniteOfSeparable ℚ F
  have D := P.finrank
  have pos := P.dim_pos
  let l := P.basis.coord ⟨P.dim - 1, by omega⟩
  have L (m) (h : m < P.dim) : l (P.gen ^ m) = if m = P.dim - 1 then 1 else 0 := by
    rw [← P.basis_eq_pow ⟨m, h⟩, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]; simp
  obtain ⟨w, p, q, -⟩ := exists_signs ((LinearMap.mul ℚ F).compr₂ l) (by simp [mul_comm]) (finrank ℚ F) (P.gen ^ ·)
    (fun i j h => by simp [← pow_add, L (i + j) (by omega)]; omega) fun i j h => by simp [← pow_add, L (i + j) (by omega)]; omega
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply'] at p q
  choose e p using p
  let o : Fin (finrank ℚ F) := ⟨0, finrank_pos⟩
  have z : w o ≠ 0 := fun h => (e o).ne_zero (by have := (p o).symm; rwa [h, mul_zero, map_zero, Int.cast_eq_zero] at this)
  let m : F →ₗ[ℚ] ℚ := ((e o : ℤ) : ℚ) • l ∘ₗ LinearMap.mulLeft ℚ (w o * w o)
  have M (a b) : m (w a / w o * (w b / w o)) = if a = b then (((e o * e a : ℤˣ) : ℤ) : ℚ) else 0 := by
    change _ * l (w o * w o * _) = _
    rw [show w o * w o * (w a / w o * (w b / w o)) = w a * w b by field_simp]
    split_ifs with h
    · simp [h, p]
    · simp [q a b h]
  have I : LinearIndependent ℚ fun a => w a / w o := Fintype.linearIndependent_iff.2 fun c h a => by
    simpa [Finset.sum_mul, M] using congrArg (fun x => m (x * (w a / w o))) h
  have : Nonempty (Fin (finrank ℚ F)) := ⟨o⟩
  exact ⟨basisOfLinearIndependentOfCardEqFinrank I (by simp), fun a => e o * e a, m, by rw [coe_basisOfLinearIndependentOfCardEqFinrank]; exact div_self z,
    by simpa [div_self z] using M o o, by simpa only [coe_basisOfLinearIndependentOfCardEqFinrank] using M⟩

@[irreducible] noncomputable def frame : Frame F := (nonempty_frame F).some

end Grand.Restrict
