import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Transvection

namespace Grand.Lower
open Matrix NumberField IsDedekindDomain

def IsStableRing (R : Type*) [CommRing R] : Prop := ∀ a b : R, IsCoprime a b → ∃ t, IsUnit (a + t * b)

theorem isStableRing_field (K : Type*) [Field K] : IsStableRing K := fun a b h => by
  by_cases z : a = 0
  · exact ⟨1, by simpa [z, isCoprime_zero_left] using h⟩
  · exact ⟨0, by simpa⟩

variable (F : Type*) [Field F] [NumberField F]

theorem isStableRing_finite : IsStableRing (FiniteAdeleRing (𝓞 F) F) := by
  classical
  rintro a b ⟨x, y, e⟩
  let t : FiniteAdeleRing (𝓞 F) F := ⟨fun v => if Valued.v (b v) ≤ Valued.v (a v) then 0 else 1, .of_forall fun v => by
    dsimp only; split; exacts [zero_mem _, one_mem _]⟩
  have eq (v) : x v * a v + y v * b v = 1 := DFunLike.congr_fun e v
  have le (v) : Valued.v (a v) ≤ Valued.v ((a + t * b) v) ∧ Valued.v (b v) ≤ Valued.v ((a + t * b) v) := by
    rw [show (a + t * b) v = a v + (if Valued.v (b v) ≤ Valued.v (a v) then 0 else 1) * b v from rfl]
    split_ifs with h
    · simpa
    · rw [one_mul, Valuation.map_add_eq_of_lt_right _ (not_le.1 h)]; exact ⟨(not_le.1 h).le, le_rfl⟩
  refine ⟨t, FiniteAdeleRing.isUnit_iff.2 ⟨fun v z => ?_, ?_⟩⟩
  · have h : a v = 0 ∧ b v = 0 := by simpa [z] using le v
    simpa [h] using eq v
  filter_upwards [x.cofinite_mem_adicCompletionIntegers, y.cofinite_mem_adicCompletionIntegers, (a + t * b).cofinite_mem_adicCompletionIntegers] with v p q r
  rw [HeightOneSpectrum.mem_adicCompletionIntegers] at p q r
  refine r.antisymm (le_of_eq_of_le (by rw [eq v, map_one]) (Valued.v.map_add_le (x := x v * a v) (y := y v * b v) ?_ ?_)) <;> rw [map_mul]
  exacts [(mul_le_of_le_one_left' p).trans (le v).1, (mul_le_of_le_one_left' q).trans (le v).2]

theorem isStableRing_adeles : IsStableRing (AdeleRing (𝓞 F) F) := fun a b h => by
  obtain ⟨t, p⟩ := isStableRing_finite F a.2 b.2 (h.map (RingHom.snd _ _))
  choose s q using fun v : InfinitePlace F => isStableRing_field _ (a.1 v) (b.1 v) (h.map ((Pi.evalRingHom _ v).comp (RingHom.fst _ _)))
  exact ⟨(s, t), Prod.isUnit_iff.2 ⟨Pi.isUnit_iff.2 q, p⟩⟩

variable {R M ι : Type*} [CommRing R] [Monoid M] [Fintype ι] [DecidableEq ι] (χ : GL ι R →* M)

def kerMatrices : Submonoid (Matrix ι ι R) := (MonoidHom.mker χ).map (Units.coeHom _)

variable {χ} (sym : ∀ g : GL ι R, g.1ᵀ = g.1 → χ g = 1)
include sym

theorem transvection_mem {i j : ι} (ne : i ≠ j) (c : R) : transvection i j c ∈ kerMatrices χ := by
  let g : GL ι R := ⟨transvection i j c, transvection i j (-c), by simp [transvection_mul_transvection_same _ _ ne],
    by simp [transvection_mul_transvection_same _ _ ne]⟩
  have := sym (GeneralLinearGroup.swap R i j * g) <| show (swap R i j * transvection i j c)ᵀ = swap R i j * transvection i j c by
    have : swap R i j * single i j c = single j j c := by
      ext a b; simp [swap, PEquiv.toMatrix_toPEquiv_mul, single_apply, Equiv.swap_apply_def]; grind
    simp [transvection, mul_add, this]
  exact ⟨g, by rwa [map_mul, sym _ (transpose_swap ..), one_mul] at this, rfl⟩

theorem block_mem (p : ι → Prop) (A : Matrix ι ι R) (h : ∀ a b, ¬(p a ∧ ¬p b) → A a b = 0) : 1 + A ∈ kerMatrices χ := by
  classical
  let f : Matrix ι ι R →+ Matrix ι ι R := .mk' (fun A => of fun a b => if p a ∧ ¬p b then A a b else 0) fun _ _ => by
    ext; simp only [of_apply, Matrix.add_apply]; split <;> simp
  have val (A a b) : f A a b = if p a ∧ ¬p b then A a b else 0 := rfl
  rw [show A = f A by ext a b; rw [val]; grind]; clear h
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B a b =>
    have z : f A * f B = 0 := by ext; exact Finset.sum_eq_zero fun c _ => by by_cases p c <;> simp [*]
    convert mul_mem a b using 1; simp [mul_add, add_mul, z, add_assoc]
  | h_std_basis i j c =>
    by_cases q : p i ∧ ¬p j
    · rw [show f (single i j c) = single i j c by ext; simp only [val, single_apply]; grind]; exact transvection_mem sym (by grind) c
    · simp [show f (single i j c) = 0 by ext; simp only [val, single_apply, Matrix.zero_apply]; grind]

theorem eq_one_of_symmetric (stable : IsStableRing R) (g) : χ g = 1 := by
  suffices ∀ (s : Finset ι) (g : GL ι R), (∀ a, ∀ c ∉ s, g a c = (1 : Matrix ι ι R) a c) → χ g = 1 from this .univ g (by simp)
  have red {g : GL ι R} {A} (m : A ∈ kerMatrices χ) (h : ∀ g' : GL ι R, g'.1 = A * g.1 → χ g' = 1) : χ g = 1 := by
    obtain ⟨a, (e : χ a = 1), rfl⟩ := m; simpa [e] using h (a * g) rfl
  intro s
  induction s using Finset.induction with
  | empty => exact fun g h => by rw [show g = 1 by ext; simp [h], map_one]
  | insert i s _ ih =>
  have one (g : GL ι R) (h : ∀ a, ∀ c ∉ insert i s, g a c = (1 : Matrix ι ι R) a c) (u : g i i = 1) : χ g = 1 := by
    refine red (block_mem sym (· ≠ i) (vecMulVec (Pi.single i 1 - fun a => g a i) (Pi.single i 1)) fun a b q => ?_) fun g' e => ih _ fun a c m => ?_
    · simp only [vecMulVec_apply, Pi.sub_apply, Pi.single_apply]; grind
    rw [e, add_mul, one_mul, vecMulVec_mul, Matrix.add_apply, vecMulVec_apply, single_one_vecMul, row_apply]
    by_cases z : c = i
    · simp [z, u, Pi.single_apply, one_apply]
    · simp [h _ c (by simp [z, m]), one_apply_ne' z]
  have unit (g : GL ι R) (h : ∀ a, ∀ c ∉ insert i s, g a c = (1 : Matrix ι ι R) a c) (u : IsUnit (g i i)) : χ g = 1 := by
    have d : IsUnit (diagonal fun a => if a = i then u.unit⁻¹.1 else 1) := isUnit_diagonal.2 (Pi.isUnit_iff.2 fun a => by split <;> simp)
    refine red ⟨d.unit, sym _ (diagonal_transpose _), d.unit_spec⟩ fun g' e => one _ (fun a c m => ?_) (by simp [e])
    rw [e, diagonal_mul, h a c m, one_apply]; grind
  intro g h
  obtain ⟨t, u⟩ := stable (g i i) (1 - g⁻¹.1 i i * g i i) ⟨g⁻¹.1 i i, 1, by ring⟩
  refine red (block_mem sym (· = i) (vecMulVec (Pi.single i t) (g⁻¹.1 i - Pi.single i (g⁻¹.1 i i))) fun a b q => ?_) fun g' e => ?_
  · simp only [vecMulVec_apply, Pi.sub_apply, Pi.single_apply]; grind
  have val (a c) : g' a c = g a c + (if a = i then t else 0) * ((1 : Matrix ι ι R) i c - g⁻¹.1 i i * g i c) := by
    rw [e, add_mul, one_mul, vecMulVec_mul, Matrix.add_apply, vecMulVec_apply, sub_vecMul, single_vecMul, Pi.single_apply, ← g.inv_mul]; rfl
  refine unit _ (fun a c m => ?_) (by rwa [val, ite_eq_left rfl, one_apply_eq])
  rw [val, h a c m, h i c m, one_apply_ne (i := i) (by grind)]; simp

end Grand.Lower
