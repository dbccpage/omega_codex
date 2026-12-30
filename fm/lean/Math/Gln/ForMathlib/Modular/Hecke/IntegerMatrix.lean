import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Matrix Finset
open scoped MatrixGroups

namespace Modular

abbrev MatInt := Matrix (Fin 2) (Fin 2) ℤ

abbrev MatMod (N : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod N)

variable {X Y : MatInt}

theorem _root_.Matrix.adjugate_adjugate_fin_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate.adjugate = A := by
  simp [Matrix.adjugate_adjugate']

section Reduction

variable {N : ℕ}

abbrev reduce (N : ℕ) (X : MatInt) : MatMod N := X.map ((↑) : ℤ → ZMod N)

theorem reduce_mul (X Y : MatInt) : reduce N (X * Y) = reduce N X * reduce N Y :=
  Matrix.map_mul (f := Int.castRingHom (ZMod N))

theorem reduce_smul (k : ℤ) (X : MatInt) : reduce N (k • X) = (k : ZMod N) • reduce N X := by
  ext i j
  exact Int.cast_mul k (X i j)

theorem det_reduce (X : MatInt) : (reduce N X).det = X.det := (Int.cast_det X).symm

theorem adjugate_reduce (X : MatInt) : (reduce N X).adjugate = reduce N X.adjugate :=
  ((Int.castRingHom (ZMod N)).map_adjugate X).symm

theorem mapMatrix_reduce {L : ℕ} (dvd : N ∣ L) (X : MatInt) :
    (ZMod.castHom dvd (ZMod N)).mapMatrix (reduce L X) = reduce N X :=
  Matrix.ext fun i j => map_intCast (ZMod.castHom dvd (ZMod N)) (X i j)

theorem isUnit_reduce (N : ℕ) (g : SL(2, ℤ)) : IsUnit (reduce N g) := by
  simp [isUnit_iff_isUnit_det, det_reduce]

theorem reduce_eq_zero_iff : reduce N X = 0 ↔ ∃ Y, X = (N : ℤ) • Y := by
  simp only [← Matrix.ext_iff, map_apply, Matrix.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd,
    dvd_def, Classical.skolem]
  rfl

theorem exists_eq_mul_of_mul_adjugate {m : ℕ} (hY : Y.det = m) (hm : m ≠ 0)
    (h : reduce m X * reduce m Y.adjugate = 0) : ∃ C, X = C * Y := by
  obtain ⟨C, hC⟩ := reduce_eq_zero_iff.1 ((reduce_mul ..).trans h)
  exact ⟨C, smul_right_injective _ (Int.natCast_ne_zero.2 hm)
    (by simp only [← smul_mul_assoc, ← hC, mul_assoc, adjugate_mul, mul_smul_one, hY])⟩

def reduceVec (N : ℕ) : (Fin 2 → ℤ) →+ Fin 2 → ZMod N := (Int.castAddHom _).compLeft _

@[simp] theorem reduceVec_apply (v : Fin 2 → ℤ) (i : Fin 2) : reduceVec N v i = v i := rfl

theorem reduceVec_surjective : Function.Surjective (reduceVec N) :=
  ZMod.intCast_surjective.comp_left

theorem reduceVec_mulVec (X : MatInt) (v : Fin 2 → ℤ) :
    reduceVec N (X *ᵥ v) = reduce N X *ᵥ reduceVec N v :=
  funext ((Int.castRingHom _).map_mulVec X v)

theorem exists_eq_mul_triangular (hX : X.det ≠ 0) : ∃ (g : SL(2, ℤ)) (a b d : ℤ),
    X = g * !![a, b; 0, d] ∧ 0 < a ∧ b ∈ Set.Ico 0 |d| := by
  let C (A : FixedDetMatrix (Fin 2) ℤ X.det) := ∃ (g : SL(2, ℤ)) (a b d : ℤ),
    A.1 = g * !![a, b; 0, d] ∧ 0 < a ∧ b ∈ Set.Ico 0 |d|
  have smul (γ : SL(2, ℤ)) (A) : C A → C (γ • A) := fun ⟨g, a, b, d, eq, bounds⟩ =>
    ⟨γ * g, a, b, d, by simp [FixedDetMatrices.smul_coe, eq, Matrix.mul_assoc], bounds⟩
  refine FixedDetMatrices.induction_on (C := C) (A := ⟨X, rfl⟩) hX ?_ (smul _) (smul _)
  exact fun A hc ha hb hd =>
    ⟨1, _, _, _, by simpa [hc] using A.1.eta_fin_two, ha, hb, lt_of_abs_lt hd⟩

theorem exists_reduce_eq [NeZero N] {M : MatMod N} (hM : M.det = 1) :
    ∃ g : SL(2, ℤ), reduce N g = M := by
  nontriviality ZMod N
  obtain ⟨X, rfl⟩ : ∃ X, reduce N X = M := ⟨M.map (·.val), by simp⟩
  rw [det_reduce] at hM
  obtain ⟨g, a, b, d, rfl, -⟩ :=
    exists_eq_mul_triangular (X := X) fun zero => by simp [zero] at hM
  have inverse : (a * d : ZMod N) = 1 := by simpa using hM
  let γ : SL(2, ℤ) := ⟨!![a, 1; a * d - 1, d] * !![1, d * (b - 1); 0, 1], by simp [-cons_mul]⟩
  have congruent : reduce N γ = reduce N !![a, b; 0, d] := by
    simp [γ, ← Matrix.ext_iff, ← mul_assoc, inverse]
  exact ⟨g * γ, by simp [reduce_mul, congruent]⟩

theorem _root_.Function.Periodic.sum_range_add_left {β : Type*} [AddCancelCommMonoid β] {f : ℕ → β}
    {d : ℕ} (hf : Function.Periodic f d) (c : ℕ) :
    ∑ b ∈ range d, f (c + b) = ∑ b ∈ range d, f b := by
  have split : ∑ b ∈ range c, f b + ∑ b ∈ range d, f (c + b) =
      ∑ b ∈ range d, f b + ∑ b ∈ range c, f (d + b) := by
    rw [← sum_range_add, ← sum_range_add, add_comm]
  simpa only [add_comm d, hf _, add_comm (∑ b ∈ range c, f b), add_left_inj] using split

theorem _root_.Function.Periodic.nsmul_sum_range_zmod [NeZero N] {β : Type*} [AddCancelCommMonoid β]
    {f : ZMod N → β} {d : ℕ} (hf : Function.Periodic f d) :
    N • ∑ b ∈ range d, f b = d • ∑ b, f b := by
  have periodic : Function.Periodic (fun b : ℕ => f b) d := fun b => by simpa using hf b
  have shift (c : ZMod N) : ∑ b ∈ range d, f (c + b) = ∑ b ∈ range d, f b := by
    simpa using periodic.sum_range_add_left c.val
  have translate (b : ZMod N) : ∑ c, f (c + b) = ∑ c, f c := Equiv.sum_comp (.addRight b) f
  calc N • ∑ b ∈ range d, f b = ∑ c, ∑ b ∈ range d, f (c + b) := by simp [shift]
    _ = ∑ b ∈ range d, ∑ c, f (c + b) := sum_comm
    _ = d • ∑ b, f b := by simp [translate]

end Reduction

section Hecke

variable {m : ℕ} {Z : MatInt}

def heckeReps (m : ℕ) : Finset MatInt :=
  (m.divisorsAntidiagonal.sigma fun x => range x.2).image fun ⟨(a, d), b⟩ => !![a, b; 0, d]

theorem mem_heckeReps (hm : 0 < m) : Z ∈ heckeReps m ↔
    ∃ a b d : ℕ, a * d = m ∧ b < d ∧ Z = !![(a : ℤ), (b : ℤ); 0, (d : ℤ)] := by
  simp only [heckeReps, mem_image, mem_sigma, Nat.mem_divisorsAntidiagonal, mem_range, Sigma.exists,
    Prod.exists]
  grind

theorem pos_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : 0 < m :=
  Nat.pos_of_ne_zero fun zero => by simp [heckeReps, zero] at hZ

theorem det_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : Z.det = m := by
  obtain ⟨a, b, d, rfl, -, rfl⟩ := (mem_heckeReps (pos_of_mem_heckeReps hZ)).1 hZ
  simp

theorem det_pos_of_mem_heckeReps (hZ : Z ∈ heckeReps m) : 0 < Z.det := by
  simpa [det_of_mem_heckeReps hZ] using pos_of_mem_heckeReps hZ

theorem sum_heckeReps {β : Type*} [AddCommMonoid β] (Φ : MatInt → β) :
    ∑ Z ∈ heckeReps m, Φ Z = ∑ x ∈ m.divisorsAntidiagonal, ∑ b ∈ range x.2,
      Φ !![(x.1 : ℤ), (b : ℤ); 0, (x.2 : ℤ)] := by
  rw [heckeReps, sum_image, sum_sigma]
  rintro ⟨⟨a, d⟩, b⟩ - ⟨⟨a', d'⟩, b'⟩ - eq
  simp_all

theorem exists_mem_heckeReps_mulVec_eq_zero_iff {p : ℕ} [Fact p.Prime] {w : Fin 2 → ZMod p}
    (hw : w ≠ 0) : ∃ Z ∈ heckeReps p, Z 0 0 = (if w 1 = 0 then p else 1 : ℕ) ∧
      ∀ A : MatMod p, A *ᵥ w = 0 ↔ A * reduce p Z.adjugate = 0 := by
  have pos := NeZero.pos p
  split_ifs with h
  ·
    have first : w 0 ≠ 0 := by simpa [funext_iff, h] using hw
    have mem : !![(p : ℤ), 0; 0, 1] ∈ heckeReps p :=
      (mem_heckeReps pos).2 ⟨p, 0, 1, mul_one p, one_pos, rfl⟩
    refine ⟨_, mem, rfl, fun A => ?_⟩
    calc A *ᵥ w = 0 ↔ ∀ i, A i 0 = 0 := by simp [funext_iff, h, first]
      _ ↔ A * reduce p (adjugate !![p, 0; 0, 1]) = 0 := by
        simp [← Matrix.ext_iff, Matrix.mul_apply]
  ·
    obtain ⟨b, lt, slope⟩ : ∃ b < p, w 0 = -(b : ℕ) * w 1 :=
      ⟨(-w 0 / w 1).val, ZMod.val_lt _, by simp [neg_div, h]⟩
    have mem : !![1, (b : ℤ); 0, p] ∈ heckeReps p :=
      (mem_heckeReps pos).2 ⟨1, b, p, one_mul p, lt, rfl⟩
    refine ⟨_, mem, rfl, fun A => ?_⟩
    calc A *ᵥ w = 0 ↔ ∀ i, (A i 0 * -b + A i 1) * w 1 = 0 := by
          simp [funext_iff, slope, add_mul, mul_assoc]
      _ ↔ ∀ i, A i 0 * -b + A i 1 = 0 := by simp only [mul_eq_zero_iff_right h]
      _ ↔ A * reduce p (adjugate !![1, b; 0, p]) = 0 := by
        simp [← Matrix.ext_iff, Matrix.mul_apply]

theorem exists_eq_mul_heckeReps (hm : 0 < m) (hX : X.det = m) :
    ∃ Z ∈ heckeReps m, ∃ g : SL(2, ℤ), X = g * Z := by
  obtain ⟨g, a, b, d, rfl, ha, hb, hd⟩ := exists_eq_mul_triangular (X := X) (by omega)
  have det_eq : a * d = m := by simpa using hX
  have d_pos : 0 < d := pos_of_mul_pos_right (by omega) ha.le
  lift a to ℕ using ha.le
  lift b to ℕ using hb
  lift d to ℕ using d_pos.le
  exact ⟨_, (mem_heckeReps hm).2 ⟨a, b, d, mod_cast det_eq, by simpa using hd, rfl⟩, g, rfl⟩

theorem eq_of_mem_heckeReps_of_eq_mul {Z' : MatInt} (hZ : Z ∈ heckeReps m) (hZ' : Z' ∈ heckeReps m)
    {g : SL(2, ℤ)} (hg : Z' = g * Z) : Z' = Z := by
  have hm := pos_of_mem_heckeReps hZ
  obtain ⟨a, b, d, had, hb, rfl⟩ := (mem_heckeReps hm).mp hZ
  obtain ⟨a', b', d', -, hb', rfl⟩ := (mem_heckeReps hm).mp hZ'
  have ha : 0 < a := Nat.pos_of_mul_pos_right (hm.trans_eq had.symm)
  obtain ⟨⟨a_eq, b_eq⟩, lower, d_eq⟩ : (a' = g 0 0 * a ∧ b' = g 0 0 * b + g 0 1 * d) ∧ g 1 0 = 0 ∧
      d' = g 1 0 * b + g 1 1 * d := by simpa [← Matrix.ext_iff, Matrix.mul_apply, ha.ne'] using hg
  have det_eq : g 0 0 * g 1 1 = 1 := by
    simpa only [det_fin_two, lower, mul_zero, sub_zero] using g.det_coe
  obtain ⟨first, second⟩ : g 0 0 = 1 ∧ g 1 1 = 1 := by
    grind [Int.eq_one_or_neg_one_of_mul_eq_one' det_eq]
  simp only [first, second, lower, one_mul, zero_mul, zero_add] at a_eq b_eq d_eq
  have trivial : g 0 1 = 0 := by zify at hb hb'; nlinarith
  simp [a_eq, b_eq, d_eq, trivial]

theorem filter_heckeReps_eq (hZ : Z ∈ heckeReps m) :
    {X ∈ heckeReps m | reduce m X * reduce m Z.adjugate = 0} = {Z} := by
  have det_Z := det_of_mem_heckeReps hZ
  have ne := (pos_of_mem_heckeReps hZ).ne'
  simp only [eq_singleton_iff_unique_mem, mem_filter]
  refine ⟨⟨hZ, by rw [← reduce_mul, Z.mul_adjugate, det_Z, reduce_smul]; simp⟩,
    fun X ⟨hX, kills⟩ => ?_⟩
  obtain ⟨C, rfl⟩ := exists_eq_mul_of_mul_adjugate det_Z ne kills
  have det_C : C.det = 1 := by simpa [det_Z, ne] using det_of_mem_heckeReps hX
  exact eq_of_mem_heckeReps_of_eq_mul hZ hX (g := ⟨C, det_C⟩) rfl

theorem sum_heckeReps_mul {β : Type*} [AddCommMonoid β] (hm : 0 < m) {Φ : MatInt → β}
    (hΦ : ∀ (γ : SL(2, ℤ)) (X : MatInt), X.det = m → Φ (γ * X) = Φ X)
    (g : SL(2, ℤ)) : ∑ Z ∈ heckeReps m, Φ (Z * g) = ∑ Z ∈ heckeReps m, Φ Z := by
  choose! ρ mem γ hρ using fun Z (hZ : Z ∈ heckeReps m) =>
    exists_eq_mul_heckeReps (X := Z * g) hm (by simp [det_of_mem_heckeReps hZ])
  have injOn : Set.InjOn ρ (heckeReps m) := fun Z hZ Z' hZ' eq => by
    refine eq_of_mem_heckeReps_of_eq_mul hZ' hZ (g := γ Z * (γ Z')⁻¹) (g.toGL.mul_left_inj.1 ?_)
    simp [hρ Z hZ, hρ Z' hZ', eq, Matrix.mul_assoc, ← Matrix.mul_assoc _ (γ Z').1, adjugate_mul]
  refine sum_nbij ρ mem injOn (surjOn_of_injOn_of_card_le ρ mem injOn le_rfl) fun Z hZ => ?_
  rw [hρ Z hZ, hΦ _ _ (det_of_mem_heckeReps (mem Z hZ))]

end Hecke

end Modular
