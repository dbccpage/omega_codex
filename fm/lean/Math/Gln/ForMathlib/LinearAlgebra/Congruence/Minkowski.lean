import Gln.ForMathlib.Compatibility02.Lemmas

namespace Matrix

variable {ι κ R : Type*} {M : ℕ}

theorem apply_eq_of_bounded_of_increments_mem (hM : 3 ≤ M) {𝒞 : Set (ℕ → Matrix ι κ ℤ)}
    (increments : ∀ Y ∈ 𝒞, ∃ D ∈ 𝒞, ∀ n, Y (n + 1) - Y n = (M : ℤ) • D n) {Y : ℕ → Matrix ι κ ℤ}
    (hY : Y ∈ 𝒞) {i : ι} {j : κ} {b : ℕ} (le : ∀ n, (Y n i j).natAbs ≤ b) (n : ℕ) :
    Y n i j = Y 0 i j := by
  induction b generalizing Y n with
  | zero => grind
  | succ b ih =>
  obtain ⟨D, hD, eq⟩ := increments Y hY
  have step (n) : Y (n + 1) i j - Y n i j = M * D n i j := congrFun₂ (eq n) i j
  have smaller (n) : (D n i j).natAbs ≤ b := by
    have third : 3 * (D n i j).natAbs ≤ (Y (n + 1) i j - Y n i j).natAbs := by
      grw [step, Int.natAbs_mul, Int.natAbs_natCast, hM]
    grind [le n, le (n + 1)]
  have progression (n : ℕ) : Y n i j - Y 0 i j = n * (M * D 0 i j) := by
    induction n with
    | zero => simp
    | succ n previous => grind [step n, ih hD smaller n]
  have zero : M * D 0 i j = 0 := by
    by_contra ne
    have far : 2 * b + 3 ≤ (Y (2 * b + 3) i j - Y 0 i j).natAbs := by
      rw [progression, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 ne)
    grw [Int.natAbs_sub_le, le, le] at far
    omega
  simpa [zero, sub_eq_zero] using progression n

variable [DecidableEq ι] [DecidableEq κ] [CommRing R]

theorem exists_eq_one_add_smul {T : Matrix ι ι R} (congr : ∀ i j, (M : R) ∣ (T - 1) i j) :
    ∃ S : Matrix ι ι R, T = 1 + M • S := by
  choose S hS using congr
  refine ⟨of S, eq_add_of_sub_eq' (ext fun i j ↦ ?_)⟩
  rw [hS, Matrix.smul_apply, of_apply, nsmul_eq_mul]

theorem mul_eq_mul_of_finite [Fintype ι] [Fintype κ] [Module.IsTorsionFree ℤ R] (hM : 3 ≤ M)
    (reduce : R →+* ZMod M) {A : Matrix ι ι R} {B : Matrix κ κ R} (hA : A.map reduce = 1)
    (hB : B.map reduce = 1) {S : Set (Matrix ι κ ℤ)} (finite : S.Finite)
    (stable : ∀ X ∈ S, ∃ Y ∈ S, A * X.map ((↑) : ℤ → R) = Y.map ((↑) : ℤ → R) * B)
    {X : Matrix ι κ ℤ} (hX : X ∈ S) : A * X.map ((↑) : ℤ → R) = X.map ((↑) : ℤ → R) * B := by
  let e : Matrix ι κ ℤ →+ Matrix ι κ R := (Int.castAddHom R).mapMatrix
  let orbits := {Y : ℕ → Matrix ι κ ℤ | ∀ n, A * e (Y n) = e (Y (n + 1)) * B}
  have congruent (Y Z) (eq : A * e Y = e Z * B) : ∃ D, Z - Y = (M : ℤ) • D := by
    have reduced : Y.map ((↑) : ℤ → ZMod M) = Z.map (↑) := by
      simpa [e, Matrix.map_mul, hA, hB, Function.comp_def] using congr(($eq).map reduce)
    choose D eq using fun i j ↦ (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 congr($reduced i j)
    exact ⟨of D, ext eq⟩
  have increments (Y) (hY : Y ∈ orbits) : ∃ D ∈ orbits, ∀ n, Y (n + 1) - Y n = (M : ℤ) • D n := by
    choose D step using fun n ↦ congruent _ _ (hY n)
    have multiple (n) : (M : ℤ) • (A * e (D n)) = (M : ℤ) • (e (D (n + 1)) * B) := by
      simp only [← Matrix.mul_smul A, ← Matrix.smul_mul _ _ B, ← map_zsmul, ← step, map_sub,
        Matrix.mul_sub, Matrix.sub_mul, hY _]
    have : Module.IsTorsionFree ℤ (Matrix ι κ R) := Pi.instModuleIsTorsionFree
    exact ⟨D, fun n ↦ smul_right_injective _ (by omega) (multiple n), step⟩
  choose! f mem image using stable
  have orbit_mem (n) : f^[n] X ∈ S := Set.MapsTo.iterate mem n hX
  have orbit : (f^[·] X) ∈ orbits := fun n ↦ by
    simpa only [f.iterate_succ_apply'] using! image _ (orbit_mem n)
  have fixed : f X = X := ext fun i j ↦ by
    obtain ⟨b, bound⟩ := (finite.image fun Y ↦ (Y i j).natAbs).bddAbove
    exact apply_eq_of_bounded_of_increments_mem hM increments orbit
      (fun n ↦ bound ⟨_, orbit_mem n, rfl⟩) 1
  rw [image X hX, fixed]

end Matrix
