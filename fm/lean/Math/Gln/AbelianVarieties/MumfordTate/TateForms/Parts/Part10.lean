import Mathlib

open Matrix
namespace MumfordTateTateForms.G

theorem parts_lemma147 {a b A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 ≤ q)
    (ha : a ^ 2 ≤ A ^ 2 * q) (hb : b ^ 2 ≤ B ^ 2 * q) : (a - b) ^ 2 ≤ (A + B) ^ 2 * q := by
  have e1 : Real.sqrt (A ^ 2 * q) = A * Real.sqrt q := by
    rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]
  have e2 : Real.sqrt (B ^ 2 * q) = B * Real.sqrt q := by
    rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
  have h1 : |a| ≤ A * Real.sqrt q := by
    rw [← e1, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ha
  have h2 : |b| ≤ B * Real.sqrt q := by
    rw [← e2, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb
  have h3 : |a - b| ≤ (A + B) * Real.sqrt q := by
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt hq] at h4

theorem parts_lemma148 {n : ℕ} (u : Fin (n + 1) → ℤ) (hu : u ≠ 0) :
    ∃ (g h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) (c : ℤ), g * h = 1 ∧ c ≠ 0 ∧
      ∀ k, ∑ j, u j * g j k = if k = 0 then c else 0 := by
  classical
  let φ : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x => ∑ j, u j * x j
      map_add' := fun x y => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by simp [Finset.mul_sum, mul_left_comm] }
  have hφ : ∀ x, φ x = ∑ j, u j * x j := fun x => rfl
  let I := LinearMap.range φ
  obtain ⟨y, hy⟩ : Submodule.IsPrincipal.generator I ∈ I := Submodule.IsPrincipal.generator_mem I
  set c := Submodule.IsPrincipal.generator I with hc
  have hc0 : c ≠ 0 := by
    intro h0
    have hI : I = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).2 h0
    apply hu; funext i
    have hm : φ (Pi.single i 1) ∈ I := LinearMap.mem_range_self φ _
    rw [hI, Submodule.mem_bot, hφ] at hm
    simpa [Pi.single_apply] using hm
  have hli : ∀ (a : ℤ), ∀ x ∈ LinearMap.ker φ, a • y + x = 0 → a = 0 := by
    intro a x hx h
    have h' := congrArg φ h
    rw [map_add, map_smul, hy, LinearMap.mem_ker.1 hx, map_zero, add_zero, smul_eq_mul] at h'
    exact (mul_eq_zero.1 h').resolve_right hc0
  have hsp : ∀ z, ∃ a : ℤ, z + a • y ∈ LinearMap.ker φ := by
    intro z
    obtain ⟨s, hs⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).1
      (LinearMap.mem_range_self φ z)
    refine ⟨-s, ?_⟩
    rw [LinearMap.mem_ker, map_add, map_smul, hy, hs, ← hc]
    simp
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin (n + 1))) (LinearMap.ker φ)
  have hm : m = n := by
    have h1 := Module.finrank_eq_card_basis (Module.Basis.mkFinCons y b hli hsp)
    have h2 := Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin (n + 1)))
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hm
  let β := Module.Basis.mkFinCons y b hli hsp
  refine ⟨Matrix.of fun i j => β j i, Matrix.of fun i j => β.repr (Pi.single j 1) i, c, ?_, hc0, ?_⟩
  · ext i j
    have h1 := congrFun (β.sum_repr (Pi.single j 1)) i
    rw [Finset.sum_apply] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    simp_rw [mul_comm (β _ i)]
    rw [h1, Pi.single_apply]
  · intro k
    have hk : ∑ j, u j * (Matrix.of fun i j => β j i) j k = φ (β k) := rfl
    rw [hk]
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp [β, hy]
    · have := LinearMap.mem_ker.1 (b k').2
      simpa [β, Fin.succ_ne_zero] using this

def partsDef48 (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun t := Fin.cons 0 t
  map_add' t t' := by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' a t := by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem parts_lemma142 {n : ℕ} (t : Fin n → ℝ) : partsDef48 n t = Fin.cons 0 t := rfl

theorem parts_lemma146 {n : ℕ} (Q : QuadraticForm ℝ (Fin (n + 1) → ℝ)) (hQ : Q.PosDef) :
    ∃ s : Fin n → ℝ, ∀ y : Fin (n + 1) → ℝ, Q (Fin.cons 0 (Fin.tail y + y 0 • s)) ≤ Q y := by
  classical
  let L := partsDef48 n
  let B := QuadraticMap.polarBilin Q
  let Φ : (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin n → ℝ) := LinearMap.compl₁₂ B L L
  have hΦ : ∀ s t, Φ s t = QuadraticMap.polar Q (L s) (L t) := fun s t => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    by_contra hne
    have h1 : QuadraticMap.polar Q (L s) (L s) = 0 := by
      rw [← hΦ, hs]; rfl
    have hLs : L s ≠ 0 := fun h0 => hne (funext fun i => by
      simpa [L, parts_lemma142] using congrFun h0 i.succ)
    have hpos := hQ _ hLs
    rw [QuadraticMap.polar_self] at h1
    simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h1
    linarith
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj
  obtain ⟨s, hs⟩ := hsurj ((B (Pi.single 0 1)).comp L)
  refine ⟨s, fun y => ?_⟩
  have hz : ∀ t, QuadraticMap.polar Q ((Pi.single 0 1 : Fin (n + 1) → ℝ) - L s) (L t) = 0 := by
    intro t
    have h1 : Φ s t = B (Pi.single 0 1) (L t) := by rw [hs]; rfl
    rw [hΦ] at h1
    rw [QuadraticMap.polar_sub_left, h1]
    simp [B, QuadraticMap.polarBilin_apply_apply]
  set w := Fin.tail y + y 0 • s with hw
  have hy : y = L w + y 0 • ((Pi.single 0 1 : Fin (n + 1) → ℝ) - L s) := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [L, parts_lemma142, hw, Fin.tail] <;> ring
  have polarization_condition : QuadraticMap.polar Q (L w) (y 0 • ((Pi.single 0 1 : Fin (n + 1) → ℝ) - L s)) = 0 := by
    rw [QuadraticMap.polar_smul_right, QuadraticMap.polar_comm, hz, smul_zero]
  have hQy : Q y = Q (L w) + Q (y 0 • ((Pi.single 0 1 : Fin (n + 1) → ℝ) - L s)) := by
    have h2 := polarization_condition
    simp only [QuadraticMap.polar] at h2
    conv_lhs => rw [hy]
    linarith
  have hnn := hQ.nonneg (y 0 • ((Pi.single 0 1 : Fin (n + 1) → ℝ) - L s))
  show Q (L w) ≤ Q y
  linarith

theorem parts_lemma143 {R : Type*} [Ring R] {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem parts_lemma144 {R : Type*} [Ring R] {m : ℕ} :
    (1 : Matrix (Fin m) (Fin m) ℤ).map (Int.cast : ℤ → R) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

end MumfordTateTateForms.G
