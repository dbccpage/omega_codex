import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
section
open NumberField Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
def AreDistinctBasisElementsUpTo {R C : Type} [CommRing R] (b : Module.Basis C ℤ R) (V : ℕ → ℕ → R) (l : ℕ) : Prop := ∃ σ : ℕ → ℕ → C,
  (∀ a c, a + c ≤ l → V a c = b (σ a c)) ∧ ∀ a c a' c', a + c ≤ l → a' + c' ≤ l → σ a c = σ a' c' → a = a' ∧ c = c'
def BasedRingLevelInduction : Prop := ∀ (R C : Type) [CommRing R] (b : Module.Basis C ℤ R) (o : C) (d : C → C) (θ : R →+* R) (V : ℕ → ℕ → R)
  (deg : C → ZMod 3), b o = 1 → (∀ A B D, 0 ≤ b.repr (b A * b B) D) → (∀ A, θ (b A) = b (d A)) → (∀ A, d (d A) = A) →
  (∀ A B, b.repr (b A * b B) o = if B = d A then 1 else 0) → V 0 0 = 1 → (∀ a c, θ (V a c) = V c a) →
  (∀ a c, V 1 0 * V a c = V (a + 1) c + (if a ≠ 0 then V (a - 1) (c + 1) else 0) + if c ≠ 0 then V a (c - 1) else 0) →
  (∀ a c D, b.repr (V a c) D ≠ 0 → deg D = a + 2 * c) → (∀ D, 0 ≤ b.repr (V 2 0) D) → (∃ A, V 1 0 = b A) →
  AreDistinctBasisElementsUpTo b V 1 ∧ (∀ l, 1 ≤ l → AreDistinctBasisElementsUpTo b V l → ∀ a c, a + c ≤ l + 1 → ∀ D, 0 ≤ b.repr (V a c) D) ∧ ((∃ A, V 1 1 = b A) → AreDistinctBasisElementsUpTo b V 2)
def Pieri : Prop := ∀ (a b : ℕ) (x y z : ℂ),
  tn {x, y, z} (schur a b x y z) = schur (a + 1) b x y z + (if a ≠ 0 then schur (a - 1) (b + 1) x y z else 0) +
    (if b ≠ 0 then (schur a (b - 1) x y z).map (x * y * z * ·) else 0) ∧
  (x ≠ 0 → y ≠ 0 → z ≠ 0 → (schur a b x y z).map (·⁻¹) = (schur b a x y z).map (((x * y * z) ^ (a + b))⁻¹ * ·)) ∧
  schur a b x y z = schur a b y x z ∧ schur a b x y z = schur a b x z y ∧
  (∀ c, schur a b (c * x) (c * y) (c * z) = (schur a b x y z).map (c ^ (a + 2 * b) * ·)) ∧
  schur 0 0 x y z = {1} ∧ schur 1 0 x y z = {x, y, z} ∧ schur 2 0 x y z = {x * x, x * y, x * z, y * y, y * z, z * z} ∧
  (a + b ≠ 0 → 2 ≤ (schur a b x y z).card) ∧
  (schur a b x y z).sum * ((x - y) * (x - z) * (y - z)) =
    x ^ (a + b + 2) * (y ^ (b + 1) - z ^ (b + 1)) - y ^ (a + b + 2) * (x ^ (b + 1) - z ^ (b + 1)) +
      z ^ (a + b + 2) * (x ^ (b + 1) - y ^ (b + 1))
def chi (a b m : ℕ) (x y z : Circle) : ℂ := (schur a b x y z).sum / ((x : ℂ) * y * z) ^ m
def WeylIntegralUnitaryThree (Φ : Circle → Circle → Circle → ℂ) : ℂ :=
  (6 * (2 * Real.pi) ^ 3 : ℂ)⁻¹ * ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi,
    Φ (.exp s) (.exp t) (.exp u) * (‖((Circle.exp s : ℂ) - Circle.exp t) * ((Circle.exp s : ℂ) - Circle.exp u) *
      ((Circle.exp t : ℂ) - Circle.exp u)‖ ^ 2 : ℝ)
def SchurCharacterOrthogonalityGL3 : Prop := Pieri → ∀ a b m : ℕ, a + 2 * b = 3 * m → WeylIntegralUnitaryThree (chi a b m) = if a + b = 0 then 1 else 0
def IsClassFunctionPU3 (Φ : Circle → Circle → Circle → ℂ) : Prop := Continuous (fun p : Circle × Circle × Circle => Φ p.1 p.2.1 p.2.2) ∧
  (∀ x y z, Φ x y z = Φ y x z ∧ Φ x y z = Φ x z y) ∧ ∀ c x y z, Φ (c * x) (c * y) (c * z) = Φ x y z
def Dense3 : Prop := Pieri → ∀ Φ, IsClassFunctionPU3 Φ → ∀ ε > (0 : ℝ), ∃ (s : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ → ℂ),
  (∀ p ∈ s, p.1 + 2 * p.2.1 = 3 * p.2.2) ∧ ∀ x y z, ‖Φ x y z - ∑ p ∈ s, c p * chi p.1 p.2.1 p.2.2 x y z‖ ≤ ε
def WeylCriterionPU3 : Prop := ∀ (ι : Type) (T : ℕ → Finset ι) (x y z : ι → Circle), Tendsto (fun X => (T X).card) atTop atTop →
  (∀ a b m : ℕ, a + 2 * b = 3 * m → a + b ≠ 0 → Mean T (fun v => chi a b m (x v) (y v) (z v)) 0) →
  ∀ Φ, IsClassFunctionPU3 Φ → Mean T (fun v => Φ (x v) (y v) (z v)) (WeylIntegralUnitaryThree Φ)
def Weyl3A : Prop := Pieri → SchurCharacterOrthogonalityGL3 → Dense3 → WeylCriterionPU3
def SymmetricSquareLiftGL3Exists : Prop := ForallTotallyRealOrCM fun F _ _ => ∀ f : Form F, f.n = 3 → Unr f → Lift f 2 0
section
variable {F : Type} [Field F] [NumberField F] (𝒮 : Sys F) (π : 𝒮.C)
def IsSchurLift (a b : ℕ) (S : Multiset 𝒮.C) : Prop := ∀ᶠ v in cofinite, ∀ x y z, 𝒮.sa π v = {x, y, z} → S.bind (𝒮.sa · v) = schur a b x y z
def SchurLiftsSimpleUpToLevel (l : ℕ) : Prop := (∀ a b, a + b ≤ l → ∃ A, IsSchurLift 𝒮 π a b {A}) ∧
  ∀ a b a' b' m : ℕ, a + b ≤ l → a' + b' ≤ l → a + 2 * b = a' + 2 * b' + 3 * m →
    (∀ᶠ v in cofinite, ∀ x y z, 𝒮.sa π v = {x, y, z} → schur a b x y z = (schur a' b' x y z).map ((x * y * z) ^ m * ·)) →
    a = a' ∧ b = b'
end
def SystemLevelInductionGL3 (F : Type) [Field F] [NumberField F] (𝒮 : Sys F) : Prop := ∀ π, 𝒮.rk π = 3 → (∃ S, IsSchurLift 𝒮 π 2 0 S) →
  SchurLiftsSimpleUpToLevel 𝒮 π 1 ∧ (∀ l, 1 ≤ l → SchurLiftsSimpleUpToLevel 𝒮 π l → ∀ a b, a + b ≤ l + 1 → ∃ S, IsSchurLift 𝒮 π a b S) ∧
  ((∃ A, IsSchurLift 𝒮 π 1 1 {A}) → SchurLiftsSimpleUpToLevel 𝒮 π 2)
def SystemLevelInductionOfBasedRing : Prop := BasedRingLevelInduction → Pieri → Basic → ForallTemperedSystem SystemLevelInductionGL3
def SatoTateGL3Reduction : Prop := SysEx → Basic → Pieri → ForallTemperedSystem SystemLevelInductionGL3 → SymmetricSquareLiftGL3Exists → TraceMeanPrimeNumberTheorem → PlN → PlaceCountRealVersusNatural → WeylCriterionPU3 → LevelStep ∧ SymmetricCubeLiftGL3 ∧ SatoTateDichotomyGL3
end CyclicBaseChange
end
end
section
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace GL3Pieri

variable {R C : Type} [CommRing R]

structure Ax (b : Module.Basis C ℤ R) (o : C) (d : C → C) (θ : R →+* R) (V : ℕ → ℕ → R)
    (deg : C → ZMod 3) : Prop where
  one : b o = 1
  nn : ∀ A B D, 0 ≤ b.repr (b A * b B) D
  th : ∀ A, θ (b A) = b (d A)
  dd : ∀ A, d (d A) = A
  sel : ∀ A B, b.repr (b A * b B) o = if B = d A then 1 else 0
  v00 : V 0 0 = 1
  sw : ∀ a c, θ (V a c) = V c a
  pieri : ∀ a c, V 1 0 * V a c = V (a + 1) c + (if a ≠ 0 then V (a - 1) (c + 1) else 0) + if c ≠ 0 then V a (c - 1) else 0
  dg : ∀ a c D, b.repr (V a c) D ≠ 0 → deg D = a + 2 * c
  v20 : ∀ D, 0 ≤ b.repr (V 2 0) D
  v10 : ∃ A, V 1 0 = b A

variable {b : Module.Basis C ℤ R} {o : C} {d : C → C} {θ : R →+* R} {V : ℕ → ℕ → R} {deg : C → ZMod 3}

def tr (b : Module.Basis C ℤ R) (o : C) (x : R) : ℤ := b.repr x o

theorem tr_add (x y : R) : tr b o (x + y) = tr b o x + tr b o y := by simp [tr]
theorem tr_zsmul (n : ℤ) (x : R) : tr b o (n • x) = n * tr b o x := by
  rw [tr, tr, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem eq_of_additive_of_eq_on_basis (b : Module.Basis C ℤ R) (f g : R → ℤ) (hf : ∀ x y, f (x + y) = f x + f y)
    (hg : ∀ x y, g (x + y) = g x + g y) (hb : ∀ B, f (b B) = g (b B)) (x : R) : f x = g x := by
  have : (AddMonoidHom.mk' f hf).toIntLinearMap = (AddMonoidHom.mk' g hg).toIntLinearMap := b.ext hb
  exact LinearMap.congr_fun this x

theorem coef (h : Ax b o d θ V deg) (x : R) (A : C) : b.repr x A = tr b o (x * b (d A)) := by
  refine eq_of_additive_of_eq_on_basis b (fun x => b.repr x A) (fun x => tr b o (x * b (d A))) (by simp) (by simp [tr, add_mul]) (fun B => ?_) x
  simp only [tr, h.sel, b.repr_self, Finsupp.single_apply]
  by_cases e : B = A
  · simp [e]
  · have : ¬ d A = d B := fun e' => e (by simpa [h.dd] using (congrArg d e').symm)
    simp [e, this]

theorem repr_th (h : Ax b o d θ V deg) (x : R) (A : C) : b.repr (θ x) A = b.repr x (d A) := by
  refine eq_of_additive_of_eq_on_basis b (fun x => b.repr (θ x) A) (fun x => b.repr x (d A)) (by simp) (by simp) (fun B => ?_) x
  simp only [h.th, b.repr_self, Finsupp.single_apply]
  by_cases e : B = d A
  · simp [e, h.dd]
  · have : ¬ d B = A := fun e' => e (by rw [← e', h.dd])
    simp [e, this]

theorem bas {l : ℕ} (hl : AreDistinctBasisElementsUpTo b V l) {a c : ℕ} (h1 : a + c ≤ l) : ∃ s, V a c = b s :=
  let ⟨σ, hσ, _⟩ := hl; ⟨_, hσ a c h1⟩

theorem hinj {l : ℕ} (hl : AreDistinctBasisElementsUpTo b V l) {a c a' c' : ℕ} {s s' : C} (e1 : V a c = b s) (e2 : V a' c' = b s')
    (h1 : a + c ≤ l) (h2 : a' + c' ≤ l) (e : s = s') : a = a' ∧ c = c' := by
  obtain ⟨σ, hσ, hi⟩ := hl
  have p1 : s = σ a c := b.injective (by rw [← e1, hσ a c h1])
  have p2 : s' = σ a' c' := b.injective (by rw [← e2, hσ a' c' h2])
  exact hi a c a' c' h1 h2 (by rw [← p1, ← p2, e])

theorem bd (h : Ax b o d θ V deg) {a c : ℕ} {s : C} (e : V a c = b s) : b (d s) = V c a := by
  rw [← h.th, ← e, h.sw]

theorem repr_eq_trace_mul_dual (h : Ax b o d θ V deg) {a c : ℕ} {s : C} (e : V a c = b s) (x : R) :
    b.repr x s = tr b o (x * V c a) := by rw [coef h, bd h e]

theorem qd (h : Ax b o d θ V deg) {l : ℕ} (hl : AreDistinctBasisElementsUpTo b V l) {a c a' c' : ℕ} (h1 : a + c ≤ l) (h2 : a' + c' ≤ l) :
    tr b o (V a c * V a' c') = if a = c' ∧ c = a' then 1 else 0 := by
  obtain ⟨s, hs⟩ := bas hl h1
  obtain ⟨s', hs'⟩ := bas hl h2
  obtain ⟨t, ht⟩ := bas hl (a := c) (c := a) (by omega)
  have e : d s = t := b.injective (by rw [bd h hs, ht])
  rw [hs, hs', tr, h.sel, e]
  by_cases q : a = c' ∧ c = a'
  · obtain ⟨rfl, rfl⟩ := q
    have : s' = t := b.injective (by rw [← hs', ht])
    simp [this]
  · rw [if_neg q, if_neg]
    intro e'
    have := hinj hl hs' ht h2 (by omega) e'
    omega

theorem pieri2 (h : Ax b o d θ V deg) (a c : ℕ) : V 0 1 * V a c =
    V a (c + 1) + (if c ≠ 0 then V (a + 1) (c - 1) else 0) + if a ≠ 0 then V (a - 1) c else 0 := by
  have := congrArg θ (h.pieri c a)
  simp only [map_mul, map_add, h.sw, apply_ite θ, map_zero] at this
  exact this

theorem trP (h : Ax b o d θ V deg) (a c : ℕ) (x : R) : tr b o (V 1 0 * V a c * x) = tr b o (V (a + 1) c * x) +
    (if a ≠ 0 then tr b o (V (a - 1) (c + 1) * x) else 0) + if c ≠ 0 then tr b o (V a (c - 1) * x) else 0 := by
  rw [h.pieri]; split_ifs <;> simp [add_mul, tr]

theorem trQ (h : Ax b o d θ V deg) (a c : ℕ) (x : R) : tr b o (V 0 1 * V a c * x) = tr b o (V a (c + 1) * x) +
    (if c ≠ 0 then tr b o (V (a + 1) (c - 1) * x) else 0) + if a ≠ 0 then tr b o (V (a - 1) c * x) else 0 := by
  rw [pieri2 h]; split_ifs <;> simp [add_mul, tr]

section lo
variable (h : Ax b o d θ V deg) {l : ℕ} (hl : AreDistinctBasisElementsUpTo b V l) {a c a' c' : ℕ} (h1 : a + c = l) (h2 : a' + c' = l)
include h hl h1 h2

theorem lo1 : (if a ≠ 0 then tr b o (V (a - 1) (c + 1) * V a' c') else 0) = if a = c' + 1 ∧ a' = c + 1 then (1 : ℤ) else 0 := by
  by_cases a0 : a = 0
  · simp [a0]
  · rw [if_pos a0, qd h hl (by omega) (by omega)]; exact if_congr (by omega) rfl rfl

theorem lo2 : (if c ≠ 0 then tr b o (V a (c - 1) * V a' c') else 0) = 0 := by
  by_cases a0 : c = 0
  · simp [a0]
  · rw [if_pos a0, qd h hl (by omega) (by omega)]; exact if_neg (by omega)

theorem lo3 : (if c ≠ 0 then tr b o (V (a + 1) (c - 1) * V a' c') else 0) = if c = a' + 1 ∧ c' = a + 1 then (1 : ℤ) else 0 := by
  by_cases a0 : c = 0
  · simp [a0]
  · rw [if_pos a0, qd h hl (by omega) (by omega)]; exact if_congr (by omega) rfl rfl

theorem lo4 : (if a ≠ 0 then tr b o (V (a - 1) c * V a' c') else 0) = 0 := by
  by_cases a0 : a = 0
  · simp [a0]
  · rw [if_pos a0, qd h hl (by omega) (by omega)]; exact if_neg (by omega)

theorem i1 : tr b o (V (a + 1) c * V a' c') = tr b o (V a c * V (a' + 1) c') := by
  have e := trP h a c (V a' c')
  have e' := trP h a' c' (V a c)
  have m : V 1 0 * V a c * V a' c' = V 1 0 * V a' c' * V a c := by ring
  rw [m, lo1 h hl h1 h2, lo2 h hl h1 h2] at e
  rw [lo1 h hl h2 h1, lo2 h hl h2 h1] at e'
  have q : (if a = c' + 1 ∧ a' = c + 1 then (1 : ℤ) else 0) = if a' = c + 1 ∧ a = c' + 1 then (1 : ℤ) else 0 :=
    if_congr (by omega) rfl rfl
  rw [mul_comm (V a c)]
  linarith

theorem i2 : tr b o (V a (c + 1) * V a' c') = tr b o (V a c * V a' (c' + 1)) := by
  have e := trQ h a c (V a' c')
  have e' := trQ h a' c' (V a c)
  have m : V 0 1 * V a c * V a' c' = V 0 1 * V a' c' * V a c := by ring
  rw [m, lo3 h hl h1 h2, lo4 h hl h1 h2] at e
  rw [lo3 h hl h2 h1, lo4 h hl h2 h1] at e'
  have q : (if c = a' + 1 ∧ c' = a + 1 then (1 : ℤ) else 0) = if c' = a + 1 ∧ c = a' + 1 then (1 : ℤ) else 0 :=
    if_congr (by omega) rfl rfl
  rw [mul_comm (V a c)]
  linarith
end lo

theorem sub1 {y : R} {t : C} (n : ∀ D, 0 ≤ b.repr y D) (c1 : 1 ≤ b.repr y t) (D : C) :
    0 ≤ b.repr (y - b t) D := by
  rw [map_sub, Finsupp.sub_apply, b.repr_self, Finsupp.single_apply]
  split_ifs with e
  · subst e; omega
  · simpa using n D

theorem step1 (h : Ax b o d θ V deg) {n : ℕ} (hl : AreDistinctBasisElementsUpTo b V (n + 1)) (D : C) : 0 ≤ b.repr (V (n + 1) 1) D := by
  obtain ⟨t, ht⟩ := bas hl (a := n) (c := 0) (by omega)
  obtain ⟨s, hs⟩ := bas hl (a := n + 1) (c := 0) (by omega)
  obtain ⟨u, hu⟩ := bas hl (a := 0) (c := 1) (by omega)
  have e := pieri2 h (n + 1) 0
  simp only [ne_eq, not_true_eq_false, if_false, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, if_true, Nat.add_sub_cancel, zero_add] at e
  have ev : V (n + 1) 1 = V 0 1 * V (n + 1) 0 - b t := by rw [e, ht]; ring
  have nn : ∀ D, 0 ≤ b.repr (V 0 1 * V (n + 1) 0) D := by rw [hu, hs]; exact h.nn _ _
  have c1 : 1 ≤ b.repr (V 0 1 * V (n + 1) 0) t := by
    rw [repr_eq_trace_mul_dual h ht]
    have m : V 0 1 * V (n + 1) 0 * V 0 n = V 0 1 * V 0 n * V (n + 1) 0 := by ring
    have t2 : (if n ≠ 0 then tr b o (V (0 + 1) (n - 1) * V (n + 1) 0) else 0) = 0 := by
      split_ifs with q
      · rw [qd h hl (by omega) (by omega)]; exact if_neg (by omega)
      · rfl
    rw [m, trQ h 0 n, t2, qd h hl (by omega) (by omega)]
    simp
  rw [ev]
  exact sub1 nn c1 D

end GL3Pieri
end CyclicBaseChange
end
end
section
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace GL3Pieri

variable {R C : Type} [CommRing R]
variable {b : Module.Basis C ℤ R} {o : C} {d : C → C} {θ : R →+* R} {V : ℕ → ℕ → R} {deg : C → ZMod 3}

theorem repr_V_succ_nonneg (h : Ax b o d θ V deg) {l : ℕ} (hl : AreDistinctBasisElementsUpTo b V l) {a c : ℕ} (hac : a + c = l)
    (hW : a ≠ 0 → 0 ≤ tr b o (V (a + 1) c * V (c + 1) (a - 1))) (D : C) : 0 ≤ b.repr (V (a + 1) c) D := by
  obtain ⟨s, hs⟩ := bas hl (a := a) (c := c) hac.le
  obtain ⟨p, hp⟩ := h.v10
  have nn : ∀ D, 0 ≤ b.repr (V 1 0 * V a c) D := by rw [hp, hs]; exact h.nn _ _
  have c2 : ∀ t, c ≠ 0 → V a (c - 1) = b t → 1 ≤ b.repr (V 1 0 * V a c) t := by
    intro t hc ht
    rw [repr_eq_trace_mul_dual h ht]
    have m : V 1 0 * V a c * V (c - 1) a = V 1 0 * V (c - 1) a * V a c := by ring
    have e1 : c - 1 + 1 = c := by omega
    have t2 : (if c - 1 ≠ 0 then tr b o (V (c - 1 - 1) (a + 1) * V a c) else 0) = 0 := by
      split_ifs with q
      · rw [qd h hl (by omega) (by omega)]; exact if_neg (by omega)
      · rfl
    have t3 : (if a ≠ 0 then tr b o (V (c - 1) (a - 1) * V a c) else 0) = 0 := by
      split_ifs with q
      · rw [qd h hl (by omega) (by omega)]; exact if_neg (by omega)
      · rfl
    rw [m, trP h (c - 1) a, t2, t3, e1, qd h hl (by omega) (by omega)]
    simp
  have c1 : ∀ t, a ≠ 0 → V (a - 1) (c + 1) = b t → 1 ≤ b.repr (V 1 0 * V a c) t := by
    intro t ha ht
    rw [repr_eq_trace_mul_dual h ht, trP h a c, if_pos ha, qd h hl (a := a - 1) (c := c + 1) (by omega) (by omega)]
    have t3 : (if c ≠ 0 then tr b o (V a (c - 1) * V (c + 1) (a - 1)) else 0) = 0 := by
      split_ifs with q
      · rw [qd h hl (by omega) (by omega)]; exact if_neg (by omega)
      · rfl
    rw [t3, if_pos ⟨rfl, rfl⟩]
    have := hW ha
    omega
  have ev : V (a + 1) c = V 1 0 * V a c - (if a ≠ 0 then V (a - 1) (c + 1) else 0) -
      if c ≠ 0 then V a (c - 1) else 0 := by rw [h.pieri]; ring
  rw [ev]
  by_cases ha : a ≠ 0
  · obtain ⟨t1, ht1⟩ := bas hl (a := a - 1) (c := c + 1) (by omega)
    rw [if_pos ha, ht1]
    by_cases hc : c ≠ 0
    · obtain ⟨t2, ht2⟩ := bas hl (a := a) (c := c - 1) (by omega)
      rw [if_pos hc, ht2]
      refine sub1 (sub1 nn (c1 t1 ha ht1)) ?_ D
      have ne : t1 ≠ t2 := fun e => by
        have := hinj hl ht1 ht2 (by omega) (by omega) e
        omega
      rw [map_sub, Finsupp.sub_apply, b.repr_self, Finsupp.single_apply, if_neg ne]
      simpa using c2 t2 hc ht2
    · rw [if_neg hc, sub_zero]
      exact sub1 nn (c1 t1 ha ht1) D
  · rw [if_neg ha, sub_zero]
    by_cases hc : c ≠ 0
    · obtain ⟨t2, ht2⟩ := bas hl (a := a) (c := c - 1) (by omega)
      rw [if_pos hc, ht2]
      exact sub1 nn (c2 t2 hc ht2) D
    · rw [if_neg hc, sub_zero]
      exact nn D

theorem tr_V_mul_V_chain (h : Ax b o d θ V deg) {l : ℕ} (hl : AreDistinctBasisElementsUpTo b V l) : ∀ c a0, a0 + 1 + c = l →
    tr b o (V (a0 + 2) c * V (c + 1) a0) = tr b o (V (a0 + c + 2) 0 * V 1 (a0 + c)) := by
  intro c
  induction c with
  | zero => intro a0 _; simp
  | succ c ih =>
    intro a0 e
    have s1 := i2 h hl (a := a0 + 2) (c := c) (a' := c + 2) (c' := a0) (by omega) (by omega)
    have s2 := i1 h hl (a := a0 + 2) (c := c) (a' := c + 1) (c' := a0 + 1) (by omega) (by omega)
    have s3 := ih (a0 + 1) (by omega)
    have q1 : a0 + 1 + c = a0 + (c + 1) := by omega
    rw [q1] at s3
    exact s1.trans (s2.symm.trans s3)

theorem top (h : Ax b o d θ V deg) {m : ℕ} (hl : AreDistinctBasisElementsUpTo b V (m + 2)) :
    tr b o (V (m + 3) 0 * V 1 (m + 1)) = tr b o (V (m + 2) 1 * V 2 m) := by
  have s1 := i1 h hl (a := m + 2) (c := 0) (a' := 1) (c' := m + 1) (by omega) (by omega)
  have s2 := i2 h hl (a := m + 2) (c := 0) (a' := 2) (c' := m) (by omega) (by omega)
  exact s1.trans s2.symm

theorem repr_nonneg_of_level_succ (h : Ax b o d θ V deg) {l : ℕ} (l1 : 1 ≤ l) (hl : AreDistinctBasisElementsUpTo b V l) {a c : ℕ} (hac : a + c = l + 1)
    (ha : a ≠ 0) (D : C) : 0 ≤ b.repr (V a c) D := by
  obtain ⟨a1, rfl⟩ : ∃ a1, a = a1 + 1 := ⟨a - 1, by omega⟩
  rcases Nat.lt_or_ge l 2 with l2 | l2
  · obtain rfl : l = 1 := by omega
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a1 = 0 ∧ c = 1) ∨ (a1 = 1 ∧ c = 0) := by omega
    · exact step1 h (n := 0) hl D
    · exact h.v20 D
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
    refine repr_V_succ_nonneg h hl (a := a1) (c := c) (by omega) (fun h0 => ?_) D
    obtain ⟨a0, rfl⟩ : ∃ a0, a1 = a0 + 1 := ⟨a1 - 1, by omega⟩
    have e1 := tr_V_mul_V_chain h hl c a0 (by omega)
    have e2 : a0 + c = m + 1 := by omega
    rw [e2] at e1
    obtain ⟨s, hs⟩ := bas hl (a := 2) (c := m) (by omega)
    have e4 : tr b o (V (m + 2) 1 * V 2 m) = b.repr (V (m + 2) 1) (d s) := by rw [coef h, h.dd, hs]
    have e5 := step1 h (n := m + 1) hl (d s)
    have := e1.trans ((top h hl).trans e4)
    show 0 ≤ tr b o (V (a0 + 2) c * V (c + 1) a0)
    rw [this]
    exact e5

theorem nonneg (h : Ax b o d θ V deg) {l : ℕ} (l1 : 1 ≤ l) (hl : AreDistinctBasisElementsUpTo b V l) {a c : ℕ} (hac : a + c ≤ l + 1)
    (D : C) : 0 ≤ b.repr (V a c) D := by
  by_cases e : a + c ≤ l
  · obtain ⟨s, hs⟩ := bas hl e
    rw [hs, b.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · by_cases ha : a = 0
    · subst ha
      rw [← h.sw c 0, repr_th h]
      exact repr_nonneg_of_level_succ h l1 hl (by omega) (by omega) _
    · exact repr_nonneg_of_level_succ h l1 hl (by omega) ha D

end GL3Pieri
end CyclicBaseChange
end
end
section
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace GL3Pieri

variable {R C : Type} [CommRing R]
variable {b : Module.Basis C ℤ R} {o : C} {d : C → C} {θ : R →+* R} {V : ℕ → ℕ → R} {deg : C → ZMod 3}

theorem normsq (h : Ax b o d θ V deg) (x : R) :
    tr b o (x * θ x) = ∑ D ∈ (b.repr x).support, (b.repr x D) ^ 2 := by
  have hy : x = ∑ D ∈ (b.repr x).support, b.repr x D • b D := by
    have := b.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
    exact this.symm
  have g : ∀ (S : Finset C) (f : C → ℤ), tr b o (x * θ (∑ D ∈ S, f D • b D)) = ∑ D ∈ S, f D * b.repr x D := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp [tr]
    | insert A S hA ih =>
      rw [Finset.sum_insert hA, Finset.sum_insert hA, map_add, mul_add, tr_add, ih, map_zsmul, h.th,
        mul_smul_comm, tr_zsmul, ← coef h]
  have := g (b.repr x).support (b.repr x)
  rw [← hy] at this
  rw [this]
  exact Finset.sum_congr rfl fun D _ => (sq _).symm

theorem unit_of {x : R} (N : ∑ D ∈ (b.repr x).support, (b.repr x D) ^ 2 = 1) (nn : ∀ D, 0 ≤ b.repr x D) :
    ∃ D, x = b D := by
  have hge : ((b.repr x).support.card : ℤ) ≤ ∑ D ∈ (b.repr x).support, (b.repr x D) ^ 2 := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    refine Finset.sum_le_sum fun D hD => ?_
    have h0 : b.repr x D ≠ 0 := Finsupp.mem_support_iff.mp hD
    have h1 : 1 ≤ b.repr x D := by have := nn D; omega
    nlinarith
  have hc : (b.repr x).support.card = 1 := by
    rcases Nat.eq_zero_or_pos (b.repr x).support.card with z | z
    · rw [Finset.card_eq_zero] at z
      rw [z] at N
      simp at N
    · omega
  obtain ⟨D0, hD⟩ := Finset.card_eq_one.mp hc
  rw [hD, Finset.sum_singleton] at N
  have h1 : b.repr x D0 = 1 := by
    have := nn D0
    nlinarith
  refine ⟨D0, b.repr.injective ?_⟩
  rw [b.repr_self]
  ext D
  by_cases e : D = D0
  · simp [e, h1]
  · have : D ∉ (b.repr x).support := by rw [hD]; simpa using e
    rw [Finsupp.notMem_support_iff.mp this, Finsupp.single_apply, if_neg (Ne.symm e)]

theorem degree_eq_of_basis_vector (h : Ax b o d θ V deg) {a c : ℕ} {s : C} (e : V a c = b s) : deg s = a + 2 * c :=
  h.dg a c s (by rw [e, b.repr_self]; simp)

theorem exists_V_two_zero_eq_basis (h : Ax b o d θ V deg) {A p : C} (hA : V 1 1 = b A) (hp : V 1 0 = b p) :
    ∃ D0, V 2 0 = b D0 ∧ D0 ≠ d p ∧ A ≠ o := by
  have e1 : V 1 0 * V 1 0 = V 2 0 + V 0 1 := by simpa using h.pieri 1 0
  have e2 : V 0 1 * V 0 1 = V 0 2 + V 1 0 := by simpa using pieri2 h 0 1
  have e3 : V 1 0 * V 0 1 = V 1 1 + 1 := by simpa [h.v00] using h.pieri 0 1
  have hq : V 0 1 = b (d p) := by rw [← h.sw 1 0, hp, h.th]
  have idn : (V 2 0 + V 0 1) * (V 0 2 + V 1 0) = (V 1 1 + 1) * (V 1 1 + 1) := by
    rw [← e1, ← e2, ← e3]; ring
  have idn2 : V 2 0 * V 0 2 + V 2 0 * V 1 0 + V 0 2 * V 0 1 + V 1 0 * V 0 1 =
      V 1 1 * V 1 1 + V 1 1 + (V 1 1 + 1) := by linear_combination idn
  have t := congrArg (tr b o) idn2
  simp only [tr_add] at t
  have t1 : tr b o (V 2 0 * V 0 2) = ∑ D ∈ (b.repr (V 2 0)).support, (b.repr (V 2 0) D) ^ 2 := by
    rw [← h.sw 2 0]; exact normsq h _
  have t2 : tr b o (V 2 0 * V 1 0) = b.repr (V 2 0) (d p) := by rw [coef h (V 2 0) (d p), h.dd, ← hp]
  have t3 : tr b o (V 0 2 * V 0 1) = b.repr (V 2 0) (d p) := by
    rw [hq, ← coef h, ← h.sw 2 0, repr_th h]
  have t4 : tr b o (V 1 0 * V 0 1) = 1 := by rw [hp, hq, tr, h.sel]; simp
  have t5 : tr b o (1 : R) = 1 := by rw [← h.one, tr, b.repr_self]; simp
  have t6 : tr b o (V 1 1) = 0 := by
    have := congrArg (tr b o) e3
    rw [tr_add, t4, t5] at this
    omega
  have dA : d A = A := b.injective (by rw [bd h hA, hA])
  have t7 : tr b o (V 1 1 * V 1 1) = 1 := by rw [hA, tr, h.sel, dA]; simp
  have t8 : tr b o (1 : R) = 1 := t5
  rw [t1, t2, t3, t4, t7, t6, t8] at t
  have u0 := h.v20 (d p)
  have n0 : 0 ≤ ∑ D ∈ (b.repr (V 2 0)).support, (b.repr (V 2 0) D) ^ 2 :=
    Finset.sum_nonneg fun D _ => sq_nonneg _
  have N : ∑ D ∈ (b.repr (V 2 0)).support, (b.repr (V 2 0) D) ^ 2 = 1 := by omega
  have u1 : b.repr (V 2 0) (d p) = 0 := by omega
  obtain ⟨D0, hD⟩ := unit_of N h.v20
  refine ⟨D0, hD, ?_, ?_⟩
  · rintro rfl
    rw [hD, b.repr_self] at u1
    simp at u1
  · rintro rfl
    rw [hA, h.one, t5] at t6
    omega

theorem hl1 (h : Ax b o d θ V deg) : AreDistinctBasisElementsUpTo b V 1 := by
  obtain ⟨p, hp⟩ := h.v10
  have hq : V 0 1 = b (d p) := by rw [← h.sw 1 0, hp, h.th]
  have h0 : V 0 0 = b o := by rw [h.v00, h.one]
  have d0 : deg o = 0 := by simpa using degree_eq_of_basis_vector h h0
  have d1 : deg p = 1 := by simpa using degree_eq_of_basis_vector h hp
  have d2 : deg (d p) = 2 := by simpa using degree_eq_of_basis_vector h hq
  have n1 : o ≠ p := fun e => by rw [e, d1] at d0; exact absurd d0 (by decide)
  have n2 : o ≠ d p := fun e => by rw [e, d2] at d0; exact absurd d0 (by decide)
  have n3 : p ≠ d p := fun e => by rw [e, d2] at d1; exact absurd d1 (by decide)
  refine ⟨fun a c => if c = 0 then (if a = 0 then o else p) else d p, ?_, ?_⟩
  · intro a c hac
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 0 ∧ c = 0) ∨ (a = 1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) := by omega
    · simpa using h0
    · simpa using hp
    · simpa using hq
  · intro a c a' c' h1 h2 e
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a = 0 ∧ c = 0) ∨ (a = 1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) := (by omega)
      <;> obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (a' = 0 ∧ c' = 0) ∨ (a' = 1 ∧ c' = 0) ∨ (a' = 0 ∧ c' = 1) := (by omega)
      <;> simp_all

theorem hl2 (h : Ax b o d θ V deg) (hA : ∃ A, V 1 1 = b A) : AreDistinctBasisElementsUpTo b V 2 := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨p, hp⟩ := h.v10
  obtain ⟨D0, hD, n4, n5⟩ := exists_V_two_zero_eq_basis h hA hp
  have hq : V 0 1 = b (d p) := by rw [← h.sw 1 0, hp, h.th]
  have h0 : V 0 0 = b o := by rw [h.v00, h.one]
  have hE : V 0 2 = b (d D0) := by rw [← h.sw 2 0, hD, h.th]
  have d0 : deg o = 0 := by simpa using degree_eq_of_basis_vector h h0
  have d1 : deg p = 1 := by simpa using degree_eq_of_basis_vector h hp
  have d2 : deg (d p) = 2 := by simpa using degree_eq_of_basis_vector h hq
  have d3 : deg D0 = 2 := by simpa using degree_eq_of_basis_vector h hD
  have d4 : deg A = 0 := by
    have := degree_eq_of_basis_vector h hA
    rw [this]; decide
  have d5 : deg (d D0) = 1 := by
    have := degree_eq_of_basis_vector h hE
    rw [this]; decide
  have ne : ∀ {s t : C}, deg s ≠ deg t → s ≠ t := fun q e => q (congrArg deg e)
  have n6 : p ≠ d D0 := fun e => n4 (by rw [e, h.dd] : d p = D0).symm
  have a1 : o ≠ p := ne (by rw [d0, d1]; decide)
  have a2 : o ≠ d p := ne (by rw [d0, d2]; decide)
  have a3 : o ≠ D0 := ne (by rw [d0, d3]; decide)
  have a4 : o ≠ d D0 := ne (by rw [d0, d5]; decide)
  have a5 : p ≠ d p := ne (by rw [d1, d2]; decide)
  have a6 : p ≠ D0 := ne (by rw [d1, d3]; decide)
  have a7 : p ≠ A := ne (by rw [d1, d4]; decide)
  have a8 : d p ≠ A := ne (by rw [d2, d4]; decide)
  have a9 : d p ≠ d D0 := ne (by rw [d2, d5]; decide)
  have a10 : D0 ≠ A := ne (by rw [d3, d4]; decide)
  have a11 : D0 ≠ d D0 := ne (by rw [d3, d5]; decide)
  have a12 : A ≠ d D0 := ne (by rw [d4, d5]; decide)
  refine ⟨fun a c => if a = 0 then (if c = 0 then o else if c = 1 then d p else d D0)
    else if a = 1 then (if c = 0 then p else A) else D0, ?_, ?_⟩
  · intro a c hac
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (a = 0 ∧ c = 0) ∨ (a = 1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) ∨ (a = 2 ∧ c = 0) ∨ (a = 1 ∧ c = 1) ∨ (a = 0 ∧ c = 2) := by omega
    · simpa using h0
    · simpa using hp
    · simpa using hq
    · simpa using hD
    · simpa using hA
    · simpa using hE
  · intro a c a' c' h1 h2 e
    clear hA hp hq h0 hD hE d0 d1 d2 d3 d4 d5 ne h
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (a = 0 ∧ c = 0) ∨ (a = 1 ∧ c = 0) ∨ (a = 0 ∧ c = 1) ∨ (a = 2 ∧ c = 0) ∨ (a = 1 ∧ c = 1) ∨ (a = 0 ∧ c = 2) := (by omega)
      <;> obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (a' = 0 ∧ c' = 0) ∨ (a' = 1 ∧ c' = 0) ∨ (a' = 0 ∧ c' = 1) ∨ (a' = 2 ∧ c' = 0) ∨ (a' = 1 ∧ c' = 1) ∨ (a' = 0 ∧ c' = 2) := (by omega)
      <;> simp_all

end GL3Pieri

theorem basedRingLevelInduction_holds : BasedRingLevelInduction := by
  intro R C _ b o d θ V deg one nn th dd sel v00 sw pieri dg v20 v10
  have h : GL3Pieri.Ax b o d θ V deg := ⟨one, nn, th, dd, sel, v00, sw, pieri, dg, v20, v10⟩
  exact ⟨GL3Pieri.hl1 h, fun l l1 hl a c hac D => GL3Pieri.nonneg h l1 hl hac D, GL3Pieri.hl2 h⟩

end CyclicBaseChange
end
end
section
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace SchurLiftsInSystem
variable {C 𝒜 : Type} [CommRing 𝒜]
def cnt (S : Multiset C) : C →₀ ℤ := (S.map fun A => Finsupp.single A (1 : ℤ)).sum
theorem cnt_apply (S : Multiset C) (A : C) : cnt S A = S.count A := by
  induction S using Multiset.induction_on with
  | empty => simp [cnt]
  | cons a s ih =>
    unfold cnt at *
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
    by_cases h : a = A
    · simp [h, add_comm]
    · simp [h, Ne.symm h]
theorem cnt_inj {S T : Multiset C} (h : cnt S = cnt T) : S = T := by
  ext A
  have := congrArg (· A) h
  simpa [cnt_apply] using this
theorem lc_cnt (β : C → 𝒜) (S : Multiset C) : Finsupp.linearCombination ℤ β (cnt S) = (S.map β).sum := by
  simp [cnt, map_multiset_sum]
theorem ex_cnt (f : C →₀ ℤ) (h : ∀ A, 0 ≤ f A) : ∃ S, cnt S = f := by
  refine ⟨Finsupp.toMultiset (f.mapRange Int.toNat rfl), ?_⟩
  ext A
  simp [cnt_apply, Finsupp.count_toMultiset, h A]
theorem lc_inj (β : C → 𝒜) (h : ∀ S T : Multiset C, (S.map β).sum = (T.map β).sum → S = T) :
    Function.Injective (Finsupp.linearCombination ℤ β) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  obtain ⟨S, hS⟩ := ex_cnt (f.mapRange (max · 0) (by simp)) (by simp)
  obtain ⟨T, hT⟩ := ex_cnt (f.mapRange (fun x => max (-x) 0) (by simp)) (by simp)
  have e : f = cnt S - cnt T := by
    ext A
    simp only [hS, hT, Finsupp.sub_apply, Finsupp.mapRange_apply]
    omega
  rw [e, map_sub, lc_cnt, lc_cnt, sub_eq_zero] at hf
  rw [e, h S T hf, sub_self]
def N (β : C → 𝒜) (deg : C → ZMod 3) (i : ZMod 3) : Submodule ℤ 𝒜 := Submodule.span ℤ (β '' {D | deg D = i})
theorem sum_mem (β : C → 𝒜) (deg : C → ZMod 3) (i : ZMod 3) (S : Multiset C) (h : ∀ D ∈ S, deg D = i) :
    (S.map β).sum ∈ N β deg i := by
  refine multiset_sum_mem _ fun x hx => ?_
  obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.1 hx
  exact Submodule.subset_span ⟨D, h D hD, rfl⟩
theorem map_mem (β : C → 𝒜) (deg : C → ZMod 3) (i j : ZMod 3) (φ : 𝒜 →+ 𝒜)
    (h : ∀ D, deg D = i → φ (β D) ∈ N β deg j) (x : 𝒜) (hx : x ∈ N β deg i) : φ x ∈ N β deg j := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨D, hD, rfl⟩ := hx; exact h D hD
  | zero => simp
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul n x _ a => rw [map_zsmul]; exact Submodule.smul_mem _ _ a
theorem V_mem (β : C → 𝒜) (deg : C → ZMod 3) (o p : C) (d : C → C) (θ : 𝒜 →+* 𝒜) (V : ℕ → ℕ → 𝒜)
    (ho : β o = 1) (dgo : deg o = 0) (dgp : deg p = 1) (dgd : ∀ A, deg (d A) = -deg A)
    (hm : ∀ A B, ∃ S : Multiset C, β A * β B = (S.map β).sum ∧ ∀ D ∈ S, deg D = deg A + deg B)
    (hθ : ∀ A, θ (β A) = β (d A)) (h0 : V 0 0 = 1) (h1 : V 1 0 = β p) (hV : ∀ a c, θ (V a c) = V c a)
    (hP : ∀ a c, V 1 0 * V a c = V (a + 1) c + (if a ≠ 0 then V (a - 1) (c + 1) else 0) + if c ≠ 0 then V a (c - 1) else 0) :
    ∀ l a c : ℕ, a + c ≤ l → V a c ∈ N β deg ((a : ZMod 3) + 2 * c) := by
  intro l
  induction l with
  | zero =>
    intro a c h
    obtain rfl : a = 0 := by omega
    obtain rfl : c = 0 := by omega
    rw [h0, ← ho]
    exact Submodule.subset_span ⟨o, by simpa using dgo, rfl⟩
  | succ l ih =>
    have h3 : (3 : ZMod 3) = 0 := rfl
    have st : ∀ a c : ℕ, a + c ≤ l → V (a + 1) c ∈ N β deg (((a + 1 : ℕ) : ZMod 3) + 2 * c) := by
      intro a c h
      have e : V (a + 1) c = β p * V a c - (if a ≠ 0 then V (a - 1) (c + 1) else 0) - if c ≠ 0 then V a (c - 1) else 0 := by
        rw [← h1, hP]; ring
      rw [e]
      refine sub_mem (sub_mem ?_ ?_) ?_
      · refine map_mem β deg _ _ (AddMonoidHom.mulLeft (β p)) (fun D hD => ?_) _ (ih a c h)
        obtain ⟨S, hS, hd⟩ := hm p D
        show β p * β D ∈ _
        rw [hS]
        exact sum_mem β deg _ S fun E hE => by rw [hd E hE, dgp, hD]; push_cast; ring
      · rcases a with _ | a
        · simp
        · have := ih a (c + 1) (by omega)
          simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, if_true, Nat.add_sub_cancel]
          convert this using 2; push_cast; ring
      · rcases c with _ | c
        · simp
        · have := ih a c (by omega)
          simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, if_true, Nat.add_sub_cancel]
          convert this using 2; push_cast; linear_combination h3
    intro a c h
    rcases a with _ | a
    · rcases c with _ | c
      · exact ih 0 0 (by omega)
      · rw [← hV]
        refine map_mem β deg _ _ θ.toAddMonoidHom (fun D hD => ?_) _ (st c 0 (by omega))
        show θ (β D) ∈ _
        rw [hθ]
        refine Submodule.subset_span ⟨d D, ?_, rfl⟩
        show deg (d D) = _
        rw [dgd, hD]; push_cast; linear_combination (-(c : ZMod 3) - 1) * h3
    · exact st a c (by omega)
def AreDistinctImagesUpTo (β : C → 𝒜) (V : ℕ → ℕ → 𝒜) (l : ℕ) : Prop := (∀ a c, a + c ≤ l → ∃ D, V a c = β D) ∧
  ∀ a c a' c', a + c ≤ l → a' + c' ≤ l → V a c = V a' c' → a = a' ∧ c = c'
theorem amb (hA : BasedRingLevelInduction) (β : C → 𝒜) (deg : C → ZMod 3) (o p : C) (d : C → C) (θ : 𝒜 →+* 𝒜) (V : ℕ → ℕ → 𝒜)
    (hi : ∀ S T : Multiset C, (S.map β).sum = (T.map β).sum → S = T)
    (ho : β o = 1) (dgo : deg o = 0) (dgp : deg p = 1) (dgd : ∀ A, deg (d A) = -deg A)
    (hm : ∀ A B, ∃ S : Multiset C, β A * β B = (S.map β).sum ∧ (∀ D ∈ S, deg D = deg A + deg B) ∧
      S.count o = if A = d B then 1 else 0)
    (hθ : ∀ A, θ (β A) = β (d A)) (h0 : V 0 0 = 1) (h1 : V 1 0 = β p) (hV : ∀ a c, θ (V a c) = V c a)
    (hP : ∀ a c, V 1 0 * V a c = V (a + 1) c + (if a ≠ 0 then V (a - 1) (c + 1) else 0) + if c ≠ 0 then V a (c - 1) else 0)
    (h2 : ∃ S : Multiset C, V 2 0 = (S.map β).sum) :
    (∀ a c (S : Multiset C), V a c = (S.map β).sum → ∀ D ∈ S, deg D = (a : ZMod 3) + 2 * c) ∧ AreDistinctImagesUpTo β V 1 ∧
    (∀ l, 1 ≤ l → AreDistinctImagesUpTo β V l → ∀ a c, a + c ≤ l + 1 → ∃ S : Multiset C, V a c = (S.map β).sum) ∧
    ((∃ A, V 1 1 = β A) → AreDistinctImagesUpTo β V 2) := by
  set L := Finsupp.linearCombination ℤ β with hL
  have Li : Function.Injective L := lc_inj β hi
  have Ls : ∀ A, L (Finsupp.single A 1) = β A := fun A => by simp [hL]
  have βi : Function.Injective β := fun A B h => Multiset.singleton_inj.1 (hi {A} {B} (by simpa using h))
  have hN : ∀ a c, ∃ f, L f = V a c ∧ ∀ D, f D ≠ 0 → deg D = (a : ZMod 3) + 2 * c := fun a c => by
    obtain ⟨f, hf, e⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 (V_mem β deg o p d θ V ho dgo dgp dgd
      (fun A B => (hm A B).imp fun S h => ⟨h.1, h.2.1⟩) hθ h0 h1 hV hP _ a c le_rfl)
    exact ⟨f, e, fun D hD => (Finsupp.mem_supported _ _).1 hf (by simpa using hD)⟩
  have cl : ∀ φ : 𝒜 →+ 𝒜, (∀ D, φ (β D) ∈ LinearMap.range L) → ∀ x ∈ LinearMap.range L, φ x ∈ LinearMap.range L := by
    rintro φ h _ ⟨f, rfl⟩
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g a b => rw [map_add, map_add]; exact add_mem a b
    | single A n => rw [hL, Finsupp.linearCombination_single, map_zsmul]; exact Submodule.smul_mem _ _ (h A)
  have bm : ∀ A, β A ∈ LinearMap.range L := fun A => ⟨_, Ls A⟩
  let R : Subring 𝒜 :=
    { carrier := LinearMap.range L
      mul_mem' := fun {x y} hx hy => cl (AddMonoidHom.mulRight y) (fun A => cl (AddMonoidHom.mulLeft (β A)) (fun B => by
        obtain ⟨S, hS, -⟩ := hm A B
        exact ⟨cnt S, (lc_cnt β S).trans hS.symm⟩) y hy) x hx
      one_mem' := ho ▸ bm o
      add_mem' := fun a b => add_mem a b
      zero_mem' := zero_mem _
      neg_mem' := fun a => neg_mem a }
  let e : (C →₀ ℤ) ≃ₗ[ℤ] R := LinearEquiv.ofBijective
    (AddMonoidHom.toIntLinearMap (L.toAddMonoidHom.codRestrict R fun f => ⟨f, rfl⟩))
    ⟨fun f g h => Li (congrArg Subtype.val h), fun ⟨x, f, hf⟩ => ⟨f, Subtype.ext hf⟩⟩
  let b : Module.Basis C ℤ R := ⟨e.symm⟩
  have hb : ∀ A, (b A : 𝒜) = β A := fun A => Ls A
  have hr : ∀ (x : R) f, L f = x → b.repr x = f := fun x f h => e.symm_apply_eq.2 (Subtype.ext h.symm)
  have hr' : ∀ x : R, L (b.repr x) = x := fun x => congrArg Subtype.val (e.apply_symm_apply x)
  let θ' : R →+* R := θ.restrict R R fun x hx => cl θ.toAddMonoidHom (fun D => (hθ D).symm ▸ bm (d D)) x hx
  let W : ℕ → ℕ → R := fun a c => ⟨V a c, (hN a c).imp fun _ h => h.1⟩
  have hc : ∀ A B, b.repr (b A * b B) o = if A = d B then 1 else 0 := fun A B => by
    obtain ⟨S, hS, -, h⟩ := hm A B
    rw [hr _ (cnt S) (by rw [lc_cnt, ← hS, ← hb, ← hb]; rfl), cnt_apply, h]; simp
  have hHL : ∀ l, AreDistinctBasisElementsUpTo b W l ↔ AreDistinctImagesUpTo β V l := fun l => by
    constructor
    · rintro ⟨σ, s1, s2⟩
      have s3 : ∀ a c, a + c ≤ l → V a c = β (σ a c) := fun a c h => (congrArg Subtype.val (s1 a c h)).trans (hb _)
      exact ⟨fun a c h => ⟨_, s3 a c h⟩, fun a c a' c' h h' e => s2 a c a' c' h h' (βi (by rw [← s3 a c h, ← s3 a' c' h', e]))⟩
    · rintro ⟨s1, s2⟩
      haveI : Nonempty C := ⟨o⟩
      choose! σ hσ using s1
      exact ⟨σ, fun a c h => Subtype.ext ((hσ a c h).trans (hb _).symm),
        fun a c a' c' h h' e => s2 a c a' c' h h' (by rw [hσ a c h, hσ a' c' h', e])⟩
  obtain ⟨r1, r2, r3⟩ := hA R C b o d θ' W deg (Subtype.ext ((hb o).trans ho))
    (fun A B D => by
      obtain ⟨S, hS, -⟩ := hm A B
      rw [hr _ (cnt S) (by rw [lc_cnt, ← hS, ← hb, ← hb]; rfl), cnt_apply]; positivity)
    (fun A => Subtype.ext (by rw [hb, ← hθ, ← hb]; rfl))
    (fun A => by
      have := hc A (d A)
      rw [mul_comm, hc, if_pos rfl] at this
      by_contra h
      rw [if_neg (Ne.symm h)] at this
      exact one_ne_zero this)
    (fun A B => by rw [mul_comm, hc]) (Subtype.ext h0) (fun a c => Subtype.ext (hV a c))
    (fun a c => Subtype.ext (by
      refine (hP a c).trans ?_
      split_ifs <;> rfl))
    (fun a c D h => by
      obtain ⟨f, e, hf⟩ := hN a c
      rw [hr _ f e] at h
      exact hf D h)
    (fun D => by
      obtain ⟨S, hS⟩ := h2
      rw [hr _ (cnt S) ((lc_cnt β S).trans hS.symm), cnt_apply]; positivity)
    ⟨p, Subtype.ext (h1.trans (hb p).symm)⟩
  refine ⟨fun a c S hS D hD => ?_, (hHL 1).1 r1, fun l hl h a c hac => ?_,
    fun ⟨A, h⟩ => (hHL 2).1 (r3 ⟨A, Subtype.ext (h.trans (hb A).symm)⟩)⟩
  · obtain ⟨f, e, hf⟩ := hN a c
    refine hf D ?_
    rw [Li (e.trans (hS.trans (lc_cnt β S).symm)), cnt_apply]
    simpa using hD
  · obtain ⟨S, hS⟩ := ex_cnt _ (r2 l hl ((hHL l).2 h) a c hac)
    exact ⟨S, by rw [← lc_cnt, hS]; exact (hr' (W a c)).symm⟩
end SchurLiftsInSystem
end CyclicBaseChange
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace SchurLiftsInSystem
abbrev G := ℂ × Multiplicative (ZMod 3)
abbrev M := MonoidAlgebra ℤ G
def kap (U : Multiset G) : M := (U.map fun g => MonoidAlgebra.single g (1 : ℤ)).sum
theorem kap_coeff (U : Multiset G) : (kap U).coeff = cnt U := by
  induction U using Multiset.induction_on with
  | empty => simp [kap, cnt]
  | cons a s ih =>
    unfold kap cnt at *
    simp only [Multiset.map_cons, Multiset.sum_cons, MonoidAlgebra.coeff_add, ih, MonoidAlgebra.coeff_single]
theorem kap_inj {U V : Multiset G} (h : kap U = kap V) : U = V := cnt_inj (by rw [← kap_coeff, ← kap_coeff, h])
theorem kap_add (U V : Multiset G) : kap (U + V) = kap U + kap V := by simp [kap]
def el (r : ℂ) (n : ℤ) (z : ℂ) : G := (z * r ^ (-n), Multiplicative.ofAdd (n : ZMod 3))
theorem zpowRescale_mul {r : ℂ} (h : r ≠ 0) (n m : ℤ) (z w : ℂ) : el r (n + m) (z * w) = el r n z * el r m w := by
  refine Prod.ext ?_ (by simp [el])
  simp only [el, Prod.fst_mul, neg_add, zpow_add₀ h]; ring
theorem zpowRescale_inv (r : ℂ) (n : ℤ) (z : ℂ) : (el r n z)⁻¹ = el r (-n) z⁻¹ := by
  refine Prod.ext ?_ (by simp [el])
  simp [el, mul_comm]
theorem el_add_three_mul {r : ℂ} (h : r ≠ 0) (n k : ℤ) (z : ℂ) : el r (n + 3 * k) ((r ^ 3) ^ k * z) = el r n z := by
  refine Prod.ext ?_ ?_
  · simp only [el, neg_add, zpow_add₀ h, zpow_neg, ← zpow_natCast, ← zpow_mul]
    have := zpow_ne_zero (3 * k) h
    push_cast
    field_simp
  · have h3 : (3 : ZMod 3) = 0 := rfl
    simp [el, h3]
theorem zpowRescale_injective {r : ℂ} (h : r ≠ 0) (n : ℤ) : Function.Injective (el r n) := fun _ _ e =>
  mul_right_cancel₀ (zpow_ne_zero (-n) h) (congrArg Prod.fst e)
def E (r : ℂ) (n : ℤ) (s : Multiset ℂ) : M := kap (s.map (el r n))
theorem E_mul {r : ℂ} (h : r ≠ 0) (n m : ℤ) (s t : Multiset ℂ) : E r n s * E r m t = E r (n + m) (tn s t) := by
  induction s using Multiset.induction_on with
  | empty => simp [E, kap, tn]
  | cons a s ih =>
    unfold E tn kap at *
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, ih, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add]
    simp only [Multiset.map_map, Function.comp_def, zpowRescale_mul h, ← Multiset.sum_map_mul_left, MonoidAlgebra.single_mul_single, mul_one]
def th0 : M →+* M := MonoidAlgebra.mapDomainRingHom ℤ (invMonoidHom : G →* G)
theorem E_inv (r : ℂ) (n : ℤ) (s : Multiset ℂ) : th0 (E r n s) = E r (-n) (s.map (·⁻¹)) := by
  simp [E, kap, map_multiset_sum, th0, zpowRescale_inv]
variable {ι : Type} (l : Filter ι) (r : ι → ℂ)
def th : Germ l M →+* Germ l M where
  toFun := Germ.map th0
  map_one' := by rw [← Germ.coe_one, Germ.map_coe]; congr 1; funext v; simp
  map_zero' := by rw [← Germ.coe_zero, Germ.map_coe]; congr 1
  map_mul' x y := Germ.inductionOn₂ x y fun f g => by
    rw [← Germ.coe_mul, Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]; congr 1; funext v; simp
  map_add' x y := Germ.inductionOn₂ x y fun f g => by
    rw [← Germ.coe_add, Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]; congr 1; funext v; simp
def Γ (n : ℤ) (f : ι → Multiset ℂ) : Germ l M := ((fun v => E (r v) n (f v) : ι → M) : Germ l M)
variable {l r}
theorem Γ_congr {n : ℤ} {f g : ι → Multiset ℂ} (h : ∀ᶠ v in l, f v = g v) : Γ l r n f = Γ l r n g :=
  Germ.coe_eq.2 (h.mono fun v e => by simp only [e])
theorem Γ_inj (hr : ∀ v, r v ≠ 0) {n : ℤ} {f g : ι → Multiset ℂ} (h : Γ l r n f = Γ l r n g) : ∀ᶠ v in l, f v = g v :=
  (Germ.coe_eq.1 h).mono fun v e => Multiset.map_injective (zpowRescale_injective (hr v) n) (kap_inj e)
theorem Γ_add (n : ℤ) (f g : ι → Multiset ℂ) : Γ l r n (fun v => f v + g v) = Γ l r n f + Γ l r n g := by
  unfold Γ; rw [← Germ.coe_add]; congr 1; funext v; simp [E, kap_add]
theorem Γ_zero (n : ℤ) : Γ l r n (fun _ => 0) = 0 := by
  unfold Γ; rw [← Germ.coe_zero]; congr 1
theorem Γ_one : Γ l r 0 (fun _ => {1}) = 1 := by
  unfold Γ; rw [← Germ.coe_one]; congr 1; funext v; simp [E, kap, el, MonoidAlgebra.one_def]; rfl
theorem Γ_mul (hr : ∀ v, r v ≠ 0) (n m : ℤ) (f g : ι → Multiset ℂ) :
    Γ l r n f * Γ l r m g = Γ l r (n + m) fun v => tn (f v) (g v) := by
  unfold Γ; rw [← Germ.coe_mul]; congr 1; funext v; exact E_mul (hr v) _ _ _ _
theorem Γ_inv (n : ℤ) (f : ι → Multiset ℂ) : th l (Γ l r n f) = Γ l r (-n) fun v => (f v).map (·⁻¹) := by
  show Germ.map th0 (Γ l r n f) = _
  unfold Γ; rw [Germ.map_coe]; congr 1; funext v; exact E_inv _ _ _
theorem Γ_shift (hr : ∀ v, r v ≠ 0) (n k m : ℤ) (e : m = n + 3 * k) (f : ι → Multiset ℂ) :
    Γ l r m (fun v => (f v).map ((r v ^ 3) ^ k * ·)) = Γ l r n f := by
  subst e
  unfold Γ; congr 1; funext v; simp only [E, Multiset.map_map, Function.comp_def, el_add_three_mul (hr v)]
theorem Γ_bind {X : Type} (n : ℤ) (s : X → ι → Multiset ℂ) (S : Multiset X) :
    Γ l r n (fun v => S.bind (s · v)) = (S.map fun A => Γ l r n (s A)).sum := by
  induction S using Multiset.induction_on with
  | empty => simpa using Γ_zero n
  | cons a S ih => simp only [Multiset.cons_bind, Γ_add, ih, Multiset.map_cons, Multiset.sum_cons]
def part {X : Type} (i : ZMod 3) (S : Multiset (X × ZMod 3)) : Multiset X := S.bind fun D => if D.2 = i then {D.1} else 0
theorem count_part {X : Type} (i : ZMod 3) (A : X) (S : Multiset (X × ZMod 3)) : (part i S).count A = S.count (A, i) := by
  induction S using Multiset.induction_on with
  | empty => simp [part]
  | cons a S ih =>
    obtain ⟨B, j⟩ := a
    unfold part at *
    rw [Multiset.cons_bind, Multiset.count_add, ih, Multiset.count_cons, add_comm]
    by_cases h : j = i
    · subst h; simp [Multiset.count_singleton]
    · simp [h, Ne.symm h]
theorem sum_germ {X : Type} (s : X → ι → Multiset ℂ) (S : Multiset (X × ZMod 3)) :
    (S.map fun D => Γ l r D.2.val (s D.1)).sum =
      ((fun v => kap (S.bind fun D => (s D.1 v).map (el (r v) D.2.val)) : ι → M) : Germ l M) := by
  induction S using Multiset.induction_on with
  | empty => rfl
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    unfold Γ; rw [← Germ.coe_add]; congr 1; funext v; simp [E, kap_add]
theorem back {X : Type} {r : ℂ} (h : r ≠ 0) (s : X → Multiset ℂ) (i : ZMod 3) (S : Multiset (X × ZMod 3)) :
    ((S.bind fun D => (s D.1).map (el r D.2.val)).bind fun g =>
      if g.2 = Multiplicative.ofAdd i then {g.1 * r ^ (i.val : ℤ)} else 0) = (part i S).bind s := by
  unfold part
  rw [Multiset.bind_assoc, Multiset.bind_assoc]
  refine Multiset.bind_congr fun ⟨A, j⟩ _ => ?_
  by_cases e : j = i
  · subst e
    simpa [el, Multiset.bind_map, zpow_ne_zero _ h] using Multiset.bind_singleton (s A) (fun a => a)
  · simp [el, Multiset.bind_map, e]
theorem indep (hr : ∀ v, r v ≠ 0) {X : Type} (s : X → ι → Multiset ℂ)
    (smo : ∀ S T : Multiset X, (∀ᶠ v in l, S.bind (s · v) = T.bind (s · v)) → S = T) (S T : Multiset (X × ZMod 3))
    (h : (S.map fun D => Γ l r D.2.val (s D.1)).sum = (T.map fun D => Γ l r D.2.val (s D.1)).sum) : S = T := by
  rw [sum_germ, sum_germ] at h
  ext ⟨A, i⟩
  rw [← count_part, ← count_part, smo (part i S) (part i T)]
  filter_upwards [Germ.coe_eq.1 h] with v e
  rw [← back (hr v), ← back (hr v), kap_inj e]
theorem schur_perm (hP : Pieri) (a b : ℕ) {x y z x' y' z' : ℂ} (h : ({x, y, z} : Multiset ℂ) = {x', y', z'}) :
    schur a b x y z = schur a b x' y' z' := by
  have s1 : ∀ x y z, schur a b x y z = schur a b y x z := fun x y z => (hP a b x y z).2.2.1
  have s2 : ∀ x y z, schur a b x y z = schur a b x z y := fun x y z => (hP a b x y z).2.2.2.1
  have p : ∀ {x y z y' z' : ℂ}, ({x, y, z} : Multiset ℂ) = {x, y', z'} → schur a b x y z = schur a b x y' z' := by
    intro x y z y' z' h
    have h : ({y, z} : Multiset ℂ) = {y', z'} := (Multiset.cons_inj_right x).1 h
    have : y ∈ ({y', z'} : Multiset ℂ) := h ▸ by simp
    rcases (by simpa using this : y = y' ∨ y = z') with rfl | rfl
    · rw [Multiset.singleton_inj.1 ((Multiset.cons_inj_right y).1 h)]
    · rw [Multiset.pair_comm y' y] at h
      rw [Multiset.singleton_inj.1 ((Multiset.cons_inj_right y).1 h), s2]
  have : x ∈ ({x', y', z'} : Multiset ℂ) := h ▸ by simp
  rcases (by simpa using this : x = x' ∨ x = y' ∨ x = z') with rfl | rfl | rfl
  · exact p h
  · rw [s1 x']; exact p (h.trans (Multiset.cons_swap _ _ _))
  · rw [s2 x', s1 x']; refine p (h.trans ?_)
    rw [Multiset.pair_comm y' x]; exact Multiset.cons_swap _ _ _
end SchurLiftsInSystem
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace SchurLiftsInSystem
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F] (𝒮 : Sys F) (r : Pl F → ℂ)
def γ (n : ℤ) (A : 𝒮.C) : Germ (cofinite : Filter (Pl F)) M := Γ cofinite r n (𝒮.sa A)
def β (D : 𝒮.C × ZMod 3) : Germ (cofinite : Filter (Pl F)) M := γ 𝒮 r D.2.val D.1
variable {𝒮 r}
theorem tw1 (hB : Basic) (χ : 𝒮.C) (h1 : 𝒮.rk χ = 1) (c : Pl F → ℂ) (hc : ∀ᶠ v in cofinite, 𝒮.sa χ v = {c v}) (A : 𝒮.C) :
    ∃ B, ∀ᶠ v in cofinite, 𝒮.sa B v = (𝒮.sa A v).map (c v * ·) := by
  obtain ⟨B, e⟩ := (hB F 𝒮).2.1 A χ h1
  refine ⟨B, ?_⟩
  filter_upwards [𝒮.tensor_satake A χ, hc] with v a b
  rw [e, b, TemperedSystemBasics.tensor_multiset_comm] at a
  simpa [tn] using a
theorem twk (hB : Basic) (hr : ∀ v, r v ≠ 0) {π : 𝒮.C} (hδ : ∀ᶠ v in cofinite, (𝒮.sa π v).prod = r v ^ 3) (k : ℤ) (A : 𝒮.C) :
    ∃ B, ∀ᶠ v in cofinite, 𝒮.sa B v = (𝒮.sa A v).map ((r v ^ 3) ^ k * ·) := by
  have d1 : ∀ᶠ v in cofinite, 𝒮.sa (𝒮.det π) v = {r v ^ 3} := by
    filter_upwards [𝒮.det_sa π, hδ] with v a b
    rw [a, b]
  have d2 : ∀ᶠ v in cofinite, 𝒮.sa (𝒮.dual (𝒮.det π)) v = {(r v ^ 3)⁻¹} := by
    filter_upwards [𝒮.dual_sa (𝒮.det π), d1] with v a b
    rw [a, b, Multiset.map_singleton]
  have k1 := ((hB F 𝒮).2.2.2.2.1 π).2.1
  induction k using Int.induction_on with
  | zero => exact ⟨A, by simp⟩
  | succ k ih =>
    obtain ⟨B, h⟩ := ih
    obtain ⟨D, h'⟩ := tw1 hB _ k1 _ d1 B
    refine ⟨D, ?_⟩
    filter_upwards [h, h'] with v a b
    rw [b, a, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [zpow_add_one₀ (pow_ne_zero 3 (hr v)), Function.comp_apply]; ring
  | pred k ih =>
    obtain ⟨B, h⟩ := ih
    obtain ⟨D, h'⟩ := tw1 hB _ (((hB F 𝒮).2.2.2.2.1 _).1.trans k1) _ d2 B
    refine ⟨D, ?_⟩
    filter_upwards [h, h'] with v a b
    rw [b, a, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [zpow_sub_one₀ (pow_ne_zero 3 (hr v)), Function.comp_apply]; ring
variable (𝒮 r) in
def Ren : Prop := ∀ n m : ℤ, (n : ZMod 3) = m → ∀ A, ∃ B, γ 𝒮 r n A = γ 𝒮 r m B
theorem renormalisation_of_prod_eq_cube (hB : Basic) (hr : ∀ v, r v ≠ 0) {π : 𝒮.C} (hδ : ∀ᶠ v in cofinite, (𝒮.sa π v).prod = r v ^ 3) : Ren 𝒮 r := by
  intro n m h A
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub n m 3).1 h
  obtain ⟨B, e⟩ := twk hB hr hδ k A
  exact ⟨B, (Γ_shift hr n k m (by push_cast at hk; omega) _).symm.trans (Γ_congr e).symm⟩
theorem cv (i : ZMod 3) : ((i.val : ℤ) : ZMod 3) = i := by simp
def nz (h : Ren 𝒮 r) (n : ℤ) (A : 𝒮.C) : 𝒮.C × ZMod 3 := ((h n _ (cv _).symm A).choose, n)
theorem β_nz (h : Ren 𝒮 r) (n : ℤ) (A : 𝒮.C) : β 𝒮 r (nz h n A) = γ 𝒮 r n A := (h n _ (cv _).symm A).choose_spec.symm
theorem β_indep (hB : Basic) (hr : ∀ v, r v ≠ 0) (S T : Multiset (𝒮.C × ZMod 3))
    (h : (S.map (β 𝒮 r)).sum = (T.map (β 𝒮 r)).sum) : S = T := indep hr 𝒮.sa (hB F 𝒮).1 S T h
theorem β_inj (hB : Basic) (hr : ∀ v, r v ≠ 0) : Function.Injective (β 𝒮 r) := fun A B h =>
  Multiset.singleton_inj.1 (β_indep hB hr {A} {B} (by simpa using h))
theorem γ_inj (hB : Basic) (hr : ∀ v, r v ≠ 0) (n : ℤ) : Function.Injective (γ 𝒮 r n) := fun A B h =>
  Multiset.singleton_inj.1 ((hB F 𝒮).1 {A} {B} (by simpa using Γ_inj hr h))
theorem γ_mul (hr : ∀ v, r v ≠ 0) (n m : ℤ) (A B : 𝒮.C) :
    γ 𝒮 r n A * γ 𝒮 r m B = ((𝒮.ten A B).map (γ 𝒮 r (n + m))).sum :=
  (Γ_mul hr _ _ _ _).trans ((Γ_congr (𝒮.tensor_satake A B)).symm.trans (Γ_bind _ _ _))
theorem γ_inv (n : ℤ) (A : 𝒮.C) : th cofinite (γ 𝒮 r n A) = γ 𝒮 r (-n) (𝒮.dual A) :=
  (Γ_inv _ _).trans (Γ_congr (𝒮.dual_sa A)).symm
theorem γ_one : γ 𝒮 r 0 𝒮.one = 1 := (Γ_congr 𝒮.one_sa).trans Γ_one
theorem sum_nz (h : Ren 𝒮 r) (n : ℤ) (S : Multiset 𝒮.C) : ((S.map (nz h n)).map (β 𝒮 r)).sum = (S.map (γ 𝒮 r n)).sum := by
  simp only [Multiset.map_map, Function.comp_def, β_nz]
def dd (h : Ren 𝒮 r) (D : 𝒮.C × ZMod 3) : 𝒮.C × ZMod 3 := nz h (-D.2.val) (𝒮.dual D.1)
theorem involution_basis_eq_basis_dual (h : Ren 𝒮 r) (D) : th cofinite (β 𝒮 r D) = β 𝒮 r (dd h D) := (γ_inv _ _).trans (β_nz h _ _).symm
theorem degree_dual_eq_neg (h : Ren 𝒮 r) (D) : (dd h D).2 = -D.2 := by simp [dd, nz]
theorem β_one : β 𝒮 r (𝒮.one, 0) = 1 := γ_one
theorem β_mul (hB : Basic) (hr : ∀ v, r v ≠ 0) (h : Ren 𝒮 r) (A B : 𝒮.C × ZMod 3) :
    ∃ S : Multiset (𝒮.C × ZMod 3), β 𝒮 r A * β 𝒮 r B = (S.map (β 𝒮 r)).sum ∧ (∀ D ∈ S, D.2 = A.2 + B.2) ∧
      S.count (𝒮.one, 0) = if A = dd h B then 1 else 0 := by
  obtain ⟨A, i⟩ := A
  obtain ⟨B, j⟩ := B
  have dg : ∀ D ∈ (𝒮.ten A B).map (nz h (i.val + j.val)), D.2 = i + j := fun D hD => by
    obtain ⟨X, -, rfl⟩ := Multiset.mem_map.1 hD
    simp [nz]
  refine ⟨(𝒮.ten A B).map (nz h (i.val + j.val)), (γ_mul hr _ _ _ _).trans (sum_nz h _ _).symm, dg, ?_⟩
  by_cases e : i + j = 0
  · obtain ⟨D, hD⟩ := h 0 (i.val + j.val) (by simpa using e.symm) 𝒮.one
    have ni : Function.Injective (nz h (i.val + j.val)) := fun X Y e =>
      γ_inj hB hr _ (by rw [← β_nz h, ← β_nz h, e])
    have e1 : nz h (i.val + j.val) D = (𝒮.one, 0) := β_inj hB hr (by rw [β_nz, ← hD]; rfl)
    have e2 : (𝒮.ten D (𝒮.dual B)).map (·, i) = {dd h (B, j)} := by
      refine β_indep hB hr _ _ ?_
      have := γ_mul (𝒮 := 𝒮) hr (i.val + j.val) (-j.val) D (𝒮.dual B)
      rw [← hD, γ_one, one_mul, add_neg_cancel_right] at this
      rw [Multiset.map_singleton, Multiset.sum_singleton, dd, β_nz, this, Multiset.map_map]
      rfl
    rw [← e1, Multiset.count_map_eq_count' _ _ ni, (hB F 𝒮).2.2.2.2.2.1, ← Multiset.count_singleton, ← e2,
      Multiset.count_map_eq_count' (fun X => (X, i)) _ (Prod.mk_left_injective i)]
  · rw [if_neg, Multiset.count_eq_zero]
    · exact fun hm => e (dg _ hm).symm
    · intro q
      have := degree_dual_eq_neg h (B, j)
      rw [← q] at this
      exact e (eq_neg_iff_add_eq_zero.1 this)
theorem exists_beta_eq_gamma_of_ren (h : Ren 𝒮 r) (n : ℤ) : ∃ u : 𝒮.C × ZMod 3 → 𝒮.C, ∀ D : 𝒮.C × ZMod 3, D.2 = n → β 𝒮 r D = γ 𝒮 r n (u D) := by
  have : ∀ D : 𝒮.C × ZMod 3, ∃ B, D.2 = n → β 𝒮 r D = γ 𝒮 r n B := fun D => by
    by_cases e : D.2 = n
    · exact (h _ n ((cv _).trans e) D.1).imp fun _ a _ => a
    · exact ⟨D.1, fun a => absurd a e⟩
  choose u hu using this
  exact ⟨u, hu⟩
end SchurLiftsInSystem
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace SchurLiftsInSystem
open RamanujanSelberg
section
variable {ι : Type} (l : Filter ι) (r x y z : ι → ℂ)
def W (a c : ℕ) : Germ l M := Γ l r (a + 2 * c) fun v => schur a c (x v) (y v) (z v)
variable {l r x y z}
theorem W_sh (hr : ∀ v, r v ≠ 0) (h3 : ∀ v, r v ^ 3 = x v * y v * z v) (a c : ℕ) (k n : ℤ) (e : n = a + 2 * c + 3 * k) :
    Γ l r n (fun v => (schur a c (x v) (y v) (z v)).map ((x v * y v * z v) ^ k * ·)) = W l r x y z a c := by
  simpa only [h3, W] using Γ_shift (l := l) hr _ k n e fun v => schur a c (x v) (y v) (z v)
theorem W_zero (hP : Pieri) : W l r x y z 0 0 = 1 := by
  simpa only [W, (hP 0 0 _ _ _).2.2.2.2.2.1, Nat.cast_zero, mul_zero, add_zero] using Γ_one
theorem W_inv (hP : Pieri) (hr : ∀ v, r v ≠ 0) (h3 : ∀ v, r v ^ 3 = x v * y v * z v) (a c : ℕ) :
    th l (W l r x y z a c) = W l r x y z c a := by
  rw [← W_sh hr h3 c a (-((a + c : ℕ) : ℤ)) (-(a + 2 * c)) (by push_cast; ring), W, Γ_inv]
  congr 1; funext v
  have := pow_ne_zero 3 (hr v)
  rw [h3, mul_ne_zero_iff, mul_ne_zero_iff] at this
  rw [(hP a c _ _ _).2.1 this.1.1 this.1.2 this.2, zpow_neg, zpow_natCast]
theorem W_pieri (hP : Pieri) (hr : ∀ v, r v ≠ 0) (h3 : ∀ v, r v ^ 3 = x v * y v * z v) (a c : ℕ) :
    W l r x y z 1 0 * W l r x y z a c = W l r x y z (a + 1) c + (if a ≠ 0 then W l r x y z (a - 1) (c + 1) else 0) +
      if c ≠ 0 then W l r x y z a (c - 1) else 0 := by
  rw [W, W, Γ_mul hr]
  simp only [(hP 0 0 _ _ _).2.2.2.2.2.2.1, (hP a c _ _ _).1, Γ_add]
  congr 1
  · congr 1
    · unfold W; congr 1; push_cast; ring
    · split_ifs with h
      · unfold W; congr 1; omega
      · exact Γ_zero _
  · split_ifs with h
    · simpa only [zpow_one] using W_sh (l := l) hr h3 a (c - 1) 1 _ (by omega)
    · exact Γ_zero _
end
variable {F : Type} [Field F] [NumberField F] {𝒮 : Sys F} {π : 𝒮.C} {r x y z : Pl F → ℂ}
theorem exists_satake_triple_cubeRoot (h : 𝒮.rk π = 3) : ∃ r x y z : Pl F → ℂ, (∀ v, r v ≠ 0) ∧ (∀ v, r v ^ 3 = x v * y v * z v) ∧
    ∀ᶠ v in cofinite, 𝒮.sa π v = {x v, y v, z v} := by
  have : ∀ v, ∃ r x y z : ℂ, r ≠ 0 ∧ r ^ 3 = x * y * z ∧
      (((𝒮.sa π v).card = 𝒮.rk π ∧ ∀ z ∈ 𝒮.sa π v, ‖z‖ = 1) → 𝒮.sa π v = {x, y, z}) := fun v => by
    by_cases q : (𝒮.sa π v).card = 𝒮.rk π ∧ ∀ z ∈ 𝒮.sa π v, ‖z‖ = 1
    · obtain ⟨x, y, z, e⟩ := Multiset.card_eq_three.1 (q.1.trans h)
      have n : ∀ w ∈ 𝒮.sa π v, w ≠ 0 := fun w hw e => by simpa [e] using q.2 w hw
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (x * y * z) (by norm_num : 0 < 3)
      refine ⟨r, x, y, z, ?_, hr, fun _ => e⟩
      rintro rfl
      exact mul_ne_zero (mul_ne_zero (n x (by simp [e])) (n y (by simp [e]))) (n z (by simp [e])) (by simpa using hr.symm)
    · exact ⟨1, 1, 1, 1, one_ne_zero, by simp, fun a => absurd a q⟩
  choose r x y z a b c using this
  exact ⟨r, x, y, z, a, b, (𝒮.card π).mono c⟩
theorem isSchurLift_iff_eq_sum (hP : Pieri) (hr : ∀ v, r v ≠ 0) (hπ : ∀ᶠ v in cofinite, 𝒮.sa π v = {x v, y v, z v}) (a c : ℕ)
    (S : Multiset 𝒮.C) : IsSchurLift 𝒮 π a c S ↔ W cofinite r x y z a c = (S.map (γ 𝒮 r (a + 2 * c))).sum := by
  refine Iff.trans ?_ (Iff.of_eq (congrArg (W cofinite r x y z a c = ·) (Γ_bind _ 𝒮.sa S)))
  constructor
  · intro h
    refine Γ_congr ?_
    filter_upwards [h, hπ] with v p q using (p _ _ _ q).symm
  · intro h
    filter_upwards [Γ_inj hr h, hπ] with v p q x' y' z' e
    rw [← p, schur_perm hP a c (q.symm.trans e)]
theorem lev (hA : BasedRingLevelInduction) (hP : Pieri) (hB : Basic) (𝒮 : Sys F) : SystemLevelInductionGL3 F 𝒮 := by
  rintro π hk ⟨S2, hS2⟩
  obtain ⟨r, x, y, z, hr, h3, hπ⟩ := exists_satake_triple_cubeRoot hk
  have h : Ren 𝒮 r := renormalisation_of_prod_eq_cube hB hr (π := π) (hπ.mono fun v e => by rw [e, h3]; simp [mul_assoc])
  have up : ∀ a c S, IsSchurLift 𝒮 π a c S → W cofinite r x y z a c = ((S.map (nz h (a + 2 * c))).map (β 𝒮 r)).sum :=
    fun a c S p => ((isSchurLift_iff_eq_sum hP hr hπ a c S).1 p).trans (sum_nz h _ _).symm
  have up1 : ∀ a c A, IsSchurLift 𝒮 π a c {A} → ∃ D, W cofinite r x y z a c = β 𝒮 r D :=
    fun a c A p => ⟨_, by simpa using up a c _ p⟩
  have h1 : W cofinite r x y z 1 0 = β 𝒮 r (π, 1) :=
    Γ_congr (n := 1) (hπ.mono fun v e => by rw [e, (hP 0 0 _ _ _).2.2.2.2.2.2.1])
  obtain ⟨r0, r1, r2, r3⟩ := amb hA (β 𝒮 r) Prod.snd (𝒮.one, 0) (π, 1) (dd h) (th cofinite) (W cofinite r x y z)
    (β_indep hB hr) β_one rfl rfl (degree_dual_eq_neg h) (fun A B => (β_mul hB hr h A B).imp fun S p => ⟨p.1, p.2.1, by convert p.2.2⟩) (involution_basis_eq_basis_dual h) (W_zero hP) h1 (W_inv hP hr h3) (W_pieri hP hr h3)
    ⟨_, up 2 0 _ hS2⟩
  have dn : ∀ a c (S : Multiset (𝒮.C × ZMod 3)), W cofinite r x y z a c = (S.map (β 𝒮 r)).sum →
      ∃ u : 𝒮.C × ZMod 3 → 𝒮.C, IsSchurLift 𝒮 π a c (S.map u) := fun a c S e => by
    obtain ⟨u, hu⟩ := exists_beta_eq_gamma_of_ren h (a + 2 * c)
    refine ⟨u, (isSchurLift_iff_eq_sum hP hr hπ a c _).2 ?_⟩
    rw [e, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun D hD => hu D (by rw [r0 a c S e D hD]; push_cast; rfl)
  have sh : ∀ a b a' b' m : ℕ, a + 2 * b = a' + 2 * b' + 3 * m → ((∀ᶠ v in cofinite, ∀ x y z, 𝒮.sa π v = {x, y, z} →
      schur a b x y z = (schur a' b' x y z).map ((x * y * z) ^ m * ·)) ↔
      W cofinite r x y z a b = W cofinite r x y z a' b') := fun a b a' b' m e => by
    rw [← W_sh hr h3 a' b' m (a + 2 * b) (by omega)]
    constructor
    · intro p
      refine Γ_congr ?_
      filter_upwards [p, hπ] with v p q
      rw [p _ _ _ q, zpow_natCast]
    · intro p
      filter_upwards [Γ_inj hr p, hπ] with v p q x' y' z' e
      have t := q.symm.trans e
      have t' : x v * y v * z v = x' * y' * z' := by simpa [mul_assoc] using congrArg Multiset.prod t
      rw [← schur_perm hP a b t, ← schur_perm hP a' b' t, p, zpow_natCast, t']
  have HL1 : ∀ l, AreDistinctImagesUpTo (β 𝒮 r) (W cofinite r x y z) l → SchurLiftsSimpleUpToLevel 𝒮 π l := fun l ⟨p, q⟩ =>
    ⟨fun a c hl => by
      obtain ⟨D, e⟩ := p a c hl
      obtain ⟨u, hu⟩ := dn a c {D} (by simpa using e)
      exact ⟨u D, hu⟩, fun a b a' b' m h h' e w => q a b a' b' h h' ((sh a b a' b' m e).1 w)⟩
  have HL2 : ∀ l, SchurLiftsSimpleUpToLevel 𝒮 π l → AreDistinctImagesUpTo (β 𝒮 r) (W cofinite r x y z) l := fun l ⟨p, q⟩ => by
    have p' : ∀ a c, a + c ≤ l → ∃ D, W cofinite r x y z a c = β 𝒮 r D := fun a c hl => (p a c hl).elim (up1 a c)
    refine ⟨p', fun a c a' c' hl hl' e => ?_⟩
    obtain ⟨D, hD⟩ := p' a c hl
    have e1 := r0 a c {D} (by simpa using hD) D (by simp)
    have e2 := r0 a' c' {D} (by simpa using e.symm.trans hD) D (by simp)
    have e3 : ((a + 2 * c : ℕ) : ZMod 3) = (a' + 2 * c' : ℕ) := by push_cast; exact e1.symm.trans e2
    have e4 : (a + 2 * c) % 3 = (a' + 2 * c') % 3 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e3
    rcases le_total (a + 2 * c) (a' + 2 * c') with w | w
    · have m : a' + 2 * c' = a + 2 * c + 3 * ((a' + 2 * c' - (a + 2 * c)) / 3) := by omega
      exact (q _ _ _ _ _ hl' hl m ((sh _ _ _ _ _ m).2 e.symm)).imp Eq.symm Eq.symm
    · have m : a + 2 * c = a' + 2 * c' + 3 * ((a + 2 * c - (a' + 2 * c')) / 3) := by omega
      exact q _ _ _ _ _ hl hl' m ((sh _ _ _ _ _ m).2 e)
  refine ⟨HL1 1 r1, fun l hl p a c hac => ?_, fun ⟨A, p⟩ => HL1 2 (r3 (up1 1 1 A p))⟩
  obtain ⟨S, e⟩ := r2 l hl (HL2 l p) a c hac
  exact (dn a c S e).elim fun u hu => ⟨_, hu⟩
end SchurLiftsInSystem
theorem systemLevelInductionOfBasedRing_holds : SystemLevelInductionOfBasedRing := fun hA hP hB _ _ _ 𝒮 => SchurLiftsInSystem.lev hA hP hB 𝒮
end CyclicBaseChange
end
end
section
open Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace TorusSchurOrthogonality

def T3 (f : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..2 * Real.pi, ∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi, f s t u

def C3 (f : ℝ → ℝ → ℝ → ℂ) : Prop := Continuous (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)

theorem c0 {f : ℝ → ℝ → ℝ → ℂ} (h : C3 f) (s t : ℝ) : Continuous (fun u => f s t u) :=
  Continuous.comp (g := fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) h
    (by fun_prop : Continuous fun u : ℝ => (s, t, u))

theorem c1 {f : ℝ → ℝ → ℝ → ℂ} (h : C3 f) :
    Continuous (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..2 * Real.pi, f p.1 p.2 u) := by
  have h' : Continuous (Function.uncurry fun (p : ℝ × ℝ) (u : ℝ) => f p.1 p.2 u) :=
    Continuous.comp (g := fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) h
      (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h' _ _

theorem c1' {f : ℝ → ℝ → ℝ → ℂ} (h : C3 f) (s : ℝ) :
    Continuous (fun t => ∫ u in (0 : ℝ)..2 * Real.pi, f s t u) :=
  Continuous.comp (g := fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..2 * Real.pi, f p.1 p.2 u) (c1 h)
    (by fun_prop : Continuous fun t : ℝ => (s, t))

theorem c2 {f : ℝ → ℝ → ℝ → ℂ} (h : C3 f) :
    Continuous (fun s => ∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi, f s t u) := by
  have h' : Continuous (Function.uncurry fun (s : ℝ) (t : ℝ) => ∫ u in (0 : ℝ)..2 * Real.pi, f s t u) := c1 h
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h' _ _

theorem T3_add {f g : ℝ → ℝ → ℝ → ℂ} (hf : C3 f) (hg : C3 g) :
    T3 (fun s t u => f s t u + g s t u) = T3 f + T3 g := by
  unfold T3
  have e1 : ∀ s t, (∫ u in (0 : ℝ)..2 * Real.pi, (f s t u + g s t u)) =
      (∫ u in (0 : ℝ)..2 * Real.pi, f s t u) + ∫ u in (0 : ℝ)..2 * Real.pi, g s t u := fun s t =>
    intervalIntegral.integral_add ((c0 hf s t).intervalIntegrable _ _) ((c0 hg s t).intervalIntegrable _ _)
  simp_rw [e1]
  have e2 : ∀ s, (∫ t in (0 : ℝ)..2 * Real.pi, ((∫ u in (0 : ℝ)..2 * Real.pi, f s t u) +
      ∫ u in (0 : ℝ)..2 * Real.pi, g s t u)) = (∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi, f s t u) +
      ∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi, g s t u := fun s =>
    intervalIntegral.integral_add ((c1' hf s).intervalIntegrable _ _) ((c1' hg s).intervalIntegrable _ _)
  simp_rw [e2]
  exact intervalIntegral.integral_add ((c2 hf).intervalIntegrable _ _) ((c2 hg).intervalIntegrable _ _)

theorem T3_mul (c : ℂ) (f : ℝ → ℝ → ℝ → ℂ) : T3 (fun s t u => c * f s t u) = c * T3 f := by
  simp only [T3, intervalIntegral.integral_const_mul]

theorem T3_zero : T3 (fun _ _ _ => 0) = 0 := by simp [T3]

theorem T3_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ → ℝ → ℂ) (h : ∀ i ∈ S, C3 (f i)) :
    T3 (fun s t u => ∑ i ∈ S, f i s t u) = ∑ i ∈ S, T3 (f i) ∧ C3 (fun s t u => ∑ i ∈ S, f i s t u) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨by simpa using T3_zero, by simpa [C3] using continuous_const⟩
  | insert a S ha ih =>
    obtain ⟨i1, i2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h0 := h a (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert ha]
    exact ⟨by rw [T3_add h0 i2, i1], Continuous.add h0 i2⟩

theorem T3_norm {f : ℝ → ℝ → ℝ → ℂ} {K : ℝ} (h : ∀ s t u, ‖f s t u‖ ≤ K) :
    ‖T3 f‖ ≤ K * (2 * Real.pi) ^ 3 := by
  have hp : |2 * Real.pi - 0| = 2 * Real.pi := by
    rw [sub_zero, abs_of_pos (by positivity)]
  have h1 : ∀ s t, ‖∫ u in (0 : ℝ)..2 * Real.pi, f s t u‖ ≤ K * (2 * Real.pi) := fun s t => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun u => f s t u) (C := K) (fun u _ => h s t u)
    rwa [hp] at this
  have h2 : ∀ s, ‖∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi, f s t u‖ ≤
      K * (2 * Real.pi) * (2 * Real.pi) := fun s => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun t => ∫ u in (0 : ℝ)..2 * Real.pi, f s t u) (C := K * (2 * Real.pi)) (fun t _ => h1 s t)
    rwa [hp] at this
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (f := fun s => ∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi, f s t u)
    (C := K * (2 * Real.pi) * (2 * Real.pi)) (fun s _ => h2 s)
  rw [hp] at this
  calc _ ≤ _ := this
    _ = _ := by ring

theorem I1 (p : ℤ) : (∫ s in (0 : ℝ)..2 * Real.pi, (Circle.exp s : ℂ) ^ p) =
    if p = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hp : p = 0
  · subst hp; simp
  have e : ∀ s : ℝ, (Circle.exp s : ℂ) ^ p = Complex.exp (((p : ℂ) * Complex.I) * s) := by
    intro s
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; ring
  have hc : (p : ℂ) * Complex.I ≠ 0 := by simp [hp]
  simp_rw [e]
  rw [integral_exp_mul_complex hc, if_neg hp]
  have e1 : Complex.exp ((p : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have := Complex.exp_int_mul_two_pi_mul_I p
    rw [← this]; congr 1; push_cast; ring
  rw [e1]; simp

theorem T3_mono (p q r : ℤ) : T3 (fun s t u => (Circle.exp s : ℂ) ^ p * (Circle.exp t : ℂ) ^ q * (Circle.exp u : ℂ) ^ r) =
    if p = 0 ∧ q = 0 ∧ r = 0 then (2 * Real.pi : ℂ) ^ 3 else 0 := by
  simp only [T3, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, I1]
  by_cases h1 : p = 0 <;> by_cases h2 : q = 0 <;> by_cases h3 : r = 0 <;> simp [h1, h2, h3]
  ring

theorem C3_mono (p q r : ℤ) : C3 (fun s t u => (Circle.exp s : ℂ) ^ p * (Circle.exp t : ℂ) ^ q * (Circle.exp u : ℂ) ^ r) := by
  have h : ∀ k : ℤ, Continuous fun s : ℝ => (Circle.exp s : ℂ) ^ k := fun k =>
    Continuous.zpow₀ ((continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp Circle.exp.continuous) k (fun s => Or.inl (Circle.coe_ne_zero _))
  exact (((h p).comp continuous_fst).mul ((h q).comp (continuous_fst.comp continuous_snd))).mul
    ((h r).comp (continuous_snd.comp continuous_snd))

end TorusSchurOrthogonality
end CyclicBaseChange
end
end
section
open Filter Topology Set
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange
namespace TorusSchurOrthogonality

def sg : Fin 6 → ℤ := ![1, -1, -1, 1, 1, -1]
def eP (A B : ℤ) : Fin 6 → ℤ := ![A, A, B, 0, B, 0]
def eQ (A B : ℤ) : Fin 6 → ℤ := ![B, 0, A, A, 0, B]
def eR (A B : ℤ) : Fin 6 → ℤ := ![0, B, 0, B, A, A]

def al (A B : ℤ) (x y z : ℂ) : ℂ := ∑ i, (sg i : ℂ) * (x ^ eP A B i * y ^ eQ A B i * z ^ eR A B i)

theorem alternant_eq_expansion (A B : ℤ) (x y z : ℂ) : al A B x y z =
    x ^ A * y ^ B - x ^ A * z ^ B - x ^ B * y ^ A + y ^ A * z ^ B + x ^ B * z ^ A - y ^ B * z ^ A := by
  simp [al, Fin.sum_univ_six, sg, eP, eQ, eR]
  ring

theorem dl (x y z : ℂ) : (x - y) * (x - z) * (y - z) = al 2 1 x y z := by
  rw [alternant_eq_expansion]
  simp only [zpow_ofNat]
  ring

theorem wy (a b : ℕ) (x y z : ℂ) : x ^ (a + b + 2) * (y ^ (b + 1) - z ^ (b + 1)) - y ^ (a + b + 2) * (x ^ (b + 1) - z ^ (b + 1)) +
      z ^ (a + b + 2) * (x ^ (b + 1) - y ^ (b + 1)) = al ((a + b + 2 : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ) x y z := by
  rw [alternant_eq_expansion]
  simp only [zpow_natCast]
  ring

theorem zpow_sub_sub_natCast {x : ℂ} (hx : x ≠ 0) (p p' : ℤ) (m : ℕ) : x ^ (p - p' - m) = x ^ p * x⁻¹ ^ p' * (x ^ m)⁻¹ := by
  rw [zpow_sub₀ hx, zpow_sub₀ hx, inv_zpow, zpow_natCast]
  rfl

theorem alternant_mul_eq_double_sum {x y z : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (A B C D : ℤ) (m : ℕ) :
    al A B x y z * al C D x⁻¹ y⁻¹ z⁻¹ * ((x * y * z) ^ m)⁻¹ = ∑ i, ∑ j, ((sg i * sg j : ℤ) : ℂ) *
      (x ^ (eP A B i - eP C D j - m) * y ^ (eQ A B i - eQ C D j - m) * z ^ (eR A B i - eR C D j - m)) := by
  unfold al
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zpow_sub_sub_natCast hx, zpow_sub_sub_natCast hy, zpow_sub_sub_natCast hz, mul_pow, mul_pow, mul_inv, mul_inv]
  push_cast
  ring

theorem pt (hP : Pieri) (a b m : ℕ) (x y z : Circle) :
    chi a b m x y z * ((‖((x : ℂ) - y) * ((x : ℂ) - z) * ((y : ℂ) - z)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, ((sg i * sg j : ℤ) : ℂ) *
      ((x : ℂ) ^ (eP ((a + b + 2 : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ) i - eP 2 1 j - m) *
       (y : ℂ) ^ (eQ ((a + b + 2 : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ) i - eQ 2 1 j - m) *
       (z : ℂ) ^ (eR ((a + b + 2 : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ) i - eR 2 1 j - m)) := by
  have hw := (hP a b x y z).2.2.2.2.2.2.2.2.2
  rw [wy] at hw
  rw [← alternant_mul_eq_double_sum (Circle.coe_ne_zero x) (Circle.coe_ne_zero y) (Circle.coe_ne_zero z), ← hw]
  have hc : ∀ w : Circle, conj (w : ℂ) = (w : ℂ)⁻¹ := fun w => by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
  have hn : ((‖((x : ℂ) - y) * ((x : ℂ) - z) * ((y : ℂ) - z)‖ ^ 2 : ℝ) : ℂ) =
      (((x : ℂ) - y) * ((x : ℂ) - z) * ((y : ℂ) - z)) * al 2 1 (x : ℂ)⁻¹ (y : ℂ)⁻¹ (z : ℂ)⁻¹ := by
    rw [← dl, ← hc, ← hc, ← hc, ← map_sub, ← map_sub, ← map_sub, ← map_mul, ← map_mul, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [hn, chi, div_eq_mul_inv]
  ring

theorem tripleIntegral_sum_monomials (c : Fin 6 → Fin 6 → ℂ) (p q r : Fin 6 → Fin 6 → ℤ) :
    T3 (fun s t u => ∑ i, ∑ j, c i j * ((Circle.exp s : ℂ) ^ p i j * (Circle.exp t : ℂ) ^ q i j * (Circle.exp u : ℂ) ^ r i j)) =
      ∑ i, ∑ j, c i j * if p i j = 0 ∧ q i j = 0 ∧ r i j = 0 then (2 * Real.pi : ℂ) ^ 3 else 0 := by
  have h1 : ∀ i j, C3 (fun s t u => c i j * ((Circle.exp s : ℂ) ^ p i j * (Circle.exp t : ℂ) ^ q i j * (Circle.exp u : ℂ) ^ r i j)) :=
    fun i j => continuous_const.mul (C3_mono _ _ _)
  have h2 := fun i => T3_sum Finset.univ _ fun j _ => h1 i j
  rw [(T3_sum Finset.univ _ fun i _ => (h2 i).2).1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h2 i).1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [T3_mul, T3_mono]

theorem zc (A B : ℤ) (i : Fin 6) : eP A B i = 0 ∨ eQ A B i = 0 ∨ eR A B i = 0 := by
  fin_cases i <;> simp [eP, eQ, eR]

theorem nn (j : Fin 6) : 0 ≤ eP 2 1 j ∧ 0 ≤ eQ 2 1 j ∧ 0 ≤ eR 2 1 j := by
  fin_cases j <;> simp [eP, eQ, eR]

theorem orth : SchurCharacterOrthogonalityGL3 := by
  intro hP a b m h
  have e : WeylIntegralUnitaryThree (chi a b m) = (6 * (2 * Real.pi) ^ 3 : ℂ)⁻¹ * T3 (fun s t u => ∑ i, ∑ j, ((sg i * sg j : ℤ) : ℂ) *
      ((Circle.exp s : ℂ) ^ (eP ((a + b + 2 : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ) i - eP 2 1 j - m) *
       (Circle.exp t : ℂ) ^ (eQ ((a + b + 2 : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ) i - eQ 2 1 j - m) *
       (Circle.exp u : ℂ) ^ (eR ((a + b + 2 : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ) i - eR 2 1 j - m))) := by
    unfold WeylIntegralUnitaryThree T3
    simp only [pt hP]
  rw [e, tripleIntegral_sum_monomials]
  by_cases hab : a + b = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    obtain rfl : m = 0 := by omega
    have hK : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    rw [if_pos rfl]
    simp [Fin.sum_univ_six, sg, eP, eQ, eR]
    field_simp
    norm_num
  · rw [if_neg hab]
    have hm : 1 ≤ m := by omega
    have z0 : ∀ i j, ¬ (eP ((a + b + 2 : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ) i - eP 2 1 j - m = 0 ∧
        eQ ((a + b + 2 : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ) i - eQ 2 1 j - m = 0 ∧
        eR ((a + b + 2 : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ) i - eR 2 1 j - m = 0) := by
      intro i j
      have h1 := zc ((a + b + 2 : ℕ) : ℤ) ((b + 1 : ℕ) : ℤ) i
      have h2 := nn j
      omega
    rw [Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [if_neg (z0 i j), mul_zero], mul_zero]

end TorusSchurOrthogonality
end CyclicBaseChange
end
end
section
open Filter Topology Set
open scoped Classical
noncomputable section
namespace CyclicBaseChange
namespace TorusSchurOrthogonality

def wt (s t u : ℝ) : ℂ := ((‖((Circle.exp s : ℂ) - Circle.exp t) * ((Circle.exp s : ℂ) - Circle.exp u) *
      ((Circle.exp t : ℂ) - Circle.exp u)‖ ^ 2 : ℝ) : ℂ)

def IsContinuousOnTorus (Φ : Circle → Circle → Circle → ℂ) : Prop := Continuous (fun p : Circle × Circle × Circle => Φ p.1 p.2.1 p.2.2)

theorem weylIntegral_eq_tripleIntegral (Φ : Circle → Circle → Circle → ℂ) : WeylIntegralUnitaryThree Φ = (6 * (2 * Real.pi) ^ 3 : ℂ)⁻¹ *
    T3 (fun s t u => Φ (.exp s) (.exp t) (.exp u) * wt s t u) := rfl

theorem cE : Continuous fun s : ℝ => (Circle.exp s : ℂ) :=
  (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp Circle.exp.continuous

theorem wt_c : C3 wt := by
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => (Circle.exp p.1 : ℂ) := cE.comp continuous_fst
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => (Circle.exp p.2.1 : ℂ) := cE.comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous fun p : ℝ × ℝ × ℝ => (Circle.exp p.2.2 : ℂ) := cE.comp (continuous_snd.comp continuous_snd)
  exact Complex.continuous_ofReal.comp ((((h1.sub h2).mul (h1.sub h3)).mul (h2.sub h3)).norm.pow 2)

theorem continuous_comp_exp_mul_weight {Φ : Circle → Circle → Circle → ℂ} (h : IsContinuousOnTorus Φ) :
    C3 (fun s t u => Φ (.exp s) (.exp t) (.exp u) * wt s t u) := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ => ((Circle.exp p.1, Circle.exp p.2.1, Circle.exp p.2.2) : Circle × Circle × Circle) :=
    (Circle.exp.continuous.comp continuous_fst).prodMk
      ((Circle.exp.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (Circle.exp.continuous.comp (continuous_snd.comp continuous_snd)))
  exact (Continuous.comp (g := fun p : Circle × Circle × Circle => Φ p.1 p.2.1 p.2.2) h hc).mul wt_c

theorem wt_le (s t u : ℝ) : ‖wt s t u‖ ≤ 64 := by
  have h : ∀ a b : Circle, ‖(a : ℂ) - b‖ ≤ 2 := fun a b => by
    have := norm_sub_le (a : ℂ) b
    rw [Circle.norm_coe, Circle.norm_coe] at this
    linarith
  have h8 : ‖((Circle.exp s : ℂ) - Circle.exp t) * ((Circle.exp s : ℂ) - Circle.exp u) *
      ((Circle.exp t : ℂ) - Circle.exp u)‖ ≤ 8 := by
    rw [norm_mul, norm_mul]
    have h1 := h (.exp s) (.exp t)
    have h2 := h (.exp s) (.exp u)
    have h3 := h (.exp t) (.exp u)
    calc _ ≤ (2 : ℝ) * 2 * 2 := by gcongr
      _ = 8 := by norm_num
  rw [wt, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ (8 : ℝ) ^ 2 := by gcongr
    _ = 64 := by norm_num

theorem weylIntegral_add {Φ Ψ : Circle → Circle → Circle → ℂ} (h1 : IsContinuousOnTorus Φ) (h2 : IsContinuousOnTorus Ψ) :
    WeylIntegralUnitaryThree (fun a b c => Φ a b c + Ψ a b c) = WeylIntegralUnitaryThree Φ + WeylIntegralUnitaryThree Ψ := by
  simp only [weylIntegral_eq_tripleIntegral, add_mul]
  rw [T3_add (continuous_comp_exp_mul_weight h1) (continuous_comp_exp_mul_weight h2), mul_add]

theorem weylIntegral_sum_mul {κ : Type} (S : Finset κ) (c : κ → ℂ) (f : κ → Circle → Circle → Circle → ℂ) (h : ∀ i ∈ S, IsContinuousOnTorus (f i)) :
    WeylIntegralUnitaryThree (fun a b d => ∑ i ∈ S, c i * f i a b d) = ∑ i ∈ S, c i * WeylIntegralUnitaryThree (f i) := by
  simp only [weylIntegral_eq_tripleIntegral, Finset.sum_mul, mul_assoc]
  rw [(T3_sum S (fun i s t u => c i * (f i (.exp s) (.exp t) (.exp u) * wt s t u))
    fun i hi => continuous_const.mul (continuous_comp_exp_mul_weight (h i hi))).1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T3_mul]
  ring

theorem norm_weylIntegral_le {Φ : Circle → Circle → Circle → ℂ} {K : ℝ} (h : ∀ a b c, ‖Φ a b c‖ ≤ K) : ‖WeylIntegralUnitaryThree Φ‖ ≤ 11 * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h 1 1 1)
  have hb : ∀ s t u, ‖Φ (.exp s) (.exp t) (.exp u) * wt s t u‖ ≤ K * 64 := fun s t u => by
    rw [norm_mul]
    exact mul_le_mul (h _ _ _) (wt_le s t u) (norm_nonneg _) hK
  have hT := T3_norm hb
  have hn : ‖(6 * (2 * Real.pi) ^ 3 : ℂ)⁻¹‖ = (6 * (2 * Real.pi) ^ 3 : ℝ)⁻¹ := by
    rw [show (6 * (2 * Real.pi) ^ 3 : ℂ) = ((6 * (2 * Real.pi) ^ 3 : ℝ) : ℂ) by push_cast; ring, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hp : (0 : ℝ) < 6 * (2 * Real.pi) ^ 3 := by positivity
  rw [weylIntegral_eq_tripleIntegral, norm_mul, hn, inv_mul_le_iff₀ hp]
  refine hT.trans ?_
  have hq : (0 : ℝ) ≤ (2 * Real.pi) ^ 3 := by positivity
  nlinarith [mul_nonneg hK hq]

theorem schur_sum (a b : ℕ) (x y z : ℂ) : (schur a b x y z).sum = ∑ i ∈ Finset.Icc b (a + b), ∑ j ∈ Finset.Icc 0 b,
    ∑ k ∈ Finset.Icc j i, x ^ k * y ^ (i + j - k) * z ^ (a + 2 * b - (i + j)) := by
  simp only [schur, Multiset.sum_bind]
  rfl

theorem chi_c (a b m : ℕ) : IsContinuousOnTorus (chi a b m) := by
  have h1 : Continuous fun p : Circle × Circle × Circle => (p.1 : ℂ) :=
    (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp continuous_fst
  have h2 : Continuous fun p : Circle × Circle × Circle => (p.2.1 : ℂ) :=
    (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous fun p : Circle × Circle × Circle => (p.2.2 : ℂ) :=
    (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp (continuous_snd.comp continuous_snd)
  unfold IsContinuousOnTorus chi
  simp only [schur_sum]
  refine Continuous.div ?_ (((h1.mul h2).mul h3).pow m) fun p => ?_
  · exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      ((h1.pow _).mul (h2.pow _)).mul (h3.pow _)
  · exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)) (Circle.coe_ne_zero _))

theorem avg {ι : Type} (F : Finset ι) (u w : ι → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, ‖u v - w v‖ ≤ δ) :
    ‖(∑ v ∈ F, u v) / (F.card : ℂ) - (∑ v ∈ F, w v) / (F.card : ℂ)‖ ≤ δ := by
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos F.card with h0 | h0
  · simp [h0, hδ]
  · rw [div_le_iff₀ (by exact_mod_cast h0)]
    calc _ ≤ ∑ v ∈ F, δ := norm_sum_le_of_le _ fun v _ => h v
      _ = _ := by simp [mul_comm]

theorem mean_lin {ι κ : Type} (T : ℕ → Finset ι) (S : Finset κ) (c m : κ → ℂ) (f : κ → ι → ℂ)
    (h : ∀ i ∈ S, Mean T (f i) (m i)) : Mean T (fun v => ∑ i ∈ S, c i * f i v) (∑ i ∈ S, c i * m i) := by
  have := tendsto_finsetSum S fun i hi => (h i hi).const_mul (c i)
  refine this.congr fun X => ?_
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

theorem mean_one {ι : Type} (T : ℕ → Finset ι) (hT : Tendsto (fun X => (T X).card) atTop atTop) :
    Mean T (fun _ => 1) 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hT.eventually_ge_atTop 1] with X hX
  have : ((T X).card : ℂ) ≠ 0 := by exact_mod_cast (by omega : (T X).card ≠ 0)
  simp [this]

theorem weyl : Weyl3A := by
  intro hP hO hD ι T x y z hT hM Φ hΦ
  have hW : IsContinuousOnTorus Φ := hΦ.1
  have hchi : ∀ a b m : ℕ, a + 2 * b = 3 * m →
      Mean T (fun v => chi a b m (x v) (y v) (z v)) (WeylIntegralUnitaryThree (chi a b m)) := by
    intro a b m h
    rw [hO hP a b m h]
    by_cases hab : a + b = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      obtain rfl : m = 0 := by omega
      have e : ∀ v, chi 0 0 0 (x v) (y v) (z v) = 1 := fun v => by
        simp [chi, (hP 0 0 (x v) (y v) (z v)).2.2.2.2.2.1]
      simp only [e]
      simpa using mean_one T hT
    · rw [if_neg hab]
      exact hM a b m h hab
  unfold Mean
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, c, hS, hb⟩ := hD hP Φ hΦ (ε / 24) (by positivity)
  set P : Circle → Circle → Circle → ℂ := fun a b d => ∑ p ∈ S, c p * chi p.1 p.2.1 p.2.2 a b d with hPdef
  have hcs : ∀ p ∈ S, IsContinuousOnTorus (chi p.1 p.2.1 p.2.2) := fun p _ => chi_c _ _ _
  have hPc : IsContinuousOnTorus P := continuous_finsetSum _ fun p hp => continuous_const.mul (hcs p hp)
  have hPm : Mean T (fun v => P (x v) (y v) (z v)) (WeylIntegralUnitaryThree P) := by
    rw [hPdef, weylIntegral_sum_mul S c _ hcs]
    exact mean_lin T S c _ _ fun p hp => hchi _ _ _ (hS p hp)
  have hDc : IsContinuousOnTorus (fun a b d => Φ a b d - P a b d) := Continuous.sub hW hPc
  have hsplit : WeylIntegralUnitaryThree Φ = WeylIntegralUnitaryThree (fun a b d => Φ a b d - P a b d) + WeylIntegralUnitaryThree P := by
    rw [← weylIntegral_add hDc hPc]
    simp
  have hDn : ‖WeylIntegralUnitaryThree (fun a b d => Φ a b d - P a b d)‖ ≤ 11 * (ε / 24) := norm_weylIntegral_le hb
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hPm (ε / 2) (by positivity)
  refine ⟨N, fun X hX => ?_⟩
  have h1 := hN X hX
  have h2 := avg (T X) (fun v => Φ (x v) (y v) (z v)) (fun v => P (x v) (y v) (z v))
    (by positivity : 0 ≤ ε / 24) fun v => hb _ _ _
  rw [dist_eq_norm] at h1 ⊢
  rw [hsplit]
  set A := (∑ v ∈ T X, Φ (x v) (y v) (z v)) / ((T X).card : ℂ)
  set B := (∑ v ∈ T X, P (x v) (y v) (z v)) / ((T X).card : ℂ)
  have e : A - (WeylIntegralUnitaryThree (fun a b d => Φ a b d - P a b d) + WeylIntegralUnitaryThree P) =
      (A - B) + (B - WeylIntegralUnitaryThree P) - WeylIntegralUnitaryThree (fun a b d => Φ a b d - P a b d) := by ring
  rw [e]
  calc _ ≤ ‖(A - B) + (B - WeylIntegralUnitaryThree P)‖ + ‖WeylIntegralUnitaryThree (fun a b d => Φ a b d - P a b d)‖ := norm_sub_le _ _
    _ ≤ ‖A - B‖ + ‖B - WeylIntegralUnitaryThree P‖ + ‖WeylIntegralUnitaryThree (fun a b d => Φ a b d - P a b d)‖ := by gcongr; exact norm_add_le _ _
    _ < ε := by linarith

end TorusSchurOrthogonality
end CyclicBaseChange
end
end
section
namespace CyclicBaseChange

theorem schurCharacterOrthogonalityGL3_holds : SchurCharacterOrthogonalityGL3 := TorusSchurOrthogonality.orth

theorem weyl3A : Weyl3A := TorusSchurOrthogonality.weyl

end CyclicBaseChange
end
section
open Filter Topology Set
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange
namespace SchurSpanDensity

abbrev TT := Circle × Circle × Circle

def e1 (u : TT) : ℂ := (u.1 : ℂ) + u.2.1 + u.2.2
def e3 (u : TT) : ℂ := (u.1 : ℂ) * u.2.1 * u.2.2
def S (a b : ℕ) (u : TT) : ℂ := (schur a b u.1 u.2.1 u.2.2).sum
def G (p : ℕ × ℕ × ℤ) (u : TT) : ℂ := S p.1 p.2.1 u * e3 u ^ p.2.2
def W : Submodule ℂ (TT → ℂ) := Submodule.span ℂ (Set.range G)
def cj (w : TT → ℂ) (u : TT) : ℂ := conj (w u)

lemma G_mem (p) : G p ∈ W := Submodule.subset_span ⟨p, rfl⟩

lemma e3_ne (u : TT) : e3 u ≠ 0 := by simp [e3]

lemma multiset_sum_map_const_mul (c : ℂ) (s : Multiset ℂ) : (s.map (c * ·)).sum = c * s.sum := by
  simpa using Multiset.sum_map_mul_left (a := c) (s := s) (f := id)

lemma sum_tensor_triple (x y z : ℂ) (s : Multiset ℂ) : (tn {x, y, z} s).sum = (x + y + z) * s.sum := by
  simp [tn, Multiset.insert_eq_cons, multiset_sum_map_const_mul]
  ring

lemma e1_S (hP : Pieri) (a b : ℕ) (u : TT) : e1 u * S a b u = S (a + 1) b u +
    (if a ≠ 0 then S (a - 1) (b + 1) u else 0) + (if b ≠ 0 then e3 u * S a (b - 1) u else 0) := by
  have h := congrArg Multiset.sum (hP a b u.1 u.2.1 u.2.2).1
  rw [sum_tensor_triple] at h
  simp only [e1, S, e3]
  rw [h]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, multiset_sum_map_const_mul]

lemma stable (f : TT → ℂ) (h : ∀ p, f * G p ∈ W) : ∀ w ∈ W, f * w ∈ W := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => obtain ⟨p, rfl⟩ := hx; exact h p
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact W.smul_mem c hx

lemma W_e1 (hP : Pieri) : ∀ w ∈ W, e1 * w ∈ W := by
  refine stable _ fun ⟨a, b, n⟩ => ?_
  have : e1 * G (a, b, n) = G (a + 1, b, n) + (if a ≠ 0 then G (a - 1, b + 1, n) else 0) +
      (if b ≠ 0 then G (a, b - 1, n + 1) else 0) := by
    funext u
    have h := e1_S hP a b u
    have h3 := e3_ne u
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp only [ha, hb, G, Pi.mul_apply, Pi.add_apply, ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false,
        Pi.zero_apply, zpow_add₀ h3, zpow_one] at h ⊢ <;> linear_combination (e3 u ^ n) * h
  rw [this]
  refine W.add_mem (W.add_mem (G_mem _) ?_) ?_
  · split_ifs
    · exact G_mem _
    · exact W.zero_mem
  · split_ifs
    · exact G_mem _
    · exact W.zero_mem

lemma W_e3 : ∀ w ∈ W, e3 * w ∈ W := by
  refine stable _ fun ⟨a, b, n⟩ => ?_
  have : e3 * G (a, b, n) = G (a, b, n + 1) := by
    funext u
    simp only [G, Pi.mul_apply, zpow_add₀ (e3_ne u), zpow_one]
    ring
  rw [this]; exact G_mem _

lemma mem_schur_norm {a b : ℕ} {x y z : Circle} {t : ℂ} (h : t ∈ schur a b x y z) : ‖t‖ = 1 := by
  simp only [schur, Multiset.mem_bind, Multiset.mem_map] at h
  obtain ⟨i, _, j, _, k, _, rfl⟩ := h
  simp [Circle.norm_coe]

lemma conj_S (hP : Pieri) (a b : ℕ) (u : TT) : conj (S a b u) = e3 u ^ (-(a + b : ℤ)) * S b a u := by
  have hx : (u.1 : ℂ) ≠ 0 := by simp
  have hy : (u.2.1 : ℂ) ≠ 0 := by simp
  have hz : (u.2.2 : ℂ) ≠ 0 := by simp
  have h := congrArg Multiset.sum ((hP a b u.1 u.2.1 u.2.2).2.1 hx hy hz)
  rw [multiset_sum_map_const_mul] at h
  have h2 : conj (S a b u) = ((schur a b u.1 u.2.1 u.2.2).map (·⁻¹)).sum := by
    simp only [S]
    rw [map_multiset_sum]
    congr 1
    refine Multiset.map_congr rfl fun t ht => ?_
    have := mem_schur_norm ht
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, this]
    simp
  rw [h2, h]
  simp only [S, e3]
  congr 1
  rw [zpow_neg]
  norm_cast

lemma conj_e3 (u : TT) : conj (e3 u) = (e3 u)⁻¹ := by
  simp only [e3, map_mul, ← Circle.coe_inv_eq_conj, mul_inv, Circle.coe_inv]

lemma W_conj (hP : Pieri) : ∀ w ∈ W, cj w ∈ W := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨a, b, n⟩, rfl⟩ := hx
    have : cj (G (a, b, n)) = G (b, a, -(a + b : ℤ) - n) := by
      funext u
      simp only [cj, G, map_mul, map_zpow₀, conj_S hP, conj_e3, sub_eq_add_neg, zpow_add₀ (e3_ne u), zpow_neg, inv_zpow]
      ring
    rw [this]; exact G_mem _
  | zero => convert W.zero_mem using 1; funext u; simp [cj]
  | add x y _ _ hx hy =>
    convert W.add_mem hx hy using 1; funext u; simp [cj]
  | smul c x _ hx =>
    convert W.smul_mem (conj c) hx using 1; funext u; simp [cj]

lemma one_mem (hP : Pieri) : (1 : TT → ℂ) ∈ W := by
  have : (1 : TT → ℂ) = G (0, 0, 0) := by
    funext u
    simp [G, S, (hP 0 0 u.1 u.2.1 u.2.2).2.2.2.2.2.1]
  rw [this]; exact G_mem _

def B (hP : Pieri) : StarSubalgebra ℂ C(TT, ℂ) where
  carrier := {f | ∀ w ∈ W, (f : TT → ℂ) * w ∈ W}
  mul_mem' := by
    intro f g hf hg w hw
    rw [ContinuousMap.coe_mul, mul_assoc]
    exact hf _ (hg _ hw)
  add_mem' := by
    intro f g hf hg w hw
    rw [ContinuousMap.coe_add, add_mul]
    exact W.add_mem (hf _ hw) (hg _ hw)
  algebraMap_mem' := by
    intro r w hw
    convert W.smul_mem r hw using 1
    funext u
    simp [Algebra.algebraMap_eq_smul_one]
  star_mem' := by
    intro f hf w hw
    convert W_conj hP _ (hf _ (W_conj hP _ hw)) using 1
    funext u
    simp [cj]

def e1c : C(TT, ℂ) := ⟨e1, by unfold e1; fun_prop⟩
def e3ContinuousMap : C(TT, ℂ) := ⟨e3, by unfold e3; fun_prop⟩

lemma esymm_one_mem_schurAlgebra (hP : Pieri) : e1c ∈ B hP := W_e1 hP
lemma esymm_three_mem_schurAlgebra (hP : Pieri) : e3ContinuousMap ∈ B hP := W_e3

end SchurSpanDensity
end CyclicBaseChange
end
end
section
open Filter Topology Set
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange
namespace SchurSpanDensity

lemma two_roots {y z b c : ℂ} (h1 : y + z = b + c) (h2 : y * z = b * c) : (b = y ∧ c = z) ∨ (b = z ∧ c = y) := by
  have h : (b - y) * (b - z) = 0 := by linear_combination (-b) * h1 + h2
  rcases mul_eq_zero.mp h with h | h
  · left
    have hb : b = y := sub_eq_zero.mp h
    subst hb
    exact ⟨rfl, (add_left_cancel h1).symm⟩
  · right
    have hb : b = z := sub_eq_zero.mp h
    subst hb
    exact ⟨rfl, by linear_combination -h1⟩

lemma three_roots {x y z a b c : ℂ} (h1 : x + y + z = a + b + c) (h2 : x * y + y * z + z * x = a * b + b * c + c * a)
    (h3 : x * y * z = a * b * c) : (a = x ∧ ((b = y ∧ c = z) ∨ (b = z ∧ c = y))) ∨
      (a = y ∧ ((b = x ∧ c = z) ∨ (b = z ∧ c = x))) ∨ (a = z ∧ ((b = x ∧ c = y) ∨ (b = y ∧ c = x))) := by
  have h : (a - x) * ((a - y) * (a - z)) = 0 := by linear_combination (-(a ^ 2)) * h1 + a * h2 - h3
  rcases mul_eq_zero.mp h with h | h
  · have ha : a = x := sub_eq_zero.mp h
    subst ha
    exact Or.inl ⟨rfl, two_roots (by linear_combination h1) (by linear_combination h2 - a * h1)⟩
  rcases mul_eq_zero.mp h with h | h
  · have ha : a = y := sub_eq_zero.mp h
    subst ha
    exact Or.inr (Or.inl ⟨rfl, two_roots (by linear_combination h1) (by linear_combination h2 - a * h1)⟩)
  · have ha : a = z := sub_eq_zero.mp h
    subst ha
    exact Or.inr (Or.inr ⟨rfl, two_roots (by linear_combination h1) (by linear_combination h2 - a * h1)⟩)

lemma e2_eq (u : TT) : (u.1 : ℂ) * u.2.1 + u.2.1 * u.2.2 + u.2.2 * u.1 = conj (e1 u) * e3 u := by
  have hc : ∀ t : Circle, conj (t : ℂ) * t = 1 := fun t => by
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul]; simp
  have hx := hc u.1
  have hy := hc u.2.1
  have hz := hc u.2.2
  simp only [e1, e3, map_add]
  linear_combination (-((u.2.1 : ℂ) * u.2.2)) * hx - ((u.1 : ℂ) * u.2.2) * hy - ((u.1 : ℂ) * u.2.1) * hz

def pp (u : TT) : ℂ × ℂ := (e1 u, e3 u)

lemma continuous_auxiliaryTorusFunction : Continuous pp := e1c.continuous.prodMk e3ContinuousMap.continuous

lemma cls_eq {Φ : Circle → Circle → Circle → ℂ} (hΦ : IsClassFunctionPU3 Φ) (u v : TT) (h : pp u = pp v) :
    Φ u.1 u.2.1 u.2.2 = Φ v.1 v.2.1 v.2.2 := by
  obtain ⟨x, y, z⟩ := u
  obtain ⟨a, b, c⟩ := v
  have h1 : e1 (x, y, z) = e1 (a, b, c) := congrArg Prod.fst h
  have h3 : e3 (x, y, z) = e3 (a, b, c) := congrArg Prod.snd h
  have h2 := e2_eq (x, y, z)
  rw [h1, h3, ← e2_eq (a, b, c)] at h2
  have hs := hΦ.2.1
  have r := three_roots h1 h2 h3
  simp only [Circle.coe_inj] at r
  rcases r with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rfl
  · exact (hs _ _ _).2
  · exact (hs _ _ _).1
  · exact (hs _ _ _).1.trans (hs _ _ _).2
  · exact (hs _ _ _).2.trans (hs _ _ _).1
  · exact (hs _ _ _).1.trans ((hs _ _ _).2.trans (hs _ _ _).1)

lemma approx (hP : Pieri) (Ψ : C(TT, ℂ)) (hs : ∀ u v, pp u = pp v → Ψ u = Ψ v) (ε : ℝ) (hε : 0 < ε) :
    ∃ w ∈ W, ∀ u, ‖Ψ u - w u‖ ≤ ε := by
  haveI : CompactSpace (range pp) := isCompact_iff_compactSpace.mp (isCompact_range continuous_auxiliaryTorusFunction)
  let q : C(TT, range pp) := ⟨rangeFactorization pp, continuous_auxiliaryTorusFunction.subtype_mk _⟩
  have hsurj : Function.Surjective q := rangeFactorization_surjective
  have hq : Topology.IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hsurj
  let Ψ' : range pp → ℂ := fun k => Ψ (Function.surjInv hsurj k)
  have hΨ : ∀ u, Ψ' (q u) = Ψ u := fun u => hs _ _ (congrArg Subtype.val (Function.surjInv_eq hsurj (q u)))
  have hc : Continuous Ψ' := by
    rw [hq.continuous_iff]
    have : Ψ' ∘ q = Ψ := funext hΨ
    rw [this]
    exact Ψ.continuous
  let A : StarSubalgebra ℂ C(range pp, ℂ) := (B hP).comap (ContinuousMap.compStarAlgHom' ℂ ℂ q)
  have hfst : (⟨fun k => k.1.1, by fun_prop⟩ : C(range pp, ℂ)) ∈ A := esymm_one_mem_schurAlgebra hP
  have hsnd : (⟨fun k => k.1.2, by fun_prop⟩ : C(range pp, ℂ)) ∈ A := esymm_three_mem_schurAlgebra hP
  have hsep : A.SeparatesPoints := by
    intro k l hkl
    by_cases h : k.1.1 = l.1.1
    · refine ⟨_, ⟨_, hsnd, rfl⟩, fun h' => hkl (Subtype.ext (Prod.ext h h'))⟩
    · exact ⟨_, ⟨_, hfst, rfl⟩, h⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmem : (⟨Ψ', hc⟩ : C(range pp, ℂ)) ∈ closure (A : Set C(range pp, ℂ)) := by
    rw [← StarSubalgebra.topologicalClosure_coe, htop]
    trivial
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨(g.comp q : C(TT, ℂ)) * 1, ?_, fun u => ?_⟩
  · exact hg 1 (one_mem hP)
  · have := ContinuousMap.norm_coe_le_norm ((⟨Ψ', hc⟩ : C(range pp, ℂ)) - g) (q u)
    rw [dist_eq_norm] at hd
    simpa [hΨ] using this.trans hd.le

end SchurSpanDensity
end CyclicBaseChange
end
end
section
open Filter Topology Set
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange
namespace SchurSpanDensity

def zt (N : ℕ) : Circle := Circle.exp (2 * Real.pi / N)

lemma isPrimitiveRoot_standardRootOfUnity {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (zt N : ℂ) N := by
  have := Complex.isPrimitiveRoot_exp N hN
  convert this using 1
  simp only [zt, Circle.coe_exp]
  congr 1
  push_cast
  ring

def sc (c : Circle) (u : TT) : TT := (c * u.1, c * u.2.1, c * u.2.2)

def RootOfUnityAverage (N : ℕ) (f : TT → ℂ) (u : TT) : ℂ := (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, f (sc (zt N ^ k) u)

def deg (p : ℕ × ℕ × ℤ) : ℤ := p.1 + 2 * p.2.1 + 3 * p.2.2

lemma S_sc (hP : Pieri) (a b : ℕ) (c : Circle) (u : TT) : S a b (sc c u) = (c : ℂ) ^ (a + 2 * b) * S a b u := by
  have h := (hP a b u.1 u.2.1 u.2.2).2.2.2.2.1 c
  simp only [S, sc, Circle.coe_mul]
  rw [h, multiset_sum_map_const_mul]

lemma e3_sc (c : Circle) (u : TT) : e3 (sc c u) = (c : ℂ) ^ 3 * e3 u := by
  simp only [e3, sc, Circle.coe_mul]
  ring

lemma G_sc (hP : Pieri) (p : ℕ × ℕ × ℤ) (c : Circle) (u : TT) : G p (sc c u) = (c : ℂ) ^ deg p * G p u := by
  obtain ⟨a, b, n⟩ := p
  have hc : (c : ℂ) ≠ 0 := by simp
  simp only [G, S_sc hP, e3_sc, deg]
  rw [mul_zpow, ← zpow_natCast (c : ℂ) 3, ← zpow_mul, ← zpow_natCast (c : ℂ) (a + 2 * b), zpow_add₀ hc]
  push_cast
  ring

lemma Av_G_eq_ite_deg_zero (hP : Pieri) (p : ℕ × ℕ × ℤ) {N : ℕ} (hN : |deg p| < N) (u : TT) :
    RootOfUnityAverage N (G p) u = if deg p = 0 then G p u else 0 := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    have := abs_nonneg (deg p)
    simp at hN
    omega
  have hN0' : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hz : (zt N : ℂ) ≠ 0 := by simp
  have hterm : ∀ k : ℕ, G p (sc (zt N ^ k) u) = ((zt N : ℂ) ^ deg p) ^ k * G p u := fun k => by
    rw [G_sc hP, Circle.coe_pow, ← zpow_natCast (zt N : ℂ) k, ← zpow_mul, ← zpow_natCast _ k, ← zpow_mul, mul_comm (k : ℤ)]
  simp only [RootOfUnityAverage, hterm, ← Finset.sum_mul]
  split_ifs with hd
  · simp [hd]
    field_simp
  · have hne : (zt N : ℂ) ^ deg p ≠ 1 := fun h1 => by
      have := ((isPrimitiveRoot_standardRootOfUnity hN0).zpow_eq_one_iff_dvd _).mp h1
      exact hd (Int.eq_zero_of_abs_lt_dvd this hN)
    have hone : ((zt N : ℂ) ^ deg p) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, (isPrimitiveRoot_standardRootOfUnity hN0).pow_eq_one, one_zpow]
    have hs : ∑ k ∈ Finset.range N, ((zt N : ℂ) ^ deg p) ^ k = 0 := by
      have := geom_sum_mul ((zt N : ℂ) ^ deg p) N
      rw [hone, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)
    simp [hs]

def schurCharacterOnTorus (p : ℕ × ℕ × ℕ) (u : TT) : ℂ := chi p.1 p.2.1 p.2.2 u.1 u.2.1 u.2.2

def D : Submodule ℂ (TT → ℂ) := Submodule.span ℂ (schurCharacterOnTorus '' {p | p.1 + 2 * p.2.1 = 3 * p.2.2})

lemma G_deg0 (p : ℕ × ℕ × ℤ) (h : deg p = 0) : G p ∈ D := by
  obtain ⟨a, b, n⟩ := p
  simp only [deg] at h
  have hm : n = -(((-n).toNat : ℕ) : ℤ) := by omega
  refine Submodule.subset_span ⟨(a, b, (-n).toNat), ?_, ?_⟩
  · show a + 2 * b = 3 * (-n).toNat
    omega
  · funext u
    simp only [schurCharacterOnTorus, chi, G, S, e3]
    conv_rhs => rw [hm, zpow_neg, zpow_natCast]
    rw [div_eq_mul_inv]

lemma eventually_Av_mem_D (hP : Pieri) : ∀ w ∈ W, ∃ N₀ : ℕ, ∀ N, N₀ < N → RootOfUnityAverage N w ∈ D := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    refine ⟨(deg p).natAbs, fun N hN => ?_⟩
    have : RootOfUnityAverage N (G p) = if deg p = 0 then G p else 0 := by
      funext u
      rw [Av_G_eq_ite_deg_zero hP p (by rw [Int.abs_eq_natAbs]; exact_mod_cast hN)]
      split_ifs <;> rfl
    rw [this]
    split_ifs with h
    · exact G_deg0 p h
    · exact D.zero_mem
  | zero =>
    refine ⟨0, fun N _ => ?_⟩
    have : RootOfUnityAverage N 0 = 0 := by funext u; simp [RootOfUnityAverage]
    rw [this]; exact D.zero_mem
  | add x y _ _ hx hy =>
    obtain ⟨n₁, h₁⟩ := hx
    obtain ⟨n₂, h₂⟩ := hy
    refine ⟨max n₁ n₂, fun N hN => ?_⟩
    have : RootOfUnityAverage N (x + y) = RootOfUnityAverage N x + RootOfUnityAverage N y := by
      funext u; simp [RootOfUnityAverage, Finset.sum_add_distrib, mul_add]
    rw [this]
    exact D.add_mem (h₁ N (lt_of_le_of_lt (le_max_left _ _) hN)) (h₂ N (lt_of_le_of_lt (le_max_right _ _) hN))
  | smul c x _ hx =>
    obtain ⟨n₁, h₁⟩ := hx
    refine ⟨n₁, fun N hN => ?_⟩
    have : RootOfUnityAverage N (c • x) = c • RootOfUnityAverage N x := by
      funext u
      simp only [RootOfUnityAverage, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [this]
    exact D.smul_mem c (h₁ N hN)

lemma norm_sub_Av_le_of_invariant {Ψ w : TT → ℂ} (hΨ : ∀ c u, Ψ (sc c u) = Ψ u) {ε : ℝ} (hw : ∀ u, ‖Ψ u - w u‖ ≤ ε) {N : ℕ} (hN : N ≠ 0)
    (u : TT) : ‖Ψ u - RootOfUnityAverage N w u‖ ≤ ε := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h : Ψ u - RootOfUnityAverage N w u = (N : ℂ)⁻¹ * ∑ k ∈ Finset.range N, (Ψ (sc (zt N ^ k) u) - w (sc (zt N ^ k) u)) := by
    simp only [RootOfUnityAverage, hΨ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [h, norm_mul, norm_inv, Complex.norm_natCast]
  have hb : ‖∑ k ∈ Finset.range N, (Ψ (sc (zt N ^ k) u) - w (sc (zt N ^ k) u))‖ ≤ N * ε := by
    simpa using norm_sum_le_of_le (Finset.range N) (fun k _ => hw (sc (zt N ^ k) u))
  calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * (N * ε) := by gcongr
    _ = ε := by field_simp

end SchurSpanDensity

theorem dense3 : Dense3 := by
  intro hP Φ hΦ ε hε
  let Ψ : C(SchurSpanDensity.TT, ℂ) := ⟨fun u => Φ u.1 u.2.1 u.2.2, hΦ.1⟩
  obtain ⟨w, hw, hclose⟩ := SchurSpanDensity.approx hP Ψ (SchurSpanDensity.cls_eq hΦ) ε hε
  obtain ⟨N₀, hN₀⟩ := SchurSpanDensity.eventually_Av_mem_D hP w hw
  have hD := hN₀ (N₀ + 1) (Nat.lt_succ_self _)
  obtain ⟨l, hl, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hD
  refine ⟨l.support, l, fun p hp => hl hp, fun x y z => ?_⟩
  have hinv : ∀ (c : Circle) (u : SchurSpanDensity.TT), Ψ (SchurSpanDensity.sc c u) = Ψ u := fun c u => hΦ.2.2 c _ _ _
  have h := SchurSpanDensity.norm_sub_Av_le_of_invariant hinv hclose (Nat.succ_ne_zero N₀) (x, y, z)
  rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at h
  simpa [SchurSpanDensity.schurCharacterOnTorus, Ψ] using h

end CyclicBaseChange
end
end
