import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Approximation.LinearEquationInLattice
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.DifferenceOfSums.ElementaryUnipotent
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.SchwartzBruhatInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ElementaryConjugateGeneration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation GeneralLinearForms.Proofs₂.MirabolicTowerConvergence GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

section pure
variable {F : Type} [Field F]

def tv (i j : Fin n) (h : i ≠ j) (c : F) : GL (Fin n) F :=
  ⟨transvection i j c, transvection i j (-c), by rw [transvection_mul_transvection_same _ _ h, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same _ _ h, neg_add_cancel, transvection_zero]⟩

theorem comm {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (a b : F) :
    tv i l hil (a * b) = tv i j hij a * tv j l hjl b * (tv i j hij a)⁻¹ * (tv j l hjl b)⁻¹ := by
  apply Units.ext
  show transvection i l (a * b) = transvection i j a * transvection j l b * transvection i j (-a) * transvection j l (-b)
  have hn : ∀ (i j : Fin n) (a : F), single i j (-a) = -single i j a := fun i j a =>
    eq_neg_of_add_eq_zero_right (by rw [← single_add, add_neg_cancel, single_zero])
  simp only [transvection, hn]
  clear hn
  have AB : single i j a * single j l b = single i l (a * b) := single_mul_single_same ..
  have AA : single i j a * single i j a = 0 := single_mul_single_of_ne _ _ _ _ hij.symm _
  have BA : single j l b * single i j a = 0 := single_mul_single_of_ne _ _ _ _ hil.symm _
  have CA : single i l (a * b) * single i j a = 0 := single_mul_single_of_ne _ _ _ _ hil.symm _
  have BB : single j l b * single j l b = 0 := single_mul_single_of_ne _ _ _ _ hjl.symm _
  have CB : single i l (a * b) * single j l b = 0 := single_mul_single_of_ne _ _ _ _ hjl.symm _
  generalize single i j a = A at *
  generalize single j l b = B at *
  generalize single i l (a * b) = C at *
  have h1 : (1 + A) * (1 + B) * (1 + -A) = 1 + B + C := by
    have : (1 + A) * (1 + B) * (1 + -A) = 1 + B + A * B - A * A - B * A - (A * B) * A := by noncomm_ring
    rw [this, AB, AA, BA, CA]; simp
  have h2 : (1 + B + C) * (1 + -B) = 1 + C - B * B - C * B := by noncomm_ring
  rw [h1, h2, BB, CB]; simp

theorem cm (S : Subgroup (GL (Fin n) F)) {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {a b : F}
    (ha : tv i j hij a ∈ S) (hb : tv j l hjl b ∈ S) : tv i l hil (a * b) ∈ S := by
  rw [comm hij hjl hil]
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

theorem conj_diag (x : GL (Fin n) F) (D : Fin n → F) (hx : x.val = diagonal D) (hD : ∀ i, D i ≠ 0) (i j : Fin n) (h : i ≠ j) (c : F) :
    x⁻¹ * tv i j h c * x = tv i j h ((D i)⁻¹ * c * D j) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  apply Units.ext
  show transvection i j c * x.val = x.val * transvection i j ((D i)⁻¹ * c * D j)
  rw [hx, transvection, transvection, add_mul, mul_add, one_mul, mul_one]
  congr 1
  ext a b
  rw [mul_diagonal, diagonal_mul, single_apply, single_apply]
  split_ifs with hab
  · rw [← hab.1, ← hab.2]; field_simp [hD i]
  · simp

def ElementarySubgroup (n : ℕ) (F : Type) [Field F] : Subgroup (GL (Fin n) F) := Subgroup.closure {g | ∃ i j, ∃ h : i ≠ j, ∃ c, g = tv i j h c}

theorem conj_mem (x : GL (Fin n) F) : ∀ g ∈ ElementarySubgroup n F, x⁻¹ * g * x ∈ ElementarySubgroup n F := by
  refine diagonal_transvection_induction_of_det_ne_zero (fun M => ∀ x : GL (Fin n) F, x.val = M → ∀ g ∈ ElementarySubgroup n F, x⁻¹ * g * x ∈ ElementarySubgroup n F)
    x.val ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero ?_ ?_ ?_ x rfl
  · intro D hD x hx g hg
    have hDi : ∀ i, D i ≠ 0 := fun i => by
      rw [det_diagonal] at hD
      exact Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i)
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, j, h, c, rfl⟩ := hg
      rw [conj_diag x D hx hDi]
      exact Subgroup.subset_closure ⟨i, j, h, _, rfl⟩
    | one => rw [mul_one, inv_mul_cancel]; exact one_mem _
    | mul a b _ _ ha hb =>
      have : x⁻¹ * (a * b) * x = (x⁻¹ * a * x) * (x⁻¹ * b * x) := by group
      rw [this]; exact mul_mem ha hb
    | inv a _ ha =>
      have : x⁻¹ * a⁻¹ * x = (x⁻¹ * a * x)⁻¹ := by group
      rw [this]; exact inv_mem ha
  · intro t x hx g hg
    have : x ∈ ElementarySubgroup n F := Subgroup.subset_closure ⟨t.i, t.j, t.hij, t.c, Units.ext hx⟩
    exact mul_mem (mul_mem (inv_mem this) hg) this
  · intro A B hA hB pA pB x hx g hg
    have e : x = GeneralLinearGroup.mkOfDetNeZero A hA * GeneralLinearGroup.mkOfDetNeZero B hB := Units.ext hx
    have : x⁻¹ * g * x = (GeneralLinearGroup.mkOfDetNeZero B hB)⁻¹ *
        ((GeneralLinearGroup.mkOfDetNeZero A hA)⁻¹ * g * GeneralLinearGroup.mkOfDetNeZero A hA) * GeneralLinearGroup.mkOfDetNeZero B hB := by
      rw [e]; group
    rw [this]
    exact pB _ rfl _ (pA _ rfl g hg)

theorem ex3 (i j : Fin (n + 3)) : ∃ l, i ≠ l ∧ l ≠ j := by
  by_contra h
  push Not at h
  have a := h 0
  have b := h 1
  have c := h 2
  simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] at a b c
  omega

theorem grow (S : Subgroup (GL (Fin (n + 3)) F)) (I : F → Prop) (I1 : I 1) (p : F) (h0 : ∀ i j h c, I c → tv i j h c ∈ S)
    (h1 : ∀ j (h : 0 ≠ j) c, I c → tv 0 j h (p * c) ∈ S) : ∀ (m : ℕ) i j h c, I c → tv i j h (p ^ m * c) ∈ S := by
  have q1 : ∀ i j h c, i ≠ 0 → j ≠ 0 → I c → tv i j h (p * c) ∈ S := fun i j h c hi hj hc => by
    have := cm S hi hj.symm h (h0 i 0 hi 1 I1) (h1 j hj.symm c hc)
    rwa [one_mul] at this
  have q : ∀ i j h c, I c → tv i j h (p * c) ∈ S := fun i j h c hc => by
    by_cases hi : i = 0
    · subst hi; exact h1 j h c hc
    by_cases hj : j = 0
    · subst hj
      obtain ⟨l, l1, l2⟩ := ex3 i 0
      have := cm S l1 l2 h (q1 i l l1 c hi l2 hc) (h0 l 0 l2 1 I1)
      rwa [mul_one] at this
    · exact q1 i j h c hi hj hc
  intro m
  induction m with
  | zero => intro i j h c hc; rw [pow_zero, one_mul]; exact h0 i j h c hc
  | succ m ih =>
    intro i j h c hc
    obtain ⟨l, l1, l2⟩ := ex3 i j
    have := cm S l1 l2 h (ih i l l1 1 I1) (q l j l2 c hc)
    have e : p ^ m * 1 * (p * c) = p ^ (m + 1) * c := by ring
    rwa [e] at this

end pure

end GeneralLinearForms.Proofs₂.ElementaryConjugateGeneration
