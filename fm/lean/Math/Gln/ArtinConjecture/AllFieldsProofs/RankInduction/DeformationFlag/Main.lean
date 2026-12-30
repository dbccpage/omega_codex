import Mathlib
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.DeformationInvariantFlag
open ArtinAllFields.Gal Matrix

variable {n : ℕ}

theorem out_asymm {up : Bool} {i j : Fin (n + 1)} (h : Out up i j) : ¬ Out up j i := by
  cases up <;> simp only [Out, Bool.false_eq_true, ↓reduceIte, not_lt] at h ⊢ <;> exact h.le

theorem out_ne {up : Bool} {i j : Fin (n + 1)} (h : Out up i j) : i ≠ j := by
  rintro rfl; cases up <;> simp [Out] at h

theorem out_or {up : Bool} {i j : Fin (n + 1)} (h : i ≠ j) : Out up i j ∨ Out up j i := by
  rcases lt_or_gt_of_ne h with h' | h' <;> cases up <;> simp [Out, h']

theorem out_trans1 {up : Bool} {p q m : Fin (n + 1)} (h : Out up p q) (h' : ¬ Out up p m) : Out up m q := by
  cases up <;> simp only [Out, Bool.false_eq_true, ↓reduceIte, not_lt] at h h' ⊢ <;>
    first | exact lt_of_lt_of_le h h' | exact lt_of_le_of_lt h' h

theorem out_trans2 {up : Bool} {p q m : Fin (n + 1)} (h : Out up p q) (h' : ¬ Out up m q) : Out up p m := by
  cases up <;> simp only [Out, Bool.false_eq_true, ↓reduceIte, not_lt] at h h' ⊢ <;>
    first | exact lt_of_lt_of_le h h' | exact lt_of_le_of_lt h' h

variable {k : Type} [Field k]

theorem single_mem_tri {up : Bool} {i j : Fin (n + 1)} (h : ¬ Out up i j) (c : k) : single i j c ∈ tri n k up := by
  rw [mem_tri]
  intro a b hab
  by_cases e : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := e; exact absurd hab h
  · exact single_apply_of_ne _ _ _ _ _ e

theorem diag_mul {up : Bool} {X Y : Mat n k} (hX : X ∈ tri n k up) (hY : Y ∈ tri n k up) (i : Fin (n + 1)) :
    (X * Y) i i = X i i * Y i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro m _ hm
    rcases out_or (up := up) (Ne.symm hm) with h | h
    · rw [mem_tri.1 hX _ _ h, zero_mul]
    · rw [mem_tri.1 hY _ _ h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sm (i a b : Fin (n + 1)) (M : Mat n k) : (single i i (1 : k) * M) a b = if a = i then M a b else 0 := by
  by_cases h : a = i
  · subst h; simp
  · rw [if_neg h]; exact single_mul_apply_of_ne _ _ _ _ _ h _

theorem ms (i a b : Fin (n + 1)) (M : Mat n k) : (M * single i i (1 : k)) a b = if b = i then M a b else 0 := by
  by_cases h : b = i
  · subst h; simp
  · rw [if_neg h]; exact mul_single_apply_of_ne _ _ _ _ _ h _

theorem trace_single_mul' (p q : Fin (n + 1)) (M : Mat n k) : (single q p (1 : k) * M).trace = M p q := by
  rw [Matrix.trace, Finset.sum_eq_single q]
  · simp [Matrix.mul_apply, Matrix.single_apply]
  · intro i _ hi; simp only [Matrix.diag_apply]; exact single_mul_apply_of_ne _ _ _ _ _ hi _
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sd_ne {p q : Fin (n + 1)} (h : p ≠ q) (i : Fin (n + 1)) : (single q p (1 : k) : Mat n k) i i = 0 :=
  single_apply_of_ne _ _ _ _ _ (fun e => h (e.2.trans e.1.symm))

theorem sd_same (p i : Fin (n + 1)) : (single p p (1 : k) : Mat n k) i i = if i = p then 1 else 0 := by
  by_cases h : i = p
  · subst h; simp
  · rw [if_neg h]; exact single_apply_of_ne _ _ _ _ _ (fun e => h e.1.symm)

section Alg
variable {G : Type} [Group G] (ρ : G →* Mat n k) (d : G → Mat n k) (ψ : G → Fin (n + 1) → k)

noncomputable def R : MonoidAlgebra k G →ₐ[k] Mat n k := MonoidAlgebra.lift k (Mat n k) G ρ
noncomputable def D : MonoidAlgebra k G →ₗ[k] Mat n k :=
  Finsupp.linearCombination k d ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
noncomputable def Φ (i : Fin (n + 1)) : MonoidAlgebra k G →ₗ[k] k :=
  Finsupp.linearCombination k (fun g => ψ g i * ρ g i i) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem coeff_of (g : G) : (MonoidAlgebra.of k G g).coeff = Finsupp.single g 1 := rfl

theorem R_of (g : G) : R ρ (MonoidAlgebra.of k G g) = ρ g := MonoidAlgebra.lift_of _ _
theorem D_of (g : G) : D d (MonoidAlgebra.of k G g) = d g := by
  simp [D, coeff_of]
theorem Φ_of (i : Fin (n + 1)) (g : G) : Φ ρ ψ i (MonoidAlgebra.of k G g) = ψ g i * ρ g i i := by
  simp [Φ, coeff_of]

theorem D_mul (hd : ∀ g h, d (g * h) = d g * ρ h + ρ g * d h) (a b : MonoidAlgebra k G) :
    D d (a * b) = D d a * R ρ b + R ρ a * D d b := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h => rw [← map_mul (MonoidAlgebra.of k G), D_of, D_of, D_of, R_of, R_of, hd]
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]; abel
    | smul r x hx => simp only [mul_smul_comm, map_smul, hx, smul_add, Matrix.mul_smul]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]; abel
  | smul r x hx => simp only [smul_mul_assoc, map_smul, hx, smul_add, Matrix.smul_mul]

theorem R_tri {up : Bool} (s : Submodule.span k (Set.range ρ) = tri n k up) (a : MonoidAlgebra k G) :
    R ρ a ∈ tri n k up := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [R_of, ← s]; exact Submodule.subset_span ⟨g, rfl⟩
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem R_surj {up : Bool} (s : Submodule.span k (Set.range ρ) = tri n k up) {M : Mat n k} (hM : M ∈ tri n k up) :
    ∃ a, R ρ a = M := by
  rw [← s] at hM
  induction hM using Submodule.span_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact ⟨_, R_of ρ g⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy => obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, map_add _ _ _⟩
  | smul r x _ hx => obtain ⟨a, rfl⟩ := hx; exact ⟨r • a, map_smul _ _ _⟩

theorem Φ_mul {up : Bool} (hρ : ∀ g, ρ g ∈ tri n k up) (hψ : ∀ g h, ψ (g * h) = ψ g + ψ h) (i : Fin (n + 1))
    (a b : MonoidAlgebra k G) : Φ ρ ψ i (a * b) = Φ ρ ψ i a * R ρ b i i + R ρ a i i * Φ ρ ψ i b := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h =>
      rw [← map_mul (MonoidAlgebra.of k G), Φ_of, Φ_of, Φ_of, R_of, R_of, map_mul ρ, diag_mul (hρ g) (hρ h), hψ, Pi.add_apply]; ring
    | add x y hx hy => simp only [mul_add, map_add, Matrix.add_apply, hx, hy]; ring
    | smul r x hx => simp only [mul_smul_comm, map_smul, Matrix.smul_apply, smul_eq_mul, hx]; ring
  | add x y hx hy => simp only [add_mul, map_add, Matrix.add_apply, hx, hy]; ring
  | smul r x hx => simp only [smul_mul_assoc, map_smul, Matrix.smul_apply, smul_eq_mul, hx]; ring

theorem trace_D (H : ∀ g, (d g).trace = ∑ i, ψ g i * ρ g i i) (a : MonoidAlgebra k G) :
    (D d a).trace = ∑ i, Φ ρ ψ i a := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [D_of, H]; simp only [Φ_of]
  | add x y hx hy => simp only [map_add, Matrix.trace_add, hx, hy, Finset.sum_add_distrib]
  | smul r x hx => simp only [map_smul, Matrix.trace_smul, hx, smul_eq_mul, Finset.mul_sum]

noncomputable def ConjugatedDerivative (x : Mat n k) (a : MonoidAlgebra k G) : Mat n k := D d a + R ρ a * x - x * R ρ a

end Alg

theorem exists_flag {G : Type} [Group G] {up : Bool} (ρ : G →* Mat n k) (s : Submodule.span k (Set.range ρ) = tri n k up)
    (d : G → Mat n k) (hd : ∀ g h, d (g * h) = d g * ρ h + ρ g * d h) (ψ : G → Fin (n + 1) → k)
    (hψ : ∀ g h, ψ (g * h) = ψ g + ψ h) (H : ∀ g, (d g).trace = ∑ i, ψ g i * ρ g i i) :
    ∃ x : Mat n k, ∀ g, d g + ρ g * x - x * ρ g ∈ tri n k up ∧
      ∀ i, (d g + ρ g * x - x * ρ g) i i = ψ g i * ρ g i i := by
  classical
  have hρ : ∀ g, ρ g ∈ tri n k up := fun g => s ▸ Submodule.subset_span ⟨g, rfl⟩
  have hRt := R_tri ρ s
  have key : ∀ b, R ρ b = 0 → ∀ w, (R ρ w * D d b).trace = ∑ i, R ρ w i i * Φ ρ ψ i b := by
    intro b hb w
    have e := D_mul ρ d hd w b
    rw [hb, mul_zero, zero_add] at e
    rw [← e, trace_D ρ d ψ H]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Φ_mul ρ ψ hρ hψ, hb, Matrix.zero_apply, mul_zero, zero_add]
  have kout : ∀ b, R ρ b = 0 → ∀ p q, Out up p q → D d b p q = 0 := by
    intro b hb p q hpq
    obtain ⟨w, hw⟩ := R_surj ρ s (single_mem_tri (out_asymm hpq) (1 : k))
    have h1 := key b hb w
    rw [hw, trace_single_mul'] at h1
    rw [h1]
    exact Finset.sum_eq_zero fun i _ => by rw [sd_ne (out_ne hpq), zero_mul]
  have kdiag : ∀ b, R ρ b = 0 → ∀ p, D d b p p = Φ ρ ψ p b := by
    intro b hb p
    obtain ⟨w, hw⟩ := R_surj ρ s (single_mem_tri (up := up) (i := p) (j := p) (fun h => out_ne h rfl) (1 : k))
    have h1 := key b hb w
    rw [hw, trace_single_mul'] at h1
    rw [h1, Finset.sum_eq_single p]
    · simp
    · intro i _ hi; rw [sd_same, if_neg hi, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have he : ∀ p, ∃ a, R ρ a = single p p (1 : k) := fun p =>
    R_surj ρ s (single_mem_tri (up := up) (i := p) (j := p) (fun h => out_ne h rfl) (1 : k))
  choose e he using he
  let x : Mat n k := Matrix.of fun i j => if Out up i j then D d (e j) i j else 0
  have hx : ∀ i j, x i j = if Out up i j then D d (e j) i j else 0 := fun _ _ => rfl
  have Dx_mul : ∀ a b, ConjugatedDerivative ρ d x (a * b) = ConjugatedDerivative ρ d x a * R ρ b + R ρ a * ConjugatedDerivative ρ d x b := by
    intro a b
    simp only [ConjugatedDerivative, D_mul ρ d hd, map_mul, add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
    abel
  have Dx_ker : ∀ b, R ρ b = 0 → ConjugatedDerivative ρ d x b = D d b := by
    intro b hb; simp [ConjugatedDerivative, hb]
  have Dx_sub_right : ∀ a b (r : k), ConjugatedDerivative ρ d x (a - r • b) = ConjugatedDerivative ρ d x a - r • ConjugatedDerivative ρ d x b := by
    intro a b r
    simp only [ConjugatedDerivative, map_sub, map_smul, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add]
    abel
  have row : ∀ p m, Out up p m → ConjugatedDerivative ρ d x (e p) p m = 0 := by
    intro p m h
    have hne := out_ne h
    have hb : R ρ (e p * e m) = 0 := by rw [map_mul, he, he]; exact single_mul_single_of_ne _ _ _ _ hne _
    have h1 := kout _ hb p m h
    rw [D_mul ρ d hd, he, he] at h1
    simp only [Matrix.add_apply, ms, sm, if_true] at h1
    simp only [ConjugatedDerivative, Matrix.sub_apply, Matrix.add_apply, he, sm, ms, if_true, if_neg (Ne.symm hne), hx,
      if_pos h]
    linear_combination h1
  have col : ∀ p m, Out up m p → ConjugatedDerivative ρ d x (e p) m p = 0 := by
    intro p m h
    simp only [ConjugatedDerivative, Matrix.sub_apply, Matrix.add_apply, he, sm, ms, if_true, if_neg (out_ne h), hx,
      if_pos h]
    ring
  have diag_e : ∀ p, ConjugatedDerivative ρ d x (e p) p p = Φ ρ ψ p (e p) := by
    intro p
    have hb : R ρ (e p * e p - e p) = 0 := by rw [map_sub, map_mul, he, single_mul_single_same, mul_one, sub_self]
    have h1 := kdiag _ hb p
    simp only [map_sub, D_mul ρ d hd, Φ_mul ρ ψ hρ hψ, he, Matrix.sub_apply, Matrix.add_apply, ms, sm,
      if_true, single_apply_same] at h1
    simp only [ConjugatedDerivative, Matrix.sub_apply, Matrix.add_apply, he, sm, ms, if_true]
    linear_combination h1
  have off : ∀ a p q, Out up p q → ConjugatedDerivative ρ d x a p q = 0 := by
    intro a p q h
    have hb : R ρ (e p * a * e q) = 0 := by
      rw [map_mul, map_mul, he, he, single_mul_mul_single, mem_tri.1 (hRt a) p q h]
      ext i j; simp [Matrix.single_apply]
    have h1 := kout _ hb p q h
    rw [← Dx_ker _ hb, Dx_mul, Dx_mul, map_mul (R ρ), he, he, mul_assoc (single p p (1 : k)) (R ρ a)] at h1
    simp only [ms, sm, Matrix.add_apply, if_true] at h1
    have t1 : (ConjugatedDerivative ρ d x (e p) * R ρ a) p q = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : Out up p m
      · rw [row p m hm, zero_mul]
      · rw [mem_tri.1 (hRt a) m q (out_trans1 h hm), mul_zero]
    have t2 : (R ρ a * ConjugatedDerivative ρ d x (e q)) p q = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : Out up m q
      · rw [col q m hm, mul_zero]
      · rw [mem_tri.1 (hRt a) p m (out_trans2 h hm), zero_mul]
    rw [t1, t2] at h1
    linear_combination h1
  have dg : ∀ a p, ConjugatedDerivative ρ d x a p p = Φ ρ ψ p a := by
    intro a p
    have hb : R ρ (e p * a * e p - R ρ a p p • e p) = 0 := by
      rw [map_sub, map_smul, map_mul, map_mul, he, single_mul_mul_single]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, Matrix.zero_apply, smul_eq_mul]
      split_ifs <;> ring
    have h1 := kdiag _ hb p
    rw [← Dx_ker _ hb, Dx_sub_right, Dx_mul, Dx_mul, map_mul (R ρ), he, mul_assoc (single p p (1 : k)) (R ρ a)] at h1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ms, sm, Matrix.add_apply, if_true,
      map_sub, map_smul, Φ_mul ρ ψ hρ hψ, map_mul (R ρ), he, single_apply_same] at h1
    have t1 : (ConjugatedDerivative ρ d x (e p) * R ρ a) p p = ConjugatedDerivative ρ d x (e p) p p * R ρ a p p := by
      rw [Matrix.mul_apply, Finset.sum_eq_single p]
      · intro m _ hm
        rcases out_or (up := up) (Ne.symm hm) with h | h
        · rw [row p m h, zero_mul]
        · rw [mem_tri.1 (hRt a) m p h, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have t2 : (R ρ a * ConjugatedDerivative ρ d x (e p)) p p = R ρ a p p * ConjugatedDerivative ρ d x (e p) p p := by
      rw [Matrix.mul_apply, Finset.sum_eq_single p]
      · intro m _ hm
        rcases out_or (up := up) (Ne.symm hm) with h | h
        · rw [mem_tri.1 (hRt a) p m h, zero_mul]
        · rw [col p m h, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [t1, t2, diag_e p] at h1
    linear_combination h1
  refine ⟨x, fun g => ?_⟩
  have hg : ConjugatedDerivative ρ d x (MonoidAlgebra.of k G g) = d g + ρ g * x - x * ρ g := by
    simp only [ConjugatedDerivative, D_of, R_of]
  refine ⟨?_, fun i => ?_⟩
  · rw [mem_tri]; intro i j h; rw [← hg]; exact off _ i j h
  · rw [← hg, dg, Φ_of]

end ArtinAllFieldsProofs.DeformationInvariantFlag
