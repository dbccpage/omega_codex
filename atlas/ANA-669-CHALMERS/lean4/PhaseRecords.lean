import Init
import ChalmersCore

set_option autoImplicit false

/-!
Exact phase and path records for the four Bell preparations in Gemini Carbon's
Chalmers proposal. Vectors omit the common normalization factor. The apparatus
lemma uses Gram preservation on factorized outputs. See `docs/phase_records.md`.
-/
namespace Chalmers.PhaseRecords

open Chalmers.Core

private theorem gaussInt_ext {x y : GaussInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x
  cases y
  subst hre
  subst him
  rfl

private theorem int_sub_sq (x y : Int) :
    (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
  simp only [Int.mul_sub, Int.sub_mul]
  have hcomm : y * x = x * y := Int.mul_comm y x
  rw [hcomm]
  omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with hlt | rfl | hgt
  · have hpos : 0 < (-x) * (-x) := Int.mul_pos (by omega) (by omega)
    rw [Int.neg_mul_neg] at hpos
    omega
  · decide
  · exact Int.le_of_lt (Int.mul_pos hgt hgt)

private theorem gaussInt_normSq_sub (a b : GaussInt) :
    GaussInt.normSq (GaussInt.sub a b) =
      (GaussInt.mul (GaussInt.conj a) a).re +
      (GaussInt.mul (GaussInt.conj b) b).re -
      2 * (GaussInt.mul (GaussInt.conj a) b).re := by
  cases a with
  | mk ar ai =>
      cases b with
      | mk br bi =>
          dsimp [GaussInt.normSq, GaussInt.sub, GaussInt.mul, GaussInt.conj]
          simp only [Int.neg_mul]
          rw [int_sub_sq ar br, int_sub_sq ai bi]
          omega

private theorem gaussInt_conj_self_im (a : GaussInt) :
    (GaussInt.mul (GaussInt.conj a) a).im = 0 := by
  cases a with
  | mk ar ai =>
      dsimp [GaussInt.mul, GaussInt.conj]
      simp only [Int.neg_mul]
      have hc : ai * ar = ar * ai := Int.mul_comm ai ar
      rw [hc]
      omega

private theorem gaussInt_normSq_nonneg (a : GaussInt) : 0 ≤ GaussInt.normSq a := by
  dsimp [GaussInt.normSq]
  have h1 := int_sq_nonneg a.re
  have h2 := int_sq_nonneg a.im
  omega

private theorem gaussInt_sub_eq_of_normSq_zero {a b : GaussInt}
    (h : GaussInt.normSq (GaussInt.sub a b) = 0) : a = b := by
  dsimp [GaussInt.normSq, GaussInt.sub] at h
  have h1 := int_sq_nonneg (a.re - b.re)
  have h2 := int_sq_nonneg (a.im - b.im)
  have hz1 : (a.re - b.re) * (a.re - b.re) = 0 := by omega
  have hz2 : (a.im - b.im) * (a.im - b.im) = 0 := by omega
  have hre : a.re = b.re := by
    rcases Int.mul_eq_zero.mp hz1 with h0 | h0 <;> omega
  have him : a.im = b.im := by
    rcases Int.mul_eq_zero.mp hz2 with h0 | h0 <;> omega
  exact gaussInt_ext hre him

/-- Arbitrary `k`-dimensional external bystander apparatus vector over `GaussInt`. -/
abbrev BystanderVec (k : Nat) : Type := Fin k → GaussInt

def innerBystander : {k : Nat} → BystanderVec k → BystanderVec k → GaussInt
  | 0, _, _ => GaussInt.zero
  | _ + 1, u, v =>
      GaussInt.add (GaussInt.mul (GaussInt.conj (u 0)) (v 0))
        (innerBystander (fun i => u i.succ) (fun i => v i.succ))

def normSqBystander {k : Nat} (u : BystanderVec k) : Int :=
  (innerBystander u u).re

def distSqBystander : {k : Nat} → BystanderVec k → BystanderVec k → Int
  | 0, _, _ => 0
  | _ + 1, u, v =>
      GaussInt.normSq (GaussInt.sub (u 0) (v 0)) +
        distSqBystander (fun i => u i.succ) (fun i => v i.succ)

private theorem innerBystander_self_im :
    ∀ {k : Nat} (u : BystanderVec k), (innerBystander u u).im = 0
  | 0, _ => rfl
  | _ + 1, u => by
      unfold innerBystander
      dsimp [GaussInt.add]
      rw [gaussInt_conj_self_im (u 0), innerBystander_self_im (fun i => u i.succ)]
      rfl

private theorem innerBystander_self_eq {k : Nat} (u : BystanderVec k) :
    innerBystander u u = ⟨normSqBystander u, 0⟩ :=
  gaussInt_ext rfl (innerBystander_self_im u)

private theorem distSqBystander_eq :
    ∀ {k : Nat} (u v : BystanderVec k),
      distSqBystander u v =
        normSqBystander u + normSqBystander v - 2 * (innerBystander u v).re
  | 0, _, _ => rfl
  | _ + 1, u, v => by
      unfold distSqBystander normSqBystander innerBystander
      dsimp [GaussInt.add]
      have ih := distSqBystander_eq (fun i => u i.succ) (fun i => v i.succ)
      unfold normSqBystander at ih
      rw [gaussInt_normSq_sub (u 0) (v 0), ih]
      omega

private theorem distSqBystander_nonneg :
    ∀ {k : Nat} (u v : BystanderVec k), 0 ≤ distSqBystander u v
  | 0, _, _ => Int.le_refl 0
  | _ + 1, u, v => by
      unfold distSqBystander
      have h0 := gaussInt_normSq_nonneg (GaussInt.sub (u 0) (v 0))
      have h1 := distSqBystander_nonneg (fun i => u i.succ) (fun i => v i.succ)
      omega

private theorem distSqBystander_zero_imp_eq :
    ∀ {k : Nat} (u v : BystanderVec k),
      distSqBystander u v = 0 → ∀ i : Fin k, u i = v i
  | 0, _, _, _, i => Fin.elim0 i
  | _ + 1, u, v, h, i => by
      unfold distSqBystander at h
      have h0 := gaussInt_normSq_nonneg (GaussInt.sub (u 0) (v 0))
      have h1 := distSqBystander_nonneg (fun j => u j.succ) (fun j => v j.succ)
      have hz0 : GaussInt.normSq (GaussInt.sub (u 0) (v 0)) = 0 := by omega
      have hz1 : distSqBystander (fun j => u j.succ) (fun j => v j.succ) = 0 := by omega
      cases i using Fin.cases with
      | zero => exact gaussInt_sub_eq_of_normSq_zero hz0
      | succ j => exact distSqBystander_zero_imp_eq (fun m => u m.succ) (fun m => v m.succ) hz1 j

/-- Twice the overlap of (|00⟩ + z|11⟩)/√2 and (|00⟩ + w|11⟩)/√2. -/
def overlap (z w : PhaseMu4) : GaussInt :=
  GaussInt.add GaussInt.one (GaussInt.mul (GaussInt.conj (phaseToGauss z)) (phaseToGauss w))

def productGram {k : Nat} (z w : PhaseMu4) (a b : BystanderVec k) : GaussInt :=
  GaussInt.mul (overlap z w) (innerBystander a b)

private theorem adjacent_quarter_turn_non_invasive_eq {k : Nat}
    (ph1 ph2 : PhaseMu4)
    (hAdj : overlap ph1 ph2 = ⟨1, 1⟩)
    (chi0 chi1 chi2 : BystanderVec k)
    (hNorm1 : productGram ph1 ph1 chi1 chi1 =
              productGram ph1 ph1 chi0 chi0)
    (hNorm2 : productGram ph2 ph2 chi2 chi2 =
              productGram ph2 ph2 chi0 chi0)
    (hCross : productGram ph1 ph2 chi1 chi2 =
              productGram ph1 ph2 chi0 chi0) :
    ∀ i : Fin k, chi1 i = chi2 i := by
  have hw1 : overlap ph1 ph1 = ⟨2, 0⟩ := by
    cases ph1 <;> rfl
  have hw2 : overlap ph2 ph2 = ⟨2, 0⟩ := by
    cases ph2 <;> rfl
  unfold productGram at hNorm1 hNorm2 hCross
  rw [hw1, innerBystander_self_eq chi1, innerBystander_self_eq chi0] at hNorm1
  rw [hw2, innerBystander_self_eq chi2, innerBystander_self_eq chi0] at hNorm2
  rw [hAdj, innerBystander_self_eq chi0] at hCross
  have hn1 : normSqBystander chi1 = normSqBystander chi0 := by
    have hr := congrArg GaussInt.re hNorm1
    dsimp [GaussInt.mul] at hr
    omega
  have hn2 : normSqBystander chi2 = normSqBystander chi0 := by
    have hr := congrArg GaussInt.re hNorm2
    dsimp [GaussInt.mul] at hr
    omega
  have hre : (innerBystander chi1 chi2).re = normSqBystander chi0 := by
    have hr := congrArg GaussInt.re hCross
    have hi := congrArg GaussInt.im hCross
    dsimp [GaussInt.mul] at hr hi
    omega
  have hdist : distSqBystander chi1 chi2 = 0 := by
    rw [distSqBystander_eq, hn1, hn2, hre]
    omega
  exact distSqBystander_zero_imp_eq chi1 chi2 hdist

/-- A common initial pointer and preservation of the product Gram matrix force one
pointer across all four phases, including opposite (orthogonal) preparations. -/
theorem undisturbed_pointer {k : Nat} (initial : BystanderVec k)
    (record : PhaseMu4 → BystanderVec k)
    (preserves : ∀ z w, productGram z w (record z) (record w) =
                        productGram z w initial initial) :
    ∀ z, record z = record .p1 := by
  have adjacent (z w : PhaseMu4) (h : overlap z w = ⟨1, 1⟩) : record z = record w :=
    funext (adjacent_quarter_turn_non_invasive_eq z w h initial (record z) (record w)
      (preserves z z) (preserves w w) (preserves z w))
  have h₁ := adjacent .p1 .pI rfl
  have h₂ := adjacent .pI .pNeg1 rfl
  have h₃ := adjacent .pNeg1 .pNegI rfl
  intro z
  cases z with
  | p1 => rfl
  | pI => exact h₁.symm
  | pNeg1 => exact (h₁.trans h₂).symm
  | pNegI => exact ((h₁.trans h₂).trans h₃).symm

/-- Coordinates in the order participant Q, partner W, path marker B. -/
abbrev State := Bool → Bool → Bool → GaussInt

def bell (z : PhaseMu4) : State := fun q w b =>
  if b || q != w then GaussInt.zero else if q then phaseToGauss z else GaussInt.one

/-- A CNOT from W to B. CNOT is its own inverse on amplitude indices. -/
def mark (ψ : State) : State := fun q w b => ψ q w (Bool.xor b w)

/-- The final CNOT from Q to W recombines the two paths. -/
def recombine (ψ : State) : State := fun q w b => ψ q (Bool.xor w q) b

private def bits := [false, true]

/-- Partial trace on two discarded bits. The entries are twice the normalized density. -/
def reduced (ψ : State) (a b : Bool) : GaussInt :=
  (bits.flatMap fun j => bits.map fun k => GaussInt.mul (ψ a j k) (GaussInt.conj (ψ b j k)))
    |>.foldl GaussInt.add GaussInt.zero

def markerDensity (ψ : State) := reduced (fun b q w => ψ q w b)

/-- The lower off-diagonal entry of the scaled Q density is ⟨X⟩ + i⟨Y⟩. -/
def readout (ψ : State) := reduced ψ true false

theorem mid_marginals (z : PhaseMu4) (a b : Bool) :
    reduced (bell z) a b = (if a = b then GaussInt.one else GaussInt.zero) ∧
    reduced (fun w q m => bell z q w m) a b = (if a = b then GaussInt.one else GaussInt.zero) := by
  cases z <;> cases a <;> cases b <;> decide

theorem phase_and_path_records (z : PhaseMu4) :
    readout (recombine (bell z)) = phaseToGauss z ∧
    readout (recombine (mark (bell z))) = GaussInt.zero ∧
    (∀ a b : Bool, markerDensity (recombine (mark (bell z))) a b =
      if a = b then GaussInt.one else GaussInt.zero) ∧
    readout (recombine (mark (mark (bell z)))) = phaseToGauss z := by
  cases z <;> refine ⟨rfl, rfl, ?_, rfl⟩ <;> intro a b <;> cases a <;> cases b <;> rfl

theorem fixed_axes_separate (z w : PhaseMu4) :
    readout (recombine (bell z)) = readout (recombine (bell w)) ↔ z = w := by
  cases z <;> cases w <;> decide

theorem x_alone_collides :
    (readout (recombine (bell .pI))).re = (readout (recombine (bell .pNegI))).re ∧
    PhaseMu4.pI ≠ PhaseMu4.pNegI := by decide

end Chalmers.PhaseRecords

#print axioms Chalmers.PhaseRecords.undisturbed_pointer
#print axioms Chalmers.PhaseRecords.mid_marginals
#print axioms Chalmers.PhaseRecords.phase_and_path_records
#print axioms Chalmers.PhaseRecords.fixed_axes_separate
#print axioms Chalmers.PhaseRecords.x_alone_collides
