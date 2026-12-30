import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.DominantWeights
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.ChamberAlternants
variable {n : ℕ}
def gl (n : ℕ) : ChamberGroup n where
  W := Equiv.Perm (Fin n)
  ac := { smul w η := η ∘ w.symm, one_smul _ := rfl, mul_smul _ _ _ := rfl, smul_zero _ := rfl, smul_add _ _ _ := rfl }
  fa := gl0.1
  J := Option (Fin n)
  l j := j.elim (-∑ i, Pi.evalAddMonoidHom _ i) fun j => ∑ i ∈ Finset.Iic j, Pi.evalAddMonoidHom _ i
  dom := gl0.2.1
  rho := gl0.2.2.1
  bd := gl0.2.2.2.1
def d4 : DihedralGroup 4 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun | .r i => !![0, -1; 1, 0] ^ i.val | .sr i => !![1, 0; 0, -1] * !![0, -1; 1, 0] ^ i.val
  map_one' := by decide
  map_mul' := by decide
theorem d4_c : ∀ w, d4 w = !![1, 0; 0, 1] ∨ d4 w = !![1, 0; 0, -1] ∨ d4 w = !![-1, 0; 0, 1] ∨ d4 w = !![-1, 0; 0, -1] ∨
    d4 w = !![0, 1; 1, 0] ∨ d4 w = !![0, 1; -1, 0] ∨ d4 w = !![0, -1; 1, 0] ∨ d4 w = !![0, -1; -1, 0] := by decide
theorem d4_s : ∀ s ∈ [1, -1], ∀ t ∈ [1, -1], (∃ w, d4 w = !![s, 0; 0, t]) ∧ ∃ w, d4 w = !![0, s; t, 0] := by decide
theorem d4_1 : ∀ w, d4 w = 1 → w = 1 := by decide
theorem d4_v (w) (η : WeightLattice 2) : (((d4 w).mulVec η 0 = η 0 ∨ (d4 w).mulVec η 0 = -η 0) ∧ ((d4 w).mulVec η 1 = η 1 ∨ (d4 w).mulVec η 1 = -η 1)) ∨
    (((d4 w).mulVec η 0 = η 1 ∨ (d4 w).mulVec η 0 = -η 1) ∧ ((d4 w).mulVec η 1 = η 0 ∨ (d4 w).mulVec η 1 = -η 0)) := by
  rcases d4_c w with h | h | h | h | h | h | h | h <;> simp [h, Matrix.mulVec, dotProduct]
theorem d4_e (η : WeightLattice 2) {a b : ℤ} (h : ((a = η 0 ∨ a = -η 0) ∧ (b = η 1 ∨ b = -η 1)) ∨ ((a = η 1 ∨ a = -η 1) ∧ (b = η 0 ∨ b = -η 0))) :
    ∃ w, (d4 w).mulVec η 0 = a ∧ (d4 w).mulVec η 1 = b := by
  have k (s t) (p : s = 1 ∨ s = -1) (q : t = 1 ∨ t = -1) := d4_s s (by simpa using p) t (by simpa using q)
  rcases h with ⟨p | p, q | q⟩ | ⟨p | p, q | q⟩
  exacts [(k 1 1 (by simp) (by simp)).1.imp fun w h => by simp [h, p, q, Matrix.mulVec, dotProduct], (k 1 (-1) (by simp) (by simp)).1.imp fun w h => by simp [h, p, q, Matrix.mulVec, dotProduct],
    (k (-1) 1 (by simp) (by simp)).1.imp fun w h => by simp [h, p, q, Matrix.mulVec, dotProduct], (k (-1) (-1) (by simp) (by simp)).1.imp fun w h => by simp [h, p, q, Matrix.mulVec, dotProduct],
    (k 1 1 (by simp) (by simp)).2.imp fun w h => by simp [h, p, q, Matrix.mulVec, dotProduct], (k 1 (-1) (by simp) (by simp)).2.imp fun w h => by simp [h, p, q, Matrix.mulVec, dotProduct],
    (k (-1) 1 (by simp) (by simp)).2.imp fun w h => by simp [h, p, q, Matrix.mulVec, dotProduct], (k (-1) (-1) (by simp) (by simp)).2.imp fun w h => by simp [h, p, q, Matrix.mulVec, dotProduct]]
theorem l2 (p : Fin 2 → (WeightLattice 2 → ℤ) → Prop) : (∀ j, p j (∑ i ∈ Finset.Iic j, Pi.evalAddMonoidHom (fun _ => ℤ) i :)) ↔ p 0 (fun η => η 0) ∧ p 1 fun η => η 0 + η 1 := by
  rw [Fin.forall_fin_two, show Finset.Iic (0 : Fin 2) = {0} by decide, show Finset.Iic (1 : Fin 2) = {0, 1} by decide, Finset.sum_singleton, Finset.sum_pair (by decide)]; rfl
theorem d4_d {η : WeightLattice 2} (a : 0 ≤ η 1) (b : η 1 ≤ η 0) : (∀ w, (d4 w).mulVec η 0 ≤ η 0) ∧ ∀ w, (d4 w).mulVec η 0 + (d4 w).mulVec η 1 ≤ η 0 + η 1 :=
  ⟨fun w => by have := d4_v w η; omega, fun w => by have := d4_v w η; omega⟩
def sp : ChamberGroup 2 where
  W := DihedralGroup 4
  ac := { smul w η := (d4 w).mulVec η, one_smul η := show (d4 1).mulVec η = η by simp, mul_smul a b η := show (d4 (a * b)).mulVec η = (d4 a).mulVec ((d4 b).mulVec η) by rw [map_mul, Matrix.mulVec_mulVec],
          smul_zero _ := Matrix.mulVec_zero _, smul_add _ := Matrix.mulVec_add _ }
  fa w h := d4_1 w (Matrix.ext_of_mulVec_single fun i => (h _).trans (Matrix.one_mulVec _).symm)
  J := Fin 2
  l j := ∑ i ∈ Finset.Iic j, Pi.evalAddMonoidHom _ i
  dom η := by
    obtain ⟨w, p, q⟩ := d4_e η (a := max |η 0| |η 1|) (b := min |η 0| |η 1|) (by cases abs_cases (η 0) <;> cases abs_cases (η 1) <;> omega)
    exact ⟨w, (l2 fun _ l => ∀ w', l ((d4 w').mulVec _) ≤ l _).2 (d4_d (η := (d4 w).mulVec η) (q ▸ le_min (abs_nonneg _) (abs_nonneg _)) (p ▸ q ▸ min_le_max))⟩
  rho := ⟨![3, 1], fun ν h => (l2 fun _ l => ∀ w', l ((d4 w').mulVec _) ≤ l _).2 (by
    have := abs_le.1 (h 0); have := abs_le.1 (h 1); exact d4_d (by simp; omega) (by simp; omega))⟩
  bd := ⟨2, fun η a h => by
    rw [Fin.forall_fin_two, abs_le, abs_le]
    rcases h with h | h
    · have := (l2 fun _ l => |l η| ≤ a).1 h; simp only [abs_le] at this; omega
    · have h := ((l2 fun _ l => ∀ w, l ((d4 w).mulVec η) ≤ a).1 h).1
      have k (x y) (p) := (d4_e η (a := x) (b := y) p).elim fun w q => q.1.ge.trans (h w)
      have := k (η 0) (η 1) (by simp); have := k (-η 0) (η 1) (by simp); have := k (η 1) (η 0) (by simp); have := k (-η 1) (η 0) (by simp); omega⟩
def tv (i : Fin n) : WeightLaurentPolynomials n := tm (Pi.single i 1)
def es (n k : ℕ) : WeightLaurentPolynomials n := (Finset.univ.val.map tv).esymm k
def van (n : ℕ) : WeightLaurentPolynomials n := ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (tv i - tv j)
def x4 : WeightLaurentPolynomials 2 := tv 0 + tv 1 + bar (tv 0) + bar (tv 1)
def x6 : WeightLaurentPolynomials 2 := 2 + (tv 0 + bar (tv 0)) * (tv 1 + bar (tv 1))
def rankTwoElement : WeightLaurentPolynomials 2 := (1 - tv 0 * tv 1) * (tv 0 - tv 1) * (1 - tv 0 ^ 2) * (1 - tv 1 ^ 2)
def T0 (y : ChamberGroup n) (F : Set (WeightLaurentPolynomials n)) : Prop := (∀ f ∈ F, f ∈ y.R0) ∧ ∀ f ∈ y.R0, ∀ a : y.J → ℤ, (∀ ν, f.coeff ν ≠ 0 → ∀ j, y.l j ν ≤ a j) →
  ∃ P ∈ Subsemiring.closure F, ∃ P' ∈ Subsemiring.closure F, f = P - P' ∧ ∀ ν, P.coeff ν ≠ 0 ∨ P'.coeff ν ≠ 0 → ∀ j, y.l j ν ≤ a j
def WeylIntegrationFormula (y : ChamberGroup n) (Δ : WeightLaurentPolynomials n) (ε : y.R0 → ℤ) : Prop := (∀ f : y.R0, Fintype.card y.W * ε f = (Δ * bar Δ * f.1).coeff 0) ∧
  ∀ η, ∃ g : y.R0, algebraMap _ (FractionRing (WeightLaurentPolynomials n)) g.1 = ∑ w : y.W, algebraMap _ _ (y.act w (tm η)) / algebraMap _ _ (y.act w Δ)
end UnramifiedPlaces.ChamberAlternants
