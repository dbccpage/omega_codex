import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthogonalBases.Basic

namespace AbsoluteGrothendieck.ConstantClassPlane.Orth
open Matrix
noncomputable section

variable {Φ : Type} [NormedField Φ] {R : ℕ}

def orE {m : ℕ} (e : Fin m → Fin R → Φ) (c : Fin m → Φ) : Fin R → Φ := ∑ j, c j • e j

def orCol {m : ℕ} (V : Matrix (Fin m) (Fin m) Φ) (e : Fin m → Fin R → Φ) (k : Fin m) : Fin R → Φ :=
  orE e (fun i => V i k)

def OrV {m : ℕ} (P : Subfield Φ) (V : Matrix (Fin m) (Fin m) Φ) : Prop :=
  (∀ i k, V i k ∈ P) ∧ (∀ k, V k k = 1) ∧ (∀ i k, k < i → V i k = 0)

def AlmostOrthogonalFamily {m : ℕ} (N : (Fin R → Φ) → ℝ) (K : ℝ) (e : Fin m → Fin R → Φ) (V : Matrix (Fin m) (Fin m) Φ) :
    Prop :=
  ∀ (la : Fin m → Φ) (k : Fin m), ‖la k‖ * N (orCol V e k) ≤ K * N (∑ j, la j • orCol V e j)

def AlmostOrthogonalRelative {m : ℕ} {Γ : Type} (N : (Fin R → Φ) → ℝ) (a : Γ → Φ →+* Φ) (P : Subfield Φ) (Q : AddSubgroup Φ)
    (K : ℝ) (e : Fin m → Fin R → Φ) : Prop :=
  ∀ (x : Fin m → Φ) (ε : ℝ), 0 ≤ ε →
    (∀ σ, ∃ q : Fin m → Φ, (∀ j, q j ∈ Q) ∧ N (orE e (fun j => a σ (x j) - x j - q j)) ≤ ε) →
    ∃ f : Fin m → Φ, (∀ j, f j ∈ P) ∧ N (orE e (fun j => x j - f j)) ≤ K * ε

section E
variable {m : ℕ} (e : Fin m → Fin R → Φ)

theorem linearCombo_add (c c' : Fin m → Φ) : orE e (fun j => c j + c' j) = orE e c + orE e c' := by
  simp [orE, add_smul, Finset.sum_add_distrib]

theorem linearCombo_sub (c c' : Fin m → Φ) : orE e (fun j => c j - c' j) = orE e c - orE e c' := by
  simp [orE, sub_smul, Finset.sum_sub_distrib]

theorem linearCombo_smul (k : Φ) (c : Fin m → Φ) : orE e (fun j => k * c j) = k • orE e c := by
  simp [orE, Finset.smul_sum, smul_smul]

theorem linearCombo_zero : orE e (fun _ => 0) = 0 := by simp [orE]

theorem linearCombo_congr {c c' : Fin m → Φ} (h : ∀ j, c j = c' j) : orE e c = orE e c' := by
  rw [show c = c' from funext h]

theorem semilinear_map_linearCombo {Γ : Type} {a : Γ → Φ →+* Φ} {b : Γ → (Fin R → Φ) →+ (Fin R → Φ)}
    (hb : ∀ σ (c : Φ) v, b σ (c • v) = a σ c • b σ v) (σ : Γ) (he : ∀ i, b σ (e i) = e i) (c : Fin m → Φ) :
    b σ (orE e c) = orE e (fun j => a σ (c j)) := by
  simp [orE, map_sum, hb, he]

theorem or_lc (V : Matrix (Fin m) (Fin m) Φ) (z : Fin m → Φ) :
    ∑ k, z k • orCol V e k = orE e (V *ᵥ z) := by
  unfold orCol orE
  simp only [Finset.smul_sum, smul_smul, mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

theorem or_det {P : Subfield Φ} {V : Matrix (Fin m) (Fin m) Φ} (hV : OrV P V) : V.det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j h => hV.2.2 i j h)]
  simp [hV.2.1]

theorem or_ne (he : LinearIndependent Φ e) {P : Subfield Φ} {V : Matrix (Fin m) (Fin m) Φ} (hV : OrV P V)
    (k : Fin m) : orCol V e k ≠ 0 := by
  intro h
  have h2 := Fintype.linearIndependent_iff.mp he (fun i => V i k) h k
  rw [hV.2.1] at h2
  exact one_ne_zero h2

end E

theorem linearCombo_castSucc_add_last {m : ℕ} (e : Fin (m + 1) → Fin R → Φ) (c : Fin (m + 1) → Φ) :
    orE e c = orE (fun i => e (Fin.castSucc i)) (fun i => c (Fin.castSucc i)) + c (Fin.last m) • e (Fin.last m) := by
  simp [orE, Fin.sum_univ_castSucc]

theorem or_coord {m : ℕ} (e : Fin (m + 1) → Fin R → Φ) {P : Subfield Φ} {V : Matrix (Fin (m + 1)) (Fin (m + 1)) Φ}
    (hV : OrV P V) (y : Fin (m + 1) → Φ) :
    ∃ la : Fin (m + 1) → Φ, ∑ k, la k • orCol V e k = orE e y ∧ la (Fin.last m) = y (Fin.last m) := by
  have hV' : V *ᵥ (V⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, mul_nonsing_inv _ (by rw [or_det hV]; exact isUnit_one), one_mulVec]
  refine ⟨V⁻¹ *ᵥ y, by rw [or_lc, hV'], ?_⟩
  have h1 := congrFun hV' (Fin.last m)
  rw [mulVec, dotProduct, Finset.sum_eq_single (Fin.last m), hV.2.1, one_mul] at h1
  · exact h1
  · intro k _ hk
    rw [hV.2.2 _ _ (Fin.lt_last_iff_ne_last.mpr hk), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end
end AbsoluteGrothendieck.ConstantClassPlane.Orth
