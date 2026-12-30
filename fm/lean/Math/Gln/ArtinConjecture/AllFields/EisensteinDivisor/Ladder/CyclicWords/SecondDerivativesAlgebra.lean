import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Cone
noncomputable section
namespace ArtinAllFields.EisensteinLadder.Second
variable {n : ℕ} {R Λ : Type} [CommRing R]

def rho (y : Cone n (0 : R)) : Matrix (Fin n) (Fin n) R := y.m.submatrix Fin.castSucc Fin.castSucc
def chi (y : Cone n (0 : R)) : R := y.m (Fin.last n) (Fin.last n)
@[simp] theorem rho_one : rho (1 : Cone n (0 : R)) = 1 := by ext; simp [rho, Matrix.one_apply]
@[simp] theorem chi_one : chi (1 : Cone n (0 : R)) = 1 := by simp [chi]
theorem rho_mul (y z : Cone n (0 : R)) : rho (y * z) = rho y * rho z := by
  ext; simp [rho, Cone.mul_m, Matrix.mul_apply, Fin.sum_univ_castSucc, coneStructureConst, Same]
theorem chi_mul (y z : Cone n (0 : R)) : chi (y * z) = chi y * chi z := by
  simp [chi, Cone.mul_m, coneStructureConst, Same]
theorem rho_unit {y : Cone n (0 : R)} (h : IsUnit y) : IsUnit (rho y) :=
  h.map (⟨⟨rho, rho_one⟩, rho_mul⟩ : Cone n (0 : R) →* _)
theorem chi_unit {y : Cone n (0 : R)} (h : IsUnit y) : IsUnit (chi y) :=
  h.map (⟨⟨chi, chi_one⟩, chi_mul⟩ : Cone n (0 : R) →* _)
theorem rho_surj (A : Matrix (Fin n) (Fin n) R) : ∃ y, rho y = A :=
  ⟨⟨Matrix.of fun i k => Fin.lastCases 0 (fun i => Fin.lastCases 0 (A i) k) i⟩, by ext; simp [rho]⟩

theorem sum_m {ι : Type} (s : Finset ι) (y : ι → Cone n (0 : R)) (i k) :
    (∑ a ∈ s, y a).m i k = ∑ a ∈ s, (y a).m i k :=
  map_sum (⟨⟨fun y => y.m i k, rfl⟩, fun _ _ => rfl⟩ : Cone n (0 : R) →+ R) _ _
theorem sum_ap {ι : Type} (s : Finset ι) (ξ : ι → Derivation ℤ R R) (r : R) :
    (∑ a ∈ s, ξ a) r = ∑ a ∈ s, ξ a r :=
  map_sum (⟨⟨fun y => y r, rfl⟩, fun _ _ => rfl⟩ : Derivation ℤ R R →+ R) _ _

def der (ξ : Derivation ℤ R R) (y : Cone n (0 : R)) : Cone n (0 : R) := ⟨y.m.map ξ⟩
@[simp] theorem der_m (ξ : Derivation ℤ R R) (y : Cone n (0 : R)) (i k) : (der ξ y).m i k = ξ (y.m i k) := rfl
theorem der_eq_zero {ξ : Derivation ℤ R R} {y : Cone n (0 : R)} : der ξ y = 0 ↔ ∀ i k, ξ (y.m i k) = 0 :=
  ⟨fun h i k => congrArg (·.m i k) h, fun h => by ext; simp [h]⟩
@[simp] theorem der_one (ξ : Derivation ℤ R R) : der ξ (1 : Cone n (0 : R)) = 0 := by
  ext; simp [Matrix.one_apply, apply_ite ξ]
theorem der_mul (ξ : Derivation ℤ R R) (y z : Cone n (0 : R)) : der ξ (y * z) = der ξ y * z + y * der ξ z := by
  ext i k
  simp only [der_m, Cone.mul_m, Cone.add_m, Matrix.add_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold coneStructureConst; split_ifs
  · simp
  · simp; ring
theorem map_rho (ξ : Derivation ℤ R R) (y : Cone n (0 : R)) : (rho y).map ξ = rho (der ξ y) := rfl
theorem map_chi (ξ : Derivation ℤ R R) (y : Cone n (0 : R)) : ξ (chi y) = chi (der ξ y) := rfl
@[simp] theorem rho_zero : rho (0 : Cone n (0 : R)) = 0 := rfl
@[simp] theorem chi_zero : chi (0 : Cone n (0 : R)) = 0 := rfl
theorem matrix_map_derivation_mul₃ {ι : Type} [Fintype ι] (ξ : Derivation ℤ R R) (A B : Matrix ι ι R) :
    (A * B).map ξ = A.map ξ * B + A * B.map ξ := by
  ext; simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem matrix_map_derivation_smul₂ {ι : Type} (ξ : Derivation ℤ R R) (a : R) (B : Matrix ι ι R) :
    (a • B).map ξ = ξ a • B + a • B.map ξ := by
  ext; simp [mul_comm, add_comm]
theorem matrix_map_derivation_sub {ι : Type} (ξ : Derivation ℤ R R) (A B : Matrix ι ι R) :
    (A - B).map ξ = A.map ξ - B.map ξ := by ext; simp

def E (c : Full n) : Cone n (0 : R) := ⟨Matrix.of fun i k => if (i, k) = c then 1 else 0⟩
abbrev col (r : Fin n) : Full n := (r.castSucc, Fin.last n)
abbrev row (r : Fin n) : Full n := (Fin.last n, r.castSucc)
theorem col_p (r : Fin n) : ¬ Same (col r).1 (col r).2 := by simp [Same]
theorem row_p (r : Fin n) : ¬ Same (row r).1 (row r).2 := by simp [Same]
theorem last_ne (r : Fin n) : Fin.last n ≠ r.castSucc := (Fin.castSucc_ne_last r).symm

theorem col_mul (r : Fin n) (y : Cone n (0 : R)) : E (col r) * y = chi y • E (col r) := by
  ext i k
  induction i using Fin.lastCases <;> induction k using Fin.lastCases <;>
    simp [Cone.mul_m, Fin.sum_univ_castSucc, coneStructureConst, Same, E, chi, last_ne]
theorem mul_row (r : Fin n) (y : Cone n (0 : R)) : y * E (row r) = chi y • E (row r) := by
  ext i k
  induction i using Fin.lastCases <;> induction k using Fin.lastCases <;>
    simp [Cone.mul_m, Fin.sum_univ_castSucc, coneStructureConst, Same, E, chi, last_ne]
theorem mul_col (r : Fin n) (y : Cone n (0 : R)) : y * E (col r) = ∑ s, rho y s r • E (col s) := by
  ext i k
  induction i using Fin.lastCases <;> induction k using Fin.lastCases <;>
    simp [Cone.mul_m, coneStructureConst, Same, E, rho, last_ne, sum_m]
theorem row_mul (r : Fin n) (y : Cone n (0 : R)) : E (row r) * y = ∑ s, rho y r s • E (row s) := by
  ext i k
  induction i using Fin.lastCases <;> induction k using Fin.lastCases <;>
    simp [Cone.mul_m, coneStructureConst, Same, E, rho, last_ne, sum_m]

theorem exists_N {A : Type} [Ring A] [Algebra R A] (ρ : List Λ → A) (χ : List Λ → R) (ρ0 : ρ [] = 1)
    (ρm : ∀ p q, ρ (p ++ q) = ρ p * ρ q) (χm : ∀ p q, χ (p ++ q) = χ p * χ q)
    (ρu : ∀ p, IsUnit (ρ p)) (χu : ∀ p, IsUnit (χ p)) (M : Λ → List Λ → Λ → List Λ → A)
    (hc : ∀ i a v j v', (i :: a :: v ++ j :: v').Nodup → χ [a] • M a v j (v' ++ [i]) = M i (a :: v) j v' * ρ [i])
    (hr : ∀ i v j a v', (i :: v ++ j :: a :: v').Nodup → χ [j] • M i v j (a :: v') = ρ [a] * M i (v ++ [j]) a v') :
    ∃ N : List Λ → A, (∀ i v j v', (i :: v ++ j :: v').Nodup → M i v j v' = χ v • (ρ v' * N (i :: v ++ j :: v'))) ∧
      ∀ p q, (p ++ q).Nodup → 3 ≤ (p ++ q).length → ρ p * N (q ++ p) = N (p ++ q) * ρ p := by
  have ex : ∀ w : List Λ, ∃ N : A, w.Nodup → ∀ i v' v j, w = i :: v ++ j :: v' → M i v j v' = χ v • (ρ v' * N) := by
    rintro (_ | ⟨i, t⟩)
    · exact ⟨0, by simp⟩
    rcases t.eq_nil_or_concat' with rfl | ⟨t, z, rfl⟩
    · exact ⟨0, by simp⟩
    obtain ⟨c, h⟩ := (χu t).exists_right_inv
    refine ⟨c • M i t z [], fun nd i' v' => ?_⟩
    induction v' with
    | nil =>
      intro v j e
      obtain ⟨rfl, rfl, rfl⟩ : i = i' ∧ t = v ∧ z = j := by simpa using e
      simp [ρ0, smul_smul, h]
    | cons a v' ih =>
      intro v j e
      apply (χu [j]).smul_left_cancel.1
      rw [hr _ _ _ _ _ (e ▸ nd), ih _ _ (by rw [e]; simp), χm, show ρ (a :: v') = _ from ρm [a] v',
        mul_smul_comm, smul_smul, mul_comm (χ v), mul_assoc]
  choose N hN using ex
  have key := fun i v j v' nd => hN _ nd i v' v j rfl
  have one : ∀ i t, (i :: t).Nodup → 3 ≤ (i :: t).length → ρ [i] * N (t ++ [i]) = N (i :: t) * ρ [i] := by
    rintro i (_ | ⟨a, _ | ⟨j, t⟩⟩) nd hl
    · simp at hl
    · simp at hl
    have := hc i a [] j t nd
    rw [key i [a] j t nd, key a [] j (t ++ [i]) (List.nodup_append_comm (l₁ := [i]).1 nd), smul_smul, ← χm,
      List.append_nil, smul_mul_assoc, (χu _).smul_left_cancel, ρm, mul_assoc, mul_assoc] at this
    exact (ρu _).mul_left_cancel this
  refine ⟨N, key, fun p => ?_⟩
  induction p with
  | nil => simp [ρ0]
  | cons i p ih =>
    intro q nd hl
    have := ih (q ++ [i]) (by rw [← List.append_assoc]; exact List.nodup_append_comm.1 nd) (by simp at hl ⊢; omega)
    rw [show ρ (i :: p) = _ from ρm [i] p, mul_assoc, List.append_cons, this, ← mul_assoc, ← List.append_assoc,
      one i (p ++ q) nd hl, mul_assoc]
    rfl
end ArtinAllFields.EisensteinLadder.Second
