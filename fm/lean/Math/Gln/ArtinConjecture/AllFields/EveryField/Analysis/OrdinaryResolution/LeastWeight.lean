import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
namespace ArtinAllFields.EF.An.OrdinaryResolution
open ArtinSoluble.L.Loc ArtinSoluble.L.Loc.Highest Matrix Polynomial
variable {N : ℕ} (𝒱 : Weight N) {R S : Type} [CommRing R] [CommRing S] {o : Fin N → ℕ}

def hv (g : Matrix (Fin N) (Fin N) R) : 𝒱.d → R := 𝒱.ρ g *ᵥ fun u => (𝒱.vec u : R)

theorem map_highestVector_apply (f : R →+* S) (g u) : f (hv 𝒱 g u) = hv 𝒱 (g.map f) u := by simp [hv, mulVec, dotProduct, apply_ρ]

theorem row_zero (w : 𝒱.d → ℤ) (h : ∀ (R : Type) [CommRing R] (l : Matrix _ _ R), (∀ i j, i < j → l i j = 0) → ∑ u, w u * hv 𝒱 l u = 0) (u) : w u = 0 := by
  have z := eq_zero_of_lower (diffs 𝒱) (f := fun g => (fun u => (w u : MvPolynomial _ ℤ)) ⬝ᵥ hv 𝒱 g) (fun g b hb => by
    simp only [hv, _root_.map_mul, ← mulVec_mulVec, ρ_vec 𝒱 hb, mulVec_smul, dotProduct_smul, smul_eq_mul]; ring) (h _)
  obtain ⟨v, n : 𝒱.vec v ≠ 0⟩ := Function.ne_iff.1 𝒱.vec_ne
  have := indep_ρ 𝒱 (k := ℚ) (fun u v => w u * 𝒱.vec v) fun g => by
    simpa [hv, mulVec, dotProduct, apply_ρ, show (mvPolynomialX (Fin N) (Fin N) ℤ).map (evalMat g.1) = g.1 by ext; simp, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
      using congrArg (evalMat g.1) z
  simpa [n] using congrFun₂ this u v

theorem exists_cochar (mono : Monotone o) : ∃ Q : 𝒱.d → 𝒱.d → ℤ[X],
    (∀ (R : Type) [CommRing R] (z : R) a b, 𝒱.ρ (diagonal fun i => z ^ o i) a b = z ^ (∑ i, o i * 𝒱.hw i) * (Q a b).eval₂ (Int.castRingHom R) z) ∧
    (StrictMono o → ∀ a b c, 𝒱.vec a * (Q b c).coeff 0 = 𝒱.vec b * (Q a c).coeff 0) := by
  obtain ⟨P, hP⟩ : ∃ P : 𝒱.d → 𝒱.d → ℤ[X], ∀ {R : Type} [CommRing R] (f : ℤ[X] →+* R) a b, 𝒱.ρ (diagonal fun i => f X ^ o i) a b = f (P a b) :=
    ⟨fun a b => 𝒱.ρ (diagonal fun i => X ^ o i) a b, by simp [apply_ρ]⟩
  have key {R : Type} [CommRing R] {l : Matrix _ _ R} (hl : ∀ i j, i < j → l i j = 0) : ∃ y : 𝒱.d → R[X],
      (∀ a k, ∑ u, (P a u).coeff k * hv 𝒱 l u = (X ^ (∑ i, o i * 𝒱.hw i) * y a).coeff k) ∧ (StrictMono o → ∃ c, ∀ a, (y a).coeff 0 = c * (𝒱.vec a : R)) := by
    let l' : Matrix (Fin N) (Fin N) R[X] := .of fun i j => C (l i j) * X ^ (o i - o j)
    refine ⟨hv 𝒱 l', fun a k => ?_, fun s => ⟨∏ i, l i i ^ 𝒱.hw i, fun a => ?_⟩⟩
    · have e : (diagonal fun i => X ^ o i) * l.map C = l' * diagonal fun i => X ^ o i := Matrix.ext fun i j => by
        simp only [diagonal_mul, mul_diagonal, map_apply, l', of_apply]
        obtain h | h := lt_or_ge i j
        · simp [hl i j h]
        · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (mono h), mul_comm]
      have := congrArg (fun g => (hv 𝒱 g a).coeff k) e
      simp only [hv, _root_.map_mul, ← mulVec_mulVec] at this
      refine .trans ?_ (this.trans ?_)
      · have := hP (mapRingHom (Int.castRingHom R))
        simp only [coe_mapRingHom, map_X] at this
        rw [← hv]; simp [mulVec, dotProduct, ← map_highestVector_apply, this]
      · rw [show 𝒱.ρ (diagonal _) *ᵥ _ = _ from 𝒱.poly_vec _ _ (blockTriangular_diagonal _)]
        simp [hv, mulVec_smul, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    · have e : l'.map (evalRingHom 0) = diagonal fun i => l i i := Matrix.ext fun i j => by
        obtain h | rfl | h := lt_trichotomy i j
        · simp [l', hl i j h, h.ne]
        · simp [l']
        · simp [l', h.ne', Nat.sub_ne_zero_of_lt (s h)]
      rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, map_highestVector_apply, e, show hv 𝒱 _ = _ from 𝒱.poly_vec _ _ (blockTriangular_diagonal _)]; simp
  generalize ∑ i, o i * 𝒱.hw i = e at key
  have d (a b) : X ^ e ∣ P a b := X_pow_dvd_iff.2 fun k lt => row_zero 𝒱 (fun b => (P a b).coeff k) (fun R _ l hl => by
    rw [(key hl).choose_spec.1, coeff_X_pow_mul', if_neg lt.not_ge]) b
  choose Q hQ using d
  refine ⟨Q, fun R _ z a b => by simpa [hQ] using hP (eval₂RingHom (Int.castRingHom R) z) a b, fun s a b c => sub_eq_zero.1 ?_⟩
  revert c
  refine row_zero 𝒱 _ fun R _ l hl => ?_
  obtain ⟨y, h, k⟩ := key hl
  obtain ⟨c, k⟩ := k s
  replace h (a) := h a (0 + e)
  simp only [hQ, coeff_X_pow_mul, k] at h
  simp only [Int.cast_sub, Int.cast_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, h]; ring

end ArtinAllFields.EF.An.OrdinaryResolution
