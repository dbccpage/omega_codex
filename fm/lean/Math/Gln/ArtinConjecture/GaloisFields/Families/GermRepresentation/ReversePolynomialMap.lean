import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.ConjugationLifting
set_option autoImplicit false
set_option maxHeartbeats 800000
open Polynomial Module
noncomputable section
namespace ArtinGaloisProofs.GermInertiaProjector

section conjA
variable {A : Type} [CommRing A] [IsLocalRing A] [CharZero (IsLocalRing.ResidueField A)] {n b : ℕ}

theorem conj_aeval (hn : n = 2 * b + 1) (M : Matrix (Fin n) (Fin n) A) {f g e : A[X]} (hfg : M.charpoly = f * g)
    (hc : IsCoprime f g) (hf : f ∣ e) (hg : g ∣ 1 - e)
    (hdeg : (g.map (IsLocalRing.residue A)).natDegree = b) :
    aeval M e * aeval M e = aeval M e ∧ Commute (aeval M e) M ∧
    ∃ Y : GL (Fin n) A, ∀ i j, (Y.val * aeval M e * (Y⁻¹).val) i j -
      (Matrix.diagonal fun i : Fin n => if i.val ≤ n / 2 then (0 : A) else 1) i j ∈ IsLocalRing.maximalIdeal A := by
  classical
  set r := IsLocalRing.residue A
  have hidem : aeval M e * aeval M e = aeval M e := by
    obtain ⟨u, hu⟩ := hf
    obtain ⟨w, hw⟩ := hg
    have h1 : e - e * e = (f * g) * (u * w) := by
      calc e - e * e = e * (1 - e) := by ring
        _ = (f * u) * (g * w) := by rw [hw, ← hu]
        _ = _ := by ring
    have h2 : aeval M (e - e * e) = 0 := by
      rw [h1, map_mul, ← hfg, Matrix.aeval_self_charpoly, zero_mul]
    rw [map_sub, map_mul, sub_eq_zero] at h2
    exact h2.symm
  refine ⟨hidem, by simpa using ((Commute.all e X).map (aeval M)), ?_⟩
  let ψ : Matrix (Fin n) (Fin n) A →+* Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField A) := r.mapMatrix
  have hcomm : (algebraMap (IsLocalRing.ResidueField A) (Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField A))).comp r =
      ψ.comp (algebraMap A (Matrix (Fin n) (Fin n) A)) := RingHom.ext fun a => by
    ext i j
    simp only [RingHom.comp_apply, ψ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  have hmap : ψ (aeval M e) = aeval (M.map r) (e.map r) := map_aeval_eq_aeval_map hcomm e M
  have hidem' : aeval (M.map r) (e.map r) * aeval (M.map r) (e.map r) = aeval (M.map r) (e.map r) := by
    rw [← hmap, ← map_mul, hidem]
  have hrank := rank_of_aeval (M.map r) (F := f.map r) (G := g.map r) (e := e.map r)
    (by rw [Matrix.charpoly_map, hfg, Polynomial.map_mul]) (hc.map (Polynomial.mapRingHom r))
    (Polynomial.map_dvd r hf) (by simpa using Polynomial.map_dvd r hg) hidem'
  rw [hdeg] at hrank
  obtain ⟨Z, hZ⟩ := conj_idem hn _ hidem' hrank
  refine lift_conj (aeval M e) _ Z ?_
  rw [show (aeval M e).map r = ψ (aeval M e) from rfl, hmap, hZ]
  ext i j
  simp only [Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

end conjA

section polys
variable {R : Type} [CommRing R]

theorem reflect_one_sub_pow (c : R) (k : ℕ) : reflect k ((1 - C c * X) ^ k) = (X - C c) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((1 - C c * X) ^ k).natDegree ≤ k := by
      refine (natDegree_pow_le).trans ?_
      have : (1 - C c * X : R[X]).natDegree ≤ 1 := by compute_degree
      nlinarith
    have h2 : (1 - C c * X : R[X]).natDegree ≤ 1 := by compute_degree
    rw [pow_succ, reflect_mul _ _ h1 h2, ih, pow_succ]
    congr 1
    rw [reflect_sub, reflect_one, show (C c * X : R[X]) = C c * X ^ 1 by rw [pow_one], reflect_C_mul_X_pow]
    simp

theorem reverse_map_of {S : Type} [CommRing S] (φ : R →+* S) {H : R[X]} {k : ℕ} (hk : H.natDegree = k) :
    H.reverse.map φ = reflect k (H.map φ) := by
  rw [reverse, hk, reflect_map]

end polys

end ArtinGaloisProofs.GermInertiaProjector
