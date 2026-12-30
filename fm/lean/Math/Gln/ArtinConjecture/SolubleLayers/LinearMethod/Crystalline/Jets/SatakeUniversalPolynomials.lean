import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
namespace ArtinSoluble.L.Crys.CrystallineJets.SatAlg
open Polynomial
open Z (ofRoots)
variable {R T : Type} [CommRing R] [CommRing T]

theorem coeff_ofRoots (a : Multiset R) (k : ℕ) : (ofRoots a).coeff k = (-1) ^ k * a.esymm k := by
  induction a using Multiset.induction generalizing k with
  | empty => cases k <;> simp [ofRoots, Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons x a ih =>
    rw [show ofRoots (x ::ₘ a) = ofRoots a - C x * (X * ofRoots a) by simp [ofRoots]; ring]
    cases k <;> simp [ih, Multiset.esymm, Multiset.sum_map_mul_left]; ring

theorem map_coeff {F : Type} [FunLike F R T] [RingHomClass F R T] (f : F) (a k) : f ((ofRoots a).coeff k) = (ofRoots (a.map f)).coeff k :=
  (coeff_map (f : R →+* T) k).symm.trans (by simp [ofRoots, Polynomial.map_multiset_prod])

theorem exists_univ (n e i : ℕ) : ∃ U : MvPolynomial ℕ ℤ, ∀ {R : Type} [CommRing R] (a : Multiset R), a.card = n →
    U.eval₂ (Int.castRingHom R) (ofRoots a).coeff = (ofRoots (a.map (· ^ e))).coeff i := by
  obtain ⟨V, h⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) ℤ le_rfl ⟨(ofRoots (Finset.univ.val.map (MvPolynomial.X · ^ e))).coeff i, fun σ => by
    conv_rhs => rw [← Multiset.map_univ_val_equiv σ]
    rw [map_coeff]
    simp only [Multiset.map_map]; simp [Function.comp_def]⟩
  refine ⟨V.eval₂ MvPolynomial.C fun k => (-1) ^ (k.1 + 1) * .X (k.1 + 1), fun {R} _ a c => ?_⟩
  obtain ⟨f, rfl⟩ : ∃ f : Fin n → R, Finset.univ.val.map f = a := by
    obtain ⟨l⟩ := a; obtain rfl : l.length = n := c; exact ⟨l.get, by simp⟩
  replace h := congrArg (MvPolynomial.aeval f ·.1) h
  simp only [MvPolynomial.esymmAlgHom_apply, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  refine Eq.trans ?_ (h.trans (by rw [map_coeff]; simp [Function.comp_def]))
  rw [← MvPolynomial.eval₂_assoc]
  simp [coeff_ofRoots, ← mul_assoc, ← mul_pow, MvPolynomial.aeval_def]

theorem exists_num (U : MvPolynomial ℕ ℤ) (P : T[X]) (h : T) : ∃ (t : T) (k : ℕ), ∀ {S : Type} [CommRing S] (f : T →+* S) (Q : S[X]),
    P.map f = f h • Q → f t = f h ^ k * U.eval₂ (Int.castRingHom S) Q.coeff := by
  induction U using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, fun _ _ _ => by rw [MvPolynomial.eval₂_C]; simp⟩
  | add _ _ a b =>
    obtain ⟨s, j, a⟩ := a; obtain ⟨t, k, b⟩ := b
    exact ⟨s * h ^ k + t * h ^ j, j + k, fun f Q e => by simp [a f Q e, b f Q e]; ring⟩
  | mul_X _ i a =>
    obtain ⟨s, j, a⟩ := a
    exact ⟨s * P.coeff i, j + 1, fun f Q e => by rw [map_mul, ← coeff_map, e, a f Q e]; simp; ring⟩

theorem exists_eqn (U : MvPolynomial ℕ ℤ) (P P' : T[X]) (h h' d : T) (i : ℕ) : ∃ t : T, ∀ {S : Type} [CommRing S] (f : T →+* S),
    (f t ≠ 0 → f h ≠ 0 ∧ f h' ≠ 0 ∧ f d ≠ 0) ∧ ∀ Q Q' : S[X], P.map f = f h • Q → P'.map f = f h' • Q' → IsUnit (f h) → IsUnit (f h') → IsUnit (f d) →
      (f t = 0 ↔ U.eval₂ (Int.castRingHom S) Q.coeff = Q'.coeff i) := by
  obtain ⟨t, k, e⟩ := exists_num U P h
  refine ⟨h * h' * d * (h' * t - h ^ k * P'.coeff i), fun f => ⟨fun n => ?_, fun Q Q' q q' a b c => ?_⟩⟩
  · refine ⟨?_, ?_, ?_⟩ <;> exact fun o => n (by simp [o])
  simp only [map_mul, map_sub, map_pow]
  rw [((a.mul b).mul c).mul_right_eq_zero, sub_eq_zero, e f Q q, ← coeff_map, q', mul_left_comm, (a.pow k).mul_right_inj, coeff_smul, smul_eq_mul, b.mul_right_inj]

end ArtinSoluble.L.Crys.CrystallineJets.SatAlg
