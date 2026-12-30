import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors
namespace ArtinSoluble.R.Cube
open System

variable {p : ℕ} [hp : Fact p.Prime] {B L : LimitField p} {A C : Type} [CommRing A] [CommRing C] {S Z : Set (Place p)}

theorem det_one_sub_pow [CharP C p] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (M : Matrix n n C) (k : ℕ) :
    (1 - M ^ p ^ k).det = (1 - M).det ^ p ^ k := by
  rw [← Matrix.det_pow, sub_pow_char_pow_of_commute _ _ (Commute.one_left M), one_pow]

theorem eul_pow (hL : IsGalPExt p B.toSubgroup L.toSubgroup) {θ : System B.toSubgroup A} {θ' : System L.toSubgroup A}
    (h : θ.NormRel S) (h' : θ'.NormRel S) (f : Iwasawa A (Cl B.toSubgroup S) →+* C)
    (f' : Iwasawa A (Cl L.toSubgroup S) →+* C) (hZ : IsPrimeSet B Z) (hS : ∀ w ∈ Z, w ∉ S) (hu : ∀ w ∈ Z, w.Unram B L)
    (he : ∀ w ∈ Z, ∀ φ k, w.IsFrob B φ → w.IsFrob L (φ ^ p ^ k) →
      f' (θ'.euler S w (φ ^ p ^ k)) = f (θ.euler S w φ) ^ p ^ k) :
    f' (θ'.eul S Z) = f (θ.eul S Z) ^ L.toSubgroup.relIndex B := by
  refine prime_induction (P := fun Z => f' (θ'.eul S Z) = f (θ.eul S Z) ^ L.toSubgroup.relIndex B) hZ (by simp)
    fun Y _ hY w hw hwY ih => ?_
  have hW := w.isPrimeSet_prime B
  have dj := disjoint_prime hY.stable hwY
  rw [θ.eul_union hY hW dj, θ'.eul_union (hY.mono hL.le) (hW.mono hL.le) dj, map_mul, map_mul, mul_pow, ih]
  congr 1
  obtain ⟨n, v, hv⟩ := (hW.mono hL.le).exists_reps
  have vZ : ∀ i, v i ∈ Z := fun i => prime_subset hZ.stable hw (hv.mem i)
  choose φ hφ using fun i => (v i).exists_isFrob B
  have hψ := fun i => (hφ i).pow (L := L) hL.le (hu _ (vZ i))
  rw [h'.eul_eq_prod (hW.mono hL.le).stable hv hψ fun i => hS _ (vZ i), ← hv.sum_relIndex hL.le, map_prod,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨m, hm⟩ := hL.pow_mem
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1
    (((hφ i).pow_mem_iff (L := L) hL.le (hu _ (vZ i)) _).1 (hm _ (hφ i).mem))
  rw [← Place.prime_eq_of_mem (hv.mem i), h.eul_prime (hS _ (vZ i)) (hφ i), hk]
  exact he _ (vZ i) _ _ (hφ i) (hk ▸ hψ i)

end ArtinSoluble.R.Cube
