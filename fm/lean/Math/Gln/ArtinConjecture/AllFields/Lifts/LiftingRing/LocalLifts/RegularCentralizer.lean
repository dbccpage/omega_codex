import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
open Gal Polynomial
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {t : Fin n → R} {y z : Mat n R}

theorem orderPolyShift_mem (t : Fin n → R) (η y) : Ot.of t (orderPolyShift t η y) ∈ Algebra.adjoin R {Ot.of t y} := by
  simp only [orderPolyShift, map_sum, map_smul, Ot.of_opow, map_sub, Ot.of_one]
  exact sum_mem fun i _ => Subalgebra.smul_mem _ (pow_mem (sub_mem (Algebra.self_mem_adjoin_singleton _ _) (one_mem _)) _) _

open TrivSqZeroExt in
theorem exists_aeval (s : (toMat t y).charpoly.Separable) (c : Commute (Ot.of t y) (Ot.of t z)) : ∃ q : R[X], Ot.of t z = aeval (Ot.of t y) q := by
  let t' : Fin n → DualNumber R := inl ∘ t
  let f : DualNumber R →+* R := fstHom R R R
  have cs (i m k) : cst t' i m k = inl (cst t i m k) := (map_cst t (inlHom R R) i m k).symm
  let F : Ot t' →+ Ot t := .mk' (fun a => Ot.of t (((Ot.of t').symm a).map f)) fun _ _ => rfl
  let S : Ot t' →+ Ot t := .mk' (fun a => Ot.of t (((Ot.of t').symm a).map snd)) fun _ _ => rfl
  have Fm (a b) : F (a * b) = F a * F b := map_orderMul t' f a b
  have sm (a b : Mat n _) : (triangularAlgebraMul t' a b).map snd = triangularAlgebraMul t (a.map fst) (b.map snd) + triangularAlgebraMul t (a.map snd) (b.map fst) := by
    ext i k; simp [orderMul_apply, cs, snd_sum, Finset.sum_add_distrib]
  have Sm (a b) : S (a * b) = F a * S b + S a * F b := sm a b
  have sc (g : DualNumber R → R) (h : g 0 = 0) (a : DualNumber R) : (a • 1 : Mat n (DualNumber R)).map g = g a • 1 := by
    ext i k; by_cases e : i = k <;> simp [e, h]
  have Fa (a : DualNumber R) : F (algebraMap _ _ a) = algebraMap R _ (f a) := sc f rfl a
  have Sa (a : DualNumber R) : S (algebraMap _ _ a) = algebraMap R _ a.snd := sc snd rfl a
  obtain ⟨γ, Fγ, Sγ, e⟩ : ∃ γ, F (Ot.of t' γ) = Ot.of t y ∧ S (Ot.of t' γ) = Ot.of t z ∧ (toMat t' γ).map f = toMat t y :=
    ⟨.of fun i k => (y i k, z i k), rfl, rfl, map_toMat ..⟩
  clear_value F S
  have key (q : (DualNumber R)[X]) : F (aeval (Ot.of t' γ) q) = aeval (Ot.of t y) (q.map f) ∧
      ∃ r : R[X], S (aeval (Ot.of t' γ) q) = aeval (Ot.of t y) (q.map f).derivative * Ot.of t z + aeval (Ot.of t y) r := by
    induction q using Polynomial.induction_on with
    | C a => exact ⟨by simp [Fa], C a.snd, by simp [Sa]⟩
    | add q q' a b =>
      obtain ⟨a, r, e⟩ := a; obtain ⟨b, r', e'⟩ := b
      exact ⟨by simp [a, b], r + r', by simp only [map_add, Polynomial.map_add, e, e', add_mul]; abel⟩
    | monomial k a ih =>
      rw [pow_succ, ← mul_assoc]; generalize C a * X ^ k = q at *
      obtain ⟨a, r, e⟩ := ih
      exact ⟨by simp [Fm, a, Fγ], r * X, by simp [Sm, a, e, Fγ, Sγ, add_mul, mul_assoc, c.eq]; abel⟩
  obtain ⟨-, r, k⟩ := key (toMat t' γ).charpoly
  rw [Ot.aeval_charpoly, map_zero, ← Matrix.charpoly_map, e] at k
  obtain ⟨a, b, s⟩ := s
  have := congrArg (aeval (Ot.of t y)) s
  rw [map_add, map_mul, map_mul, Ot.aeval_charpoly, mul_zero, zero_add, map_one] at this
  exact ⟨b * -r, by rw [map_mul, map_neg, neg_eq_of_add_eq_zero_left k.symm, ← mul_assoc, this, one_mul]⟩

theorem exists_orderPolyShift [Nontrivial R] (s : (toMat t y).charpoly.Separable) (c : triangularAlgebraMul t y z = triangularAlgebraMul t z y) : ∃ η, z = orderPolyShift t η y := by
  obtain ⟨q, e⟩ := exists_aeval s c
  have d : (toMat t y).charpoly.natDegree = n + 1 := by simp
  have l := natDegree_modByMonic_lt q (toMat t y).charpoly_monic fun e => by rw [e] at d; simp at d
  rw [d, ← natDegree_taylor _ 1] at l
  refine ⟨fun i => (taylor 1 (q %ₘ (toMat t y).charpoly)).coeff i, (Ot.of t).injective ?_⟩
  simp only [orderPolyShift, map_sum, map_smul, Ot.of_opow]
  refine .trans ?_ ((aeval_eq_sum_range' l _).trans (Finset.sum_range _))
  rw [taylor_apply, aeval_comp]
  simp [modByMonic_eq_sub_mul_div, Matrix.charpoly_monic, Ot.aeval_charpoly, e]

theorem sep_of_map [IsLocalRing R] [IsArtinianRing R] [Nontrivial R'] {f : R →+* R'} (su : Function.Surjective f)
    (s : (toMat (f ∘ t) (y.map f)).charpoly.Separable) : (toMat t y).charpoly.Separable := by
  rw [← map_toMat, Matrix.charpoly_map] at s
  generalize (toMat t y).charpoly = q at *
  obtain ⟨a, b, e⟩ := (map_surjective f su).exists₂.1 s
  have z : (a * q + b * q.derivative - 1).map f = 0 := by simpa [sub_eq_zero] using e
  obtain ⟨u, e⟩ := ((Polynomial.isNilpotent_iff (P := a * q + b * q.derivative - 1)).2 fun i =>
    Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 fun u => (u.map f).ne_zero (by rw [← coeff_map, z, coeff_zero])).isUnit_add_one.exists_left_inv
  exact ⟨u * a, u * b, by linear_combination e⟩

theorem sep_of_mem {k : Type} [Field k] {t : Fin n → k} {y z : Mat n k} (s : (toMat t z).charpoly.Separable) (m : Ot.of t z ∈ Algebra.adjoin k {Ot.of t y}) :
    (toMat t y).charpoly.Separable := by
  classical
  have key {K : Type} [Field K] [IsAlgClosed K] (M : Mat n K) (q : K[X]) (s : (aeval M q).charpoly.Separable) : M.charpoly.Separable := by
    have c (M : Mat n K) : M.charpoly.roots.card = n + 1 := by simp [IsAlgClosed.card_roots_eq_natDegree]
    have sp (M : Mat n K) : (M.charpoly.roots.toFinset : Set K) = spectrum K M := by
      ext x; simp [Matrix.mem_spectrum_iff_isRoot_charpoly, M.charpoly_monic.ne_zero]
    rw [← nodup_roots_iff_of_splits M.charpoly_monic.ne_zero (IsAlgClosed.splits _), ← Multiset.toFinset_card_eq_card_iff_nodup]
    refine (Multiset.toFinset_card_le _).antisymm (((c M).trans (c (aeval M q)).symm).trans_le ?_)
    rw [← Multiset.toFinset_card_of_nodup (nodup_roots s)]
    refine Finset.card_le_card_of_surjOn (eval · q) ?_
    rw [sp, sp]
    exact (spectrum.map_polynomial_aeval_of_nonempty M q (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K M)).le
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨q, e⟩ := (AlgHom.mem_range _).1 m
  rw [← separable_map (algebraMap k (AlgebraicClosure k)), ← Matrix.charpoly_map] at s ⊢
  refine key ((Algebra.ofId k _).mapMatrix.comp (Ot.mat t) (Ot.of t y)) (q.map (algebraMap k _)) ?_
  rwa [aeval_map_algebraMap, aeval_algHom_apply, e]

end ArtinAllFields.GaloisLifts.LiftingRing.LocalLifts
