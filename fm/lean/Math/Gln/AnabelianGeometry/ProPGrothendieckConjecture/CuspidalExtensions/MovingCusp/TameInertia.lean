import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.MarkedLineExtension

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open IntermediateField ProPGrothendieck.MarkedLine Polynomial
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] {V : ValuationSubring Ω} {x y : Ω ≃ₐ[F] Ω}
theorem valuation_apply_eq_of_stabilizes (h : ∀ z, x z ∈ V ↔ z ∈ V) (r : Ω) : V.valuation (x r) = V.valuation r := by
  obtain ⟨n, n0, w, e⟩ := exists_valuation_pow_eq_valuation_algebraMap (F := F) (V := V) r
  obtain rfl | r0 := eq_or_ne r 0
  · simp
  have w0 : V.valuation (algebraMap F Ω w) ≠ 0 := e ▸ by simpa [n0] using r0
  have a : V.valuation (r ^ n / algebraMap F Ω w) = 1 := by rw [map_div₀, map_pow, e, div_self w0]
  have b : V.valuation (x (r ^ n / algebraMap F Ω w)) = 1 := ((V.valuation_le_one_iff _).2 ((h _).2 ((V.valuation_le_one_iff _).1 a.le))).eq_of_not_lt
    (mt (ac_lt x.toRingEquiv h _).1 a.not_lt)
  rw [map_div₀, map_pow, x.commutes, map_div₀, map_pow, div_eq_one_iff_eq w0, ← e] at b
  exact (pow_left_inj₀ zero_le zero_le n0).1 b
theorem valuation_pow_apply_sub_lt (h : ∀ z, x z ∈ V ↔ z ∈ V) (i : FinitelyGeneratedFields.In V x) {r c : Ω} (m : c ∈ V) (o : V.valuation (x r - c * r) < V.valuation r) (n : ℕ) :
    V.valuation ((x ^ n) r - c ^ n * r) < V.valuation r := by
  have r0 : 0 < V.valuation r := zero_le.trans_lt o
  induction n with
  | zero => simpa using r0
  | succ n ih =>
    rw [show (x ^ (n + 1)) r - c ^ (n + 1) * r = x ((x ^ n) r - c ^ n * r) + (x (c ^ n) - c ^ n) * x r + c ^ n * (x r - c * r) by
      rw [pow_succ' x, AlgEquiv.mul_apply, map_sub, map_mul]; ring]
    refine V.valuation.map_add_lt (V.valuation.map_add_lt (by rwa [valuation_apply_eq_of_stabilizes h]) ?_) ?_
    · rw [map_mul, valuation_apply_eq_of_stabilizes h]
      exact mul_lt_of_lt_one_left r0 (i _ (pow_mem m n))
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le ((V.valuation_le_one_iff _).2 (pow_mem m n))).trans_lt o
theorem conj_mul_pow_inv_mem_of_rootsOfUnity [CharZero Ω] [IsAlgClosed Ω] (n : ∀ m : ℕ, m ≠ 0 → V.valuation m = 1) (h : ∀ z, x z ∈ V ↔ z ∈ V) (i : FinitelyGeneratedFields.In V x) (hy : ∀ z, y z ∈ V ↔ z ∈ V) {N : Subgroup (Ω ≃ₐ[F] Ω)}
    (nn : N.Normal) (nc : IsClosed (N : Set (Ω ≃ₐ[F] Ω))) {q e : ℕ} (q0 : 0 < q) (m : x ^ q ∈ N) (hz : ∀ ζ : Ω, ζ ^ q = 1 → y ζ = ζ ^ e) : y * x * y⁻¹ * (x ^ e)⁻¹ ∈ N := by
  have e1 : (fixedField N).fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField ⟨N, nc⟩
  have : IsGalois F (fixedField N) := (InfiniteGalois.normal_iff_isGalois _).1 (e1.symm ▸ nn)
  have key : ∀ r ∈ fixedField N, r ≠ 0 → V.valuation ((y * x * y⁻¹ * (x ^ e)⁻¹) r - r) < V.valuation r := fun r rn r0 => by
    have v0 : 0 < V.valuation r := zero_lt_iff.2 (by simpa using r0)
    have u1 : V.valuation (x r / r) = 1 := by rw [map_div₀, valuation_apply_eq_of_stabilizes h, div_self v0.ne']
    have a := valuation_pow_apply_sub_lt h i (r := r) ((V.valuation_le_one_iff _).1 u1.le) (by rwa [div_mul_cancel₀ _ r0, sub_self, map_zero]) q
    rw [show (x ^ q) r = r from rn ⟨_, m⟩, ← one_sub_mul, map_mul, mul_lt_iff_lt_one_left v0, Valuation.map_sub_swap] at a
    have : NeZero q := ⟨q0.ne'⟩
    obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω q
    obtain ⟨ζ, z1, z2⟩ : ∃ ζ : Ω, ζ ^ q = 1 ∧ V.valuation (x r / r - ζ) < 1 := by
      by_contra! o
      have := congrArg (eval (x r / r)) (X_pow_sub_one_eq_prod q0 hη)
      simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at this
      rw [this, map_prod] at a
      exact a.not_ge (Finset.one_le_prod' fun ζ z => o ζ ((mem_nthRootsFinset q0 1).1 z))
    have zv : ζ ∈ V := (V.valuation_le_one_iff _).1 ((pow_eq_one_iff_left q0.ne').1 (by rw [← map_pow, z1, map_one])).le
    have b : ∀ s, V.valuation s = V.valuation r → V.valuation (x s - ζ * s) < V.valuation s := fun s o => by
      have w1 : V.valuation (s / r) = 1 := by rw [map_div₀, o, div_self v0.ne']
      rw [show x s - ζ * s = (x (s / r) - s / r) * x r + (x r / r - ζ) * s by
        have : x r ≠ 0 := by simpa using r0
        rw [map_div₀]; field_simp; ring]
      refine V.valuation.map_add_lt ?_ ?_
      · rw [map_mul, valuation_apply_eq_of_stabilizes h, o]
        exact mul_lt_of_lt_one_left v0 (i _ ((V.valuation_le_one_iff _).1 w1.le))
      · rw [map_mul]
        exact mul_lt_of_lt_one_left (o ▸ v0) z2
    obtain ⟨s, rfl⟩ := (x ^ e * y).surjective r
    have hp : ∀ (j : ℕ) s, V.valuation ((x ^ j) s) = V.valuation s := fun j => by
      induction j with
      | zero => simp
      | succ j ih => intro s; rw [pow_succ, AlgEquiv.mul_apply, ih, valuation_apply_eq_of_stabilizes h]
    rw [← AlgEquiv.mul_apply, show y * x * y⁻¹ * (x ^ e)⁻¹ * (x ^ e * y) = y * x by group]
    simp only [AlgEquiv.mul_apply, hp] at b ⊢
    have c1 := b s (valuation_apply_eq_of_stabilizes hy s).symm
    rw [← valuation_apply_eq_of_stabilizes hy, ← valuation_apply_eq_of_stabilizes hy s, map_sub, map_mul, hz ζ z1] at c1
    simpa using V.valuation.map_sub_lt c1 (valuation_pow_apply_sub_lt h i zv (b _ rfl) e)
  generalize y * x * y⁻¹ * (x ^ e)⁻¹ = d at key
  have := eq_one_of_valuation_sub_lt_valuation (V := V.comap (algebraMap (fixedField N) Ω)) (d := AlgEquiv.restrictNormalHom (fixedField N) d) (fun m m0 =>
    ((ValuationSubring.valuation_le_one_iff _ _).2 (natCast_mem _ m)).eq_of_not_lt (by rw [cm_lt, map_natCast, n m m0]; exact lt_irrefl _)) fun r r0 => by
      have := key r r.2 (by simpa using r0)
      rw [← div_lt_one₀ (zero_lt_iff.2 (by simpa using r0)), ← map_div₀] at this ⊢
      rw [cm_lt, map_div₀, map_sub]
      exact (d.restrictNormal_commutes (fixedField N) r).symm ▸ this
  rw [← e1, ← IntermediateField.restrictNormalHom_ker]
  exact this
end ProPGrothendieck.CuspidalExtension
