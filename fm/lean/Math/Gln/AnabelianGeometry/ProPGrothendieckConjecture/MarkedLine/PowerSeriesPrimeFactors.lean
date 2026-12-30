import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine

noncomputable section
namespace ProPGrothendieck.MarkedLine
open PowerSeries
theorem hilbert90_isLocallyConstant_cocycle {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (κ : (Ω ≃ₐ[F] Ω) → Ω) (hκ : IsLocallyConstant κ) (k0 : ∀ g, κ g ≠ 0)
    (cc : ∀ g h, κ (g * h) = κ g * g (κ h)) : ∃ r ≠ 0, ∀ g, g r = κ g * r := by
  have k1 : κ 1 = 1 := by have := cc 1 1; rw [mul_one] at this; exact (mul_eq_left₀ (k0 1)).1 this.symm
  obtain ⟨E, hE, hk⟩ := (krullTopology_mem_nhds_one_iff F Ω _).1 ((hκ {1}).mem_nhds k1)
  let N := E.fixingSubgroup
  let ρ : (Ω ≃ₐ[F] Ω) ⧸ N → (E →ₐ[F] Ω) := fun q => (q.out : Ω →ₐ[F] Ω).comp E.val
  have hρ : Function.Injective ρ := by
    intro q q' e
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => q.out.symm_apply_eq.2 (DFunLike.congr_fun e ⟨x, hx⟩).symm
  haveI := Finite.of_injective ρ hρ
  letI := Fintype.ofFinite ((Ω ≃ₐ[F] Ω) ⧸ N)
  have li := (linearIndependent_monoidHom E Ω).comp (fun q => ((ρ q : E →ₐ[F] Ω) : E →* Ω)) fun q q' e => hρ (AlgHom.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨y, hy⟩ : ∃ y : E, ∑ q : (Ω ≃ₐ[F] Ω) ⧸ N, (κ q.out)⁻¹ * q.out (y : Ω) ≠ 0 := by
    by_contra! hn
    exact inv_ne_zero (k0 _) (Fintype.linearIndependent_iff.1 li (fun q => (κ q.out)⁻¹) (funext fun y => (Finset.sum_apply ..).trans (hn y)) (1 : Ω ≃ₐ[F] Ω))
  refine ⟨_, hy, fun g => ?_⟩
  rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm g) fun q : (Ω ≃ₐ[F] Ω) ⧸ N => (κ q.out)⁻¹ * q.out (y : Ω), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N (g * q.out)
  have e : (MulAction.toPerm g q : _ ⧸ N) = ((g * q.out :) : _ ⧸ N) := (MulAction.Quotient.mk_smul_out N g q).symm
  have h1 : κ n = 1 := hk n.2
  have h2 : n.1 (y : Ω) = y := (IntermediateField.mem_fixingSubgroup_iff _ _).1 n.2 y y.2
  have := k0 g
  rw [e, hn, cc, h1, map_one, mul_one, cc, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2, map_mul, map_inv₀, mul_inv]
  field_simp
open scoped PowerSeries.WithPiTopology in
theorem exists_limit_unit_mul_prime_pow_powers {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A] (p : ℕ) (u : ℕ → A⟦X⟧) (u1 : ∀ m, constantCoeff (u m) = 1)
    (h : ∀ m, ∃ w, constantCoeff w = 1 ∧ u (m + 1) = u m * w ^ p ^ m) : ∃ U, constantCoeff U = 1 ∧ ∀ m, ∃ v, constantCoeff v = 1 ∧ u m = U * v ^ p ^ m := by
  have : CompactSpace A⟦X⟧ := inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → A))
  have c := PowerSeries.WithPiTopology.continuous_constantCoeff A
  let S : ℕ → Set A⟦X⟧ := fun m => Prod.fst '' {z : A⟦X⟧ × A⟦X⟧ | constantCoeff z.1 = 1 ∧ constantCoeff z.2 = 1 ∧ u m = z.1 * z.2 ^ p ^ m}
  have k : ∀ m, IsCompact (S m) := fun m => ((isClosed_eq (c.comp continuous_fst) continuous_const).inter ((isClosed_eq (c.comp continuous_snd) continuous_const).inter
    (isClosed_eq continuous_const (continuous_fst.mul (continuous_snd.pow _))))).isCompact.image continuous_fst
  obtain ⟨U, o⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S (by
    rintro m _ ⟨⟨U, v⟩, ⟨a, b, e⟩, rfl⟩
    obtain ⟨w, w1, d⟩ := h m
    obtain ⟨w', i⟩ := (isUnit_iff_constantCoeff.2 (w1 ▸ isUnit_one)).exists_right_inv
    refine ⟨⟨U, v ^ p * w'⟩, ⟨a, ?_, ?_⟩, rfl⟩
    · simpa [w1, show constantCoeff v = 1 from b] using congrArg constantCoeff i
    · simp only at e ⊢
      rw [mul_pow, ← pow_mul, ← pow_succ', ← mul_assoc, ← e, d, mul_assoc, ← mul_pow, i, one_pow, mul_one])
    (fun m => ⟨_, ⟨u m, 1⟩, ⟨u1 m, by simp, by simp⟩, rfl⟩) (k 0) fun m => (k m).isClosed
  obtain ⟨_, ⟨a, -⟩, rfl⟩ := Set.mem_iInter.1 o 0
  refine ⟨_, a, fun m => ?_⟩
  obtain ⟨z, ⟨-, b, c⟩, d⟩ := Set.mem_iInter.1 o m
  exact ⟨_, b, d ▸ c⟩
variable {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
theorem C_dvd_iff_map_residue_eq_zero {π : A} (i : Irreducible π) (a : A⟦X⟧) : C π ∣ a ↔ a.map (IsLocalRing.residue A) = 0 := by
  have : ∀ x, IsLocalRing.residue A x = 0 ↔ π ∣ x := fun x => by rw [IsLocalRing.residue_eq_zero_iff, i.maximalIdeal_eq, Ideal.mem_span_singleton]
  refine ⟨by rintro ⟨b, rfl⟩; simp [(this π).2 dvd_rfl], fun h => ?_⟩
  choose b e using fun n => (this (coeff n a)).1 (by simpa using congrArg (coeff n) h)
  exact ⟨mk b, PowerSeries.ext fun n => by simp [← e]⟩
theorem prime_C_powerSeries_of_irreducible {π : A} (i : Irreducible π) : Prime (C π : A⟦X⟧) :=
  ⟨fun e => i.ne_zero (by simpa using congrArg constantCoeff e), fun u => i.not_isUnit (by simpa using u.map constantCoeff), fun a b => by simp [C_dvd_iff_map_residue_eq_zero i]⟩
theorem exists_eq_C_mul_of_dvd_C {a : A⟦X⟧} {e : A} (e0 : e ≠ 0) (h : a ∣ C e) : ∃ c ≠ 0, ∃ v, constantCoeff v = 1 ∧ a = C c * v := by
  obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible e0 i
  rw [map_mul, (u.isUnit.map C).dvd_mul_left, map_pow, dvd_prime_pow (prime_C_powerSeries_of_irreducible i)] at h
  obtain ⟨j, -, h⟩ := h
  obtain ⟨w, rfl⟩ := h.symm
  obtain ⟨c, d⟩ := (w.isUnit.map constantCoeff).exists_right_inv
  refine ⟨π ^ j * constantCoeff w.1, mul_ne_zero (pow_ne_zero _ i.ne_zero) (left_ne_zero_of_mul_eq_one d), w * C c, by simpa using d, ?_⟩
  rw [map_mul, map_pow, mul_comm w.1, mul_assoc, ← mul_assoc (C _), ← map_mul, d, map_one, one_mul]
variable [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
theorem exists_polynomial_eq_mul_unit (a : A⟦X⟧) : ∃ P : Polynomial A, ∃ w, IsUnit w ∧ (P : A⟦X⟧) = a * w := by
  rcases eq_or_ne a 0 with rfl | a0
  · exact ⟨0, 1, by simp⟩
  obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨k, b, n, rfl⟩ := WfDvdMonoid.max_power_factor' a0 (prime_C_powerSeries_of_irreducible i).not_unit
  obtain ⟨P, w, -, ⟨w, rfl⟩, rfl⟩ := b.exists_isWeierstrassFactorization (mt (C_dvd_iff_map_residue_eq_zero i b).2 n)
  exact ⟨.C π ^ k * P, w⁻¹.1, w⁻¹.isUnit, by simp [mul_assoc]⟩
theorem dvd_C_or_exists_polynomial_division [CharZero A] {a : A⟦X⟧} (a0 : a ≠ 0) : (∃ e ≠ 0, a ∣ C e) ∨ ∃ P : Polynomial A, Prime (P : A⟦X⟧) ∧ ↑P ∣ a ∧ (∀ e ≠ 0, ¬ (P : A⟦X⟧) ∣ C e) ∧
    ¬ (P : A⟦X⟧) ∣ ↑P.derivative ∧ ∀ (N : ℕ) (b : A⟦X⟧), ∃ (q : A⟦X⟧) (S : Polynomial A), b = P ^ N * q + S := by
  obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨k, b, n, rfl⟩ := WfDvdMonoid.max_power_factor' a0 (prime_C_powerSeries_of_irreducible i).not_unit
  by_cases u : IsUnit b
  · exact .inl ⟨π ^ k, pow_ne_zero _ i.ne_zero, by rw [u.mul_right_dvd, map_pow]⟩
  obtain ⟨q, j, d⟩ := WfDvdMonoid.exists_irreducible_factor u (right_ne_zero_of_mul a0)
  obtain ⟨P, w, z, w1, rfl⟩ := q.exists_isWeierstrassFactorization (mt (C_dvd_iff_map_residue_eq_zero i q).2 fun h => n (h.trans d))
  rw [w1.mul_right_dvd] at d
  have j := ((irreducible_mul_isUnit w1).1 j).prime
  refine .inr ⟨P, j, d.mul_left _, fun e e0 h => ?_, fun h => ?_, fun N b => ?_⟩
  · obtain ⟨c, -, v, v1, o⟩ := exists_eq_C_mul_of_dvd_C e0 h
    refine n (.trans ?_ d)
    rw [o] at j ⊢
    exact (map_dvd C (Ideal.mem_span_singleton.1 (i.maximalIdeal_eq ▸ fun x => j.not_unit ((x.map C).mul (isUnit_iff_constantCoeff.2 (v1 ▸ isUnit_one)))))).mul_right _
  · have : P ∣ P.derivative := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
      exact z.algEquivQuotient.injective (by simpa [Polynomial.IsDistinguishedAt.algEquivQuotient] using h)
    rw [Polynomial.dvd_derivative_iff] at this
    exact j.not_unit (by rw [z.monic.natDegree_eq_zero.1 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero this)]; simp)
  · induction N with
    | zero => exact ⟨b, 0, by simp⟩
    | succ N ih =>
      obtain ⟨q, S, rfl⟩ := ih
      obtain ⟨q', S', -, rfl⟩ := q.exists_isWeierstrassDivision (g := P) (mt (C_dvd_iff_map_residue_eq_zero i _).2 fun h => n (h.trans d))
      exact ⟨q', P ^ N * S' + S, by push_cast; ring⟩
end ProPGrothendieck.MarkedLine
