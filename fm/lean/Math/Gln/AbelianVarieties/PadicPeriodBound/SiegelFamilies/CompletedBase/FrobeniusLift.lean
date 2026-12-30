import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.SimpleRoots
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.Sheets
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.FiniteIndexFixer
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Polynomial IntermediateField
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.K

section
variable (F : Type) [NormedField F] [IsUltrametricDist F]
def ball : Subring F := (NormedField.valuation (K := F)).integer
variable {F}
theorem mem_ball {x : F} : x ∈ ball F ↔ ‖x‖ ≤ 1 := Iff.rfl
theorem int_le {R : Type} [CommRing R] (φ : R →+* F) (h : ∀ r, ‖φ r‖ ≤ 1) {x : F} (hx : φ.IsIntegralElem x) : ‖x‖ ≤ 1 := by
  obtain ⟨p, m, e⟩ := hx
  refine (Valuation.integer.integers (NormedField.valuation (K := F))).mem_of_integral
    ⟨p.map (φ.codRestrict (ball F) h), m.map _, ?_⟩
  exact (eval₂_map _ _ _).trans e
theorem eval_le {R : Type} [CommRing R] (φ : R →+* F) (h : ∀ r, ‖φ r‖ ≤ 1) {x : F} (hx : ‖x‖ ≤ 1) (B : R[X]) :
    ‖B.eval₂ φ x‖ ≤ 1 := by
  have := (B.eval₂ (φ.codRestrict (ball F) h) ⟨x, hx⟩).2
  rwa [← Subring.subtype_apply, hom_eval₂] at this
end

variable {q : ℕ} [Fact q.Prime]

theorem nat_one {b : ℕ} (h : ¬q ∣ b) : ‖(b : ℂ_[q])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[q] ℂ_[q]), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)
theorem norm_q : ‖(q : ℂ_[q])‖ = (q : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[q] ℂ_[q]), norm_algebraMap', Padic.norm_p]
theorem q_lt : ‖(q : ℂ_[q])‖ < 1 := by
  rw [norm_q]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)

theorem expand_sub {R : Type} [CommRing R] (π : R →+* ZMod q) (h : ∀ r, π r = 0 → (q : R) ∣ r) (B : R[X]) :
    C (q : R) ∣ expand R q B - B ^ q := by
  refine (C_dvd_iff_dvd_coeff _ _).2 fun k => h _ ?_
  rw [← coeff_map, Polynomial.map_sub, map_expand, Polynomial.map_pow, ZMod.expand_card, sub_self, coeff_zero]

theorem pow_near {R : Type} [CommRing R] (π : R →+* ZMod q) (h : ∀ r, π r = 0 → (q : R) ∣ r) (φ : R →+* ℂ_[q])
    (h1 : ∀ r, ‖φ r‖ ≤ 1) {x} (hx : ‖x‖ ≤ 1) (B : R[X]) : ‖B.eval₂ φ (x ^ q) - B.eval₂ φ x ^ q‖ < 1 := by
  obtain ⟨D, e⟩ := expand_sub π h B
  have := congrArg (eval₂ φ x) e
  rw [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, map_natCast, expand_eq_comp_X_pow, eval₂_comp, eval₂_X_pow] at this
  rw [this, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) q_lt (eval_le φ h1 hx D)

theorem frob {x : ℂ_[q]} (hx : (Int.castRingHom _).IsIntegralElem x) : ∃ s : ℂ_[q] →+* ℂ_[q], (∀ y, ‖s y‖ = ‖y‖) ∧ ‖s x - x ^ q‖ < 1 := by
  have x1 := int_le _ (fun r => by rw [eq_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ r) hx
  obtain ⟨f, m, e⟩ := hx
  obtain ⟨α, rfl⟩ := (IsAlgClosed.splits (f.map (Int.castRingHom (PadicAlgCl q)))).mem_range_of_isRoot (m.map _).ne_zero
    (i := algebraMap _ ℂ_[q]) (x := x) (by rw [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]; exact e)
  have i : IsIntegral ℤ_[q] α := by
    refine IsIntegral.tower_top (R := ℤ) ⟨f, m, (algebraMap _ ℂ_[q]).injective ?_⟩
    rw [hom_eval₂, map_zero, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _)]; exact e
  have k := pow_near PadicInt.toZMod (fun r hr => Ideal.mem_span_singleton.1 (by
      rw [← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; exact hr))
    ((algebraMap (PadicAlgCl q) ℂ_[q]).comp (algebraMap ℤ_[q] _)) (fun r => by
      change ‖algebraMap ℚ_[q] ℂ_[q] r‖ ≤ 1
      rw [norm_algebraMap']; exact r.2) x1 (minpoly ℤ_[q] α)
  rw [← map_pow, ← hom_eval₂, ← hom_eval₂, ← aeval_def, ← aeval_def, minpoly.aeval, map_zero, zero_pow (Fact.out : q.Prime).ne_zero,
    sub_zero, ← PadicComplex.coe_eq, PadicComplex.norm_extends, ← aeval_map_algebraMap ℚ_[q],
    ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[q] i,
    (IsAlgClosed.splits _).aeval_eq_prod_aroots_of_monic (minpoly.monic i.tower_top)] at k
  obtain ⟨β, hb, k⟩ : ∃ β ∈ (minpoly ℚ_[q] α).aroots (PadicAlgCl q), ‖α ^ q - β‖ < 1 := by
    by_contra c
    refine k.not_ge (Multiset.prod_induction (fun y => 1 ≤ ‖y‖) _ (fun a b ha hb => ?_) (by simp) fun y hy => ?_)
    · rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le ha hb
    · obtain ⟨β, hb, rfl⟩ := Multiset.mem_map.1 hy
      exact not_lt.1 fun k => c ⟨β, hb, k⟩
  obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic α) (mem_aroots.1 hb).2
  obtain ⟨H, h1, h2⟩ := exists_hat q
  refine ⟨(H σ).toRingHom, h1 σ, ?_⟩
  change ‖H σ (α : ℂ_[q]) - _‖ < 1
  rwa [h2, PadicComplex.coe_eq, ← map_pow, ← map_sub, ← PadicComplex.coe_eq, PadicComplex.norm_extends, norm_sub_rev]

def frS (s : ℂ_[q] →+* ℂ_[q]) (hs : ∀ y, ‖s y‖ = ‖y‖) : Subring ℂ_[q] where
  carrier := {x | ‖x‖ ≤ 1 ∧ ‖s x - x ^ q‖ < 1}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem (mem_ball.2 ha.1) hb.1, by
    rw [show s (a * b) - (a * b) ^ q = s a * (s b - b ^ q) + (s a - a ^ q) * b ^ q by rw [map_mul]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_right (hs a ▸ ha.1) (norm_nonneg _) hb.2
    · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ha.2 (pow_mem (mem_ball.2 hb.1) q)⟩
  add_mem' := fun {a b} ha hb => ⟨add_mem (mem_ball.2 ha.1) hb.1, by
    obtain ⟨r, e⟩ := exists_add_pow_prime_eq (Fact.out : q.Prime) (⟨a, ha.1⟩ : ball ℂ_[q]) ⟨b, hb.1⟩
    have e' : (a + b) ^ q = a ^ q + b ^ q + q * a * b * r := congrArg Subtype.val e
    rw [show s (a + b) - (a + b) ^ q = (s a - a ^ q) + (s b - b ^ q) + q * -(a * b * r) by rw [map_add, e']; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha.2 hb.2)) ?_)
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) q_lt (neg_mem (mul_mem (mul_mem (mem_ball.2 ha.1) hb.1) r.2))⟩
  neg_mem' := fun {a} ha => ⟨neg_mem (mem_ball.2 ha.1), by
    have := pow_near (Int.castRingHom _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r q).1 hr) (Int.castRingHom ℂ_[q])
      (fun r => IsUltrametricDist.norm_intCast_le_one _ r) ha.1 (-X)
    simp only [eval₂_neg, eval₂_X] at this
    rw [show s (-a) - (-a) ^ q = -(s a - a ^ q) + (-a ^ q - (-a) ^ q) by rw [map_neg]; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rw [norm_neg]; exact ha.2) this)⟩
  one_mem' := by simp
  zero_mem' := by simp [(Fact.out : q.Prime).ne_zero]

theorem mem_frobeniusSubring_of_unit_mul {s : ℂ_[q] →+* ℂ_[q]} {hs : ∀ y, ‖s y‖ = ‖y‖} {u x : ℂ_[q]} (hu : u ∈ frS s hs) (h1 : ‖u‖ = 1)
    (h : u * x ∈ frS s hs) : x ∈ frS s hs := by
  have x1 : ‖x‖ ≤ 1 := by simpa [h1] using h.1
  refine ⟨x1, ?_⟩
  rw [show ‖s x - x ^ q‖ = ‖s u * (s x - x ^ q)‖ by rw [norm_mul, hs, h1, one_mul],
    show s u * (s x - x ^ q) = (s (u * x) - (u * x) ^ q) + (s u - u ^ q) * -x ^ q by rw [map_mul]; ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h.2 ?_)
  rw [norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hu.2 (neg_mem (pow_mem (mem_ball.2 x1) q))

theorem prim (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] : ∃ θ ∈ K, IsIntegral ℤ θ ∧ ∃ N : ℤ, N ≠ 0 ∧
    ∀ x ∈ K, IsIntegral ℤ x → ∃ B : ℤ[X], N * x = aeval θ B := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨d, -, d0, i, -⟩ := exists_nat_mul_isSmallAlgebraicInteger (x := α) (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic α))
  have dn : ∀ x : K, IsIntegral ℤ (x : ℂ) → IsIntegral ℤ x := fun x =>
    (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).1
  have i' := dn (d * α) i
  have t : ℚ⟮(d * α : K)⟯ = ⊤ := by
    refine top_unique (hα ▸ adjoin_simple_le_iff.2 ?_)
    have := mul_mem (inv_mem (_root_.natCast_mem _ d)) (mem_adjoin_simple_self ℚ (d * α : K))
    rwa [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 d0)] at this
  let P := (adjoin.powerBasis (K := ℚ) i'.tower_top).map ((equivOfEq t).trans topEquiv)
  have g : P.gen = d * α := rfl
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.discr_isIntegral ℚ (R := ℤ) (b := P.basis) fun k => by
    rw [P.basis_eq_pow, g]; exact i'.pow _)
  refine ⟨_, (d * α : K).2, i, N, fun h => Algebra.discr_not_zero_of_basis ℚ P.basis (by rw [← hN, h, map_zero]), fun x hx ix => ?_⟩
  have := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := P) i' (dn ⟨x, hx⟩ ix)
  rw [Algebra.adjoin_singleton_eq_range_aeval, ← hN] at this
  obtain ⟨B, e⟩ := this
  refine ⟨B, ?_⟩
  have := congrArg (K.val.restrictScalars ℤ) e
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algHom_apply, algebraMap_smul, map_zsmul, zsmul_eq_mul] at this
  exact this.symm

theorem integersAway_etale_and_frobeniusLift (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] : ∃ M ≠ 0, ∀ b ≠ 0, M ∣ b → Et (Int.castRingHom (IntegersAwayFrom₂ K b)) ∧
    ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]), ¬q ∣ b → ∃ s hs, ∀ x ∈ IntegersAwayFrom₂ K b, j x ∈ frS s hs := by
  obtain ⟨θ, hθ, i, N, N0, hN⟩ := prim K
  obtain ⟨r, r0, u, v, e⟩ := bez (minpoly.prime_of_isIntegrallyClosed i) (B := derivative (minpoly ℤ θ))
    (not_dvd_of_natDegree_lt (fun h => (minpoly.natDegree_pos i).ne' (natDegree_eq_zero_of_derivative_eq_zero h))
      (natDegree_derivative_lt (minpoly.natDegree_pos i).ne'))
  refine ⟨(N * r).natAbs, Int.natAbs_ne_zero.2 (mul_ne_zero N0 r0), fun b b0 hb => ?_⟩
  obtain ⟨c, hc⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 hb)
  have b0' : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.2 b0
  have gen : ∀ x ∈ IntegersAwayFrom₂ K b, ∃ (k : ℕ) (B : ℤ[X]), b ^ k * x = aeval θ B := fun x hx => by
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact ⟨1, 1, by simp [b0']⟩
      · obtain ⟨B, e⟩ := hN x hx.1 hx.2
        refine ⟨1, C (r * c) * B, ?_⟩
        rw [map_mul, ← e, pow_one, ← Int.cast_natCast, hc]; simp; ring
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨0, 1, by simp⟩
    | add f g _ _ a a' =>
      obtain ⟨m, B, a⟩ := a
      obtain ⟨k, D, a'⟩ := a'
      exact ⟨m + k, B * b ^ k + b ^ m * D, by simp only [map_add, map_mul, map_pow, map_natCast, ← a, ← a']; ring⟩
    | neg f _ a =>
      obtain ⟨m, B, a⟩ := a
      exact ⟨m, -B, by rw [map_neg, ← a]; ring⟩
    | mul f g _ _ a a' =>
      obtain ⟨m, B, a⟩ := a
      obtain ⟨k, D, a'⟩ := a'
      exact ⟨m + k, B * D, by rw [map_mul, ← a, ← a']; ring⟩
  let a : IntegersAwayFrom₂ K b := ⟨θ, Subring.subset_closure (.inr ⟨hθ, i⟩)⟩
  have ev : ∀ B : ℤ[X], (B.eval₂ (Int.castRingHom _) a).1 = aeval θ B := fun B => by
    rw [← Subring.subtype_apply, hom_eval₂, aeval_def]; congr 1
  refine ⟨et_of (a := a) (d := b) (u := C (N * c) * u) (w := C (N * c) * v) (minpoly.monic i) (fun B => ?_) ?_
    (IsUnit.of_mul_eq_one ⟨_, Subring.subset_closure (.inl rfl)⟩ (Subtype.ext (by simp [b0]))) fun x => ?_, fun q _ j hq => ?_⟩
  · rw [← minpoly.isIntegrallyClosed_dvd_iff i, ← ev]; exact Subtype.ext_iff
  · rw [mul_assoc, mul_assoc, ← mul_add, e, ← C_mul, hc]; congr 1; ring
  · obtain ⟨k, B, e⟩ := gen x x.2
    exact ⟨k, B, Subtype.ext (by rw [ev, ← e]; simp)⟩
  · have i' : (Int.castRingHom _).IsIntegralElem (j θ) := map_isIntegral_int j i
    obtain ⟨s, hs, h⟩ := frob i'
    refine ⟨s, hs, fun x hx => ?_⟩
    obtain ⟨k, B, e⟩ := gen x hx
    refine mem_frobeniusSubring_of_unit_mul (pow_mem (_root_.natCast_mem _ b) k) (by rw [norm_pow, nat_one hq, one_pow]) ?_
    have := (B.eval₂ (Int.castRingHom (frS s hs)) ⟨j θ, int_le _ (fun r => by
      rw [eq_intCast]; exact IsUltrametricDist.norm_intCast_le_one _ r) i', h⟩).2
    rw [← Subring.subtype_apply, hom_eval₂] at this
    rw [← map_natCast j, ← map_pow, ← map_mul, e, aeval_def, hom_eval₂,
      RingHom.ext_int (RingHom.comp _ _) ((frS s hs).subtype.comp (Int.castRingHom _))]
    exact this

end MumfordTateTateForms.LG.LevelRing.K
