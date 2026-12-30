import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.ValuationRings
open Filter Topology Polynomial IsLocalRing
namespace ArtinSoluble.L.CharacterCase.DL
variable {p : ℕ} [hp : Fact p.Prime] {W F : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [NormedField F] [IsUltrametricDist F]
  [Algebra W F] (le : ∀ a, ‖algebraMap W F a‖ ≤ 1) (lt : ∀ a, ¬ IsUnit a → ‖algebraMap W F a‖ < 1)
include le lt

theorem norm_aeval {ϖ : W} (irr : Irreducible ϖ) {n : ℕ} (un : IsUnit (n : W)) {ζ : F} (hζ : ζ ^ n = 1) (f : W[X]) (ne : aeval ζ f ≠ 0) :
    ∃ k : ℕ, ‖aeval ζ f‖ = ‖algebraMap W F ϖ‖ ^ k := by
  have ζ1 : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := n) (by rintro rfl; simp at un)).1 (by rw [← norm_pow, hζ, norm_one])
  have bd (f : W[X]) : ‖aeval ζ f‖ ≤ 1 := by
    induction f using Polynomial.induction_on' with
    | add f g a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    | monomial k a => simp [ζ1, le]
  have step (f : W[X]) (l : ‖aeval ζ f‖ < 1) : ∃ g : W[X], ‖aeval ζ f‖ = ‖algebraMap W F ϖ‖ * ‖aeval ζ g‖ := by
    classical
    have sq := (X_pow_sub_one_separable_iff (F := ResidueField W) (n := n)).2 (by simpa using (un.map (residue W)).ne_zero)
    obtain ⟨u, v, e⟩ := (gcd_dvd_iff_exists (f.map (residue W) ^ 2) (X ^ n - 1)).1
      (((sq.squarefree.squarefree_of_dvd (gcd_dvd_right _ _)).dvd_pow_iff_dvd two_ne_zero).1 (gcd_dvd_left _ _))
    obtain ⟨u, rfl⟩ := map_surjective _ residue_surjective u
    obtain ⟨v, rfl⟩ := map_surjective _ residue_surjective v
    have : f - (f ^ 2 * u + (X ^ n - 1) * v) ∈ RingHom.ker (mapRingHom (residue W)) := by simpa [sub_eq_zero] using e
    rw [ker_mapRingHom, ker_residue, irr.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
    obtain ⟨g, e⟩ := this
    have e : aeval ζ f * (-(aeval ζ f * aeval ζ u) + 1) = algebraMap W F ϖ * aeval ζ g := by
      have := congrArg (aeval ζ) e; simp [hζ] at this; linear_combination this
    have s : ‖-(aeval ζ f * aeval ζ u)‖ < ‖(1 : F)‖ := by simpa using mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) l (bd u)
    exact ⟨g, by rw [← norm_mul, ← e, norm_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm s.ne, max_eq_right s.le]; simp⟩
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 ne) (lt ϖ irr.1)
  clear ne
  induction m generalizing f with
  | zero => exact absurd (bd f) (by simpa using hm)
  | succ m ih =>
    obtain e | l := (bd f).eq_or_lt
    · exact ⟨0, by simp [e]⟩
    obtain ⟨g, e⟩ := step f l
    rw [e, pow_succ'] at hm
    obtain ⟨k, h⟩ := ih g (lt_of_mul_lt_mul_left hm (norm_nonneg _))
    exact ⟨k + 1, by rw [e, h, pow_succ']⟩

theorem exists_dvr_containing_frobenius_fixed [IsAlgClosed F] [FaithfulSMul W F] (np : ¬ IsUnit (p : W)) :
    ∃ (R : Subring F) (π : F), Fam.IsClosedDiscreteValuationRing R π ∧ (∀ a, algebraMap W F a ∈ R) ∧ ∀ x, ∀ n > 0, x ^ p ^ n = x → x ∈ R := by
  obtain ⟨ϖ, irr⟩ := IsDiscreteValuationRing.exists_irreducible W
  have ne : algebraMap W F ϖ ≠ 0 := by simpa using irr.ne_zero
  let A (n : {n : ℕ // IsUnit (n : W)}) : Subring F := (Algebra.adjoin W {x : F | x ^ n.1 = 1}).toSubring
  have n₀ : {n : ℕ // IsUnit (n : W)} := ⟨1, by simp⟩
  have := Nonempty.intro n₀
  have disc : ∀ x ∈ ⨆ n, A n, x ≠ 0 → ∃ k : ℕ, ‖x‖ = ‖algebraMap W F ϖ‖ ^ k := fun x m => by
    obtain ⟨⟨n, un⟩, m⟩ := (Subring.mem_iSup_of_directed (S := A) fun a b => ⟨⟨a * b, by simp [a.2, b.2]⟩,
      Algebra.adjoin_mono (R := W) fun x (e : x ^ a.1 = 1) => by simp [pow_mul, e],
      Algebra.adjoin_mono (R := W) fun x (e : x ^ b.1 = 1) => by simp [pow_mul', e]⟩).1 m
    have : NeZero (n : F) := ⟨by simpa using (un.map (algebraMap W F)).ne_zero⟩
    have := NeZero.of_neZero_natCast F (n := n)
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F n
    obtain ⟨f, rfl⟩ := Algebra.adjoin_le (S := (aeval (R := W) ζ).range)
      (fun x (e : x ^ n = 1) => (h.eq_pow_of_pow_eq_one e).elim fun i k => ⟨X ^ i, by simp [k.2]⟩) m
    exact norm_aeval le lt irr un h.1 f
  obtain ⟨L, cl, sub, gap⟩ : ∃ L : Subfield F, IsClosed (L : Set F) ∧ (∀ n, ∀ x ∈ A n, x ∈ L) ∧
      (L : Set F) ⊆ {x | ‖x‖ ≤ ‖algebraMap W F ϖ‖} ∪ {x | 1 ≤ ‖x‖} := by
    refine ⟨(Subfield.closure (⨆ n, A n : Subring F)).topologicalClosure, isClosed_closure,
      fun n x m => subset_closure (Subfield.subset_closure (le_iSup A n m)),
      closure_minimal (fun x m => ?_) ((isClosed_le continuous_norm continuous_const).union (isClosed_le continuous_const continuous_norm))⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 m
    rw [Subring.closure_eq] at hy hz
    by_cases o : y / z = 0
    · rw [o]; simp
    obtain ⟨y0, z0⟩ := div_ne_zero_iff.1 o
    obtain ⟨i, hi⟩ := disc y hy y0
    obtain ⟨j, hj⟩ := disc z hz z0
    change ‖y / z‖ ≤ _ ∨ _ ≤ ‖y / z‖
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 z0), one_le_div (norm_pos_iff.2 z0), hi, hj, ← pow_succ']
    exact (lt_or_ge j i).imp (pow_le_pow_of_le_one (norm_nonneg _) (le ϖ)) (pow_le_pow_of_le_one (norm_nonneg _) (le ϖ))
  have w (a) : algebraMap W F a ∈ L := sub n₀ _ (Subalgebra.algebraMap_mem _ a)
  refine ⟨L.toSubring ⊓ (NormedField.valuation (K := F)).integer, _, ⟨⟨w ϖ, le ϖ⟩, ne, lt ϖ irr.1, fun _ m => m.2,
    cl.inter (isClosed_le continuous_norm (continuous_const (y := 1))), fun x m => ?_⟩, fun a => ⟨w a, le a⟩, fun x n n0 e => ?_⟩
  · obtain l | l := gap m.1
    · exact ⟨x / algebraMap W F ϖ, ⟨L.div_mem m.1 (w ϖ), (norm_div x _).trans_le (div_le_one_of_le₀ l (norm_nonneg _))⟩, .inl (mul_div_cancel₀ _ ne).symm⟩
    · exact ⟨x⁻¹, ⟨L.inv_mem m.1, (norm_inv x).trans_le (inv_le_one_of_one_le₀ l)⟩, .inr (mul_inv_cancel₀ (norm_pos_iff.1 (one_pos.trans_le l)))⟩
  obtain rfl | x0 := eq_or_ne x 0
  · exact zero_mem _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ n))
  rw [hk, pow_succ, mul_eq_right₀ x0] at e
  have un : IsUnit (k : W) := by
    simpa [← Nat.cast_pow, hk] using isUnit_one_sub_self_of_mem_nonunits ((p : W) ^ n) (mt (isUnit_pow_iff n0.ne').1 np)
  exact ⟨sub ⟨k, un⟩ x (Algebra.subset_adjoin (R := W) e),
    (pow_le_one_iff_of_nonneg (norm_nonneg x) (n := k) (by rintro rfl; simp at un)).1 (by rw [← norm_pow, e, norm_one])⟩

end ArtinSoluble.L.CharacterCase.DL
