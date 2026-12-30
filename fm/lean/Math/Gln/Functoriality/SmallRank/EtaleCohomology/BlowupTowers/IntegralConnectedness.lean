import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.GluingLemmas
import Gln.ForMathlib.Compatibility.Statements
open IsLocalRing
noncomputable section
namespace EtaleDuality.IntegralQuotientConnected
variable {B A L : Type} [CommRing B] [HenselianLocalRing B] [CommRing A] [Field L]
  [Algebra B A] [Algebra A L] [Algebra B L] [IsScalarTower B A L]

omit [HenselianLocalRing B] in
theorem pow_div {s : B} {J : Ideal B} (hJ : J ≤ Ideal.span {s} * J) (n : ℕ) :
    ∀ j ∈ J, ∃ j' ∈ J, j = s ^ n * j' := by
  induction n with
  | zero => exact fun j hj => ⟨j, hj, by simp⟩
  | succ n ih =>
    intro j hj
    obtain ⟨j₁, hj₁, rfl⟩ := Ideal.mem_span_singleton_mul.1 (hJ hj)
    obtain ⟨j₂, hj₂, rfl⟩ := ih j₁ hj₁
    exact ⟨j₂, hj₂, by ring⟩

omit [HenselianLocalRing B] [Field L] [Algebra A L] [Algebra B L] [IsScalarTower B A L] in
theorem pow_div' {s : B} {J : Ideal B} (hJ : J ≤ Ideal.span {s} * J) (n : ℕ) (C : Subalgebra B A)
    (c : C) (hc : c ∈ J.map (algebraMap B C)) :
    ∃ c' ∈ J.map (algebraMap B C), c = algebraMap B C s ^ n * c' := by
  refine Submodule.span_induction (p := fun c _ => ∃ c' ∈ J.map (algebraMap B C),
    c = algebraMap B C s ^ n * c') ?_ ⟨0, zero_mem _, by simp⟩ ?_ ?_ hc
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨j', hj', rfl⟩ := pow_div hJ n j hj
    exact ⟨_, Ideal.mem_map_of_mem _ hj', by simp⟩
  · rintro x y _ _ ⟨x', hx', rfl⟩ ⟨y', hy', rfl⟩
    exact ⟨x' + y', add_mem hx' hy', by ring⟩
  · rintro a x _ ⟨x', hx', rfl⟩
    exact ⟨a * x', Ideal.mul_mem_left _ _ hx', by simp only [smul_eq_mul]; ring⟩

omit [HenselianLocalRing B] [Field L] [Algebra A L] [Algebra B L] [IsScalarTower B A L] in
theorem mem_map_of {s : B} {J : Ideal B} (hJ : J ≤ Ideal.span {s} * J)
    (hm : ∀ x : A, ∃ n : ℕ, IsIntegral B (algebraMap B A s ^ n * x))
    (t : A) (ht : t ∈ J.map (algebraMap B A)) :
    ∃ c ∈ J.map (algebraMap B (integralClosure B A)), (c : A) = t := by
  refine Submodule.span_induction (p := fun t _ => ∃ c ∈ J.map (algebraMap B (integralClosure B A)),
    (c : A) = t) ?_ ⟨0, zero_mem _, rfl⟩ ?_ ?_ ht
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨_, Ideal.mem_map_of_mem _ hj, rfl⟩
  · rintro x y _ _ ⟨x', hx', rfl⟩ ⟨y', hy', rfl⟩
    exact ⟨x' + y', add_mem hx' hy', rfl⟩
  · rintro a x _ ⟨c, hc, rfl⟩
    obtain ⟨n, hn⟩ := hm a
    obtain ⟨c', hc', rfl⟩ := pow_div' hJ n _ c hc
    refine ⟨⟨_, hn⟩ * c', Ideal.mul_mem_left _ _ hc', ?_⟩
    simp only [smul_eq_mul, Subalgebra.coe_mul]
    change _ = a * ((algebraMap B A s) ^ n * _)
    ring

omit [HenselianLocalRing B] [Field L] [Algebra A L] [Algebra B L] [IsScalarTower B A L] in
theorem ne_top [IsLocalRing B] [Nontrivial A] {s : B} (hs : s ∈ maximalIdeal B) {J : Ideal B}
    (hJ : J ≤ Ideal.span {s} * J)
    (hm : ∀ x : A, ∃ n : ℕ, IsIntegral B (algebraMap B A s ^ n * x)) :
    J.map (algebraMap B A) ≠ ⊤ := by
  intro h
  obtain ⟨c, hc, h1⟩ := mem_map_of hJ hm 1 (h ▸ trivial)
  have c1 : c = 1 := Subtype.ext h1
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (integralClosure B A)
  have hJm : J ≤ M.comap (algebraMap B (integralClosure B A)) := by
    have : Algebra.IsIntegral B (integralClosure B A) := inferInstance
    have e : M.comap (algebraMap B (integralClosure B A)) = maximalIdeal B :=
      IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
    rw [e]
    intro j hj
    obtain ⟨j', _, rfl⟩ := Ideal.mem_span_singleton_mul.1 (hJ hj)
    exact Ideal.mul_mem_right _ _ hs
  have : (1 : integralClosure B A) ∈ M := c1 ▸ Ideal.map_le_iff_le_comap.2 hJm hc
  exact hM.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem idem {s : B} {J : Ideal B} (hJ : J ≤ Ideal.span {s} * J)
    (hm : ∀ x : A, ∃ n : ℕ, IsIntegral B (algebraMap B A s ^ n * x))
    (hi : Function.Injective (algebraMap A L))
    (hcl : ∀ y : L, IsIntegral A y → y ∈ (algebraMap A L).range)
    (e : A) (he : e * e - e ∈ J.map (algebraMap B A)) :
    e ∈ J.map (algebraMap B A) ∨ 1 - e ∈ J.map (algebraMap B A) := by
  obtain ⟨c, -, hc⟩ := mem_map_of hJ hm _ he
  have ie : IsIntegral (integralClosure B A) e := by
    refine ⟨Polynomial.X ^ (1 + 1) - (Polynomial.X + Polynomial.C c),
      Polynomial.monic_X_pow_sub (by compute_degree; exact_mod_cast Nat.lt_succ_self 1), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C]
    change e ^ (1 + 1) - (e + (c : A)) = 0
    rw [hc]; ring
  have ie' : IsIntegral B e := isIntegral_trans (R := B) (A := integralClosure B A) _ ie
  have ie'' : IsIntegral B (algebraMap A L e) := ie'.map (IsScalarTower.toAlgHom B A L)
  obtain ⟨w, hw, h⟩ := EtaleCohomologyTheory.hens_unit (A := B) ie''
  obtain ⟨w', rfl⟩ := hcl w (hw.tower_top)
  set I := J.map (algebraMap B A)
  rcases h with h | h
  · right
    have h' : e * w' = 1 := hi (by simpa using h)
    have : 1 - e = -((e * e - e) * w') := by
      linear_combination (1 - e) * (-h')
    rw [this]
    exact neg_mem (Ideal.mul_mem_right _ _ he)
  · left
    have h' : (1 - e) * w' = 1 := hi (by simpa using h)
    have : e = -((e * e - e) * w') := by
      linear_combination e * (-h')
    rw [this]
    exact neg_mem (Ideal.mul_mem_right _ _ he)

theorem conn [Nontrivial A] {s : B} (hs : s ∈ maximalIdeal B) {J : Ideal B} (hJ : J ≤ Ideal.span {s} * J)
    (hm : ∀ x : A, ∃ n : ℕ, IsIntegral B (algebraMap B A s ^ n * x))
    (hi : Function.Injective (algebraMap A L))
    (hcl : ∀ y : L, IsIntegral A y → y ∈ (algebraMap A L).range) :
    ConnectedSpace (PrimeSpectrum (A ⧸ J.map (algebraMap B A))) := by
  have hne := ne_top hs hJ hm
  have : Nontrivial (A ⧸ J.map (algebraMap B A)) := Ideal.Quotient.nontrivial_iff.2 hne
  have hp : PreconnectedSpace (PrimeSpectrum (A ⧸ J.map (algebraMap B A))) := by
    rw [preconnectedSpace_iff_clopen]
    intro S hS
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hS
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
    have h0 : e * e - e ∈ J.map (algebraMap B A) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, he.eq, sub_self]
    rcases idem hJ hm hi hcl e h0 with h | h
    · left
      rw [← Ideal.Quotient.eq_zero_iff_mem] at h
      rw [h]; simp
    · right
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero] at h
      rw [← h]; simp
  exact { toPreconnectedSpace := hp, toNonempty := inferInstance }
end EtaleDuality.IntegralQuotientConnected
