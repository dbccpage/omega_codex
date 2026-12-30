import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.NoetherianNormalDomain
variable {R : Type} [CommRing R]

theorem exists_associatedPrime_of_not_dvd [IsNoetherianRing R] {s z : R} (h : ¬ s ∣ z) :
    ∃ (Q : Ideal R) (w : R), Q.IsPrime ∧ z ∣ w ∧ ∀ a, a ∈ Q ↔ s ∣ a * w := by
  let I : R → Ideal R := fun w => Submodule.comap (LinearMap.toSpanSingleton R R w) (Ideal.span {s})
  have hI : ∀ w a, a ∈ I w ↔ s ∣ a * w := fun w a => by simp [I, Ideal.mem_span_singleton]
  obtain ⟨_, ⟨w, ⟨h1, h2⟩, rfl⟩, mx⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian R R)
    (I '' {w | z ∣ w ∧ ¬ s ∣ w}) ⟨_, z, ⟨dvd_rfl, h⟩, rfl⟩
  refine ⟨I w, w, ⟨(Ideal.ne_top_iff_one _).2 fun o => h2 (by simpa using (hI w 1).1 o), fun {a b} hab => ?_⟩, h1, hI w⟩
  by_contra hn
  rw [not_or] at hn
  refine mx (I (b * w)) ⟨_, ⟨h1.mul_left b, fun o => hn.2 ((hI w b).2 o)⟩, rfl⟩ (lt_of_le_of_ne (fun c hc => ?_) fun e => hn.1 ?_)
  · rw [hI] at hc ⊢
    rw [mul_left_comm]
    exact hc.mul_left b
  · rw [e, hI, ← mul_assoc]
    exact (hI w _).1 hab

def ReadsDivisibilityAt (Q : Ideal R) (v : AbsoluteValue R ℝ) : Prop := (∀ a ∈ Q, v a < 1) ∧ (∀ y ∉ Q, v y = 1) ∧
  ∀ a ≠ 0, ∀ z, v z ≤ v a → ∃ s ∉ Q, a ∣ s * z

theorem ReadsDivisibilityAt.le_one_of_readsDivisibilityAt {Q : Ideal R} {v : AbsoluteValue R ℝ} (g : ReadsDivisibilityAt Q v) (a : R) : v a ≤ 1 := by
  by_cases h : a ∈ Q
  · exact (g.1 a h).le
  · exact (g.2.1 a h).le

theorem ReadsDivisibilityAt.min [IsDomain R] {Q Q' : Ideal R} {v : AbsoluteValue R ℝ} (g : ReadsDivisibilityAt Q v) (p : Q'.IsPrime) (le : Q' ≤ Q) {b : R}
    (hb : b ∈ Q') (b0 : b ≠ 0) : Q ≤ Q' := fun a ha => by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (v.pos b0) (g.1 a ha)
  obtain ⟨s, hs, c, e⟩ := g.2.2 b b0 (a ^ n) (by rw [map_pow]; exact hn.le)
  exact p.mem_of_pow_mem n ((p.mem_or_mem (e ▸ Q'.mul_mem_right c hb)).resolve_left fun o => hs (le o))

theorem exists_readsDivisibilityAt_of_discreteValuationRing [IsDomain R] (Q : Ideal R) [Q.IsPrime] [IsDiscreteValuationRing (Localization.AtPrime Q)]
    {π : Localization.AtPrime Q} (hπ : Irreducible π) (w : AbsoluteValue (Localization.AtPrime Q) ℝ) (h1 : w π < 1)
    (h2 : ∀ z n, π ^ n ∣ z ↔ w z ≤ w π ^ n) (h3 : ∀ y, ¬ π ∣ y → w y = 1) : ∃ v, ReadsDivisibilityAt Q v := by
  have inj : Function.Injective (algebraMap R (Localization.AtPrime Q)) :=
    IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors
  have mem : ∀ a : R, π ∣ algebraMap R _ a ↔ a ∈ Q := fun a => by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q a, hπ.maximalIdeal_eq,
      Ideal.mem_span_singleton]
  refine ⟨w.comp inj, fun a ha => ?_, fun y hy => h3 _ fun o => hy ((mem y).1 o), fun a a0 z h => ?_⟩
  · have := (h2 (algebraMap R _ a) 1).1 (by simpa using (mem a).2 ha)
    rw [pow_one] at this
    exact this.trans_lt h1
  · obtain ⟨k, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ((map_ne_zero_iff _ inj).2 a0) hπ
    have h' : w (algebraMap R _ z) ≤ w (algebraMap R _ a) := h
    rw [e, map_mul, map_pow, h3 u fun o => hπ.not_isUnit (isUnit_of_dvd_unit o u.isUnit), one_mul, ← h2] at h'
    obtain ⟨c, hc⟩ : algebraMap R (Localization.AtPrime Q) a ∣ algebraMap R _ z := by
      rw [e]
      exact (Units.mul_left_dvd).2 h'
    obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj Q.primeCompl c
    refine ⟨s, s.2, r, inj ?_⟩
    rw [map_mul, map_mul, hc, ← hs]
    ring

theorem exists_absoluteValues_principal_of_not_krullDimLE_one [IsDomain R] [IsNoetherianRing R] (hd : ¬ Ring.KrullDimLE 1 R)
    (hv : ∀ (s b : R) (Q : Ideal R), Q.IsPrime → s ≠ 0 → (∀ a, a ∈ Q ↔ s ∣ a * b) → ∃ v, ReadsDivisibilityAt Q v) :
    ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (v : J → AbsoluteValue R ℝ) (x : R), x ≠ 0 ∧ (∀ i, v i x < 1) ∧
      (∀ (z : R) (n : ℕ), x ^ n ∣ z ↔ ∀ i, v i z ≤ v i x ^ n) ∧
      ∀ c : R, c ≠ 0 → ∃ (e : ℕ) (y : R), (∀ i, v i y = 1) ∧ c ∉ Ideal.span {x ^ e, y} := by
  classical
  rw [Ring.krullDimLE_one_iff_of_noZeroDivisors] at hd
  simp only [not_forall] at hd
  obtain ⟨p, p0, pp, pm⟩ := hd
  obtain ⟨m, hm, pl⟩ := p.exists_le_maximal pp.ne_top
  obtain ⟨x, xp, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p0
  let S : Set (Ideal R) := {Q | Q.IsPrime ∧ x ∈ Q ∧ ∃ v, ReadsDivisibilityAt Q v}
  have fin : S.Finite := (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {x})).subset fun Q ⟨a, b, v, g⟩ =>
    ⟨⟨a, (Ideal.span_singleton_le_iff_mem _).2 b⟩, fun Q' h le => g.min h.1 le ((Ideal.span_singleton_le_iff_mem _).1 h.2) x0⟩
  have ex : ∀ (z : R) (n : ℕ), ¬ x ^ n ∣ z → ∃ Q ∈ S, ∀ a, x ^ n ∣ a * z → a ∈ Q := fun z n h => by
    obtain ⟨Q, w, a, b, c⟩ := exists_associatedPrime_of_not_dvd h
    exact ⟨Q, ⟨a, a.mem_of_pow_mem n ((c _).2 (dvd_mul_right _ _)), hv _ w Q a (pow_ne_zero n x0) c⟩,
      fun s hs => (c s).2 (hs.trans (mul_dvd_mul_left s b))⟩
  choose v g using fun i : S => i.2.2.2
  obtain ⟨Q₀, h₀, -⟩ := ex 1 1 fun o => pp.ne_top (p.eq_top_of_isUnit_mem xp (by simpa using isUnit_of_dvd_one o))
  refine ⟨S, fin, ⟨⟨Q₀, h₀⟩⟩, v, x, x0, fun i => (g i).1 x i.2.2.1, fun z n => ⟨?_, fun h => ?_⟩, fun c c0 => ?_⟩
  · rintro ⟨c, rfl⟩ i
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_right (by positivity) ((g i).le_one_of_readsDivisibilityAt c)
  · by_contra hn
    obtain ⟨Q, hQ, a⟩ := ex z n hn
    obtain ⟨s, hs, d⟩ := (g ⟨Q, hQ⟩).2.2 _ (pow_ne_zero n x0) z (by rw [map_pow]; exact h _)
    exact hs (a s d)
  · obtain ⟨e, he⟩ : ∃ e : ℕ, c ∉ m ^ e := by
      by_contra hn
      simp only [not_exists, not_not] at hn
      have : c ∈ ⨅ e : ℕ, m ^ e := Submodule.mem_iInf _ |>.2 hn
      rw [Ideal.iInf_pow_eq_bot_of_isDomain m hm.ne_top] at this
      exact c0 this
    obtain ⟨y, ym, hy⟩ : ∃ y ∈ m, ∀ Q ∈ S, y ∉ Q := by
      by_contra hn
      have sub : (m : Set R) ⊆ ⋃ Q ∈ (fin.toFinset : Set (Ideal R)), ((id Q : Ideal R) : Set R) := fun y hy => by
        by_contra o
        exact hn ⟨y, hy, fun Q hQ yQ => o (Set.mem_iUnion₂.2 ⟨Q, by simpa using hQ, yQ⟩)⟩
      obtain ⟨Q, hQ, le⟩ := (Ideal.subset_union_prime Q₀ Q₀ fun Q hQ _ _ => (fin.mem_toFinset.1 hQ).1).1 sub
      obtain ⟨-, -, u, gu⟩ := fin.mem_toFinset.1 hQ
      have : p = m := le_antisymm pl (le.trans (gu.min pp (pl.trans le) xp x0))
      exact pm (this ▸ hm)
    refine ⟨e, y ^ e, fun i => by rw [map_pow, (g i).2.1 y (hy _ i.2), one_pow], fun o => he (Ideal.span_le.2 ?_ o)⟩
    rintro _ (rfl | rfl)
    · exact Ideal.pow_mem_pow (pl xp) e
    · exact Ideal.pow_mem_pow ym e

end HilbertianFields.HilbertianProofs.NoetherianNormalDomain
