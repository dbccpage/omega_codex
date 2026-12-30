import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative Topology
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] (τ : G →* Multiplicative ℤ_[p])
theorem mem_lv_iff_pow_dvd_toAdd {k : ℕ} {d : G} : d ∈ X.E.LevelSubgroupAt τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := Ideal.mem_span_singleton
theorem character_inv_mul_mul_eq (o d : G) : τ (o⁻¹ * d * o) = τ d := by rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
theorem mem_level_of_map_eq_one {k : ℕ} {d : G} (h : τ d = 1) : d ∈ X.E.LevelSubgroupAt τ k := (mem_lv_iff_pow_dvd_toAdd τ).2 (by rw [h]; exact dvd_zero _)
theorem conj_mem_level₄ {k : ℕ} {d : G} (o : G) (h : d ∈ X.E.LevelSubgroupAt τ k) : o⁻¹ * d * o ∈ X.E.LevelSubgroupAt τ k := by rwa [mem_lv_iff_pow_dvd_toAdd, character_inv_mul_mul_eq, ← mem_lv_iff_pow_dvd_toAdd]
theorem pow_prime_pow_mem_level (k : ℕ) (d : G) : d ^ p ^ k ∈ X.E.LevelSubgroupAt τ k := (mem_lv_iff_pow_dvd_toAdd τ).2 (by rw [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]; exact dvd_mul_right _ _)
theorem additive_on_subgroup_conj_eq₂ {H : Subgroup G} {E : G → ℤ_[p]} (h : ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b) {n d : G} (hn : n ∈ H) (hd : d ∈ H) : E (n⁻¹ * d * n) = E d := by
  have := h n hn _ (mul_mem (mul_mem (inv_mem hn) hd) hn)
  rw [← mul_assoc, mul_inv_cancel_left, h d hd n hn] at this
  linear_combination -this
variable [TopologicalSpace G]
theorem isOpen_level₂ (c : Continuous τ) (k : ℕ) : IsOpen (X.E.LevelSubgroupAt τ k : Set G) := by
  convert ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ k).comp_continuous (continuous_toAdd.comp c)).isOpen_fiber 0 using 1
  ext d
  rw [SetLike.mem_coe, mem_lv_iff_pow_dvd_toAdd, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
  rfl
theorem prime_dvd_on_ker_of_dvd_second_difference {O : Subgroup G} (odd : p ≠ 2) {τ : O →* Multiplicative ℤ_[p]} {t : O} {e : ℕ → O → ℤ_[p]} (h : IsNormCompatibleClasses τ t e)
    (hk : ∀ᶠ k in atTop, ∀ s, s = t ^ p ^ k → ∀ g, τ g = 1 → (p : ℤ_[p]) ∣ e (k + 1) (s⁻¹ * (s⁻¹ * g * s) * s) - e (k + 1) (s⁻¹ * g * s) - (e (k + 1) (s⁻¹ * g * s) - e (k + 1) g))
    (k : ℕ) : ∀ d, τ d = 1 → (p : ℤ_[p]) ∣ e k d := by
  obtain ⟨K, hK, le⟩ := (hk.and (eventually_ge_atTop k)).exists
  have top : ∀ d, τ d = 1 → (p : ℤ_[p]) ∣ e K d := fun g hg => by
    generalize hs : t ^ p ^ K = s
    let c : ℕ → O := fun i => (s ^ i)⁻¹ * g * s ^ i
    have c1 (i) : c (i + 1) = s⁻¹ * c i * s := by simp only [c, pow_succ, mul_inv_rev, mul_assoc]
    let a := fun i => e (K + 1) (c i)
    have a1 (i) : (p : ℤ_[p]) ∣ a (i + 1) - a i - (a 1 - a 0) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have := hK s hs.symm (c i) ((character_inv_mul_mul_eq τ _ _).trans hg)
        rw [← c1, ← c1] at this
        convert this.add ih using 1
        simp only [a]; ring
    have a2 (i : ℕ) : (p : ℤ_[p]) ∣ a i - a 0 - i * (a 1 - a 0) := by
      induction i with
      | zero => simp
      | succ i ih => convert (a1 i).add ih using 1; push_cast; ring
    obtain ⟨m, hm⟩ := hp.out.odd_of_ne_two odd
    have s1 : ∑ i ∈ Finset.range p, i = p * m := by
      have := Finset.sum_range_id_mul_two p
      rw [show p - 1 = m * 2 by omega, ← mul_assoc] at this
      omega
    have s2 : e K g = ∑ i ∈ Finset.range p, (a i - a 0 - i * (a 1 - a 0)) + p * (a 0 + m * (a 1 - a 0)) := by
      rw [(h.2 K).2.2 g (mem_level_of_map_eq_one τ hg), Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Nat.cast_sum, s1]
      simp only [a, c, ← hs, ← pow_mul, mul_comm (p ^ K), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [s2]
    exact (Finset.dvd_sum fun i _ => a2 i).add (dvd_mul_right _ _)
  clear hK
  induction K, le using Nat.le_induction with
  | base => exact top
  | succ K _ ih => exact ih fun d hd => by rw [(h.2 K).2.2 d (mem_level_of_map_eq_one τ hd)]; exact Finset.dvd_sum fun i _ => top _ ((character_inv_mul_mul_eq τ _ _).trans hd)
variable [IsTopologicalGroup G]
theorem frattini_exists_isOpen_le_ker_zmod_characters {g : ℕ} {a b : Fin g → G} (h : IsProPSurfaceGroup p a b) : ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ l : G →* Multiplicative (ZMod p), Continuous l → U ≤ l.ker := by
  have f : {l : G →* Multiplicative (ZMod p) | Continuous l}.Finite := by
    refine Set.Finite.of_finite_image (f := fun l => (l ∘ a, l ∘ b)) (Set.toFinite _) fun l c l' c' e => ?_
    have := h.2.2 (Multiplicative (ZMod p)) (IsPGroup.of_card (n := 1) (by simp)) (l ∘ a) (l ∘ b) (List.prod_eq_one fun x m => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 m
      rw [mul_right_comm _ ((l ∘ b) i), mul_inv_cancel, one_mul, mul_inv_cancel])
    exact this.unique ⟨(IsLocallyConstant.iff_continuous _).2 c, rfl, rfl⟩ ⟨(IsLocallyConstant.iff_continuous _).2 c', (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
  refine ⟨⨅ l ∈ {l : G →* Multiplicative (ZMod p) | Continuous l}, l.ker, ?_, fun l c => iInf₂_le l c⟩
  simp only [Subgroup.coe_iInf]
  exact f.isOpen_biInter fun l c => (isOpen_discrete {1}).preimage c
variable [CompactSpace G]
theorem exists_open_normal_pPower_index_of_conjugates_dvd (c : Continuous τ) (k : ℕ) {f : G → ℤ_[p]} (cf : ContinuousOn f (X.E.LevelSubgroupAt τ k)) (h : ∀ a ∈ X.E.LevelSubgroupAt τ k, ∀ b ∈ X.E.LevelSubgroupAt τ k, f (a * b) = f a + f b) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ U.Normal ∧ (∃ e, U.index = p ^ e) ∧ ∀ d, d ∈ U ↔ d ∈ X.E.LevelSubgroupAt τ k ∧ ∀ o, (p : ℤ_[p]) ∣ f (o⁻¹ * d * o) := by
  let F : X.E.LevelSubgroupAt τ k →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun d => ofAdd (f d)) fun a b => by rw [← ofAdd_add, ← h _ a.2 _ b.2]; rfl
  let H := (X.E.LevelSubgroupAt F 1).map (X.E.LevelSubgroupAt τ k).subtype
  have o : IsOpen (H : Set G) := (isOpen_level₂ τ c k).isOpenMap_subtype_val _ (isOpen_level₂ F (continuous_ofAdd.comp cf.restrict) 1)
  have m (d) : d ∈ H ↔ d ∈ X.E.LevelSubgroupAt τ k ∧ (p : ℤ_[p]) ∣ f d :=
    ⟨fun ⟨x, a, b⟩ => b ▸ ⟨x.2, by simpa [F] using (mem_lv_iff_pow_dvd_toAdd F).1 a⟩, fun ⟨a, b⟩ => ⟨⟨d, a⟩, (mem_lv_iff_pow_dvd_toAdd F).2 (by simpa [F] using b), rfl⟩⟩
  have : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen _ o
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨H.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen o)), inferInstance, IsPGroup.iff_card.1 fun q => ?_, fun d => ⟨fun a => ⟨((m d).1 (H.normalCore_le a)).1, fun o => ?_⟩, fun a o => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨k + 1, (QuotientGroup.eq_one_iff (g ^ p ^ (k + 1))).2 fun b => ?_⟩
    rw [← conj_pow, pow_add, pow_mul]
    exact ⟨_, pow_prime_pow_mem_level F 1 ⟨_, pow_prime_pow_mem_level τ k _⟩, rfl⟩
  · simpa using ((m _).1 (a o⁻¹)).2
  · simpa using (m _).2 ⟨conj_mem_level₄ τ o⁻¹ a.1, a.2 o⁻¹⟩
theorem exists_padic_character_eq_prime_pow_mul_surjective (c : Continuous τ) (n : ∃ d, τ d ≠ 1) : ∃ (j : ℕ) (σ : G →* Multiplicative ℤ_[p]) (T : G), Continuous σ ∧ σ T = ofAdd 1 ∧ ∀ d, (τ d).toAdd = p ^ j * (σ d).toAdd := by
  classical
  have p0 (j : ℕ) : (p : ℤ_[p]) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have ex : ∃ j, ∃ d, ¬ (p : ℤ_[p]) ^ (j + 1) ∣ (τ d).toAdd := by
    obtain ⟨d, n⟩ := n
    by_contra! a
    refine n (PadicInt.ext_of_toZModPow.1 fun j => ?_ : (τ d).toAdd = 0)
    rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ j.le_succ).trans (a j d)
  obtain ⟨j, ⟨d, n⟩, al⟩ : ∃ j, (∃ d, ¬ (p : ℤ_[p]) ^ (j + 1) ∣ (τ d).toAdd) ∧ ∀ d, (p : ℤ_[p]) ^ j ∣ (τ d).toAdd := by
    refine ⟨_, Nat.find_spec ex, fun d => ?_⟩
    rcases e : Nat.find ex with _ | i
    · simp
    · exact not_not.1 fun a => Nat.find_min ex (m := i) (by omega) ⟨d, a⟩
  choose s hs using al
  let σ : G →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun d => ofAdd (s d)) fun a b => by
    rw [← ofAdd_add]; congr 1; apply mul_left_cancel₀ (p0 j); rw [mul_add, ← hs, ← hs, ← hs, map_mul, toAdd_mul]
  have cs : Continuous s := ((continuous_const_mul ((p : ℤ_[p]) ^ j)).isClosedEmbedding (mul_right_injective₀ (p0 j))).isInducing.continuous_iff.2
    ((continuous_toAdd.comp c).congr hs)
  obtain ⟨u, hu⟩ : IsUnit (s d) := not_not.1 fun a => n (by
    rw [hs, pow_succ]; exact mul_dvd_mul_left _ ((PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 a)))
  have : ∀ x : ℤ_[p], x * s d ∈ Set.range s := fun x => PadicInt.denseRange_natCast.induction_on x ((isCompact_range cs).isClosed.preimage (continuous_mul_const _))
    fun i => ⟨d ^ i, by rw [← nsmul_eq_mul]; exact congrArg toAdd (map_pow σ d i)⟩
  obtain ⟨T, hT⟩ := this ↑u⁻¹
  exact ⟨j, σ, T, continuous_ofAdd.comp cs, by rw [← hu, u.inv_mul] at hT; exact congrArg ofAdd hT, hs⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w w' : AbsoluteValue F ℝ} {u : F}
theorem abs_eq_on_adjoin_of_gs (h : LiesOverDiscBoundary p w u) (h' : LiesOverDiscBoundary p w' u) : ∀ a ∈ (Qb p)⟮u⟯, w a = w' a := fun a m => by
  have k (f : Polynomial (Qb p)) : w (f.aeval u) = w' (f.aeval u) := by
    rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := f))]
    simp only [map_mul, map_multiset_prod, Multiset.map_map, Polynomial.aeval_C, h.1.2, h'.1.2, Function.comp, map_sub, Polynomial.aeval_X, h.2, h'.2]
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff _ _).1 m
  rw [map_div₀, map_div₀, k, k]
theorem exists_finset_liesOverDiscBoundary_on_adjoin (h4 : H4) (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) (a b : F) :
    ∃ S : Finset (AbsoluteValue F ℝ), ∀ w, LiesOverDiscBoundary p w u → ∃ w' ∈ S, LiesOverDiscBoundary p w' u ∧ ∀ c ∈ (Qb p)⟮a, b⟯, w c = w' c := by
  by_cases e : ∃ w, LiesOverDiscBoundary p w u
  · obtain ⟨w, g⟩ := e
    have m : u ∈ (Qb p)⟮u, a, b⟯ := subset_adjoin _ _ (by simp)
    obtain ⟨S, s1, s2⟩ := (h4 p F u (Qb p)⟮u, a, b⟯ t al m (fg_adjoin_of_finite (Set.toFinite _))).2.2 w g.1
    refine ⟨S, fun w' g' => ?_⟩
    obtain ⟨v, v1, v2⟩ := (s1 w' g'.1).1 (abs_eq_on_adjoin_of_gs g' g)
    exact ⟨v, v1, ⟨s2 v v1, fun c => by rw [← v2 _ (sub_mem m (IntermediateField.algebraMap_mem _ c)), g'.2]⟩, fun c o => v2 c (adjoin.mono _ _ _ (Set.subset_insert _ _) o)⟩
  · exact ⟨∅, fun w g => absurd ⟨w, g⟩ e⟩
theorem norm_natCast_prime_lt_one₂ : ‖(p : Qb p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
  exact Padic.norm_p_lt_one
theorem algebraMap_const_mem_place {V : ValuationSubring F} (h : IsPlaceTrivialOnConstants (Qb p) V) (c : Qb p) : algebraMap _ F c ∈ V := h.2 _ (isAlgebraic_algebraMap c)
theorem exists_denominator_hasNoPoleOverDisc (h4 : H4) (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) (z : F) :
    ∃ q ∈ (Qb p)⟮u⟯, q ≠ 0 ∧ HasNoPoleOverDisc p u (q * z) ∧ ∀ w, LiesOverDiscBoundary p w u → w (q * z) ≤ 1 := by
  obtain ⟨q, q0, hq⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1 (al.1 z)).exists_integral_multiple
  obtain ⟨S, hS⟩ := exists_finset_liesOverDiscBoundary_on_adjoin h4 t al (q * z) 0
  obtain ⟨n, hn⟩ := ((eventually_all_finset S).2 fun w _ => ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_natCast_prime_lt_one₂ (p := p))).mul_const (w (q * z))).eventually_le_const
    (by simp : 0 * w (q * z) < 1)).exists
  refine ⟨algebraMap (Qb p) F (p ^ n) * q, mul_mem (IntermediateField.algebraMap_mem _ _) (algebra_adjoin_le_adjoin _ _ q.2),
    mul_ne_zero ((map_ne_zero _).2 (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))) (by simpa using q0), fun V c pl _ l => ?_, fun w g => ?_⟩
  · rw [mul_assoc]
    refine mul_mem (algebraMap_const_mem_place pl _) ?_
    have m : u ∈ V := by simpa using add_mem ((V.valuation_le_one_iff _).1 l.le) (algebraMap_const_mem_place pl c)
    have le : ∀ x ∈ Algebra.adjoin (Qb p) {u}, x ∈ V := fun x o => by
      induction o using Algebra.adjoin_induction with
      | mem x o => exact o ▸ m
      | algebraMap r => exact algebraMap_const_mem_place pl r
      | add _ _ _ _ a b => exact add_mem a b
      | mul _ _ _ _ a b => exact mul_mem a b
    let φ : Algebra.adjoin (Qb p) {u} →+* V := (Algebra.adjoin (Qb p) {u}).val.toRingHom.codRestrict V fun x => le x x.2
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hq.map_of_comp_eq φ (RingHom.id F) rfl)
    exact (show y.1 = q * z from hy) ▸ y.2
  · obtain ⟨v, v1, -, v3⟩ := hS w g
    rw [mul_assoc, map_mul, g.1.2, norm_pow, v3 _ (subset_adjoin _ _ (by simp))]
    exact hn v v1
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
