import Gln.AbelianVarieties.EllipticCurves.ExtensionFieldPoints

namespace Map
open Polynomial IsLocalRing IntermediateField

section
variable {F Ω Γ : Type*} [Field F] [Field Ω] [Algebra F Ω] [LinearOrderedCommGroupWithZero Γ]
  (w : Valuation Ω Γ)

lemma exists_primitive {g : Polynomial Ω} (g0 : g ≠ 0) : ∃ (j : ℕ) (G : w.valuationSubring[X]),
    g.coeff j ≠ 0 ∧ G.map (algebraMap _ Ω) = g * C (g.coeff j)⁻¹ ∧ G.natDegree = g.natDegree ∧
      G.map (residue _) ≠ 0 := by
  obtain ⟨j, hj, hmax⟩ := g.support.exists_max_image (fun i => w (g.coeff i))
    (support_nonempty.2 g0)
  have c0 := mem_support_iff.1 hj
  obtain ⟨G, hG, hd⟩ := exists_degree_eq_of_mem_lifts (f := algebraMap w.valuationSubring Ω)
    (p := g * C (g.coeff j)⁻¹) <| by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    rw [coeff_mul_C]
    refine ⟨⟨_, show w (_ * _) ≤ 1 from ?_⟩, rfl⟩
    by_cases h : i ∈ g.support
    · simpa [mul_inv_le_iff₀, pos_iff_ne_zero, c0] using hmax i h
    · simp [notMem_support_iff.1 h]
  refine ⟨j, G, c0, hG, (natDegree_eq_of_degree_eq hd).trans (natDegree_mul_C (inv_ne_zero c0)),
    fun h => ?_⟩
  have e : G.coeff j = 1 := Subtype.ext <| by simpa [c0] using congrArg (coeff · j) hG
  simpa [e] using congrArg (coeff · j) h

variable (F) in
def IsMaxUnram : Prop := ∀ θ, IsIntegral F θ →
  (∀ G : (w.comap (algebraMap F Ω)).valuationSubring[X], G.map (residue _) ≠ 0 →
    G.natDegree < (minpoly F θ).natDegree → ∃ k, w (aeval θ G) = w (algebraMap F Ω k)) →
  θ ∈ (algebraMap F Ω).range

variable (F) in
theorem exists_isMaxUnram : ∃ L : IntermediateField F Ω,
    (∀ x ∈ L, ∃ k, w x = w (algebraMap F Ω k)) ∧ IsMaxUnram L w := by
  obtain ⟨L, hL⟩ := zorn_le₀ {L : IntermediateField F Ω | ∀ x ∈ L, ∃ k, w x = w (algebraMap F Ω k)}
    fun c hc h => ⟨sSup c, fun x hx => by
    obtain rfl | hne := c.eq_empty_or_nonempty
    · rw [sSup_empty] at hx
      obtain ⟨k, rfl⟩ := hx
      exact ⟨k, rfl⟩
    have := hne.to_subtype
    rw [sSup_eq_iSup', ← SetLike.mem_coe, coe_iSup_of_directed h.directedOn.directed_val] at hx
    obtain ⟨L, hx⟩ := Set.mem_iUnion.1 hx
    exact hc L.2 x hx, fun _ => le_sSup⟩
  refine ⟨L, hL.1, fun θ hθ h => ⟨⟨θ, hL.2 (y := L⟮θ⟯.restrictScalars F) (fun x hx => ?_)
    (fun x hx => L⟮θ⟯.algebraMap_mem ⟨x, hx⟩) (mem_adjoin_simple_self L θ)⟩, rfl⟩⟩
  obtain ⟨g, hg, e⟩ := (adjoin.powerBasis hθ).exists_eq_aeval ⟨x, hx⟩
  obtain rfl : x = aeval θ g := by
    simpa [← aeval_algebraMap_apply] using congrArg (algebraMap _ Ω) e
  obtain rfl | g0 := eq_or_ne g 0
  · exact ⟨0, by simp⟩
  obtain ⟨j, G, c0, hG, hd, G0⟩ := exists_primitive (w.comap (algebraMap L _)) g0
  obtain ⟨k, hk⟩ := h G G0 (hd ▸ hg)
  obtain ⟨k', hk'⟩ := hL.1 _ (k * g.coeff j).2
  refine ⟨k', hk' ▸ ?_⟩
  rw [← aeval_map_algebraMap L, hG] at hk
  simpa [mul_inv_eq_iff_eq_mul₀, c0] using hk

lemma exists_pow_eq_val [Algebra.IsAlgebraic F Ω] {x : Ω} (hx : x ≠ 0) :
    ∃ m ≠ 0, ∃ a, w x ^ m = w (algebraMap F Ω a) := by
  by_contra! H
  obtain ⟨g, g0, hg⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  have ne {i j} (hj : j ∈ g.support) (h : i < j) : w (g.coeff i • x ^ i) ≠ w (g.coeff j • x ^ j) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine fun e => H (m + 1) m.succ_ne_zero (g.coeff i / g.coeff (i + m + 1)) ?_
    rw [map_div₀, map_div₀, eq_div_iff (by simpa using hj)]
    refine mul_right_cancel₀ (b := w x ^ i) (by simpa [hx]) ?_
    simpa [Algebra.smul_def, pow_add, mul_comm, mul_left_comm, mul_assoc] using e.symm
  obtain ⟨j, hj, hmax⟩ := g.support.exists_max_image (fun i => w (g.coeff i • x ^ i))
    (support_nonempty.2 g0)
  have := w.map_sum_eq_of_lt hj fun i hi => have ⟨hi, hij⟩ := Finset.mem_sdiff.1 hi
    (hmax i hi).lt_of_ne ((lt_or_gt_of_ne (by simpa using hij)).elim (ne hj) fun h => (ne hi h).symm)
  rw [aeval_def, eval₂_eq_sum, sum_def] at hg
  simp only [Algebra.smul_def, hg] at this
  simpa [hx, mem_support_iff.1 hj] using this.symm

variable {w}

lemma aeval_le_one {θ : Ω} (hθ : w θ ≤ 1) (G : (w.comap (algebraMap F Ω)).valuationSubring[X]) :
    w (aeval θ G) ≤ 1 := by
  rw [aeval_eq_sum_range]
  exact w.map_sum_le fun i _ => by
    simpa [Algebra.smul_def] using! mul_le_one' (G.coeff i).2 (pow_le_one' hθ i)

lemma aeval_sub_lt {θ : Ω} {a : (w.comap (algebraMap F Ω)).valuationSubring}
    (h : w (θ - algebraMap _ Ω a) < 1) (G : (w.comap (algebraMap F Ω)).valuationSubring[X]) :
    w (aeval θ G - algebraMap _ Ω (G.eval a)) < 1 := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := G) (a := a)
  convert small_mul w h (aeval_le_one (θ := θ) (sub_add_cancel θ _ ▸ w.map_add_le h.le a.2) q) using 2
  simpa using congrArg (aeval θ) hq

variable [IsAlgClosed Ω]

lemma exists_root_near {R : Type*} [CommRing R] [Algebra R Ω] {f : R[X]} (hf : f.Monic) {x : Ω}
    (h : w (aeval x f) < 1) : ∃ θ, aeval θ f = 0 ∧ w (θ - x) < 1 := by
  by_contra! h'
  rw [← eval_map_algebraMap, (IsAlgClosed.splits _).eq_prod_roots_of_monic (hf.map _),
    eval_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map] at h
  refine h.not_ge (Multiset.one_le_prod_of_one_le fun y hy => ?_)
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hy
  simpa [w.map_sub_swap x] using h' θ (mem_aroots'.1 hθ).2

variable (hmax : IsMaxUnram F w) [Algebra.IsAlgebraic F Ω]
include hmax

theorem IsMaxUnram.exists_sub_lt {x : Ω} (hx : w x ≤ 1) : ∃ a, w (x - algebraMap F Ω a) < 1 := by
  set O := (w.comap (algebraMap F Ω)).valuationSubring
  let φ : O →+* w.valuationSubring := (algebraMap F Ω).restrict _ _ fun _ h => h
  letI : Algebra (ResidueField O) (ResidueField w.valuationSubring) := RingHom.toAlgebra <|
    Ideal.Quotient.lift _ ((residue _).comp φ) fun a ha => (residue_eq_zero_iff _).2 <|
      (Valuation.mem_maximalIdeal_iff _ _).2 ((Valuation.mem_maximalIdeal_iff F _).1 ha)
  have key (Q : O[X]) (θ : w.valuationSubring) :
      aeval (residue _ θ) (Q.map (residue O)) = 0 ↔ w (aeval θ.1 Q) < 1 := by
    rw [aeval_def, eval₂_map, ← show (Q.eval₂ φ θ).1 = aeval θ.1 Q from
      hom_eval₂ Q φ w.valuationSubring.subtype _, ← Valuation.mem_maximalIdeal_iff, ← residue_eq_zero_iff,
      hom_eval₂]
    rfl
  have hi : IsIntegral (ResidueField O) (residue w.valuationSubring ⟨x, hx⟩) := by
    obtain ⟨g, g0, hg⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
    obtain ⟨j, G, -, hG, -, G0⟩ := exists_primitive (w.comap (algebraMap F Ω)) g0
    refine IsAlgebraic.isIntegral ⟨_, G0, (key ..).2 ?_⟩
    rw [← aeval_map_algebraMap F, hG]
    simp [hg]
  obtain ⟨P, hP, hd, Pm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective residue_surjective _) (minpoly.monic hi)
  obtain ⟨θ, hθ, h⟩ := exists_root_near Pm ((key P ⟨x, hx⟩).1 (hP ▸ minpoly.aeval _ _))
  let t : w.valuationSubring := ⟨θ, sub_add_cancel θ x ▸ add_mem h.le hx⟩
  have e : residue _ t = residue _ ⟨x, hx⟩ :=
    Ideal.Quotient.eq.2 ((Valuation.mem_maximalIdeal_iff _ _).2 h)
  obtain ⟨a, rfl⟩ := hmax θ (Algebra.IsIntegral.isIntegral θ) fun G G0 hg => ⟨1, by
    rw [map_one, map_one]
    refine le_antisymm (aeval_le_one t.2 G) (not_lt.1 fun h => hg.not_ge ?_)
    refine (natDegree_le_natDegree (minpoly.min F θ (Pm.map (algebraMap O F))
      (by rwa [aeval_map_algebraMap]))).trans ?_
    rw [Pm.natDegree_map, hd]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ G0
      (e ▸ (key G t).2 h))).trans natDegree_map_le⟩
  exact ⟨a, by rwa [w.map_sub_swap]⟩

theorem IsMaxUnram.isAlgClosed :
    IsAlgClosed (ResidueField (w.comap (algebraMap F Ω)).valuationSubring) := by
  set O := (w.comap (algebraMap F Ω)).valuationSubring
  refine .of_exists_root _ fun p pm hp => ?_
  obtain ⟨P, rfl, -, Pm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective residue_surjective p) pm
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_aeval_eq_zero Ω P (by
    rw [← Pm.degree_map (residue O)]
    exact (degree_pos_of_irreducible hp).ne')
  let φ : O →+* w.valuationSubring := (algebraMap F Ω).restrict _ _ fun _ h => h
  have t : w θ ≤ 1 := (Valuation.valuationSubring.integers w).mem_of_integral
    ⟨P.map φ, Pm.map _, by rwa [eval₂_map]⟩
  obtain ⟨a, ha⟩ := hmax.exists_sub_lt t
  let b : O := ⟨a, by simpa using! w.map_sub_le t ha.le⟩
  refine ⟨residue O b, ?_⟩
  rw [eval_map_apply, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  simpa [hθ] using! aeval_sub_lt (a := b) ha P

theorem IsMaxUnram.henselian {π : (w.comap (algebraMap F Ω)).valuationSubring}
    (hπ : ∀ a ∈ maximalIdeal _, π ∣ a) (harch : ∀ x ≠ 0, ∃ n, w (algebraMap _ Ω π) ^ n < w x) :
    HenselianLocalRing (w.comap (algebraMap F Ω)).valuationSubring := by
  let O := (w.comap (algebraMap F Ω)).valuationSubring
  refine ⟨fun f fm a₀ h₀ h₁ => ?_⟩
  obtain ⟨θ, hθ, ha₀⟩ := exists_root_near (w := w) (x := algebraMap O Ω a₀) fm
    (aeval_algebraMap_apply Ω a₀ f ▸ (Valuation.mem_maximalIdeal_iff _ _).1 h₀)
  have t : w θ ≤ 1 := sub_add_cancel θ _ ▸ w.map_add_le ha₀.le a₀.2
  have unit {G : O[X]} (hG : IsUnit (G.eval a₀)) : w (aeval θ G) = 1 := by
    have : w (algebraMap O Ω (G.eval a₀)) = 1 :=
      (Valuation.valuationSubring.integers (w.comap (algebraMap F Ω))).one_of_isUnit hG
    exact (w.map_eq_of_sub_lt (this ▸ aeval_sub_lt ha₀ G)).trans this
  obtain ⟨h, hh⟩ := X_sub_C_dvd_sub_C_eval (p := f) (a := a₀)
  have h1 := unit (G := h) (by convert h₁ using 1; simpa using congr(eval a₀ (derivative $hh.symm)))
  obtain ⟨c, hc⟩ := hπ _ h₀
  have step (n : ℕ) (G : O[X]) : (∃ k, w (aeval θ G) = w (algebraMap F Ω k)) ∨
      w (aeval θ G) ≤ w (algebraMap O Ω π) ^ n := by
    induction n generalizing G with
    | zero => exact .inr (by simpa using aeval_le_one t G)
    | succ n ih =>
    by_cases hG : IsUnit (G.eval a₀)
    · exact .inl ⟨1, by simp [unit hG]⟩
    obtain ⟨b, hb⟩ := hπ _ hG
    obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := G) (a := a₀)
    have e : G * h = C π * (C b * h - C c * q) + f * q := by
      rw [hb, C_mul] at hq
      rw [hc, C_mul] at hh
      linear_combination h * hq - q * hh
    replace e := congr(w (aeval θ $e))
    rw [map_add, map_mul _ f, hθ, zero_mul, add_zero, map_mul, map_mul, map_mul, map_mul, h1,
      mul_one, aeval_C] at e
    rw [e, pow_succ']
    exact (ih _).imp (fun ⟨k, hk⟩ => ⟨π * k, by rw [hk, map_mul, map_mul]; rfl⟩)
      (mul_le_mul_right · _)
  obtain ⟨a, rfl⟩ := hmax θ (Algebra.IsIntegral.isIntegral θ) fun G _ _ => by
    obtain h | h := eq_or_ne (aeval θ G) 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨n, hn⟩ := harch _ h
    exact (step n G).resolve_right hn.not_ge
  refine ⟨⟨a, t⟩, FaithfulSMul.algebraMap_injective O Ω ?_,
    (Valuation.mem_maximalIdeal_iff _ _).2 (by simpa using! ha₀)⟩
  rw [map_zero, ← hθ]
  exact (aeval_algebraMap_apply Ω _ f).symm
end

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

theorem exists_strictHenselian_of (hπ : Irreducible π) {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation (AlgebraicClosure K) Γ)
    (le1 : ∀ r : R, w (algebraMap R _ r) ≤ 1) (π1 : w (algebraMap R _ π) < 1) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (O : ValuationSubring L) (f : R →+* O)
      (_ : IsDiscreteValuationRing O), (∀ r, (f r : L) = algebraMap K L (algebraMap R K r)) ∧
      Irreducible (f π) ∧ HenselianLocalRing O ∧ IsAlgClosed (ResidueField O) ∧
      O = (w.comap (algebraMap L _)).valuationSubring ∧ IsMaxUnram L w ∧
      ∀ c x, w c < 1 → x ≠ 0 → ∃ n, w c ^ n < w x := by
  have inj : Function.Injective (algebraMap R (AlgebraicClosure K)) :=
    (algebraMap K _).injective.comp (IsFractionRing.injective R K)
  have π0 : algebraMap R (AlgebraicClosure K) π ≠ 0 := (map_ne_zero_iff _ inj).2 hπ.ne_zero
  obtain ⟨L, hL, hmax⟩ := exists_isMaxUnram K w
  have hpow (x : L) (x0 : x ≠ 0) (hx : w x ≤ 1) : ∃ n : ℕ, w x = w (algebraMap R _ π) ^ n := by
    obtain ⟨k, hk⟩ := hL x x.2
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ
      (x := k) (by rintro rfl; simp [x0] at hk)
    have : w (algebraMap R _ u) = 1 :=
      eq_one_of_one_le_mul_left (le1 u) (le1 ↑u⁻¹) (by rw [← map_mul, ← map_mul]; simp)
    simp only [Units.smul_def, Algebra.smul_def, map_mul, map_zpow₀,
      ← IsScalarTower.algebraMap_apply, this, one_mul] at hk
    lift n to ℕ using (zpow_le_one_iff_right_of_lt_one₀ (by simpa [pos_iff_ne_zero]) π1).1 (hk ▸ hx)
    exact ⟨n, by simpa using hk⟩
  let O := (w.comap (algebraMap L _)).valuationSubring
  let f : R →+* O := ((algebraMap K L).comp (algebraMap R K)).codRestrict _ le1
  have hO := Valuation.valuationSubring.integers (w.comap (algebraMap L _))
  have hle (a : L) (h : w a < 1) : w a ≤ w (algebraMap R _ π) := by
    obtain rfl | a0 := eq_or_ne a 0
    · simp
    obtain ⟨_ | n, hn⟩ := hpow a a0 h.le
    · simp [hn] at h
    · exact hn ▸ pow_le_of_le_one zero_le π1.le n.succ_ne_zero
  have hm : maximalIdeal O = .span {f π} := Ideal.ext fun a => by
    rw [Valuation.mem_maximalIdeal_iff, Ideal.mem_span_singleton, ← hO.le_iff_dvd]
    exact ⟨hle a, π1.trans_le'⟩
  have irr : Irreducible (f π) := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
    (fun h => π0 (congrArg (algebraMap O (AlgebraicClosure K)) h)) hm
  have harch (c x : AlgebraicClosure K) (hc : w c < 1) (x0 : x ≠ 0) : ∃ n, w c ^ n < w x := by
    obtain h | h := lt_or_ge (w c) (w x)
    · exact ⟨1, by simpa⟩
    obtain ⟨m, m0, a, ha⟩ := exists_pow_eq_val (F := L) w (x := c) (by rintro rfl; simp [x0] at h)
    obtain ⟨m', m0', b, hb⟩ := exists_pow_eq_val (F := L) w x0
    obtain ⟨n, hn⟩ := hpow b (by rintro rfl; simp [x0] at hb)
      (hb.ge.trans (pow_le_one' (h.trans hc.le) _))
    have := ha.trans_le (hle a (ha.ge.trans_lt (pow_lt_one' hc m0)))
    refine ⟨m * (n + 1), pow_mul (w c) m _ ▸ (pow_le_pow_left' this _).trans_lt ?_⟩
    exact (pow_lt_pow_right_of_lt_one₀ (by simpa [pos_iff_ne_zero]) π1 n.lt_succ_self).trans_le
      ((hb.trans hn).ge.trans (pow_le_of_le_one zero_le (h.trans hc.le) m0'))
  refine ⟨L, O, f, .ofHasUnitMulPowIrreducibleFactorization ⟨_, irr, fun {x} x0 => ?_⟩,
    fun _ => rfl, irr, hmax.henselian (fun a ha => Ideal.mem_span_singleton.1 (hm ▸ ha))
      fun x => harch _ x π1, hmax.isAlgClosed, rfl, hmax, harch⟩
  obtain ⟨n, hn⟩ := hpow x (by simpa) x.2
  exact ⟨n, associated_of_dvd_dvd (hO.le_iff_dvd.1 (by simpa using! hn.le))
    (hO.le_iff_dvd.1 (by simpa using! hn.ge))⟩

variable (K) in
theorem exists_strictHenselian (hπ : Irreducible π) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (O : ValuationSubring L) (f : R →+* O)
      (_ : IsDiscreteValuationRing O), (∀ r, (f r : L) = algebraMap K L (algebraMap R K r)) ∧
      Irreducible (f π) ∧ HenselianLocalRing O ∧ IsAlgClosed (ResidueField O) := by
  obtain ⟨A, hA, hloc⟩ := exists_factor_valuationRing (algebraMap R (AlgebraicClosure K))
  obtain ⟨L, O, f, _, h₁, h₂, h₃, h₄, -⟩ := exists_strictHenselian_of hπ A.valuation
    (fun r => (A.valuation_le_one_iff _).2 (hA r))
    ((A.valuation_lt_one_iff ⟨_, hA π⟩).1 fun h => hπ.not_isUnit (hloc.1 π h))
  exact ⟨L, O, f, ‹_›, h₁, h₂, h₃, h₄⟩

end Map
