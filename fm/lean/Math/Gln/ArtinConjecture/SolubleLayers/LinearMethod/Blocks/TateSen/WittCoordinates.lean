import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.PeriodRings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.CanonicalLift
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tilt
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_algebraic_near (a : Qp p) {ε : ℝ} (e0 : 0 < ε) : ∃ b, IsAlgebraic ℚ b ∧ ‖a - b‖ < ε := by
  have hi : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  have d0 := minpoly.natDegree_pos hi
  have : Tendsto (fun e : ℝ => (((minpoly ℚ_[p] a).natDegree + 1) * e) ^ ((minpoly ℚ_[p] a).natDegree : ℝ)⁻¹ * max ‖a‖ 1) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop (disch := positivity)) _ _ (by simp [d0.ne']))
  obtain ⟨e, h, (he : 0 < e)⟩ := ((this.eventually (gt_mem_nhds e0)).and self_mem_nhdsWithin).exists
  obtain ⟨g, g1, g2, g3⟩ := Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt (K := ℚ)
    (Padic.denseRange_ratCast p) (minpoly.monic hi) he
  obtain ⟨b, b1, b2⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt he (minpoly.aeval ℚ_[p] a) (minpoly.monic hi)
    (g1.map _) (by rw [g2, Polynomial.natDegree_map]) g3 (IsAlgClosed.splits _)
  exact ⟨b, ⟨g, g1.ne_zero, (Polynomial.aeval_map_algebraMap ℚ_[p] b g).symm.trans (Polynomial.mem_aroots.1 b1).2⟩, b2.trans h⟩

instance instSeparableSpaceQp : TopologicalSpace.SeparableSpace (Qp p) := ⟨_, Algebraic.countable ℚ (Qp p), fun a => Metric.mem_closure_iff.2 fun _ e =>
  (exists_algebraic_near a e).imp fun _ h => ⟨h.1, by rw [dist_eq_norm]; exact h.2⟩⟩

instance instSeparableSpaceCfl : TopologicalSpace.SeparableSpace (Cfl p) := by
  have : TopologicalSpace.SeparableSpace (PadicComplexIntegers₃ p) := (TopologicalSpace.IsSeparable.of_separableSpace (𝓞_ℂ_[p] : Set ℂ_[p])).separableSpace
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (PadicComplexIntegers₃ p)
  choose X hX using fun i => untilt_surj (d i)
  let S := Set.range fun z : ℕ × ℕ => algebraMap _ (Cfl p) (X z.1 ^ p ^ z.2)
  have k (x : Cfl p) (h : ‖x‖ ≤ 1) : x ∈ closure S := Metric.mem_closure_range_iff.2 fun ε e0 => by
    obtain ⟨x, rfl⟩ := exists_algebraMap_eq_of_norm_le_one₂ h
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one e0 (norm_p_lt (p := p))
    obtain ⟨i, hi⟩ := hd.exists_dist_lt (rt n x).untilt (norm_p_padicComplex_pos (p := p))
    rw [← hX, Subtype.dist_eq, dist_eq_norm] at hi
    refine ⟨(i, n), lt_of_le_of_lt (le_trans ?_ (norm_p_pow_le_norm_p_pow (self_le_prime_pow (p := p) n))) hn⟩
    rw [dist_eq_norm, ← map_sub, norm_algebraMap_tilt, ← tiltRoot_pow₂ n x, ← sub_pow_char_pow, tiltNorm_pow₃]
    exact pow_le_pow_left₀ (tiltNorm_nonneg₄ _) ((coeff0_iff' _ _).2 hi.le) _
  refine ⟨S ∪ Inv.inv '' S, (Set.countable_range _).union ((Set.countable_range _).image _), fun x => ?_⟩
  rw [closure_union]
  refine (le_or_gt ‖x‖ 1).imp (k x) fun h => ?_
  simpa only [inv_inv] using mem_closure_image (continuousAt_inv₀ (inv_ne_zero (norm_pos_iff.1 (one_pos.trans h))))
    (k x⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le))

theorem exists_lead {x y : Cfl p} (y0 : y ≠ 0) (h : ‖x‖ ≤ ‖y‖) : ∃ c : algClosurePrimeField p, ‖x - c * y‖ < ‖y‖ := by
  obtain ⟨z, rfl⟩ := Blk.exists_eq_mul_algebraMap_of_norm_le h
  obtain ⟨r, a, b⟩ := exists_residue_rep_tiltNorm_sub_lt_one z
  refine ⟨⟨_, algebraMap_mem_fbar_iff.2 a⟩, ?_⟩
  rw [mul_comm y, ← sub_mul, ← map_sub, norm_mul, norm_algebraMap_tilt]
  exact mul_lt_of_lt_one_left (norm_pos_iff.2 y0) b

theorem exists_basis {F : Type} [NormedField F] [TopologicalSpace.SeparableSpace F] (k : Subfield F)
    (lead : ∀ x y : F, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ∃ c : k, ‖x - c * y‖ < ‖y‖) :
    ∃ S : Set F, 1 ∈ S ∧ 0 ∉ S ∧ S.InjOn (‖·‖) ∧ ∀ (x : F), ∀ ε > 0, ∃ c : S →₀ k, ‖x - c.sum fun y a => a.1 * y.1‖ < ε := by
  classical
  have red (x : F) (s : Finset F) : 0 ∉ s → ∃ z ∈ Submodule.span k (s : Set F), ∀ y ∈ s, ‖y‖ ≠ ‖x - z‖ := by
    induction s using Finset.induction_on_min_value (f := fun y : F => ‖y‖) with
    | empty => simp
    | insert a s _ le ih =>
      rw [Finset.mem_insert, not_or]
      intro h0
      obtain ⟨z, z1, z2⟩ := ih h0.2
      have z1 := Submodule.span_mono (Finset.coe_subset.2 (s.subset_insert a)) z1
      simp only [Finset.forall_mem_insert]
      by_cases e : ‖a‖ = ‖x - z‖
      · obtain ⟨c, hc⟩ := lead _ a (Ne.symm h0.1) e.ge
        rw [sub_sub] at hc
        exact ⟨z + c • a, add_mem z1 (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), hc.ne', fun y hy => (hc.trans_le (le y hy)).ne'⟩
      · exact ⟨z, z1, e, z2⟩
  let G := {s : Finset F // 0 ∉ s ∧ Set.InjOn (‖·‖) (s : Set F)}
  have step (x : F) (s : G) : ∃ t : G, s.1 ⊆ t.1 ∧ x ∈ Submodule.span k (t.1 : Set F) := by
    obtain ⟨z, z1, z2⟩ := red x s.1 s.2.1
    by_cases e : x = z
    · exact ⟨s, subset_rfl, e ▸ z1⟩
    refine ⟨⟨insert (x - z) s.1, by simp [s.2.1, (sub_ne_zero.2 e).symm], ?_⟩, Finset.subset_insert .., ?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert fun h => z2 _ h rfl]
      exact ⟨s.2.2, fun ⟨y, a, b⟩ => z2 y a b⟩
    · rw [Finset.coe_insert, Submodule.mem_span_insert]
      exact ⟨1, z, z1, by simp⟩
  choose f f1 f2 using step
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq F
  let s (n : ℕ) : G := n.rec ⟨{1}, by simp⟩ fun n s => f (d n) s
  have mono : Monotone fun n => ((s n).1 : Set F) := monotone_nat_of_le_succ fun n => f1 _ _
  refine ⟨⋃ n, (s n).1, Set.mem_iUnion.2 ⟨0, Finset.mem_singleton_self 1⟩, by simpa using fun n => (s n).2.1,
    Set.inj_on_iUnion_of_directed mono.directed_le fun n => (s n).2.2, fun x ε e0 => ?_⟩
  obtain ⟨n, hn⟩ := hd.exists_dist_lt x e0
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_iff_linearCombination _ _ _).1
    (Submodule.span_mono (Set.subset_iUnion (fun n => ((s n).1 : Set F)) (n + 1)) (f2 (d n) (s n)))
  rw [dist_eq_norm, ← hc] at hn
  exact ⟨c, hn⟩

variable (p) in
irreducible_def basis : Set (Cfl p) := (exists_basis (algClosurePrimeField p) fun _ _ => exists_lead).choose

theorem basis_spec : 1 ∈ basis p ∧ 0 ∉ basis p ∧ (basis p).InjOn (‖·‖) ∧
    ∀ x : Cfl p, ∀ ε > 0, ∃ c : basis p →₀ algClosurePrimeField p, ‖x - c.sum fun y a => a.1 * y.1‖ < ε := by
  rw [basis_def]; exact (exists_basis (algClosurePrimeField p) fun _ _ => exists_lead).choose_spec

instance : One (basis p) := ⟨⟨1, basis_spec.1⟩⟩
@[simp] theorem basis_one : (1 : basis p).1 = 1 := rfl
theorem basis_pos (y : basis p) : 0 < ‖y.1‖ := norm_pos_iff.2 fun h => basis_spec.2.1 (h ▸ y.2)
theorem basis_inj {y z : basis p} (h : ‖y.1‖ = ‖z.1‖) : y = z := Subtype.ext (basis_spec.2.2.1 y.2 z.2 h)

theorem basis_orth (c : basis p →₀ algClosurePrimeField p) {y : basis p} (h : c y ≠ 0) : ‖y.1‖ ≤ ‖c.sum fun y a => a.1 * y.1‖ := by
  have e (y : basis p) (h : y ∈ c.support) : ‖(c y).1 * y.1‖ = ‖y.1‖ := by
    rw [norm_mul, norm_per (p := p) (c y).2 (by simpa using h), one_mul]
  have m := Finsupp.mem_support_iff.2 h
  rw [← e y m, Finsupp.sum, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨y, m⟩]
  · exact Finset.le_sup' (fun y => ‖(c y).1 * y.1‖) m
  · exact fun a ha b hb ne k => ne (basis_inj (by rwa [← e a ha, ← e b hb]))

def red : BoundedDigitWittVectors p →+* Cfl p := WittVector.constantCoeff.comp (BoundedDigitWittVectors p).subtype
@[simp] theorem red_teichmuller₂ (y : Cfl p) : red (BoundedDigitWittVectors.tch y) = y := rfl
theorem red_inf (a : Ainf p) : red (BoundedDigitWittVectors.inf a) = algebraMap _ _ (a.coeff 0) := rfl
theorem inf_teichmuller (z : Fl p) : BoundedDigitWittVectors.inf (tm z) = BoundedDigitWittVectors.tch (algebraMap _ _ z) := Subtype.ext (WittVector.map_teichmuller ..)

def resid : Unr p →+* algClosurePrimeField p := (red.comp (BoundedDigitWittVectors.inf.comp lift)).codRestrict _ fun u => algebraMap_mem_fbar_iff.2 (coeff_per (lifts u).frob 0)

theorem exists_resid (c : algClosurePrimeField p) : ∃ u, resid u = c ∧ BoundedDigitWittVectors.inf (lift u) = BoundedDigitWittVectors.tch c.1 := by
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_norm_le_one₂ (norm_per_le (p := p) c.2)
  obtain ⟨u, hu⟩ := exists_lift_eq_teichmuller (algebraMap_mem_fbar_iff.1 (hr ▸ c.2))
  have : BoundedDigitWittVectors.inf (lift u) = BoundedDigitWittVectors.tch c.1 := by rw [hu, inf_teichmuller, hr]
  exact ⟨u, Subtype.ext (congrArg red this), this⟩

def fil (x : Cfl p) : AddSubgroup (BoundedDigitWittVectors p) := ((AddMonoidHom.mulLeft (BoundedDigitWittVectors.tch x)).comp BoundedDigitWittVectors.inf.toAddMonoidHom).range

variable {x x' : Cfl p} {z : BoundedDigitWittVectors p}

theorem mem_fil : z ∈ fil x ↔ ∃ a, BoundedDigitWittVectors.tch x * BoundedDigitWittVectors.inf a = z := Iff.rfl

theorem mul_fil (b : Ainf p) (h : z ∈ fil x) : BoundedDigitWittVectors.inf b * z ∈ fil x := by
  obtain ⟨a, e⟩ := mem_fil.1 h
  exact mem_fil.2 ⟨b * a, by rw [← e, map_mul, mul_left_comm]⟩

theorem teichmuller_mem_fil_of_norm_le (h : ‖x'‖ ≤ ‖x‖) : BoundedDigitWittVectors.tch x' ∈ fil x := by
  obtain ⟨z, e⟩ := Blk.exists_eq_mul_algebraMap_of_norm_le h
  exact mem_fil.2 ⟨tm z, by rw [inf_teichmuller, e, map_mul]⟩

theorem fil_mono (h : ‖x'‖ ≤ ‖x‖) (k : z ∈ fil x') : z ∈ fil x := by
  obtain ⟨a, e⟩ := mem_fil.1 k
  rw [← e, mul_comm]; exact mul_fil a (teichmuller_mem_fil_of_norm_le h)

theorem norm_red (h : z ∈ fil x) : ‖red z‖ ≤ ‖x‖ := by
  obtain ⟨a, e⟩ := mem_fil.1 h
  rw [← e, map_mul, red_teichmuller₂, red_inf, norm_mul, norm_algebraMap_tilt]
  exact mul_le_of_le_one_right (norm_nonneg _) (tiltNorm_le_one₃ _)

theorem fil_div (h : z ∈ fil x) (k : red z = 0) : ∃ w ∈ fil x, z = p * w := by
  obtain ⟨a, e⟩ := mem_fil.1 h
  rw [← e, map_mul, red_teichmuller₂, red_inf, mul_eq_zero, IsFractionRing.to_map_eq_zero_iff, ← p_dvd_iff] at k
  rcases k with rfl | ⟨b, rfl⟩
  · exact ⟨0, zero_mem _, by rw [← e, show BoundedDigitWittVectors.tch (0 : Cfl p) = 0 from Subtype.ext (WittVector.teichmuller_zero p), zero_mul, mul_zero]⟩
  · exact ⟨_, mem_fil.2 ⟨b, rfl⟩, by rw [← e, map_mul, map_natCast, mul_left_comm]⟩

def comb : (basis p →₀ Unr p) →+ BoundedDigitWittVectors p :=
  Finsupp.liftAddHom fun y => (AddMonoidHom.mulRight (BoundedDigitWittVectors.tch y.1)).comp (BoundedDigitWittVectors.inf.comp lift).toAddMonoidHom

theorem comb_apply (c : basis p →₀ Unr p) : comb c = c.sum fun y u => BoundedDigitWittVectors.inf (lift u) * BoundedDigitWittVectors.tch y.1 := rfl

theorem comb_single (y : basis p) (u : Unr p) : comb (.single y u) = BoundedDigitWittVectors.inf (lift u) * BoundedDigitWittVectors.tch y.1 := Finsupp.liftAddHom_apply_single ..

theorem comb_smul (u : Unr p) (c : basis p →₀ Unr p) : comb (u • c) = BoundedDigitWittVectors.inf (lift u) * comb c := by
  rw [comb_apply, comb_apply, Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
  simp only [map_mul, mul_assoc]

theorem red_comb (c : basis p →₀ Unr p) : red (comb c) = (c.mapRange resid (map_zero _)).sum fun y a => a.1 * y.1 := by
  rw [comb_apply, map_finsuppSum, Finsupp.sum_mapRange_index (by simp)]
  exact Finsupp.sum_congr fun _ _ => map_mul ..

theorem comb_fil {c : basis p →₀ Unr p} (h : ∀ y, c y ≠ 0 → ‖y.1‖ ≤ ‖x‖) : comb c ∈ fil x :=
  comb_apply c ▸ sum_mem fun y hy => mul_fil _ (teichmuller_mem_fil_of_norm_le (h y (Finsupp.mem_support_iff.1 hy)))

theorem comb_indep (n : ℕ) {c : basis p →₀ Unr p} (h : comb c + p ^ n * z ∈ fil x) {y : basis p} (hy : ‖x‖ < ‖y.1‖) :
    (p : Unr p) ^ n ∣ c y := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have r : ‖red (comb c)‖ ≤ ‖x‖ := by simpa using norm_red h
    have : ∀ u : Unr p, ∃ v, (u = 0 → v = 0) ∧ (resid u = 0 → u = p * v) := fun u => by
      by_cases u0 : u = 0
      · exact ⟨0, by simp [u0]⟩
      by_cases e : resid u = 0
      · exact Exists.imp (fun v h => ⟨(absurd · u0), fun _ => h⟩)
          (p_dvd_of_coeff ((IsFractionRing.to_map_eq_zero_iff (K := Cfl p)).1 (congrArg Subtype.val e)))
      · exact ⟨0, by simp [e]⟩
    choose d d0 hd using this
    let c' := c.mapRange d (d0 0 rfl)
    have e (y : basis p) (hy : ‖x‖ < ‖y.1‖) : c y = p * c' y := hd _ (by_contra fun k =>
      hy.not_ge ((basis_orth (c.mapRange resid (map_zero _)) k).trans (red_comb c ▸ r)))
    have m : comb (c - (p : Unr p) • c') ∈ fil x := comb_fil fun y k => not_lt.1 fun hy => k (sub_eq_zero.2 (e y hy))
    rw [map_sub, comb_smul, map_natCast, map_natCast] at m
    obtain ⟨w, w1, w2⟩ := fil_div (x := x) (z := p * (comb c' + p ^ n * z)) (by convert sub_mem h m using 1; ring) (by simp)
    rw [← mul_left_cancel₀ (fun h => WittVector.p_nonzero p (Cfl p) (congrArg Subtype.val h)) w2] at w1
    rw [e y hy, pow_succ']
    exact mul_dvd_mul_left _ (ih w1)

theorem comb_span (n : ℕ) (h : z ∈ fil x) (x0 : x' ≠ 0) : ∃ c : basis p →₀ Unr p, ∃ w ∈ fil x, comb c + p ^ n * w - z ∈ fil x' := by
  rcases le_total ‖x‖ ‖x'‖ with le | le
  · exact ⟨0, 0, zero_mem _, by simpa using fil_mono le h⟩
  induction n with
  | zero => exact ⟨0, z, h, by simp⟩
  | succ n ih =>
    obtain ⟨c, w, w1, w2⟩ := ih
    obtain ⟨a, ha⟩ := basis_spec.2.2.2 (red w) _ (norm_pos_iff.2 x0)
    have : ∀ a : algClosurePrimeField p, ∃ u, (a = 0 → u = 0) ∧ resid u = a := fun a => by
      by_cases e : a = 0
      · exact ⟨0, by simp [e]⟩
      · exact (exists_resid a).imp fun u h => ⟨(absurd · e), h.1⟩
    choose s s0 hs using this
    let d := a.mapRange s (s0 0 rfl)
    have e : red (comb d) = a.sum fun y a => a.1 * y.1 := by
      rw [red_comb, show d.mapRange resid (map_zero _) = a from Finsupp.ext fun y => hs _]
    have m : comb d ∈ fil x := comb_fil fun y k => (basis_orth a (mt (s0 _) k)).trans (by
      simpa only [sub_sub_cancel] using (norm_sub_le_max_ultrametric₃ _ _).trans (max_le (norm_red w1) (ha.le.trans le)))
    rw [← e] at ha
    obtain ⟨v, v1, v2⟩ := fil_div (sub_mem (sub_mem w1 m) (teichmuller_mem_fil_of_norm_le (ha.le.trans le))) (by simp)
    refine ⟨c + p ^ n • d, v, v1, ?_⟩
    convert sub_mem w2 (mul_fil (p ^ n) (teichmuller_mem_fil_of_norm_le ha.le)) using 1
    rw [pow_succ, mul_assoc, ← v2, map_add, map_nsmul, nsmul_eq_mul, map_natCast, Nat.cast_pow]; ring

theorem exists_small {ε : ℝ} (e0 : 0 < ε) : ∃ x : Cfl p, x ≠ 0 ∧ ‖x‖ < ε :=
  (exists_pow_lt_of_lt_one e0 (norm_p_lt (p := p))).elim fun n h =>
    ⟨algebraMap _ _ (pb p) ^ n, by simp [pFlat_ne_zero₇], by rwa [norm_pow, norm_algebraMap_tilt, tiltNorm_pFlat₄]⟩

variable (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]

omit hp in
theorem norm_pow_mul_le (a b : R) (n : ℕ) : ‖a ^ n * b‖ ≤ ‖a‖ ^ n * ‖b‖ := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ', mul_assoc] using norm_mul_le_of_le (a₁ := a) le_rfl ih

theorem exists_wittCoeff (y : basis p) : ∃ Λ : BoundedDigitWittVectors p →+ R, (∀ u z, Λ (BoundedDigitWittVectors.inf (lift u) * z) = algebraMap _ _ u * Λ z) ∧ (∀ z, ‖Λ z‖ ≤ 1) ∧
    (∀ x, ‖x‖ < ‖y.1‖ → ∀ z ∈ fil x, Λ z = 0) ∧ ∀ c, Λ (comb c) = algebraMap _ _ (c y) := by
  have := hR.complete
  let N (n : ℕ) (z : BoundedDigitWittVectors p) (u : Unr p) : Prop := ∃ c w, ∃ x : Cfl p, c y = u ∧ ‖x‖ < ‖y.1‖ ∧ comb c + p ^ n * w - z ∈ fil x
  have sub {n z z' u u'} (h : N n z u) (k : N n z' u') : N n (z - z') (u - u') := by
    obtain ⟨c, w, x, rfl, a, b⟩ := h
    obtain ⟨c', w', x', rfl, a', b'⟩ := k
    obtain ⟨t, t1, t2, t3⟩ : ∃ t : Cfl p, ‖t‖ < ‖y.1‖ ∧ ‖x‖ ≤ ‖t‖ ∧ ‖x'‖ ≤ ‖t‖ :=
      (le_total ‖x‖ ‖x'‖).elim (fun h => ⟨x', a', h, le_rfl⟩) fun h => ⟨x, a, le_rfl, h⟩
    refine ⟨c - c', w - w', t, rfl, t1, ?_⟩
    convert sub_mem (fil_mono t2 b) (fil_mono t3 b') using 1
    rw [map_sub]; ring
  have near {n z u u'} (h : N n z u) (k : N n z u') : dist (algebraMap _ R u) (algebraMap _ R u') ≤ ‖(p : R)‖ ^ n := by
    obtain ⟨c, w, x, e, a, b⟩ := sub h k
    rw [sub_self, sub_zero] at b
    obtain ⟨v, hv⟩ := comb_indep n b a
    rw [dist_eq_norm, ← map_sub, ← e, hv, map_mul, map_pow, map_natCast]
    exact (norm_pow_mul_le R _ _ n).trans (mul_le_of_le_one_right (by positivity) (hR.norm_le v))
  obtain ⟨t, t0, t1⟩ := exists_small (p := p) (basis_pos y)
  have ex (z n) : ∃ u, N n z u := by
    obtain ⟨x, a, e⟩ := BoundedDigitWittVectors.exists_eq z
    obtain ⟨c, w, -, h⟩ := comb_span n (mem_fil.2 ⟨a, e.symm⟩) t0
    exact ⟨_, c, w, t, rfl, t1, h⟩
  choose U hU using ex
  have cv (z) : ∃ l, Tendsto (fun n => algebraMap _ R (U z n)) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ 1 hR.norm_p fun n => by
      obtain ⟨c, w, x, e, a, b⟩ := hU z (n + 1)
      rw [pow_succ, mul_assoc] at b
      rw [one_mul]; exact near (hU z n) ⟨c, _, x, e, a, b⟩)
  choose Λ hΛ using cv
  have uniq {z l} (u : ℕ → Unr p) (h : ∀ n, N n z (u n)) (k : Tendsto (fun n => algebraMap _ R (u n)) atTop (𝓝 l)) : Λ z = l :=
    dist_le_zero.1 (le_of_tendsto_of_tendsto' ((hΛ z).dist k) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hR.norm_p)
      fun n => near (hU z n) (h n))
  refine ⟨.ofMapSub Λ fun a b => uniq _ (fun n => sub (hU a n) (hU b n)) (by simpa only [map_sub] using (hΛ a).sub (hΛ b)),
    fun u z => uniq (fun n => u * U z n) (fun n => ?_) (by simp only [map_mul]; exact (hΛ z).const_mul _),
    fun z => le_of_tendsto' (hΛ z).norm fun n => hR.norm_le _,
    fun x hx z hz => uniq (fun _ => 0) (fun n => ⟨0, 0, x, rfl, hx, by simpa⟩) (by simp),
    fun c => uniq (fun _ => c y) (fun n => ⟨c, 0, t, rfl, t1, by simp⟩) tendsto_const_nhds⟩
  obtain ⟨c, w, x, e, a, b⟩ := hU z n
  refine ⟨u • c, BoundedDigitWittVectors.inf (lift u) * w, x, congrArg (u * ·) e, a, ?_⟩
  convert mul_fil (lift u) b using 1
  rw [comb_smul]; ring

end ArtinSoluble.L.Blk.Tilt
