import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.BoundedFamily
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.ConstantTermLemmas
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.RingAsLattice
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part03
noncomputable section
open Classical Matrix Polynomial Pointwise MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V : P X.kb X.L}
  {Om : Type} [Field Om] {N : ℤ} {Φ : G X k → Om} {γ : GL (Fin k) K} {δ c : G X k}

theorem tg_mem_kb_of_e0 (h0 : E0) (hX : X.IsValidConstantExtension) (h : c ∈ Kb X x N) : tg X c ∈ Kb X x N :=
  mem_kb_iff_cong.2 fun _ hV => cong_tg_of_cong_pl h0 hX (mem_kb_iff_cong.1 h _ (ov_pl_of_e0 h0 hX hV))

theorem localOrbit_eq_apply_twistedConj (h0 : E0) (hX : X.IsValidConstantExtension) (h : IsBiinvariantCompactSupport X x N Φ) (g : G X k) : lo X x N δ Φ g = Φ (g⁻¹ * δ * tg X g) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (Kb X x N) g
  rw [lo, hu, map_mul, ← mul_assoc, (h.1 _ _ (tg_mem_kb_of_e0 h0 hX u.2)).2, _root_.mul_inv_rev, mul_assoc, mul_assoc,
    (h.1 _ _ (inv_mem u.2)).1, mul_assoc]

theorem lo_zc_smul (h0 : E0) (hX : X.IsValidConstantExtension) (h : IsBiinvariantCompactSupport X x N Φ) (z : TwistedCentralizer₂ X δ) (y) : lo X x N δ Φ (z • y) = lo X x N δ Φ y := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  rw [show z • (g : G X k ⧸ Kb X x N) = (z.1 * g : G X k) from rfl, localOrbit_eq_apply_twistedConj h0 hX h, localOrbit_eq_apply_twistedConj h0 hX h, map_mul]
  conv_rhs => rw [← mem_zc_iff.1 z.2]
  congr 1; group

theorem finite_places_over₃ (h0 : E0) (hX : X.IsValidConstantExtension) (x : P ka K) : {W | liesOverPlace₄ X x W}.Finite := Set.finite_of_ncard_ne_zero (by
  have := h0 ka K X ℚ 1 hX le_rfl
  rw [(this.2.2.2.2.2.2 x).1]; exact Nat.gcd_ne_zero_left (by have := this.2.1; omega))

theorem isIntegralAtPlace_and_inv_bound_of_weight_ne_zero {V : P ka K} {j : ℤ} (ht : B.IsUnif V t) (h : (fp V j γ : Om) ≠ 0) :
    IsIntegralMatrixAtPlace V γ ∧ ∀ a b, t ^ j * γ⁻¹.val a b ∈ V.1 := by
  obtain ⟨M, h1, h2⟩ := exists_integral_matrix_of_fp_ne_zero h
  refine ⟨fun a b => h1 ▸ (M a b).2, fun a b => ?_⟩
  have e : γ.val.adjugate a b = M.adjugate a b := by rw [← h1]; exact (congrFun (congrFun (V.1.subtype.map_adjugate M) a) b).symm
  rw [coe_units_inv, inv_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, e, Ring.inverse_eq_inv']
  refine mul_mem ?_ (M.adjugate a b).2
  rw [← V.1.valuation_le_one_iff, map_mul, map_inv₀, h2 t ht, map_zpow₀, mul_inv_cancel₀ (zpow_ne_zero _ (valuation_unif_pos₃ ht).ne')]

theorem pow_mul_entry_mem_of_fj_ne_zero {V : P ka K} {j : ℤ} (ht : B.IsUnif V t) (h : (fj V j γ : Om) ≠ 0) (a b) :
    t ^ j.natAbs * γ.val a b ∈ V.1 ∧ t ^ j.natAbs * γ⁻¹.val a b ∈ V.1 := by
  have h1 := pow_mem ((V.1.valuation_le_one_iff _).1 ht.1.le) j.natAbs
  rw [fj] at h
  split_ifs at h with hj
  · exact ⟨mul_mem h1 ((isIntegralAtPlace_and_inv_bound_of_weight_ne_zero ht h).1 a b), by rw [← zpow_natCast, Int.natAbs_of_nonneg hj]; exact (isIntegralAtPlace_and_inv_bound_of_weight_ne_zero ht h).2 a b⟩
  · exact ⟨by rw [← zpow_natCast, show (j.natAbs : ℤ) = -j by omega]; exact (isIntegralAtPlace_and_inv_bound_of_weight_ne_zero ht h).2 a b, mul_mem h1 ((isIntegralAtPlace_and_inv_bound_of_weight_ne_zero ht h).1 a b)⟩

theorem isBiinvariantCompactSupport_leg_function (h0 : E0) (H : LocalExtensionProperties X x t) (hV : liesOverPlace₄ X x V) (j : ℤ) : IsBiinvariantCompactSupport X x 0 (lg X x V j : G X k → Om) := by
  refine ⟨fun u h hh => ?_, ?_⟩
  · have a := mem_level_zero_iff_forall_over.1 hh
    have b := fun h h' => @fj_biinvariant _ _ _ _ _ Om _ k V j u h h'
    exact ⟨if_congr (forall₃_congr fun W hW _ => mul_mem_cancel_left (a W hW)) (by simpa using b _ _ (a V hV) (one_mem _)) rfl,
      if_congr (forall₃_congr fun W hW _ => mul_mem_cancel_right (a W hW)) (by simpa using b _ _ (one_mem _) (a V hV)) rfl⟩
  have a : ∀ u : {u // (lg X x V j u : Om) ≠ 0}, ∀ W, liesOverPlace₄ X x W → ∀ a b, algebraMap K X.L (t ^ j.natAbs) * (u.1 : G X k).val a b ∈ W.1 ∧
      algebraMap K X.L (t ^ j.natAbs) * u.1⁻¹.val a b ∈ W.1 := fun ⟨u, hu⟩ W hW a b => by
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hu
    rw [map_pow]
    by_cases e : W = V
    · subst e; exact pow_mul_entry_mem_of_fj_ne_zero (H.up W hW) h2 a b
    · have := pow_mem ((W.1.valuation_le_one_iff _).1 (H.up W hW).1.le) j.natAbs
      exact ⟨mul_mem this ((mem_kx_iff_isIntegralAtPlace.1 (h1 W hW e)).1 a b), mul_mem this ((mem_kx_iff_isIntegralAtPlace.1 (h1 W hW e)).2 a b)⟩
  have b := pow_mem ((x.1.valuation_le_one_iff _).1 H.un.1.le) j.natAbs
  have b' := pow_ne_zero j.natAbs (ne_zero_of_isUnif₁₂ H.un)
  have := finite_range_coset_of_boundedMatrixFamilies H (finite_places_over₃ h0 H.ok x) (g := Subtype.val) (mem_boundedMatrixFamilies_iff.2 ⟨_, b, b', fun u W h p q => (a u W h p q).1⟩)
    (mem_boundedMatrixFamilies_iff.2 ⟨_, b, b', fun u W h p q => (a u W h p q).2⟩) 0
  exact ⟨this.toFinset.image Quotient.out, fun u hu => ⟨_, Finset.mem_image_of_mem _ (this.mem_toFinset.2 ⟨⟨u, hu⟩, rfl⟩),
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩⟩

theorem charpoly_coeff_mem_of_isIntegralAtPlace_conj (hV : liesOverPlace₄ X x V) (h : IsIntegralMatrixAtPlace V (c⁻¹ * io X γ * c)) (i) : γ.val.charpoly.coeff i ∈ x.1 := by
  have e := charpoly_map (Matrix.of fun a b => (⟨_, h a b⟩ : V.1)) V.1.subtype
  rw [show (Matrix.of fun a b => (⟨_, h a b⟩ : V.1)).map V.1.subtype = c⁻¹.val * (io X γ).val * c.val from rfl, coe_units_inv, charpoly_units_conj',
    show (io X γ).val = γ.val.map (algebraMap K X.L) from rfl, charpoly_map] at e
  have := congrArg (coeff · i) e
  simp only [coeff_map] at this
  rw [← hV, ValuationSubring.mem_comap, this]; exact Subtype.prop _

theorem valuation_det_eq_of_twistedConj (H : IsPlaceCycleAbove X x t V) (h : IsUnitAwayFromPlace X x δ V c) {j j₀ : ℤ} (hP : IsEllipticNormPair X γ δ) (hj : j₀ * x.deg = j * X.n * V.deg)
    (hr : V.1.valuation (c⁻¹ * δ * tg X c).val.det = V.1.valuation (algebraMap K X.L t) ^ j) :
    x.1.valuation γ.val.det = x.1.valuation t ^ j₀ := by
  have h0 := valuation_unif_pos₃ (H.H.up V H.hV)
  have h1 : V.1.valuation (c⁻¹ * (fun g => δ * tg X g)^[Nat.gcd X.n x.deg] c).val.det = V.1.valuation (algebraMap K X.L t) ^ j := by
    rw [← hr, ← mul_one (V.1.valuation (c⁻¹ * δ * tg X c).val.det), ← valuation_det_eq_one_of_mem_kx (inv_mul_twist_iterate_mem_integralGL H h), ← map_mul, ← det_mul, ← Units.val_mul]
    congr 3; group
  have h2 : ∀ a : ℕ, V.1.valuation (c⁻¹ * (fun g => δ * tg X g)^[Nat.gcd X.n x.deg * a] c).val.det =
      V.1.valuation (algebraMap K X.L t) ^ (j * a) := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      have := (valuation_det_iterate_eq_iff_pl_iterate H (Nat.gcd X.n x.deg * a) j).2 ((pl_iterate_gcd_mul H a).symm ▸ h1)
      rw [Nat.cast_succ, mul_add_one j, zpow_add₀ h0.ne', ← ih, ← this, ← map_mul, ← det_mul, ← Units.val_mul,
        ← iterate_twistedMul_inv_mul (δ := δ), mul_add_one, iterate_add_apply, mul_assoc, mul_inv_cancel_left]
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left X.n x.deg
  have h3 := h2 a
  rw [← ha, iterate_mul_tg_eq_nm_mul H, hP.2.2, ← mul_assoc, det_conj_gl, det_baseChange₂] at h3
  have h7 : ((V.deg * Nat.gcd X.n x.deg : ℕ) : ℤ) = x.deg := by rw [H.deg]
  have h8 : (X.n : ℤ) = (Nat.gcd X.n x.deg * a : ℕ) := by rw [← ha]
  have : j₀ = j * a := by
    refine mul_right_cancel₀ (Int.natCast_ne_zero.2 (place_deg_ne_zero_of_extension H.H.ok x)) ?_
    push_cast at h7 h8
    linear_combination hj + j * V.deg * h8 + j * a * h7
  rw [← map_zpow₀, ← valuation_map_eq_iff_of_comap_eq _ H.hV, map_zpow₀, map_zpow₀, this, h3]

theorem irreducible_charpoly_inv (h : Irreducible γ.val.charpoly) : Irreducible γ⁻¹.val.charpoly := by
  have e := charpoly_inv γ⁻¹.val (Units.isUnit _)
  rw [← coe_units_inv, inv_inv, ← reverse_charpoly] at e
  have u : IsUnit ((-1) ^ Fintype.card (Fin k) * C (Ring.inverse γ⁻¹.val.det)) :=
    (isUnit_one.neg.pow _).mul (isUnit_C.2 (isUnits_det_units _).ringInverse)
  have h' := h
  rw [e, irreducible_isUnit_mul u] at h'
  have c0 : γ⁻¹.val.charpoly.coeff 0 ≠ 0 := fun z => (isUnits_det_units γ⁻¹).ne_zero (by rw [det_eq_sign_charpoly_coeff, z, mul_zero])
  have k1 : ∀ a : K[X], a.coeff 0 ≠ 0 → IsUnit a.reverse → IsUnit a := fun a ha hu => by
    have := natDegree_eq_zero_of_isUnit hu
    rw [reverse_natDegree, natTrailingDegree_eq_zero.2 (.inr ha)] at this
    rw [eq_C_of_natDegree_eq_zero this]; exact isUnit_C.2 ha.isUnit
  refine ⟨not_isUnit_of_natDegree_pos _ (by simpa using h.natDegree_pos), fun a b hab => ?_⟩
  rw [hab, mul_coeff_zero] at c0
  exact (h'.2 (by rw [hab, reverse_mul_of_domain])).imp (k1 a (left_ne_zero_of_mul c0)) (k1 b (right_ne_zero_of_mul c0))

theorem twist_borelPreservingInvolution (g : G X k) : tg X (BorelPreservingInvolution g) = BorelPreservingInvolution (tg X g) := Units.ext rfl

theorem borelPreservingInvolution_mem_maximalCompact_iff {V : P ka K} : BorelPreservingInvolution γ ∈ Kx k V ↔ γ ∈ Kx k V := ⟨fun h => borelPreservingInvolution_involutive γ ▸ borelInvolution_mem_maximalCompact h, borelInvolution_mem_maximalCompact⟩

theorem fj_borelPreservingInvolution {V : P ka K} (hF : B.IsFunField ka K) (j : ℤ) : (fj V j (BorelPreservingInvolution γ) : Om) = fj V (-j) γ := by
  by_cases hj : j = 0
  swap; · exact fj_borelPreservingInvolution₂ hj
  subst hj
  obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF V
  have a : ∀ g : GL (Fin k) K, (fj V 0 g : Om) = if g ∈ Kx k V then fj V 0 (1 : GL (Fin k) K) else 0 := fun g => by
    split_ifs with h
    · simpa using fj_biinvariant (Om := Om) (j := 0) (c := 1) h (one_mem _)
    · by_contra e
      exact h (mem_kx_iff_isIntegralAtPlace.2 ⟨fun a b => by simpa using (pow_mul_entry_mem_of_fj_ne_zero ht e a b).1, fun a b => by simpa using (pow_mul_entry_mem_of_fj_ne_zero ht e a b).2⟩)
  rw [neg_zero, a, a γ, borelPreservingInvolution_mem_maximalCompact_iff]

theorem orbitalIntegral_regular_lemma_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → AdjoinRingOverPlace → LegBiinvariance := by
  intro h0 _ hC _ ka K _ _ _ X Om _ _ k hX hk x V j j₀ hV hj
  obtain ⟨t, H⟩ := exists_isPlaceCycleAbove h0 hX hV
  have bi := isBiinvariantCompactSupport_leg_function (k := k) (Om := Om) h0 H.H hV
  refine ⟨bi j, fun γ δ hP => ⟨fun j0 hd => finsum_eq_zero_of_forall_eq_zero fun o => mul_eq_zero_of_left (by_contra fun h => hd ?_) _, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    rw [fj, if_pos j0.le] at h2
    have h3 := (isLatticeLE_and_cy_of_sp H hP (isInTwistedSupport_of_integral h1 (isIntegralAtPlace_and_inv_bound_of_weight_ne_zero (H.H.up V hV) h2).1)).1
    refine ⟨charpoly_coeff_mem_of_isIntegralAtPlace_conj hV (latticeLE_smul_left_iff.1 h3 V hV), fun s hs => ?_⟩
    rw [valuation_det_eq_of_twistedConj H h1 hP hj ((exists_integral_matrix_of_fp_ne_zero h2).choose_spec.2 _ (H.H.up V hV)), le_antisymm (hs.2 _ H.H.un.1) (H.H.un.2 _ hs.1)]
  have n1 : ∀ n, nm (tg X) n (BorelPreservingInvolution δ) = BorelPreservingInvolution (nm (tg X) n δ) := fun n => by
    induction n with
    | zero => simp [nm]
    | succ n ih => rw [twistedNorm_succ, twistedNorm_succ, ih, map_mul, (Semiconj.iterate_right (f := BorelPreservingInvolution) (fun g => (twist_borelPreservingInvolution g).symm) n) δ]
  obtain ⟨u, hu⟩ := ((hC ka K X ℚ k hX hk (BorelPreservingInvolution δ)).2 γ⁻¹ (irreducible_charpoly_inv hP.1)).1 (by
    rw [TwistedNorm₃, n1, ← TwistedNorm₃, hP.2.2, ← charpoly_map, ← charpoly_transpose, ← charpoly_reindex Fin.revPerm.symm]; rfl)
  refine ⟨_, hu, ?_⟩
  have z : ∀ c, u⁻¹ * BorelPreservingInvolution c * u⁻¹⁻¹ ∈ TwistedCentralizer₂ X (u⁻¹ * BorelPreservingInvolution δ * tg X u) ↔ c ∈ TwistedCentralizer₂ X δ := fun c => by
    rw [mem_zc_iff, mem_zc_iff, ← (LeftInverse.injective borelPreservingInvolution_involutive).eq_iff (b := δ), ← mul_right_inj u⁻¹ (c := BorelPreservingInvolution δ),
      ← mul_left_inj (tg X u) (c := u⁻¹ * BorelPreservingInvolution δ)]
    simp only [map_mul, map_inv, twist_borelPreservingInvolution]
    exact Eq.congr (by group) rfl
  have kb : ∀ g : G X k, BorelPreservingInvolution g ∈ Kb X x 0 ↔ g ∈ Kb X x 0 := fun g => by simp only [mem_level_zero_iff_forall_over, borelPreservingInvolution_mem_maximalCompact_iff]
  have := uc_normal (x := x) (u⁻¹ * BorelPreservingInvolution δ * tg X u)
  refine os_closure_eq_of_equivariant_matching (hU := this) (lo_zc_smul h0 hX (bi j)) (fun c c' => ∃ g : G X k, c = g ∧ c' = (u⁻¹ * BorelPreservingInvolution g : G X k))
    ((((MulAut.conj u⁻¹).toMonoidHom.comp BorelPreservingInvolution).comp (TwistedCentralizer₂ X δ).subtype).codRestrict _ fun c => (z _).2 c.2)
    ⟨fun a b e => Subtype.ext (LeftInverse.injective borelPreservingInvolution_involutive ((MulAut.conj u⁻¹).injective (congrArg Subtype.val e))), fun c => ?_⟩
    (fun e => ⟨fun ⟨g, hg⟩ => ⟨BorelPreservingInvolution (u * g), (kb _).1 ?_⟩, fun ⟨g, hg⟩ => ⟨u⁻¹ * BorelPreservingInvolution g, ?_⟩⟩) ?_ ?_
    (fun c _ => ⟨_, _, c.out_eq'.symm, rfl⟩) (fun c _ => ⟨_, BorelPreservingInvolution (u * c.out), rfl, by simp [borelPreservingInvolution_involutive]⟩) ?_
  · have e : u⁻¹ * BorelPreservingInvolution (BorelPreservingInvolution (u * c.1 * u⁻¹)) * u⁻¹⁻¹ = c.1 := by rw [borelPreservingInvolution_involutive]; group
    exact ⟨⟨_, (z _).1 (e.symm ▸ c.2)⟩, Subtype.ext e⟩
  · simpa [borelPreservingInvolution_involutive, mul_assoc] using hg
  · simpa [mul_assoc] using (kb _).2 hg
  · rintro _ _ _ _ ⟨g, rfl, rfl⟩ ⟨g', rfl, rfl⟩
    rw [QuotientGroup.eq, QuotientGroup.eq, ← kb]; simp [mul_assoc]
  · rintro _ _ e ⟨g, rfl, rfl⟩
    exact ⟨e.1 * g, rfl, congrArg QuotientGroup.mk (show (u⁻¹ * BorelPreservingInvolution e.1 * u⁻¹⁻¹) * _ = _ by simp [mul_assoc])⟩
  · rintro _ _ ⟨g, rfl, rfl⟩
    rw [localOrbit_eq_apply_twistedConj h0 hX (bi _), localOrbit_eq_apply_twistedConj h0 hX (bi _), show (u⁻¹ * BorelPreservingInvolution g)⁻¹ * (u⁻¹ * BorelPreservingInvolution δ * tg X u) * tg X (u⁻¹ * BorelPreservingInvolution g) =
      BorelPreservingInvolution (g⁻¹ * δ * tg X g) by simp [twist_borelPreservingInvolution, mul_assoc]]
    simp only [lg, borelPreservingInvolution_mem_maximalCompact_iff, fj_borelPreservingInvolution hX.2.2.1]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
