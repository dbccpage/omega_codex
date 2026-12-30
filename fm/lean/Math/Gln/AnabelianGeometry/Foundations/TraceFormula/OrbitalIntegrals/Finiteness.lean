import Gln.AnabelianGeometry.Foundations.TraceFormula.TwistedConjugacy.CommutantTensorProduct
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.Part02
noncomputable section
open Classical Matrix Polynomial Pointwise MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V : P X.kb X.L}
  {Om : Type} [Field Om] {γ : GL (Fin k) K} {δ c : G X k}
  {E : Type} [Field E] [Algebra K E] {ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K} {e : Eˣ} {g₀ : GL (Fin k) K} {v₀ : Fin k → K}

theorem inv_mul_unitsToGeneralLinear_entry_eq_sum (X : Ce ka K) {R : Subring E} [IsPrincipalIdealRing R] [IsFractionRing R E] (hk : 1 ≤ k) (D : EllipticElementLatticeData x γ ρ e R g₀ v₀)
    (g : GL (Fin k) K) : ∃ (y : Eˣ) (r : Fin k → Fin k → E), IsIntegralAbove₂ X x ((io X (UnitsToGeneralLinear ρ y * g₀))⁻¹ * io X g) ∧ (∀ j l, r j l ∈ R) ∧
      ∀ a l, ((io X g)⁻¹ * io X (UnitsToGeneralLinear ρ y * g₀)).val a l = ∑ j, ((io X g)⁻¹.val * MatrixBaseChangeHom X (ρ (r j l)) * (io X g).val) a j := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  choose y hy using fun j => D.sur (g.val.col j)
  choose z hz using fun j => D.sur (g₀.val.col j)
  beta_reduce at hy hz
  obtain ⟨w, hw⟩ : (Submodule.span R (Set.range y)).IsPrincipal := FractionalIdeal.isPrincipal (K := E)
    ⟨_, FractionalIdeal.isFractional_of_fg (Submodule.fg_span (Set.finite_range y))⟩
  choose p hp using fun j => Submodule.mem_span_singleton.1 (hw.le (Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hw.ge (Submodule.mem_span_singleton_self w))
  have w0 : w ≠ 0 := fun h => g.ne_zero (Matrix.ext fun i j => (congrFun (hy j) i).symm.trans (by simp [← hp j, h]))
  refine ⟨.mk0 w w0, fun j l => q j * z l, fun V hV => ?_, fun j l => mul_mem (q j).2 ((D.mem _).2 fun i => ?_), fun a l => ?_⟩
  · rw [← map_inv, ← map_mul]
    refine (isIntegralAtPlace_io_iff hV).2 fun a j => ?_
    have := (mulVec_mem_columnLattice_mul_iff (h := UnitsToGeneralLinear ρ (.mk0 w w0))).2 ((D.mem _).1 (p j).2)
    rw [mulVec_mulVec, show (UnitsToGeneralLinear ρ (.mk0 w w0)).val * ρ (p j) = ρ (y j) by rw [← hp, Subring.smul_def, smul_eq_mul, mul_comm, map_mul]; rfl,
      hy] at this
    exact this a
  · rw [hz]
    show (g₀⁻¹ * g₀).val i l ∈ _
    rw [inv_mul_cancel]; exact one_mem (IntegralMatricesOverPlace (one ka K) x k) x rfl i l
  · have : (g⁻¹.val * ρ w * g₀.val) a l = ∑ j, (g⁻¹.val * ρ (q j * z l) * g.val) a j := by
      show ((g⁻¹.val * ρ w) *ᵥ g₀.val.col l) a = ∑ j, ((g⁻¹.val * ρ (q j * z l)) *ᵥ g.val.col j) a
      simp only [← hy, ← hz, mulVec_mulVec, mul_assoc, ← map_mul, ← hq,
        Finset.sum_mul, Subring.smul_def, smul_eq_mul, mul_comm (z l)]
      rw [map_sum, Finset.mul_sum, sum_mulVec, Finset.sum_apply]
    have := congrArg (algebraMap K X.L) this
    rw [map_sum, mul_assoc] at this
    rw [← map_inv, ← map_mul]
    refine this.trans (Finset.sum_congr rfl fun j _ => ?_)
    show MatrixBaseChangeHom X _ a j = _
    rw [map_mul, map_mul]; rfl

theorem exists_integral_unit_of_mem_uc (hC : TwistedClassNorms) (H : LocalExtensionProperties X x t) (hk : 1 ≤ k) (hP : IsEllipticNormPair X γ δ) {R} (D : EllipticElementLatticeData x γ ρ e R g₀ v₀) {c} (h : c ∈ TwistedCentralizerUnits X x δ) :
    ∃ y : Eˣ, io X (UnitsToGeneralLinear ρ y) = c.1 ∧ IsIntegral x.1 y.1 ∧ IsIntegral x.1 y⁻¹.1 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨V, hV⟩ := H.ex
  have a : ∀ (y : Eˣ) g, g⁻¹ * io X (UnitsToGeneralLinear ρ y) * g ∈ Kb X x 0 → IsIntegral x.1 y.1 := fun y g h => by
    obtain ⟨p, h1, -, h2⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap x.1 K)
      ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, charpoly_coeff_mem_of_isIntegralAtPlace_conj hV ((mem_kb_zero_iff_it.1 h).1 V hV) i⟩, rfl⟩) (charpoly_monic _)
    refine ⟨p, h2, ?_⟩
    rw [← aeval_def, ← aeval_map_algebraMap K, h1]
    exact ρ.toRingHom.injective (by
      show ρ _ = ρ _
      rw [← aeval_algHom_apply, map_zero]; exact aeval_self_charpoly _)
  induction h using Subgroup.closure_induction with
  | mem c h =>
    obtain ⟨g, hg⟩ := h
    obtain ⟨u, h1, h2⟩ := ((((hC ka K X ℚ k H.ok hk δ).2 γ hP.1).2 hP).1 _).1 c.2
    obtain ⟨y, hy⟩ := D.commutantMemRange _ h1.units_val
    obtain ⟨y, rfl⟩ : ∃ y, UnitsToGeneralLinear ρ y = u := ⟨.mk0 y fun e0 => u.ne_zero (by rw [← hy, e0, map_zero]), Units.ext hy⟩
    exact ⟨y, h2, a y g (h2 ▸ hg), a _ g (by simpa [h2, mul_assoc] using inv_mem hg)⟩
  | one => exact ⟨1, by simp, isIntegral_one, isIntegral_one⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨y, a, b, c⟩ := h
    obtain ⟨z, a', b', c'⟩ := h'
    exact ⟨y * z, by simp [a, a'], b.mul b', c'.mul c⟩
  | inv _ _ h => obtain ⟨y, a, b, c⟩ := h; exact ⟨y⁻¹, by simp [a], c, b⟩

theorem eventually_mem_integralMatricesOverPlace (h0 : E0) (hX : X.IsValidConstantExtension) (y) : ∀ᶠ x in Filter.cofinite, y ∈ IntegralMatricesOverPlace X x k := by
  have := hX.1
  obtain ⟨b, hb, -⟩ := exists_place_map_ov_iff_finite_fibers h0 hX
  refine ((Set.finite_iUnion fun i : Fin k × Fin k => finite_places_not_mem₅ hX.2.2.1 (y i.1 i.2)).image b).subset fun x h => by_contra fun h' =>
    h fun V hV p q => by_contra fun e => h' ⟨V, Set.mem_iUnion.2 ⟨(p, q), e⟩, (hb _ _).1 hV⟩

theorem orbitalIntegralFiniteness_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → AdjoinRingOverPlace → OrbitalSumFiniteness := by
  intro h0 hB hC _ ka K _ _ _ X Om _ _ k hX hk γ δ hP
  have := finite_constantField_of_extension hX
  have HH : ∀ x, ∃ t V, IsPlaceCycleAbove X x t V := fun x => by
    obtain ⟨⟨s, hs, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hX.2.1 x
    obtain ⟨V, hV⟩ := (localExtensionProperties_of_isUnif h0 hX hs).ex
    exact (exists_isPlaceCycleAbove h0 hX hV).imp fun _ h => ⟨V, h⟩
  obtain ⟨E, _, _, _, _, _, ρ, e, -, D⟩ := exists_ellipticElementLatticeData ka hX.2.1 hk hP.1
  choose g₀ v₀ D using D
  have pe := fun x => @inv_mul_unitsToGeneralLinear_entry_eq_sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X _ (integralClosure_semilocal_isPrincipalIdealRing E hX.2.1 x).2.2 (integralClosure_semilocal_isPrincipalIdealRing E hX.2.1 x).1 hk (D x)
  have hZ : ∀ (x : P ka K) y, io X (UnitsToGeneralLinear ρ y) ∈ TwistedCentralizer₂ X δ := fun x y => ((((hC ka K X ℚ k hX hk δ).2 γ hP.1).2 hP).1 _).2
    ⟨_, (D x).ue ▸ (Commute.all e y).map _, rfl⟩
  have cm : ∀ (x : P ka K) y, Commute (io X γ).val (MatrixBaseChangeHom X (ρ y)) := fun x y =>
    (D x).ue ▸ ((Commute.all e.1 y).map ρ).map (MatrixBaseChangeHom X)
  refine ⟨fun x N Φ _ hΦ => ?_, ?_⟩
  · obtain ⟨t, V, H⟩ := HH x
    have fin := fun ι g => @finite_range_coset_of_boundedMatrixFamilies _ _ _ _ _ k _ _ ι _ H.H (finite_places_over₃ h0 hX x) g
    have bR : ∀ (ι : Type) (r : ι → E), (∀ i, IsIntegral x.1 (r i)) → (fun i => MatrixBaseChangeHom X (ρ (r i))) ∈ BoundedMatrixFamilies X x ι k := fun ι r h => by
      convert mul_mem (mul_mem (const_mem_boundedMatrixFamilies hX (io X (g₀ x)).val) (mem_boundedMatrixFamilies_iff.2 ⟨1, one_mem _, one_ne_zero, fun i W hW a b => by
        rw [map_one, one_mul]; exact (mem_iff_conj_mem_integralMatricesOverPlace (D x) H.hV _).1 (h i) W hW a b⟩)) (const_mem_boundedMatrixFamilies hX (io X (g₀ x))⁻¹.val) using 2 with i
      simp only [Pi.mul_apply, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
    refine ⟨⟨lo_zc_smul h0 hX hΦ, ?_⟩, fun c _ => ⟨fun z hz => Subgroup.subset_closure ⟨c.out, mem_level_zero_of_mem_level (N := N) ?_⟩, ?_⟩⟩
    · obtain ⟨T, hT⟩ := hΦ.2
      choose τ τ1 τ2 using fun c : {c // lo X x N δ Φ c ≠ 0} => hT _ c.2
      obtain ⟨s, s1, s2, s3⟩ := exists_common_denominator_boundedMatrixFamilies (x := x) fun j : T => const_mem_boundedMatrixFamilies (ι := Unit) hX j.1.val
      have b1 : (fun c : {c // lo X x N δ Φ c ≠ 0} => (c.1.out⁻¹ * δ * tg X c.1.out).val) ∈ BoundedMatrixFamilies X x _ k := by
        convert mul_mem (mem_boundedMatrixFamilies_iff.2 ⟨s, s1, s2, fun c => s3 ⟨_, τ1 c⟩ ()⟩ : (fun c => (τ c).val) ∈ _)
          (mem_boundedMatrixFamilies_of_it fun c => (mem_kb_zero_iff_it.1 (mem_level_zero_of_mem_level (τ2 c))).1) using 2 with c
        exact congrArg Units.val (mul_inv_cancel_left _ _).symm
      have b2 := (nm_tg_mem_boundedMatrixFamilies H b1 X.n).1
      simp only [← TwistedNorm₃.eq_1, norm_twistedConj_of_localExtension H.H, hP.2.2] at b2
      have b3 : (fun c : {c // lo X x N δ Φ c ≠ 0} => (c.1.out⁻¹ * 1 * tg X c.1.out).val) ∈ BoundedMatrixFamilies X x _ k := by
        convert mul_mem (conj_mem_boundedMatrixFamilies hX hk hP.1 (fun _ => hP.2.1.inv_right.units_val) (const_mem_boundedMatrixFamilies hX _) b2) b1 using 2 with c
        simp only [Pi.mul_apply, ← Units.val_mul]; congr 1; group
      obtain ⟨s, s1, s2, s3⟩ := exists_common_denominator_boundedMatrixFamilies fun j : Fin X.n => (nm_tg_mem_boundedMatrixFamilies H b3 j).1
      simp only [twistedNorm_twistedConj₂] at s3
      simp only [twistedNorm_one, mul_one] at s3
      choose g g1 g2 using fun c : {c // lo X x N δ Φ c ≠ 0} => exists_rational_points_of_lattice H.H c.1.out
      have b4 := mem_boundedMatrixFamilies_of_it g1
      have b5 : (fun c => ((io X (g c))⁻¹ * c.1.out).val) ∈ BoundedMatrixFamilies X x _ k := mem_boundedMatrixFamilies_iff.2 ⟨s, s1, s2, fun c => by
        have := g2 c (algebraMap K X.L s • c.1.out.val) fun a ha => by
          rw [← (Semiconj.iterate_right (f := fun g : G X k => algebraMap K X.L s • g.val) (ga := tg X) (gb := MatrixTwistHom X)
            (fun g => Matrix.ext fun i j => by simp [tg, -algebraMap_smul]) a) c.1.out, mul_smul_comm]
          exact s3 ⟨a, ha⟩ c
        rwa [mul_smul_comm] at this⟩
      have b6 : (fun c => ((io X (g c))⁻¹ * io X γ * io X (g c)).val) ∈ BoundedMatrixFamilies X x _ k := by
        convert mul_mem (mul_mem b5 b2) b4 using 2 with c
        simp only [Pi.mul_apply, ← Units.val_mul]; congr 1; group
      choose y r y1 y2 y3 using fun c => pe x (g c)
      have b7 : (fun c => ((io X (g c))⁻¹ * io X (UnitsToGeneralLinear ρ (y c) * g₀ x)).val) ∈ BoundedMatrixFamilies X x _ k := fun a l => by
        convert sum_mem (t := Finset.univ) fun j _ => conj_mem_boundedMatrixFamilies hX hk hP.1 (fun c => cm x (r c j l)) (bR _ (r · j l) fun c => y2 c j l) b6 a j using 2 with c
        rw [Finset.sum_apply]; exact y3 c a l
      have := fin _ (fun c => (io X (UnitsToGeneralLinear ρ (y c)))⁻¹ * c.1.out) (by
        convert mul_mem (mul_mem (const_mem_boundedMatrixFamilies hX (io X (g₀ x)).val) (mem_boundedMatrixFamilies_of_it y1)) b5 using 2 with c
        simp only [Pi.mul_apply, ← Units.val_mul, map_mul]; congr 1; group) (by
        convert mul_mem (mul_mem b4 b7) (const_mem_boundedMatrixFamilies hX (io X (g₀ x))⁻¹.val) using 2 with c
        simp only [Pi.mul_apply, ← Units.val_mul, map_mul]; congr 1; group) N
      exact ⟨this.toFinset, fun c hc => ⟨⟨_, hZ x (y ⟨c, hc⟩)⟩⁻¹, this.mem_toFinset.2 ⟨⟨c, hc⟩, MulAction.Quotient.coe_smul_out _ (io X (UnitsToGeneralLinear ρ (y ⟨c, hc⟩)))⁻¹ c⟩⟩⟩
    · rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq']
      exact ((MulAction.Quotient.coe_smul_out _ z.1 c).trans hz).symm
    · choose y y1 y2 y3 using fun z : TwistedCentralizerUnits X x δ => exists_integral_unit_of_mem_uc hC H.H hk hP (D x) z.2
      refine (fin _ (fun z => io X (UnitsToGeneralLinear ρ (y z)) * c.out) (mul_mem (bR _ _ y2) (const_mem_boundedMatrixFamilies hX _))
        (mul_mem (const_mem_boundedMatrixFamilies hX _) (bR _ _ y3)) N).subset ?_
      rintro _ ⟨z, rfl⟩
      exact ⟨z, by beta_reduce; rw [y1]; exact MulAction.Quotient.coe_smul_out _ z.1.1 c⟩
  obtain ⟨Q, hQ⟩ := conj_eq_sum_smul_pow_of_commute (ka := ka) hk hP.1
  obtain ⟨u, hu, _⟩ := hX.2.1.2.1
  obtain ⟨T, hT⟩ := exists_finset_span_integralClosure_of_regular E hX.2.1.1 hu
  have ae := (((eventually_mem_integralMatricesOverPlace h0 hX (MatrixBaseChangeHom X Q * δ.val)).and (eventually_mem_integralMatricesOverPlace h0 hX (MatrixBaseChangeHom X Q * δ⁻¹.val))).and (eventually_mem_integralMatricesOverPlace h0 hX (io X γ).val)).and
    (((Filter.eventually_all_finset T).2 fun b _ => eventually_mem_integralMatricesOverPlace h0 hX (MatrixBaseChangeHom X Q * MatrixBaseChangeHom X (ρ b))).and
      (Filter.eventually_cofinite.2 (finite_places_not_mem₅ hX.2.1 u)))
  refine ⟨(Filter.eventually_cofinite.1 ae).toFinset, fun x hx => ?_⟩
  rw [Set.Finite.mem_toFinset] at hx
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4, a5⟩ := not_not.1 hx
  obtain ⟨t, V, H⟩ := HH x
  have k1 : ∀ y (c : G X k), Commute (io X γ).val y → MatrixBaseChangeHom X Q * y ∈ IntegralMatricesOverPlace X x k → IsIntegralAbove₂ X x (c⁻¹ * io X γ * c) →
      c⁻¹.val * y * c.val ∈ IntegralMatricesOverPlace X x k := fun y c h1 h2 h3 => by
    rw [hQ X y c h1]
    exact sum_mem fun j _ W hW a b => mul_mem (h2 W hW _ _) (pow_mem (S := IntegralMatricesOverPlace X x k) h3 j.1 W hW a b)
  have k2 : ∀ c : G X k, IsIntegralAbove₂ X x (c⁻¹ * io X γ * c) → c⁻¹ * δ * c ∈ Kb X x 0 := fun c h => mem_kb_zero_iff_it.2 ⟨k1 _ c hP.2.1.units_val a1 h, by
    rw [show (c⁻¹ * δ * c)⁻¹ = c⁻¹ * δ⁻¹ * c by group]; exact k1 _ c hP.2.1.inv_right.units_val a2 h⟩
  have k3 : ∀ y, IsIntegral x.1 y → MatrixBaseChangeHom X Q * MatrixBaseChangeHom X (ρ y) ∈ IntegralMatricesOverPlace X x k := fun y h => by
    refine Submodule.span_induction (p := fun y _ => MatrixBaseChangeHom X Q * MatrixBaseChangeHom X (ρ y) ∈ IntegralMatricesOverPlace X x k) a4 (by simp)
      (fun _ _ _ _ h h' => by simpa only [map_add, mul_add] using add_mem h h') (fun o y _ h W hW a b => ?_) (hT x a5 y h)
    rw [← map_mul] at h
    rw [show o • y = o.1 • y from rfl, map_smul, ← map_mul, mul_smul_comm]
    exact (algebraMap_mem_place_over_iff hW).2 (mul_mem o.2 ((algebraMap_mem_place_over_iff hW).1 (h W hW a b)))
  have k4 : ∀ g, IsIntegralAbove₂ X x ((io X g)⁻¹ * io X γ * io X g) → ∃ y, (io X (UnitsToGeneralLinear ρ y * g₀ x))⁻¹ * io X g ∈ Kb X x 0 := fun g h => by
    obtain ⟨y, r, y1, y2, y3⟩ := pe x g
    refine ⟨y, mem_kb_zero_iff_it.2 ⟨y1, fun W hW a l => ?_⟩⟩
    rw [_root_.mul_inv_rev, inv_inv, y3]
    exact sum_mem fun j _ => k1 _ _ (cm x _) (k3 _ (y2 j l)) h W hW a j
  have k5 : IsIntegralAbove₂ X x (1⁻¹ * io X γ * 1) := by rw [inv_one, one_mul, mul_one]; exact a3
  refine ⟨fun c hc => ?_, funext fun c => ?_⟩
  · obtain ⟨y, y1, y2, y3⟩ := exists_integral_unit_of_mem_uc hC H.H hk hP (D x) hc
    have := fun y h => k1 _ 1 (cm x y) (k3 y h) k5
    simp only [inv_one, Units.val_one, one_mul, mul_one] at this
    exact y1 ▸ mem_kb_zero_iff_it.2 ⟨this _ y2, this _ y3⟩
  by_cases h : c ∈ orbit (TwistedCentralizer₂ X δ) ((1 : G X k) : G X k ⧸ Kb X x 0)
  · rw [Set.indicator_of_mem h]
    obtain ⟨z, rfl⟩ := h
    exact (lo_zc_smul h0 hX isBiinvariantCompactSupport_unit_function z _).trans ((localOrbit_eq_apply_twistedConj h0 hX isBiinvariantCompactSupport_unit_function 1).trans (if_pos (by rw [map_one]; exact k2 1 k5)))
  rw [Set.indicator_of_notMem h]
  refine if_neg fun hc => h ?_
  have h1 := conj_io_mem_kb_zero_of_twisted_conj H hP hc
  obtain ⟨g, hg⟩ := (hB ka K X ℚ k hX hk x 0 le_rfl).2.2.1 c.out (by
    convert mul_mem (inv_mem (k2 _ (mem_kb_zero_iff_it.1 h1).1)) hc using 1; group)
  obtain ⟨y, hy⟩ := k4 g (mem_kb_zero_iff_it.1 (by convert mul_mem (mul_mem hg h1) (inv_mem hg) using 1; group)).1
  obtain ⟨z, hz⟩ := k4 1 (by rw [map_one]; exact k5)
  refine ⟨⟨_, hZ x (y * z⁻¹)⟩, (QuotientGroup.eq.2 ?_ : ((io X (UnitsToGeneralLinear ρ (y * z⁻¹)) * 1 : G X k) : G X k ⧸ Kb X x 0) = c.out).trans (QuotientGroup.out_eq' c)⟩
  convert mul_mem (mul_mem (inv_mem hz) hy) hg using 1
  simp only [map_mul, map_inv, map_one]; group
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
