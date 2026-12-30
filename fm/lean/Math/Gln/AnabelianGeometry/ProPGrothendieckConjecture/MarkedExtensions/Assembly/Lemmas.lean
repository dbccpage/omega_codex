import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.ConstantFieldCardinality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Part06

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.L
open Classical PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear HE HR FunctionFieldLanglands ProductFormulaTraceTheory.KroneckerEigenvalues ProductFormulaTraceTheory.MultisetOfRthRoots LocalFactorRoots Module
theorem count_eq_of_psm_eq {l : ℕ} [Fact l.Prime] {X Y : Multiset (PadicAlgCl l)} (h : ∀ n, 1 ≤ n → psm X n = psm Y n) {a} (z : a ≠ 0) : X.count a = Y.count a := by
  have k : ∀ (X : Multiset (PadicAlgCl l)) n, 1 ≤ n → psm (X.filter (· ≠ 0)) n = psm X n := fun X n u => by
    induction X using Multiset.induction_on with
    | empty => rfl
    | cons b X ih => by_cases c : b = 0 <;> simp_all [psm, Nat.ne_of_gt u]
  simpa [z] using congrArg (Multiset.count a) ((localSystem_roots_holds _ _ _ (by simp) (by simp)).2 1 fun n u => (k X n u).trans ((h n u).trans (k Y n u).symm))
theorem weightsOnCurve_of (lc : LC) (k0 : K0) (w2 : W2) (tf : ProductFormulaTraceTheory.LFunctionRationality) (tm : ProductFormulaTraceTheory.TM) (e1 : ProductFormulaTraceTheory.E1) : B.WeightsOnCurveExactConstants := by
  rintro l _ ka K _ _ _ _ S io d σ L _ ρ hl fg td ac fS ct fL mL un rfl hρ
  have := Fintype.ofFinite ka
  obtain ⟨p, _, r, hp, hr⟩ := FiniteField.card' ka
  replace hr := Nat.card_eq_fintype_card.trans hr
  generalize (r : ℕ) = r at hr
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (td ▸ one_ne_zero : Algebra.trdeg ka K ≠ 0)).transcendental
  have hK : B.IsFunField ka K := ⟨fg, ⟨t, ht, have := finiteDimensional_adjoin_of_trdeg_eq_one fg td ht; .of_finite _ _⟩, fun a h => IntermediateField.mem_bot.1 (ac.le (mem_algebraicClosure_iff.2 h))⟩
  have hB : ProductFormulaTraceTheory.IsFunctionFieldCharPrimeToEll l p ka K := ⟨hp, fun e => hl (e ▸ CharP.cast_eq_zero ka p), ‹_›, ‹_›, hK⟩
  have : CharP (Cl K) p := charP_of_injective_ringHom ((algebraMap K (Cl K)).comp (algebraMap ka K)).injective p
  obtain ⟨sq, hq⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card ka : PadicAlgCl l) two_pos
  let s : Gal K l d := ⟨σ.toHomUnits, ct, L, fL, mL⟩
  have ur : ∀ V : P ka K, V.1 ∉ S → s.Unr V := fun V h u e g i => Units.ext (un g ⟨u, ProductFormulaTraceTheory.RankOneTwistsMain.nt (e ▸ V.2.2), show below u ∉ S from e ▸ h, by simpa using i.2⟩)
  have fr : (s.Ram ka).Finite := fS.subset (by rintro _ ⟨V, rfl, h⟩; exact not_not.1 (mt (ur V) h))
  obtain ⟨⟨τ, hτ⟩, -, k3⟩ := k0 ka K l sq d hK hl hq s
  replace hτ : ∀ g, (τ.ρ g).val = (σ g⁻¹).transpose := hτ
  refine ⟨?_, fun ⟨i1, m, m0, i2⟩ x q q1 fb => ?_⟩
  · rintro rfl x hx
    obtain ⟨N, e, u, la, a, b⟩ := k3 fr
    have c : ∀ {n} (M : Matrix (Fin n) (Fin n) (PadicAlgCl l)), IsOfFinOrder M.det ↔ IsOfFinOrder (M.charpoly.coeff 0) := fun M => by
      rw [Matrix.det_eq_sign_charpoly_coeff, ← (isOfFinOrder_pow (n := 2)).trans (or_iff_left two_ne_zero), mul_pow, pow_right_comm, neg_one_sq, one_pow, one_mul,
        isOfFinOrder_pow, or_iff_left two_ne_zero]
    have := b x⁻¹ 0 fun y h => by simpa using (mem_fixingSubgroup_iff _).1 (inv_mem hx) y h
    simp only [inv_inv, pow_zero, one_smul] at this
    have : IsOfFinOrder (σ x).det := (c _).2 (by
      erw [this, Polynomial.coeff_zero_prod]
      exact (CommMonoid.torsion _).prod_mem fun i _ => (c _).1 (isOfFinOrder_iff_pow_eq_one.2 ((isOfFinOrder_iff_pow_eq_one.1 (a i).1.2.2.2).imp fun m h =>
        ⟨h.1, by simpa using congrArg Units.val (DFunLike.congr_fun h.2 x)⟩)))
    convert (Matrix.scalar (Fin 1)).toMonoidHom.isOfFinOrder this
    ext i k; simp [Subsingleton.elim i 0, Subsingleton.elim k 0]
  rcases d.eq_zero_or_pos with rfl | d0
  · exact ⟨fun α e => (e (Subsingleton.elim _ _)).elim, fun _ _ _ _ _ _ _ => .inl ⟨0, fun _ _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨l1, ⟨_, -, l2⟩, -⟩ := (lc ka K l sq d hK hl hq).2.2.2.2 s ⟨d0, fr, Submodule.map_injective_of_injective Matrix.toLin'.injective (by
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp, ← i1, funext hρ]; rfl),
    isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, MonoidHom.ext fun g => Units.ext (by simpa [hρ, s] using i2 g)⟩⟩
  choose! A a1 a2 using fun (V : P ka K) (h : V.1 ∉ S) => show ∃ a, τ.HasFrobeniusRootsAt V a ∧ ∀ b ∈ a, ‖io b‖ = 1 by
    obtain ⟨a, u⟩ := (l1 V (ur V h)).exists
    refine ⟨a.map (·⁻¹), ⟨fun t e g i => Units.ext (by rw [hτ, show σ g⁻¹ = (s.ρ g⁻¹).val from rfl, map_inv, u.1 t e g i]; simp), fun t e g i => ?_⟩, fun b hb => ?_⟩
    · rw [hτ, Matrix.charpoly_transpose, show σ g⁻¹⁻¹ = (s.ρ g⁻¹⁻¹).val from rfl, map_inv, Matrix.coe_units_inv, TopologicallyUnipotent.roots_inv _ (Units.isUnit _), u.2 t e g i]
    · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
      simp [((l2 V a u).2 c hc).1 io]
  obtain ⟨⟨n, rfl⟩, xk, -⟩ := (B.kf_holds ka K (Cl K) S _ fg td fS rfl).2.2 x q q1 fb
  rw [ringChar.eq ka p] at *
  have n0 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at q1)
  obtain ⟨u, u0, u1, u2⟩ := fb
  obtain ⟨V, hV⟩ := ProductFormulaTraceTheory.FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) u0
  have vS : V.1 ∉ S := hV ▸ u1
  obtain ⟨b, hb⟩ := p0 l p ka K hB r hr
  obtain ⟨-, b1, b2⟩ := (hb V).2 u hV.symm
  obtain ⟨-, f1, -, -, f2, -⟩ := (e1 l p ka K hB ⊤ isOpen_univ).2 u u0
  obtain ⟨⟨j, hj⟩, f2⟩ := f2 x trivial n ⟨n0, B.apply_mem_iff_of_valuation_sub_pow_lt_one (by omega) u2, u2⟩
  have pu : ∀ α, (ρ x).HasEigenvalue α → ‖io α‖ = 1 := fun α e => by
    have : σ (x * _) = 1 := congrArg Units.val (ur V vS u hV.symm _ f2)
    rw [← inv_mul_cancel_right x (ProductFormulaTraceTheory.fr p ⊤ u ^ (n / ProductFormulaTraceTheory.dg p ⊤ u)), map_mul, hρ, this, Matrix.toLin'_one, ← End.one_eq_id, one_mul, map_pow, End.hasEigenvalue_iff_mem_spectrum,
      spectrum.map_pow_of_pos _ (Nat.div_pos (Nat.le_of_dvd n0 ⟨j, hj⟩) f1.1)] at e
    obtain ⟨β, e, rfl⟩ := e
    rw [map_pow, norm_pow, a2 V vS β, one_pow]
    rw [← (a1 V vS).2 u hV.symm _ ((b2 _).2 (b1 ▸ f1)), hτ, inv_inv, Matrix.charpoly_transpose, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Matrix.spectrum_toLin', ← hρ]
    exact e
  refine ⟨pu, fun z μ v z1 z2 z3 z4 => or_iff_not_imp_left.2 fun nz => ?_⟩
  by_cases μ0 : μ = 0
  · exact .inl (by simp [μ0])
  let T : Finset (P ka K) := insert V (fS.preimage Subtype.val_injective.injOn).toFinset
  have mT : ∀ y ∉ T, y.1 ∉ S := fun y h c => h (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 c))
  have fZ : (B2.sS T).Finite := T.finite_toSet.image _
  have nZ : ∃ W ∈ B2.sS T, W ≠ ⊤ := ⟨_, mS.2 (Finset.mem_insert_self _ _), V.2.2⟩
  have R := rc_top_of_unr_outside (S := T) fun y h => (a1 y (mT y h)).1
  obtain ⟨⟨Y, Y', c1, c2, -⟩, -⟩ := w2 ka K l sq d hK hl hq τ T A io ⟨Finset.insert_nonempty _ _, fun y h => ⟨a1 y (mT y h), a2 y (mT y h)⟩⟩
  obtain ⟨E, E', g1, g2, g3⟩ := core (A := A) tf hB hr fZ nZ R fun y h => (iv_and_eq_charpoly_roots_of_rt hB (a1 y (mT y (mt mS.2 h)))).2
  obtain ⟨_, t1⟩ := tm l p ka K hB ⊤ _ d _ isOpen_univ fZ nZ R
  have du : ∀ g, ProductFormulaTraceTheory.du (fun g => (τ.ρ g).val) g = σ g := fun g => (congrArg Matrix.transpose (hτ g⁻¹)).trans (by simp)
  have ks := B.exists_pow_prime_pow_eq_iff_zero_or_isOfFinOrder (Ω := Cl K) hp
  have hG := fun g => mem_fixingSubgroup_iff (HE.GK K) (s := {y : Cl K | IsOfFinOrder y}) (m := g)
  generalize fixingSubgroup (HE.GK K) {y : Cl K | IsOfFinOrder y} = G at *
  have bp : barPart p ⊤ = (G : Set (HE.GK K)) := Set.ext fun g => ⟨fun h => (hG g).2 fun y c => h.2 y ((ks y).2 (.inr c)), fun h => ⟨trivial, fun y c =>
    ((ks y).1 c).elim (by rintro rfl; simp) ((hG g).1 h y)⟩⟩
  have cj : ∀ (x g : HE.GK K), g ∈ G → x⁻¹ * g * x ∈ G := fun x g h => (hG _).2 fun y c => by
    rw [mul_smul, mul_smul, (hG g).1 h (x • y) (x.toRingEquiv.toMonoidHom.isOfFinOrder c), inv_smul_smul]
  have cx : ∀ g, x⁻¹ * g * x ∈ G ↔ g ∈ G := fun g => ⟨fun h => by simpa [mul_assoc] using cj x⁻¹ _ h, cj x g⟩
  choose! F t2 t3 using fun i (h : 1 ≤ i) => t1 (x ^ i) trivial (n * i) r (Nat.mul_pos n0 h) (fun y c => by
    clear h
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, ((ks y).1 c).elim (by rintro rfl; simp [hp.ne_zero]) (xk y), ← pow_mul, ← pow_add, Nat.mul_succ, add_comm])
    ((B.card_fixed_constants_eq_card hp ac).trans hr)
  simp only [du] at t2 t3
  have t4 : ∀ i w g, ((F 1 ^ i) w).1 g = (σ (x ^ i)).mulVec (w.1 ((x ^ i)⁻¹ * g * x ^ i)) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => exact fun w g => by rw [pow_succ', End.mul_apply, t2 1 le_rfl, ih]; simp [pow_succ', mul_assoc]
  have mk : ∀ w : HE.GK K → Fin d → PadicAlgCl l, ContinuousOn w G → (∀ y, IsFrobeniusOffSet S y 1 → w y = 0) → (∀ y ∈ G, ∀ y' ∈ G, w (y * y') = w y + ρ y (w y')) →
      (G : Set (HE.GK K)).indicator w ∈ ProductFormulaTraceTheory.GeometricCocycles₂ p ⊤ (B2.sS T) fun g => (τ.ρ g).val := fun w w1 w2 w3 => Submodule.subset_span (by
    rw [Set.mem_ofPred_eq, bp]
    refine ⟨w1.congr fun g h => Set.indicator_of_mem h w, fun g h => Set.indicator_of_notMem h w, fun g ⟨t, a, c⟩ => Set.indicator_apply_eq_zero.2 fun _ => w2 g ⟨t, a.1, fun e => ?_, by simpa using c.2⟩,
      fun g a h c => by rw [Set.indicator_of_mem a, Set.indicator_of_mem c, Set.indicator_of_mem (mul_mem a c), w3 g a h c, du, hρ]; rfl⟩
    obtain ⟨y, hy⟩ := ProductFormulaTraceTheory.FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) a.1
    exact mT y (fun k => a.2 ⟨y, k, hy⟩) (hy ▸ e))
  let c : (Fin d → PadicAlgCl l) →ₗ[PadicAlgCl l] ProductFormulaTraceTheory.GeometricCocycles₂ p ⊤ (B2.sS T) fun g => (τ.ρ g).val := (LinearMap.pi fun g => if g ∈ G then ρ g - 1 else 0).codRestrict _ fun u => by
    convert mk (fun g => ρ g u - u) (Continuous.continuousOn (by simp only [hρ, Matrix.toLin'_apply]; fun_prop)) (fun y h => by simp [hρ, un y h]) fun y _ y' _ => by simp
    funext g; by_cases h : g ∈ G <;> simp [h]
  have hc : ∀ u g, (c u).1 g = if g ∈ G then ρ g u - u else 0 := fun u g => by by_cases h : g ∈ G <;> simp [c, h]
  have sx : ∀ w, (σ (x ^ 1)).mulVec w = ρ x w := fun w => by rw [pow_one, hρ]; rfl
  refine (B.exists_eigenvector_or_rootMultiplicity_lt (ρ x) (F 1) c (z := ⟨_, mk z (continuousOn_pi.2 fun i => z1 (.proj i)) z2 z3⟩) (μ := μ) (v := v) (fun u => Subtype.ext (funext fun g => ?_)) (Subtype.ext (funext fun g => ?_))
    fun u e => nz ⟨u, fun y h => by simpa [hc, h] using (congrFun (congrArg Subtype.val e) y).symm⟩).symm.imp (fun h => ?_) fun ⟨u, a, b, e⟩ =>
      ⟨u, a, fun y h => by simpa [hc, h, sub_eq_zero] using congrFun (congrArg Subtype.val b) y, e⟩
  · rw [t2 1 le_rfl, sx, pow_one, hc, hc]
    by_cases h : g ∈ G
    · rw [if_pos h, if_pos ((cx g).2 h), map_sub, ← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul]; simp [mul_assoc]
    · simp [h, cx]
  · rw [t2 1 le_rfl, sx, pow_one]
    by_cases h : g ∈ G <;> simp [h, cx, hc, z4]
  have r0 := r1 hB hr
  have q0 : (p : PadicAlgCl l) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  rw [b1, mul_assoc] at hj
  generalize V.deg * j = j at hj
  have := count_eq_of_psm_eq (X := (σ x).charpoly.roots.map ((p : PadicAlgCl l) ^ n * ·) + Y.map (· ^ j)) (Y := (F 1).charpoly.roots.map ((p : PadicAlgCl l) ^ n * ·) + Y'.map (· ^ j)) (fun i h => by
    have j0 : 1 ≤ j * i := Nat.mul_pos (Nat.pos_of_mul_pos_left (hj ▸ n0 :)) h
    have e := (g2.2 _ (Nat.mul_pos n0 h)).symm.trans (t3 i h)
    rw [powerSum_rootMultiset r0 g1, powerSum_rootMultiset r0 g3.1, pow_mul, show n * i = r * (j * i) by rw [hj, mul_assoc], if_pos (dvd_mul_right _ _), if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ r0, ← mul_sub, ← g3.2 _ j0,
      c1.2 _ j0, mul_assoc, mul_right_inj' (Nat.cast_ne_zero.2 (Nat.ne_of_gt r0)), show F i = F 1 ^ i from LinearMap.ext fun w => Subtype.ext (funext fun g => (t2 i h w g).trans (t4 i w g).symm),
      LinearMap.trace_eq_matrix_trace _ (finBasis _ _), ← LinearMap.toMatrix_pow, map_pow, ← TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ _ h, ← TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ _ h, LinearMap.charpoly_toMatrix] at e
    have k : ∀ B : Multiset (PadicAlgCl l), psm (B.map (· ^ j)) i = psm B (j * i) := fun B => by simp [psm, pow_mul]
    rw [psm_add_eq, psm_add_eq, psm_map_mul₂, psm_map_mul₂, k, k]
    linear_combination -e) (mul_ne_zero q0 μ0)
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_map_eq_count' _ _ (mul_right_injective₀ q0), Multiset.count_map_eq_count' _ _ (mul_right_injective₀ q0), Polynomial.count_roots,
    Polynomial.count_roots] at this
  rw [hρ, Matrix.charpoly_toLin'] at h
  obtain ⟨β, m, e⟩ := Multiset.mem_map.1 ((@Multiset.count_pos _ (_) _ _).1 (Nat.pos_of_lt_add_right (h.trans_le (le_self_add.trans_eq this.symm))))
  have := pow_le_pow_left₀ (sq_nonneg _) (c2 β m) j
  rw [pow_right_comm, ← norm_pow, ← map_pow, e, hr, ← Nat.cast_pow, ← Nat.cast_pow, ← pow_mul, ← hj, map_mul, map_natCast, norm_mul, Complex.norm_natCast] at this
  have : (1 : ℝ) < (p ^ n : ℕ) := Nat.one_lt_cast.2 q1
  nlinarith
end ProPGrothendieck.MarkedExtensions₂.L
