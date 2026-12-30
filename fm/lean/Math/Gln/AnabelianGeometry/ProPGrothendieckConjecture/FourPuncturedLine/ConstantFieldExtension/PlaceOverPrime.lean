import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.AlgebraicPointsStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.KummerRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.PointInLayer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Tower.ValuationRingLocalisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.CoverExtension

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.Z
open IntermediateField Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Polynomial ProPGrothendieck.FourPuncturedLine.G ProPGrothendieck.SurfaceActionWeightCriterion
theorem exists_lift_aut_fixing_transcendental {k K F : Type} [Field k] [CharZero k] [Field K] [Field F] [Algebra k K] [Algebra k F] [Algebra K F] [IsScalarTower k K F] [IsGalois k K] [IsAlgClosed F] {u : F}
    [Algebra.IsAlgebraic k⟮u⟯ F] (t : Transcendental k u) (σ : K ≃ₐ[k] K) : ∃ s : F ≃ₐ[k⟮u⟯] F, ∀ z, s (algebraMap K F z) = algebraMap K F (σ z) := by
  have := isGalois_of_isAlgClosed_of_charZero k⟮u⟯
  let f := IsScalarTower.toAlgHom k K F
  let e : K ≃ₐ[k] f.fieldRange := AlgEquiv.ofInjectiveField f
  have : IsGalois k f.fieldRange := IsGalois.of_algEquiv e
  obtain ⟨s, hs⟩ := FinitelyGeneratedFields.gh_surj f.fieldRange k⟮u⟯ (algebraicClosure_adjoin_transcendental_eq_bot t) (e.autCongr σ)
  refine ⟨s, fun z => ?_⟩
  have := restrictRestrictAlgEquivMapHom_apply _ k⟮u⟯ s (e z)
  rw [hs] at this
  refine this.symm.trans ?_
  show (e (σ (e.symm (e z)))).1 = _
  rw [e.symm_apply_apply]; rfl
section
variable {p : ℕ} [hp : Fact p.Prime] {K F : Type} [Field K] [Field F] [Algebra ℚ F] {u : F}
omit [Algebra ℚ F] in
theorem cu_eq_sub_cusp_value {k : Type} [Field k] [Algebra k F] (u : F) (x : k) {i : Fin 4} (h : i ≠ 2) : cu u (algebraMap k F x) i = u - algebraMap k F (![0, 1, 0, x] i) := by
  fin_cases i <;> simp [cu] at h ⊢
theorem isLocallyConstant_geometric_apply [Algebra.IsAlgebraic ℚ⟮u⟯ F] (z : F) : IsLocallyConstant fun s : Ge ℚ⟮u⟯ => s.1 z := (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
  Filter.Eventually.mono ((((isOpen_stabilizer_algEquiv ℚ⟮u⟯ z).preimage (f := fun t : Ge ℚ⟮u⟯ => s.1⁻¹ * t.1) (by fun_prop))).mem_nhds (by simp)) fun t h => (s.1.symm_apply_eq.1 h :)
variable [IsAlgClosed F] [Algebra.IsAlgebraic ℚ⟮u⟯ F]
theorem nu_fixes_root_of_unit {C} {s : Ge ℚ⟮u⟯} (h : s ∈ MaxProPUnramifiedKernel _ C p) {w : F} (z : ℚ⟮u⟯) (a : w ^ p = z) (o : ∀ V, IsPlaceTrivialOnConstants ℚ V → V.comap (algebraMap ℚ⟮u⟯ F) ∉ C → V.valuation z = 1) : s.1 w = w := by
  have := compactSpace_Ge ℚ⟮u⟯
  let H := (MulAction.stabilizer (F ≃ₐ[ℚ⟮u⟯] F) w).comap (Ge ℚ⟮u⟯).subtype
  have ho : IsOpen (H : Set (Ge ℚ⟮u⟯)) := (isOpen_stabilizer_algEquiv _ w).preimage continuous_subtype_val
  have := H.quotient_finite_of_isOpen ho
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  refine H.normalCore_le (Subgroup.mem_sInf.1 h _ ⟨inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen ho)),
    IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun x => ⟨1, ?_⟩), fun V v n s i g => ?_⟩)
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    intro g
    rw [← conj_pow]
    exact pow_fix_root_of_fix_rootsOfUnity (NeZero.ne _) (geometric_fix_rootsOfUnity (Subtype.prop _) 1) (by rw [pow_one, a]; exact AlgEquiv.commutes _ z)
  · refine g.1.eq_symm_apply.1 ?_
    have b : g.1.symm w ^ p = z := by rw [← map_pow, a]; exact g.1.symm.commutes z
    exact inertia_fixes_root_of_unit₄ (y := g.1.symm w) hp.out.ne_zero v i (by rw [b]; exact s.1.commutes z) (b ▸ o V v n)
variable [CharZero K] [IsAlgClosure ℚ K] [Algebra K F] [IsScalarTower ℚ K F]
omit [IsAlgClosed F] [Algebra.IsAlgebraic ℚ⟮u⟯ F] in
theorem mem_ge_iff_fixes_constants {s : F ≃ₐ[ℚ⟮u⟯] F} : s ∈ Ge ℚ⟮u⟯ ↔ ∀ a, s (algebraMap K F a) = algebraMap K F a := by
  have := IsAlgClosure.isAlgClosed ℚ (K := K)
  refine (mem_Ge_iff_fixes_algebraic _ _).trans ⟨fun h a => h _ (Algebra.IsAlgebraic.isAlgebraic a).algebraMap, fun h x a => ?_⟩
  obtain ⟨y, rfl⟩ := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible (a.tower_top K).isIntegral))
  exact h y
omit [IsAlgClosed F] [Algebra.IsAlgebraic ℚ⟮u⟯ F] [IsAlgClosure ℚ K] in
theorem adjoin_simple_le_restrictScalars_adjoin : ℚ⟮u⟯ ≤ K⟮u⟯.restrictScalars ℚ := adjoin_simple_le_iff.2 (mem_adjoin_simple_self K _)
omit [IsAlgClosed F] [IsAlgClosure ℚ K] in
theorem isAlgebraic_over_adjoin_constants : Algebra.IsAlgebraic K⟮u⟯ F := ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ⟮u⟯) x).tower_top_of_subalgebra_le adjoin_simple_le_restrictScalars_adjoin⟩
variable (t : Transcendental ℚ u)
include t
omit [IsAlgClosed F] [Algebra.IsAlgebraic ℚ⟮u⟯ F] in
theorem transcendental_over_constants : Transcendental K u := fun a => t (a.restrictScalars ℚ)
theorem exists_inertia_lift_gauss_point (O : ValuationSubring K) (σ : K ≃ₐ[ℚ] K) (i : ∀ x ∈ O, O.valuation (σ x - x) < 1) : ∃ (R : ValuationSubring F) (s : F ≃ₐ[ℚ⟮u⟯] F),
    LiesOverGaussPoint O u R ∧ (∀ z, s (algebraMap K F z) = algebraMap K F (σ z)) ∧ ∀ x ∈ R, R.valuation (s x - x) < 1 := by
  obtain ⟨s, sc⟩ := exists_lift_aut_fixing_transcendental t σ
  have := isAlgebraic_over_adjoin_constants (K := K) (u := u)
  obtain ⟨V, h, e, j, r⟩ := FinitelyGeneratedFields.GaussPlace.gi (transcendental_over_constants t) O σ.toRingEquiv i s.toRingEquiv sc (algEquiv_apply_adjoin_gen s)
  refine ⟨V, .ofRingEquiv (f := h.toRingEquiv.trans s.toRingEquiv) fun x => (congrArg s (h.commutes ⟨x, adjoin_simple_le_restrictScalars_adjoin x.2⟩)).trans (s.commutes x), ⟨SetLike.ext_iff.1 e, fun a m => ?_⟩,
    fun z => (congrArg s (h.commutes (algebraMap _ _ z))).trans (sc z), j⟩
  have c1 : ∀ i, (1 : K[X]).coeff i ∈ O := fun i => by rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]
  have c2 : ∀ i, (X - C a).coeff i ∈ O := fun i => by
    rw [coeff_sub, coeff_X, coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs
    exacts [one_mem _, zero_mem _, m, zero_mem _]
  refine ((V.valuation_le_one_iff _).2 (by simpa using r _ _ c2 c1 monic_one)).eq_of_not_lt fun l => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V _).1 l).elim
    (fun z => transcendental_over_constants (K := K) t (sub_eq_zero.1 z ▸ isAlgebraic_algebraMap a)) (· (by simpa using r _ _ c1 c2 (monic_X_sub_C a)))
variable {P : Type} [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 P) (φ : Ge ℚ⟮u⟯ →* P) (φc : Continuous φ) {O : ValuationSubring K} {R : ValuationSubring F} (g : LiesOverGaussPoint O u R)
include S φc g
theorem map_inertia_gauss_point_eq_one (v : O.valuation p = 1) (c : Ge ℚ⟮u⟯) (i : ∀ x ∈ R, R.valuation (c.1 x - x) < 1) : φ c = 1 := by
  have := IsAlgClosure.isAlgClosed ℚ (K := K)
  have := isGalois_of_isAlgClosed_of_charZero ℚ⟮u⟯
  have := compactSpace_Ge ℚ⟮u⟯
  have := isAlgebraic_over_adjoin_constants (K := K) (u := u)
  by_contra n
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := φ c)) fun z => n (Eq.symm z)
  obtain ⟨e, he⟩ := S.pro U.toOpenSubgroup
  have := U.isNormal'
  let Z : ClosedSubgroup (F ≃ₐ[ℚ⟮u⟯] F) := ⟨(U.toSubgroup.comap φ).map (Ge ℚ⟮u⟯).subtype, ((U.isClosed.preimage φc).isCompact.image continuous_subtype_val).isClosed⟩
  obtain ⟨d, m, r⟩ : c.1 ∈ Z.1 := by
    rw [← InfiniteGalois.fixingSubgroup_fixedField Z]
    intro w
    refine MarkedExtensions₂.M.eq_of_tame_inertia_pow_apply_eq R c.1.toRingEquiv (mem_ge_iff_fixes_constants.1 c.2) i (fun y => ((MarkedExtensions₂.M.gaussPoints_holds K _ u (transcendental_over_constants t) O).2 R g).2.2 y (Algebra.IsAlgebraic.isAlgebraic _)) (n := p ^ e) ?_ ?_
    · rw [Nat.cast_pow, map_pow, ← map_natCast (algebraMap K F), (valuation_map_eq_one_iff g.1 _).2 v, one_pow]
    have := w.2 ⟨(c ^ p ^ e).1, c ^ p ^ e, show φ (c ^ p ^ e) ∈ U.toSubgroup from by rw [map_pow, ← he]; exact U.toSubgroup.pow_index_mem _, rfl⟩
    refine Eq.trans ?_ this
    exact congrArg (fun a : RingAut F => a w.1) (map_pow (MulSemiringAction.toRingAut (F ≃ₐ[ℚ⟮u⟯] F) F) c.1 (p ^ e)).symm
  obtain rfl : d = c := Subtype.ext r
  exact hU m rfl
theorem gauss_point_decomposition_surjective (φs : Function.Surjective φ) {x ζ : K} (xo : x ∈ O) (v2 : O.valuation x = 1) (v3 : O.valuation (1 - x) = 1) (hζ : IsPrimitiveRoot ζ p) (y : Fin 4 → F)
    (hy : ∀ i, y i ^ p = cu u (algebraMap K F x) i) (hk : ∀ s, φ s = 1 → ∀ i ≠ 2, s.1 (y i) = y i)
    (hg : ∀ l ≠ 2, ∃ γ q, φ γ = q * S.c l (ofAdd 1) * q⁻¹ ∧ γ.1 (y l) = algebraMap K F ζ * y l ∧ ∀ i ≠ 2, i ≠ l → γ.1 (y i) = y i) (d : P) : ∃ s, SurfaceActionWeightCriterion.PreservesValuationSubring₃ s.1 R ∧ φ s = d := by
  classical
  have := IsAlgClosure.isAlgClosed ℚ (K := K)
  have := compactSpace_Ge ℚ⟮u⟯
  have := isAlgebraic_over_adjoin_constants (K := K) (u := u)
  have := isGalois_of_isAlgClosed_of_charZero K⟮u⟯
  have cl : ∀ H : Subgroup (Ge ℚ⟮u⟯), IsClosed (H : Set (Ge ℚ⟮u⟯)) → (∀ l : P →* Multiplicative (ZMod p), IsLocallyConstant l → (∀ x ∈ H, l (φ x) = 1) → l = 1) → ∀ d, d ∈ H.map φ := fun H c h d =>
    (c.isCompact.image φc).isClosed.closure_subset ((finite_quotients_auxiliary_lemma_holds p P S.pro (H.map φ)).1 (fun l a b => h l a fun x m => b _ ⟨x, m, rfl⟩) d)
  let D : Subgroup (Ge ℚ⟮u⟯) :=
    { carrier := {d | SurfaceActionWeightCriterion.PreservesValuationSubring₃ d.1 R}
      one_mem' := fun z => Iff.rfl
      mul_mem' := fun a b z => (a _).trans (b z)
      inv_mem' := fun {c} a z => (a _).symm.trans (iff_of_eq (congrArg (· ∈ R) (c.1.apply_symm_apply z))) }
  refine cl D ?_ (fun l a hl => g0_gen S l a fun i i2 => by_contra fun n => n ?_) d
  · have : (D : Set (Ge ℚ⟮u⟯)) = ⋂ z, (fun d => d.1 z) ⁻¹' {y | y ∈ R ↔ z ∈ R} := by ext; rw [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_iInter fun z => ⟨isLocallyConstant_geometric_apply z _ᶜ⟩
  let b : Fin 4 → O := ![0, 1, 0, ⟨x, xo⟩]
  let e : Fin 4 → ℕ := fun j => (l (S.c j (ofAdd 1))).toAdd.val
  let w := ∏ j ∈ Finset.univ.erase 2, y j ^ e j
  have hw : w ^ p = ∏ j ∈ Finset.univ.erase 2, (u - algebraMap K _ (b j)) ^ e j := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j m => ?_
    rw [pow_right_comm, hy j]
    fin_cases j <;> simp [cu, b] at m ⊢
  have w0 : w ≠ 0 := fun z => by
    rw [z, zero_pow hp.out.ne_zero] at hw
    exact Finset.prod_ne_zero_iff.2 (fun j _ => pow_ne_zero _ fun z => by simpa [z] using g.2 _ (b j).2) hw.symm
  let χ : Ge ℚ⟮u⟯ →* K := (AddChar.zmodChar p hζ.pow_eq_one).toMonoidHom.comp (l.comp φ)
  let H : Subgroup (Ge ℚ⟮u⟯) :=
    { carrier := {q | q.1 w = algebraMap K _ (χ q) * w}
      one_mem' := by simp
      mul_mem' := fun {a b} (c : _ = _) (d : _ = _) => show a.1 (b.1 w) = _ by rw [d, map_mul, mem_ge_iff_fixes_constants.1 a.2, c, map_mul, map_mul]; ring
      inv_mem' := fun {a} (c : _ = _) => a.1.symm_apply_eq.2 (by
        rw [map_mul a.1, mem_ge_iff_fixes_constants.1 a.2, c, ← mul_assoc, ← map_mul, ← map_mul]; simp) }
  have hH := cl H ⟨((isLocallyConstant_geometric_apply w).prodMk (a.comp_continuous φc)) {z | z.1 = algebraMap K _ (AddChar.zmodChar p hζ.pow_eq_one z.2.toAdd) * w}ᶜ⟩ fun m c h => g0_gen S m c fun j j2 => by
    obtain ⟨γ, q, g1, g2, g3⟩ := hg j j2
    have k : ∀ m : P →* Multiplicative (ZMod p), m (φ γ) = m (S.c j (ofAdd 1)) := fun m => by simp [g1]
    rw [← k]
    refine h _ ?_
    show _ = algebraMap K _ (ζ ^ (l (φ γ)).toAdd.val) * w
    have m : j ∈ Finset.univ.erase 2 := by simp [j2]
    simp only [w]
    rw [k, ← Finset.mul_prod_erase _ _ m, map_mul, map_pow, g2, mul_pow, map_pow, mul_assoc, map_prod]
    congr 2
    refine Finset.prod_congr rfl fun r o => ?_
    rw [map_pow, g3 r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase o)) (Finset.ne_of_mem_erase o)]
  replace hH : ∀ s, s ∈ H := fun s => by
    obtain ⟨r, m, k⟩ := hH (φ s)
    have k' : φ (r⁻¹ * s) = 1 := by rw [map_mul, map_inv, k, inv_mul_cancel]
    refine (H.mul_mem_cancel_left (inv_mem m)).1 (show _ = algebraMap K _ (ζ ^ (l (φ _)).toAdd.val) * w from ?_)
    simp only [k', map_one, toAdd_one, ZMod.val_zero, pow_zero, one_mul, w, map_prod, map_pow]
    exact Finset.prod_congr rfl fun j o => by rw [hk _ k' j (Finset.ne_of_mem_erase o)]
  have z0 : ∀ c : Multiplicative (ZMod p), p ∣ c.toAdd.val → c = 1 := fun c o => (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt o (ZMod.val_lt _))
  have one := fun {R R'} (g : LiesOverGaussPoint O u R) (g' : LiesOverGaussPoint O u R') {z} => g0_one (z := z) (transcendental_over_constants t) b e (s := Finset.univ.erase 2) (i := i) (by simp [i2]) (fun j m => g0_b O xo v2 v3 i j i2 (Finset.ne_of_mem_erase m)) g hp.out g' (fun o => n (z0 _ o)) hw
  obtain ⟨q, hq⟩ := φs (S.c i (ofAdd 1))
  rw [← hq]
  have g' : LiesOverGaussPoint O u (R.comap (q.1 : F →+* F)) := (gs_map_iff (e := (q.1 : F →+* F)) (fun _ => Iff.rfl) (mem_ge_iff_fixes_constants.1 q.2) O u).1 (by rwa [RingHom.coe_coe, algEquiv_apply_adjoin_gen])
  obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := K⟮u⟯⟮w⟯) R (R.comap (q.1 : F →+* F)) (SetLike.ext fun z => ⟨one g g' z.2, one g' g z.2⟩)
  let c : Ge ℚ⟮u⟯ := ⟨.ofRingEquiv (f := γ.toRingEquiv) fun z => γ.commutes (algebraMap K⟮u⟯ _ ⟨z, adjoin_simple_le_restrictScalars_adjoin z.2⟩), mem_ge_iff_fixes_constants.2 fun a : K => γ.commutes (algebraMap K⟮u⟯ _ (algebraMap K _ a))⟩
  have := hl (q * c) hγ
  have o : γ w = _ := hH c
  rw [show γ w = w from γ.commutes (AdjoinSimple.gen _ w), eq_comm, mul_eq_right₀ w0, map_eq_one_iff _ (algebraMap K F).injective] at o
  rwa [map_mul, map_mul, z0 (l (φ c)) ((hζ.pow_eq_one_iff_dvd _).1 o), mul_one] at this
end
theorem exists_place_over_prime_inertia {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (w : Ideal (𝓞 K)) [w.IsPrime] {σ : K ≃ₐ[ℚ] K} (hσ : σ ∈ w.inertia (K ≃ₐ[ℚ] K)) : ∃ W : ValuationSubring K,
    (∀ n : ℕ, (n : 𝓞 K) ∉ w → W.valuation n = 1) ∧ ∀ x ∈ W, W.valuation (σ x - x) < 1 := by
  obtain ⟨W, hW⟩ := NumberFieldCase₂.W.exists_valuationSubring_centre_eq_prime (algebraMap (𝓞 K) K) Subtype.val_injective w
  have k : ∀ b : 𝓞 K, W.valuation (σ b - b) < 1 := fun b => (hW _).2.2 (hσ b)
  refine ⟨W, fun n h => ((W.valuation_le_one_iff _).2 (natCast_mem W n)).eq_of_not_lt fun l => h ((hW n).2.1 (by rwa [map_natCast])), fun x o => ?_⟩
  obtain ⟨u, y, b, c⟩ := exists_integer_denominator_of_mem_valuationSubring W ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic x)) o
  have u1 : W.valuation (u : K) = 1 := ((W.valuation_le_one_iff _).2 (hW u).1).eq_of_not_lt b
  have u2 : W.valuation (σ u) = 1 := by rw [← sub_add_cancel (σ u) u, W.valuation.map_add_eq_of_lt_right (u1 ▸ k u), u1]
  have := W.valuation.map_sub_lt (k y) (show W.valuation ((σ u - u) * x) < 1 by rw [map_mul]; exact mul_lt_one_of_lt_of_le (k u) ((W.valuation_le_one_iff _).2 o))
  rwa [← c, show σ (u * x) - u * x - (σ u - u) * x = σ u * (σ x - x) by simp only [map_mul]; ring, map_mul, u2, one_mul] at this
theorem valuation_ratCast_eq_one₂ {K : Type} [Field K] [CharZero K] (W : ValuationSubring K) (r : ℚ) (a : W.valuation (r.num.natAbs : ℕ) = 1) (b : W.valuation r.den = 1) : W.valuation (r : K) = 1 := by
  rw [Rat.cast_def, map_div₀, b, div_one, ← a]
  rcases Int.natAbs_eq r.num with h | h <;> rw [h] <;> simp
theorem rationalLineUnramifiedOutside_holds (p : ℕ) [hp : Fact p.Prime] : RationalLineUnramifiedOutside p := by
  rintro K P E _ _ _ _ _ _ _ _ _ M ε - - ep x ⟨x0, x1, F, _, _, _, u, ι, h, t, al, hc, hπ, hm, hk, hg⟩
  let _ := ι.toAlgebra
  have : IsScalarTower ℚ K F := .of_algebraMap_eq' (Subsingleton.elim _ _)
  choose f hf using fun s : Ge ℚ⟮u⟯ => hm.le ⟨s.1, s.2, rfl⟩
  replace hf : ∀ s, M.j (f s) = h s.1 := hf
  let φ : Ge ℚ⟮u⟯ →* P := .mk' f fun a b => M.inj (by rw [map_mul, hf, hf, hf, ← map_mul]; rfl)
  have φc : Continuous φ := (M.j.continuous.isClosedEmbedding M.inj).isInducing.continuous_iff.2 ((hc.comp continuous_subtype_val).congr fun s => (hf s).symm)
  have φs : Function.Surjective φ := fun q => by
    obtain ⟨s, m, e⟩ := hm.ge ⟨q, rfl⟩
    exact ⟨⟨s, m⟩, M.inj ((hf _).trans e)⟩
  choose y hy using fun i => IsAlgClosed.exists_pow_nat_eq (cu u (algebraMap ℚ F x) i) hp.out.pos
  have um := mem_adjoin_simple_self ℚ u
  have cm : ∀ i ≠ 2, cu u (algebraMap ℚ F x) i ∈ ℚ⟮u⟯ := fun i n => by rw [cu_eq_sub_cusp_value u x n]; exact sub_mem um (_root_.algebraMap_mem _ _)
  have le := fun (V : ValuationSubring F) {a} (m : a ∈ V) => (V.valuation_le_one_iff a).2 m
  refine ⟨p * (x.num.natAbs * x.den * ((1 - x).num.natAbs * (1 - x).den)), by simp [hp.out.ne_zero, x0, sub_ne_zero.2 x1.symm], fun w hw n σ hσ => ?_⟩
  obtain ⟨O, o1, o2⟩ := exists_place_over_prime_inertia w hσ
  replace o1 := fun a (d : a ∣ _) => o1 a fun m => n (w.mem_of_dvd (Nat.cast_dvd_cast d) m)
  have v2 := valuation_ratCast_eq_one₂ O x (o1 _ ⟨p * (x.den * ((1 - x).num.natAbs * (1 - x).den)), by ring⟩) (o1 _ ⟨p * (x.num.natAbs * ((1 - x).num.natAbs * (1 - x).den)), by ring⟩)
  have v3 := valuation_ratCast_eq_one₂ O (1 - x) (o1 _ ⟨p * (x.num.natAbs * x.den * (1 - x).den), by ring⟩) (o1 _ ⟨p * (x.num.natAbs * x.den * (1 - x).num.natAbs), by ring⟩)
  obtain ⟨R, s, g, s1, s2⟩ := exists_inertia_lift_gauss_point t O σ o2
  refine ⟨h s, AlgEquiv.ext fun z => ι.injective ((hπ s z).trans (s1 z)), fun q => ?_⟩
  obtain ⟨d, d1, rfl⟩ := gauss_point_decomposition_surjective t M.S φ φc g φs ((O.valuation_le_one_iff _).1 v2.le) v2 (by simpa using v3) (pow_one p ▸ (ep 1).1) y (fun i => by rw [hy]; simp) (fun r e i n => by
    refine nu_fixes_root_of_unit (hk.le (show h r.1 = 1 by rw [← hf, show f r = 1 from e, map_one])) ⟨_, cm i n⟩ (hy i) fun V v o => (le V ?_).eq_of_not_lt fun l =>
      o ⟨i, ⟨_, cm i n⟩, rfl, (valuation_map_lt_one_iff_of_mem_iff₂ (fun _ => Iff.rfl) _).1 l⟩
    show cu _ _ _ ∈ V
    rw [cu_eq_sub_cusp_value u x n]
    refine sub_mem (by_contra fun z => o ⟨2, ⟨_, inv_mem um⟩, rfl, (valuation_map_lt_one_iff_of_mem_iff₂ (fun _ => Iff.rfl) _).1 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V u⁻¹).2 (.inr (by rwa [inv_inv])))⟩) (v.2 _ (isAlgebraic_algebraMap _))) (fun l n => by
    obtain ⟨W, γ, q, a1, a2, a3, a4, a5⟩ := hg l
    refine ⟨⟨γ, mem_ge_iff_fixes_constants.2 fun a : K => (hπ γ a).symm.trans (by rw [(M.ex _).2 ⟨_, a4.symm⟩]; rfl)⟩, q, M.inj ((hf _).trans a4), a5 1 _ (by rw [pow_one, hy]), fun i m o => ?_⟩
    refine inertia_fixes_root_of_unit₄ hp.out.ne_zero a1 a3 (by rw [hy]; exact γ.commutes ⟨_, cm i m⟩) ?_
    have b : W.valuation (algebraMap ℚ F (![0, 1, 0, x] l - ![0, 1, 0, x] i)) = 1 := (le W (a1.2 _ (isAlgebraic_algebraMap _))).eq_of_not_lt fun z => by
      have := MarkedLine.isAlgebraic_eq_zero_of_valuation_lt_one a1 (isAlgebraic_algebraMap _) z
      rw [map_eq_zero, sub_eq_zero] at this
      clear z a2 a4 a5
      revert this n m o
      fin_cases i <;> fin_cases l <;> simp [x0, x1, x0.symm, x1.symm]
    rw [cu_eq_sub_cusp_value u x n, ← b] at a2
    rw [hy, cu_eq_sub_cusp_value u x m, ← b, ← W.valuation.map_add_eq_of_lt_right a2, map_sub (algebraMap ℚ F), sub_add_sub_cancel]) q
  have ks : SurfaceActionWeightCriterion.PreservesValuationSubring₃ s R := G.apply_mem_iff_of_inertia s.toRingEquiv s2
  have := map_inertia_gauss_point_eq_one t M.S φ φc g (o1 p (dvd_mul_right _ _)) (⟨_, (Ge_normal₃ _).conj_mem _ d.2 s⟩ * d⁻¹) fun z m => by
    obtain ⟨z, rfl⟩ := d.1.surjective z
    obtain ⟨z, rfl⟩ := s.surjective z
    have zm := (ks z).1 ((d1 _).1 m)
    show R.valuation (s (d.1 (s.symm (d.1.symm _))) - _) < 1
    rw [d.1.symm_apply_apply, s.symm_apply_apply, ← sub_sub_sub_cancel_right _ _ (d.1 z), ← map_sub]
    exact R.valuation.map_sub_lt (s2 _ ((d1 z).2 zm)) ((valuation_map_lt_one_iff_of_kp (s := d.1.toRingEquiv) d1).2 (s2 z zm))
  have e := (hf _).symm.trans ((congrArg M.j this).trans (map_one _))
  rw [show M.j (φ d) = _ from hf d]
  simpa [Commute, SemiconjBy, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using e
end ProPGrothendieck.FourPuncturedLine.Z
