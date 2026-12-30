import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Inertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.PlaceOverPrime
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.ValueGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.CuspidalDivisorRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.PowerSeriesPrimeFactors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.GroupAlgebraFiltration.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p q : ℕ} [hp : Fact p.Prime]
theorem exists_inertia_pow_dvd_of_fixed (hq : q.Prime) (ne : q ≠ p) : ∃ σ ∈ padicInertiaSubgroup p, ∀ (j : ℕ) (z : Qb p), z ^ q ^ (j + 1) = p → ∀ (m : ℕ) (a : ℤ) d, (σ ^ m) d = d → ‖d‖ = ‖z‖ ^ a → (q : ℤ) ^ (j + 1) ∣ m * a := by
  obtain ⟨x, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) hq.pos
  have x0 := (CurvesOverTowers.exists_rootOfUnity_apply_root_eq_mul (σ := 1) hq.ne_zero CurvesOverTowers.prime_cast_padicAlgClosure_ne_zero rfl e).1
  obtain ⟨σ, m, h⟩ : ∃ σ ∈ padicInertiaSubgroup p, σ x ≠ x := by
    by_contra! H
    obtain ⟨n, k⟩ := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.K0.discrete_exists_norm_eq_zpow_of_mem_maxUnramified₂ (AbsoluteGrothendieck.PadicGaloisTowers.Red.integralSpanReduction_holds p) x (by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (maxUnramified p), IntermediateField.mem_fixedField_iff]
      exact H) x0
    have := congrArg norm e
    rw [norm_pow, k, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one,
      zpow_right_inj₀ (Nat.cast_pos.2 hp.out.pos) (Nat.cast_ne_one.2 hp.out.ne_one)] at this
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.1 (dvd_neg.1 (Dvd.intro_left _ this)))
  refine ⟨σ, m, fun j z ez n a d hd nd => ?_⟩
  have := Fact.mk hq
  have nq := CurvesOverTowers.not_prime_dvd_other_prime_pow hq ne
  obtain ⟨z0, ω, w1, w2⟩ := CurvesOverTowers.exists_rootOfUnity_apply_root_eq_mul (pow_ne_zero _ hq.ne_zero) CurvesOverTowers.prime_cast_padicAlgClosure_ne_zero (map_natCast σ p) ez
  have w3 : ω ^ q ^ j ≠ 1 := fun o => h (by
    have := CurvesOverTowers.mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity.1 m (z ^ q ^ j / x) _ (nq 1) (by rw [pow_one, div_pow, ← pow_mul, ← pow_succ, ez, e, div_self CurvesOverTowers.prime_cast_padicAlgClosure_ne_zero])
    rw [map_div₀, map_pow, w2, mul_pow, o, one_mul, div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' (pow_ne_zero _ z0)] at this
    exact inv_injective this)
  have pr : IsPrimitiveRoot ω (q ^ (j + 1)) := orderOf_eq_prime_pow w3 w1 ▸ IsPrimitiveRoot.orderOf ω
  have it : ∀ N : ℕ, (σ ^ N) z = ω ^ N * z := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, CurvesOverTowers.mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity.1 m ω _ (nq _) w1, w2, pow_succ, mul_assoc]
  have za : ‖z‖ ^ a ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.2 z0)
  have u1 : ‖z ^ a / d‖ = 1 := by rw [norm_div, norm_zpow, nd, div_self za]
  have u2 := (mem_padicInertiaSubgroup_iff _).1 (pow_mem m n) _ u1.le
  rw [map_div₀, map_zpow₀, it, hd, mul_zpow, mul_div_assoc, ← sub_one_mul, norm_mul, u1, mul_one, ← zpow_natCast, ← zpow_mul] at u2
  have r : (ω ^ ((n : ℤ) * a)) ^ q ^ (j + 1) = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, w1, one_zpow]
  have := (pr.zpow_eq_one_iff_dvd _).1 (eq_one_of_pow_eq_one_of_norm_sub_one_lt_one (nq _) r (ForallProSigmaSurfaceQuotients.l1_n1 (pow_ne_zero (j + 1) hq.ne_zero) (by rw [← norm_pow, r, norm_one])) u2)
  exact_mod_cast this
theorem exists_ringAut_lift_finite_orbits {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] {L : IntermediateField (Qb p) Ω} (cv : Cv L ∅) (σ : padicAbsGaloisGroup p) :
    ∃ γ : RingAut Ω, (∀ x, γ (algebraMap _ Ω x) = algebraMap _ Ω (σ x)) ∧ ∀ z, ∃ m ≠ 0, (γ ^ m) z = z := by
  let := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq' rfl
  have d : Algebra.trdeg ℚ_[p] Ω = 1 := by rw [← trdeg_add_eq ℚ_[p] (Qb p) (A := Ω), trdeg_eq_zero, zero_add, AbsoluteGenusZero.trdeg_eq_one_of_isCurve cv]
  obtain ⟨t, ht⟩ : ∃ t : Ω, Transcendental ℚ_[p] t := by
    by_contra! o
    have : Algebra.IsAlgebraic ℚ_[p] Ω := ⟨fun x => not_not.1 (o x)⟩
    simp [trdeg_eq_zero] at d
  have h2 : AlgebraicIndependent ℚ_[p] (fun _ : Unit => t) := algebraicIndependent_unique_type_iff.2 ht
  have al := (h2.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [d])).isAlgebraic_field
  rw [Set.range_const] at al
  obtain ⟨s, hs⟩ := FourPuncturedLine.Z.exists_lift_aut_fixing_transcendental ht σ
  have : Algebra.IsAlgebraic ℚ_[p]⟮t⟯.toSubfield Ω := al
  exact ⟨s.toRingEquiv, hs, Z.exists_pow_apply_eq_self_of_isAlgebraic ℚ_[p]⟮t⟯.toSubfield fun a m => s.commutes ⟨a, m⟩⟩
end
section
variable {p q : ℕ} [hq : Fact q.Prime] {k Ω P : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {M L : IntermediateField k Ω}
omit [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] in
theorem isLocallyConstant_galois_apply [Algebra.IsAlgebraic L Ω] (z : Ω) : IsLocallyConstant fun s : Ge L => s.1 z := (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
  Filter.Eventually.mono ((((isOpen_stabilizer_algEquiv L z).preimage (f := fun t : Ge L => s.1⁻¹ * t.1) (by fun_prop))).mem_nhds (by simp)) fun t h => (s.1.symm_apply_eq.1 h :)
variable [Group P] [TopologicalSpace P] [T2Space P]
theorem exists_padic_lift_kummer_class {h : Ge M →* P} (mc : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h) {O : OpenSubgroup P} (le : M ≤ L) (hy : ∀ s, h s ∈ O ↔ ∀ z ∈ L, s.1 z = z) {g} {a b : Fin g → O.toSubgroup} (sf : IsProPSurfaceGroup q a b)
    {y : Ω} (yL : y ^ q ∈ L) (y0 : y ≠ 0) (yv : ∀ V, IsPlaceTrivialOnConstants k V → ∃ u ∈ L, V.valuation (y ^ q) = V.valuation u ^ q) {ζ : Ω} (hζ : IsPrimitiveRoot ζ q) :
    Cv L ∅ ∧ ∃ l : Ge L →* Multiplicative ℤ_[q], Continuous l ∧ (∀ V, IsPlaceTrivialOnConstants k V → ∀ s : Ge L, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → l s = 1) ∧
      ∀ r : ℤ_[q] →+* ZMod q, IsLocallyConstant r → ∀ s, s.1 y = ζ ^ (r (l s).toAdd).val * y := by
  have a1 := have := mc.1.2.2.2.1; ker_le_of_inertia_mem h mc.2.2.2.1
  obtain ⟨cv, hc, hs, -, -, hI⟩ := mc
  have cy : Cv L ∅ := AbsoluteGenusZero.cv_of_isOpen_fixing cv le (by convert O.isOpen.preimage hc using 1; exact Set.ext fun s => (hy s).symm)
  have := cv.2.2.2.1
  have := cy.2.2.2.1
  have := AbsoluteGenusZero.compactSpace_geometricGroup₂ (M := L)
  obtain ⟨j, jc, je, jr⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup le
  let f : Ge L →* O.toSubgroup := (h.comp j).codRestrict _ fun s => (hy _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)
  have fs : Function.Surjective f := fun x => by
    obtain ⟨s, e⟩ := hs x
    obtain ⟨t, rfl⟩ := jr s ((hy s).1 (e ▸ x.2))
    exact ⟨t, Subtype.ext e⟩
  have fc : Continuous f := (hc.comp jc).subtype_mk _
  have i1 : ∀ V, IsPlaceTrivialOnConstants k V → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → h s = 1 := fun V v s w => (Set.mem_singleton_iff.1 (hI.ge ⟨V, v, rfl⟩)).le ⟨s, w, rfl⟩
  have q0 := hq.out.ne_zero
  have rt : ∀ s : Ω ≃+* Ω, s (y ^ q) = y ^ q → (s y / y) ^ q = 1 := fun s e => by rw [div_pow, ← map_pow, e, div_self (pow_ne_zero _ y0)]
  have al : ∀ c : Ω, c ^ q = 1 → IsAlgebraic k c := fun c e => .of_pow q0.bot_lt (e ▸ isAlgebraic_one)
  have kr : ∀ s, f s = 1 → s.1 y = y := fun s e => (je s y).symm.trans (a1 ((MulAction.stabilizer (Ω ≃ₐ[M] Ω) y).comap (Ge M).subtype) ((isOpen_stabilizer_algEquiv _ y).preimage continuous_subtype_val) (fun V v _ t w => by
    have fL := (hy t).1 (i1 V v t w ▸ one_mem _)
    obtain ⟨u, uL, uv⟩ := yv V v
    rw [map_pow, pow_left_inj₀ zero_le zero_le q0] at uv
    have := MarkedLine.eq_one_of_inertia_apply_eq_mul (r := y / u) v w (by rw [map_div₀, ← uv, div_self ((map_ne_zero _).2 y0)]) (al _ (rt t.1.toRingEquiv (fL _ yL)))
      (by rw [map_div₀, fL u uL, div_mul_div_cancel₀ y0]; rfl)
    exact (div_eq_one_iff_eq y0).1 this) (congrArg Subtype.val e))
  let ε := AddChar.zmodChar q hζ.pow_eq_one
  have εi : ∀ i i', ε i * y = ε i' * y → i = i' := fun i i' e => ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ y0 e))
  have ex : ∀ x : O.toSubgroup, ∃ i : ZMod q, ∀ s, f s = x → s.1 y = ε i * y := fun x => by
    obtain ⟨t, rfl⟩ := fs x
    obtain ⟨i, -, e⟩ := hζ.eq_pow_of_pow_eq_one (rt t.1.toRingEquiv (t.1.commutes ⟨_, yL⟩))
    refine ⟨i, fun s o => ?_⟩
    rw [AddChar.zmodChar_apply', e, div_mul_cancel₀ _ y0]
    exact t.1.symm_apply_eq.1 (kr (t⁻¹ * s) (by rw [map_mul, map_inv, o, inv_mul_cancel]))
  choose i hi using ex
  let ψ : O.toSubgroup →* Multiplicative (ZMod q) := .mk' (fun x => ofAdd (i x)) fun x x' => by
    obtain ⟨s, rfl⟩ := fs x
    obtain ⟨t, rfl⟩ := fs x'
    refine εi _ (i _ + i _) ((hi _ (s * t) (map_mul ..)).symm.trans ?_)
    show s.1 (t.1 y) = _
    rw [hi _ t rfl, map_mul, hi _ s rfl, (mem_Ge_iff_fixes_algebraic _ _).1 s.2 _ (al _ (by rw [← AddChar.map_nsmul_eq_pow]; simp)), AddChar.map_add_eq_mul]
    ring
  have lc : IsLocallyConstant ψ := fun S => by
    rw [← (fc.isClosedMap.isQuotientMap fc fs).isOpen_preimage]
    convert isLocallyConstant_galois_apply (L := L) y {w | ∃ n ∈ S, w = ε n.toAdd * y} using 1
    exact Set.ext fun s => ⟨fun m => ⟨_, m, hi _ s rfl⟩, fun ⟨n, m, e⟩ => show ofAdd (i (f s)) ∈ S by rw [εi _ _ ((hi _ s rfl).symm.trans e)]; exact m⟩
  obtain ⟨l, cl, l1, l2⟩ := FinitelyGeneratedFields.et_ex sf (fun n => ((ψ (a n)).toAdd.val : ℕ)) fun n => ((ψ (b n)).toAdd.val : ℕ)
  refine ⟨cy, l.comp f, cl.comp fc, fun V v s w => ?_, fun r rc s => ?_⟩
  · rw [MonoidHom.comp_apply, show f s = 1 from Subtype.ext (i1 V v _ fun x m => by rw [je]; exact w x m), map_one]
  let ρ : Multiplicative ℤ_[q] →* Multiplicative (ZMod q) := r.toAddMonoidHom.toMultiplicative
  have er : ∀ z, (ρ z).toAdd = r z.toAdd := fun _ => rfl
  have e : ρ.comp l = ψ := FinitelyGeneratedFields.et_uniq sf (IsPGroup.of_card (n := 1) (by simp)) _ _ ((rc.comp_continuous (continuous_toAdd.comp cl)).comp ofAdd) lc
    (funext fun n => toAdd.injective (by simp [er, l1])) (funext fun n => toAdd.injective (by simp [er, l2]))
  rw [hi _ s rfl, show i (f s) = r (l (f s)).toAdd from (DFunLike.congr_fun e (f s)).symm]
  rfl
omit hq [Group P] [TopologicalSpace P] [T2Space P] in
theorem exists_kummer_root_of_unramified_character (cv : Cv L ∅) (χ : Ge L →* k) (lc : IsLocallyConstant χ) (un : ∀ V, IsPlaceTrivialOnConstants k V → ∀ s : Ge L, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → χ s = 1) :
    ∃ w ≠ 0, (∀ s : Ge L, s.1 w = algebraMap k Ω (χ s) * w) ∧ ∀ V, IsPlaceTrivialOnConstants k V → ∃ u ∈ L, V.valuation w = V.valuation u := by
  have := cv.2.2.2.1
  have := AbsoluteGenusZero.isGalois_of_isAlgebraic₂ (M := L)
  obtain ⟨w, w0, e⟩ := MarkedLine.hilbert90_isLocallyConstant_cocycle (fun s : Ω ≃ₐ[L] Ω => algebraMap k Ω (χ ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩)) ((lc.comp_continuous (continuous_id.subtype_mk AbsoluteGenusZero.algEquiv_mem_geometricGroup)).comp _)
    (fun s => (((Group.isUnit _).map χ).map _).ne_zero) fun s t => by
      rw [show s (algebraMap k Ω _) = _ from (s.restrictScalars k).commutes _, ← map_mul, ← map_mul]; rfl
  refine ⟨w, w0, fun s => e s.1, fun V v => ?_⟩
  obtain ⟨u, hu⟩ := Z.df_holds L Ω V w w0 fun s o => by
    rw [e, un V v ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩ fun x m => ?_, map_one, one_mul]
    obtain ⟨c, l⟩ := AbsoluteGenusZero.exists_valuation_sub_algebraMap_lt_one₂ cv v m
    have := V.valuation.map_sub_lt (show V.valuation (s (x - algebraMap k Ω c)) < 1 by
      rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at l ⊢
      rwa [map_eq_zero, ← map_inv₀, o]) l
    rwa [map_sub s, show s (algebraMap k Ω c) = _ from (s.restrictScalars k).commutes _, sub_sub_sub_cancel_right] at this
  exact ⟨u, u.2, (V.valuation.map_eq_of_sub_lt (by rwa [V.valuation.map_sub_swap])).symm⟩
end
theorem fixed_class_statement_of_previous (sq : CenterlessWithSurfaceGroupLayers) : FX := by
  intro p hp g Ω P _ _ _ _ _ _ _ _ _ M h p2 gn mc q hq O L ne ⟨le, hy⟩ ⟨S, n, n0, hn⟩ f ⟨fL, f0, fv⟩ J c c0 c1
  classical
  obtain ⟨a, b, sf⟩ := (sq p g Ω P M h p2 gn mc).2 O q hq.out
  have q0 := hq.out.ne_zero
  have ij := (algebraMap (Qb p) Ω).injective
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq f hq.out.pos
  have y0 : y ≠ 0 := ne_zero_pow q0 f0
  have pr : ∀ m : ℕ, ∃ ζ : Qb p, IsPrimitiveRoot ζ (q ^ m) := fun m => HasEnoughRootsOfUnity.exists_primitiveRoot _ _
  have cv := (exists_padic_lift_kummer_class mc le hy sf fL y0 fv ((HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) q).choose_spec.map_of_injective ij)).1
  have := cv.2.2.2.1
  have := AbsoluteGenusZero.isGalois_of_isAlgebraic₂ (M := L)
  have := AbsoluteGenusZero.compactSpace_geometricGroup₂ (M := L)
  have fx : ∀ z, (∀ s : Ge L, s.1 z = z) → z ∈ L := fun z o => by
    obtain ⟨w, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) z).2 fun s => o ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩
    exact w.2
  obtain ⟨σ, σH, hσ⟩ := exists_inertia_pow_dvd_of_fixed hq.out ne
  obtain ⟨γ, γc, fin⟩ := exists_ringAut_lift_finite_orbits cv σ
  replace γc : ∀ (m : ℕ) x, (γ ^ m) (algebraMap _ Ω x) = algebraMap _ Ω ((σ ^ m) x) := fun m => m.rec (fun _ => rfl) fun m o x => by
    rw [pow_succ', pow_succ']
    exact (congrArg γ (o x)).trans (γc _)
  obtain ⟨T, hT⟩ := cv.1
  choose r r0 hr using fin
  obtain ⟨R, R0, hR⟩ : ∃ R ≠ 0, ∀ z ∈ S ∪ T ∪ J.image (↑), (γ ^ R) z = z := ⟨_, Finset.prod_ne_zero_iff.2 fun z _ => r0 z, fun z o => Z.h9_up γ (hr z) (Finset.dvd_prod_of_mem r o)⟩
  replace hn := hn (γ ^ R) (σ ^ R) (γc R) ((mem_padicInertiaSubgroup_iff _).1 (pow_mem σH R)) fun z o => hR z (by simp [o])
  rw [← pow_mul] at hn
  replace hR := fun z o => Z.h9_up γ (hR z o) (dvd_mul_right R n)
  have N0 := mul_ne_zero R0 n0
  generalize R * n = N at hn hR N0
  have st : ∀ z ∈ L, (γ ^ N) z ∈ L := fun z m => by
    rw [← hT] at m
    induction m using IntermediateField.adjoin_induction with
    | mem x o => rw [hR x (by simp [Finset.mem_coe.1 o])]; exact hT.le (subset_adjoin _ _ o)
    | algebraMap x => rw [γc]; exact L.algebraMap_mem _
    | add _ _ _ _ u v => rw [map_add]; exact add_mem u v
    | inv _ _ u => rw [map_inv₀]; exact inv_mem u
    | mul _ _ _ _ u v => rw [map_mul]; exact mul_mem u v
  obtain ⟨B, B0, A, hA⟩ := ForallProSigmaSurfaceQuotients.l1_val c0
  have A0 : A ≠ 0 := fun o => c1.ne (ForallProSigmaSurfaceQuotients.l1_n1 B0 (by rw [hA, o, zpow_zero]))
  obtain ⟨j, hj⟩ := Z.exists_prime_pow_dvd_of_dvd_mul_pow hq.out hp.out ne (mul_ne_zero (Int.natCast_ne_zero.2 N0) A0) 1
  obtain ⟨ζ, hζ⟩ := pr (j + 1)
  have j0 := pow_ne_zero (j + 1) q0
  have ζ1 : IsPrimitiveRoot (ζ ^ q ^ j) q := hζ.pow j0.bot_lt (pow_succ q j)
  obtain ⟨-, l, lc, lu, ly⟩ := exists_padic_lift_kummer_class mc le hy sf fL y0 fv (ζ1.map_of_injective ij)
  let χ : Ge L →* Qb p := (AddChar.zmodChar _ hζ.pow_eq_one).toMonoidHom.comp ((PadicInt.toZModPow (j + 1)).toAddMonoidHom.toMultiplicative.comp l)
  have χe : ∀ s, χ s = ζ ^ (PadicInt.toZModPow (j + 1) (l s).toAdd).val := fun _ => rfl
  have χ1 : ∀ s, χ s ^ q ^ (j + 1) = 1 := fun s => by rw [χe, pow_right_comm, hζ.pow_eq_one, one_pow]
  have χ0 : ∀ s, algebraMap _ Ω (χ s) ≠ 0 := fun s => (((Group.isUnit _).map χ).map _).ne_zero
  obtain ⟨w, w0, hw, wv⟩ := exists_kummer_root_of_unramified_character cv χ (((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ (j + 1)).comp_continuous (continuous_toAdd.comp lc)).comp fun x => ζ ^ x.val) fun V v s o => by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, lu V v s o, map_one, map_one]
  have wL : w ^ q ^ (j + 1) ∈ L := fx _ fun s => by rw [map_pow, hw, mul_pow, ← map_pow, χ1, map_one, one_mul]
  have gL : w ^ q ^ j / y ∈ L := fx _ fun s => by
    rw [map_div₀, map_pow, hw, ly ((ZMod.castHom (dvd_pow_self q j.succ_ne_zero) _).comp (PadicInt.toZModPow (j + 1))) ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ (j + 1)).comp _), mul_pow,
      RingHom.comp_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, ← pow_eq_pow_mod _ (ζ1.map_of_injective ij).pow_eq_one, ← map_pow _ (ζ ^ _), pow_right_comm, ← χe, map_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ (χ0 s))]
  let l' : Ge L → ℂ_[q] := fun s => algebraMap ℚ_[q] _ (l s).toAdd
  have c' : Continuous l' := (continuous_algebraMap _ _).comp (continuous_subtype_val.comp (continuous_toAdd.comp lc))
  have a' : ∀ s t, l' (s * t) = l' s + l' t := fun s t => by simp [l']
  replace hn := hn l' ⟨c', a', fun x m => AbsoluteGenusZero.eq_zero_of_forall_norm_lt fun ε e => by
    obtain ⟨U, u1, u2, u3, u⟩ := AbsoluteGenusZero.exists_open_normal_subgroup_norm_lt c' a' e
    exact (u x).1 (Subgroup.mem_sInf.1 m U ⟨u1, u2, u3, fun V v _ s o => (u s).2 (by simpa [l', lu V v s o] using e)⟩)⟩
  obtain ⟨u, uL, u0, hu⟩ := Z.h9_holds Ω L.toSubfield (γ ^ N) q (j + 1) w hq.out (fun z => ⟨_, r0 z, by rw [← pow_mul]; exact Z.h9_up γ (hr z) (dvd_mul_left _ _)⟩) st w0 wL (fx _ fun s => by
    obtain ⟨t, ht⟩ := AbsoluteGenusZero.exists_geometricGroup_eq_ringEquiv (M := L) (((γ ^ N).trans s.1.toRingEquiv).trans (γ ^ N).symm) fun z m => (γ ^ N).symm_apply_eq.2 (s.1.commutes ⟨_, st z m⟩)
    have e : ∀ z, s.1 ((γ ^ N) z) = (γ ^ N) (t.1 z) := fun z => (γ ^ N).symm_apply_eq.1 (ht z).symm
    have : χ t = χ s := by rw [χe, χe, show (l s).toAdd = (l t).toAdd from Subtype.ext ((algebraMap ℚ_[q] ℂ_[q]).injective (hn t s e))]
    rw [map_div₀, e, hw, hw, this, map_mul, γc, CurvesOverTowers.mem_padicInertiaSubgroup_iff_fixes_rootsOfUnity.1 (pow_mem σH N) _ _ (CurvesOverTowers.not_prime_dvd_other_prime_pow hq.out ne _) (χ1 s), mul_div_mul_left _ _ (χ0 s)]) fun i => by
    obtain ⟨i', hi⟩ := Z.exists_prime_pow_dvd_of_dvd_mul_pow hq.out hp.out ne (Int.natCast_ne_zero.2 N0) i
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) (pow_pos hq.out.pos (i' + 1))
    refine ⟨_, L.algebraMap_mem z, fun m o => ?_⟩
    rw [← pow_mul, γc] at o
    exact_mod_cast hi m 0 ((pow_dvd_pow _ i'.le_succ).trans (by simpa using hσ i' z hz _ 1 z (ij o) (zpow_one _).symm))
  have e : y ^ q * (w ^ q ^ j / y * u ^ q ^ j) ^ q = (u * w) ^ q ^ (j + 1) := by
    rw [← mul_pow, ← mul_assoc, mul_div_cancel₀ _ y0, ← mul_pow, ← pow_mul, ← pow_succ, mul_comm]
  refine ⟨γ ^ N, σ ^ N, q ^ (j + 1), _, mul_mem gL (pow_mem uL (q ^ j)), γc N, fun z o => hR z (Finset.mem_union_right _ (Finset.mem_image_of_mem _ o)), j0, ?_, ?_, fun i d o k => ?_⟩
  · rw [e]
    refine ⟨by rw [mul_pow]; exact mul_mem (pow_mem uL _) wL, pow_ne_zero _ (mul_ne_zero u0 w0), fun V v => ?_⟩
    obtain ⟨x, xL, hx⟩ := wv V v
    exact ⟨u * x, mul_mem uL xL, by rw [map_pow, map_mul, map_mul, hx]⟩
  · rw [e, map_pow, hu]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) j0.bot_lt
  have := hσ j z hz N (A * i) (d ^ B) (by rw [map_pow, o]) ((pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _) j0).1 (by
    rw [norm_pow, pow_right_comm, ← k, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hA, ← hz, norm_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul]
    congr 1; ring))
  simpa using hj i 0 ((pow_dvd_pow _ j.le_succ).trans (by simpa [mul_assoc] using this))
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
