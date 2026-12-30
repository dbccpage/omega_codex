import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Prolongation

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.C ProPGrothendieck.CurveTowers.T.B Polynomial
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
open scoped NNReal
theorem mem_valuationSubring_of_isIntegral_subring {F : Type} [Field F] {A : Subring F} (V : ValuationSubring F) (h : ∀ a ∈ A, a ∈ V) {x : F} (i : IsIntegral A x) : x ∈ V := (V.valuation_le_one_iff x).1
  ((Valuation.valuationSubring.integers V.valuation).mem_of_integral (i.map_of_comp_eq (A.subtype.codRestrict _ fun a => (V.valuation_le_one_iff _).2 (h a a.2)) (RingHom.id _) rfl))
variable {p : ℕ} [hp : Fact p.Prime]
theorem hensel_exists_root_lift_of_norm_derivative_eq_one (g : (integralSeriesOverFiniteExtensions p)[X]) (mo : g.Monic) {r : Qb p} (r1 : ‖r‖ ≤ 1) (e : integralSeriesOverFiniteExtensions p →+* Qb p) (he : ∀ a, e a = PowerSeries.constantCoeff a.1) (h0 : (g.map e).eval r = 0) (h1 : ‖(g.derivative.map e).eval r‖ = 1) : ∃ Y, g.eval Y = 0 ∧ e Y = r := by
  have na : IsNonarchimedean (NormedField.toAbsoluteValue (Qb p)) := IsUltrametricDist.norm_add_le_max
  choose K k1 k2 using fun i : Fin (g.natDegree + 1) => (g.coeff i).2.1
  have := adjoin.finiteDimensional (K := ℚ_[p]) (Algebra.IsIntegral.isIntegral r)
  let K' := (⨆ i, K i) ⊔ ℚ_[p]⟮r⟯
  let R : Subring (Qb p) := K'.toSubring ⊓ integralElementsSubring₂ na
  let j : PowerSeries R →+* integralSeriesOverFiniteExtensions p := (PowerSeries.map R.subtype).codRestrict _ fun Y => ⟨⟨K', inferInstance, fun n => (PowerSeries.coeff n Y).2.1⟩, fun n => (PowerSeries.coeff n Y).2.2⟩
  obtain ⟨f, ef, -, m⟩ := lifts_and_natDegree_eq_and_monic (f := j) ((lifts_iff_coeff_lifts g).2 fun i => (lt_or_ge g.natDegree i).elim (fun o => ⟨0, by rw [coeff_eq_zero_of_natDegree_lt o, map_zero]⟩) fun o =>
    ⟨PowerSeries.mk fun n => ⟨_, (le_sup_of_le_left (le_iSup K ⟨i, by omega⟩) : _ ≤ K') (k2 _ n), (g.coeff i).2.2 n⟩, Subtype.ext (PowerSeries.ext fun n => (PowerSeries.coeff_map _ _ _).trans (congrArg Subtype.val (PowerSeries.coeff_mk _ _)))⟩) mo
  rw [← ef] at h0 h1
  let x : R := ⟨r, (le_sup_right : _ ≤ K') (mem_adjoin_simple_self _ r), r1⟩
  have ej : ∀ a, e (j a) = (PowerSeries.constantCoeff a : R) := fun a => he _
  have ev : ∀ q : (PowerSeries R)[X], (PowerSeries.constantCoeff (q.eval (PowerSeries.C x))).1 = ((q.map j).map e).eval r := fun q => by
    rw [← ej, Polynomial.map_map, show r = (e.comp j) (PowerSeries.C x) from ((ej _).trans (congrArg Subtype.val (PowerSeries.constantCoeff_C x))).symm, eval_map, eval₂_hom]; rfl
  rw [derivative_map, ← ev] at h1
  obtain ⟨Y, y1, y2⟩ := HenselianRing.is_henselian (I := .span {PowerSeries.X}) f m (PowerSeries.C x) (Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 (Subtype.ext ((ev f).trans h0))))
    ((PowerSeries.isUnit_iff_constantCoeff.2 (IsUnit.of_mul_eq_one (⟨_⁻¹, K'.inv_mem (Subtype.prop (_ : R)).1, (norm_inv _).trans_le (by rw [h1, inv_one])⟩ : R) (Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.1 (h1 ▸ one_ne_zero)))))).map _)
  refine ⟨j Y, (congrArg (eval (j Y)) ef).symm.trans (by rw [eval_map, eval₂_hom, y1.eq_zero, map_zero]), (ej Y).trans (congrArg Subtype.val (show _ = x from ?_))⟩
  simpa [sub_eq_zero] using PowerSeries.X_dvd_iff.1 (Ideal.mem_span_singleton.1 y2)
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {s : F} {W : ResidueDisc₂ F}
theorem valuation_aeval_sub_lt_one_and_exists_root {A : Subring F} {V : ValuationSubring F} (h : ∀ a ∈ A, a ∈ V) {e : A →+* Qb p} (he : ∀ a : A, V.valuation (a - algebraMap _ F (e a)) < 1) {x : F} (m : x ∈ V) :
    (∀ y, V.valuation (x - y) < 1 → ∀ g : A[X], V.valuation (aeval x g - aeval y (g.map e)) < 1) ∧ ∀ f : A[X], f.Monic → aeval x f = 0 → ∃ r, (f.map e).eval r = 0 ∧ V.valuation (x - algebraMap _ F r) < 1 := by
  have ml : ∀ {a b c d : F}, b ∈ V → c ∈ V → V.valuation (a - b) < 1 → V.valuation (c - d) < 1 → V.valuation (a * c - b * d) < 1 := fun {a b c d} u w o q => by
    rw [show a * c - b * d = (a - b) * c + b * (c - d) by ring]
    refine V.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    exacts [mul_lt_one_of_lt_of_le o ((V.valuation_le_one_iff _).2 w), mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 u) zero_le q]
  have mv : ∀ {a b}, a ∈ V → V.valuation (a - b) < 1 → b ∈ V := fun u o => by simpa using sub_mem u ((V.valuation_le_one_iff _).1 o.le)
  have k : ∀ y, V.valuation (x - y) < 1 → ∀ g : A[X], V.valuation (aeval x g - aeval y (g.map e)) < 1 := fun y o g => by
    induction g using Polynomial.induction_on' with
    | add a b u w => rw [Polynomial.map_add, map_add, map_add, add_sub_add_comm]; exact V.valuation.map_add_lt u w
    | monomial n a =>
      rw [map_monomial, aeval_monomial, aeval_monomial]
      exact ml (mv (h a a.2) (he a)) (pow_mem m n) (he a) (n.rec (by simp) fun n q => by rw [pow_succ, pow_succ]; exact ml (pow_mem (mv m o) n) m q o)
  refine ⟨k, fun f mo z => by_contra fun n => (k x (by simp) f).not_ge ?_⟩
  rw [z, zero_sub, Valuation.map_neg, (IsAlgClosed.splits _).eq_prod_roots_of_monic (mo.map e), map_multiset_prod, map_multiset_prod]
  refine Multiset.one_le_prod_of_one_le ?_
  simp only [Multiset.mem_map]
  rintro _ ⟨_, ⟨_, ⟨r, o, rfl⟩, rfl⟩, rfl⟩
  exact not_lt.1 fun q => n ⟨r, (mem_roots'.1 o).2, by simpa using q⟩
theorem exists_expansion_hom_valuation_sub_constantCoeff_lt (dk : IsDiscParameter₂ v D L W s) : ∃ (ms : s ∈ W.A) (φ : W.A →+* integralSeriesOverFiniteExtensions p), (φ ⟨s, ms⟩).1 = PowerSeries.X ∧ ∀ a, integralSeriesGaussNorm p (φ a) = v a ∧ (∀ c, a.1 = algebraMap _ _ c → (φ a).1 = PowerSeries.C c) ∧
    W.valuation (a - algebraMap _ F (PowerSeries.constantCoeff (φ a).1)) < 1 := by
  have sp := @layerCount_sp (h := dk) (s0 := fun o => (disc_parameter_eq_one_and_ne_algebraMap dk).2 0 (by rw [o, map_zero]))
  obtain ⟨pt, un, -, aW, -, ms, φ, φs, h1, -⟩ := dk
  let φ₀ : W.A →+* integralSeriesOverFiniteExtensions p := φ.codRestrict _ fun a => ⟨⟨_, (h1 a).2.2.1, fun n => subset_adjoin _ _ ⟨n, rfl⟩⟩, fun n => ((h1 a).2.1.2 ⟨n, rfl⟩).trans (pt.1 _ (aW _ a.2))⟩
  refine ⟨ms, φ₀, φs, fun a => ⟨le_antisymm (integralSeriesGaussNorm_le_of_norm_coeff_le fun n => (h1 a).2.1.2 ⟨n, rfl⟩) (let ⟨n, e⟩ := (h1 a).2.1.1; e.ge.trans (norm_coeff_le_integralSeriesGaussNorm (φ₀ a) n)), (h1 a).1, ?_⟩⟩
  obtain ⟨b, a', m, e⟩ := sp a.2
  have := (h1 (a - ⟨s, ms⟩ * ⟨a', m⟩)).1 b (sub_eq_of_eq_add e)
  rw [map_sub, map_mul, φs, sub_eq_iff_eq_add] at this
  rw [show (φ₀ a).1 = _ from this, e]
  simpa using mul_lt_one_of_lt_of_le un.2.1 ((W.W.valuation_le_one_iff _).2 (aW _ m))
theorem dk_congr_of_eqOn {v' : AbsoluteValue F ℝ} {V : ValuationSubring F} (dk : IsDiscParameter₂ v D L W s) (pt : IsSpecialFibrePoint₂ p v' V) (e : ∀ a ∈ L, v' a = v a) (h : ∀ a ∈ L, a ∈ V ↔ a ∈ W.W) : IsDiscParameter₂ v' D L ⟨V, W.A⟩ s := by
  have s0 : s ≠ 0 := fun o => (disc_parameter_eq_one_and_ne_algebraMap dk).2 0 (by rw [o, map_zero])
  obtain ⟨-, un, h3, h4, h5, ms, φ, k1, k2, k3, k4⟩ := dk
  have aL : ∀ a ∈ W.A, a ∈ L := fun a m => ((h3 a).1 m).1
  have lt : ∀ a ∈ L, V.valuation a < 1 ↔ W.valuation a < 1 := fun a m => by rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, h _ (inv_mem m)]
  have le : ∀ (U : ValuationSubring F) a, U.valuation a ≤ U.valuation s ↔ a / s ∈ U := fun U a => by rw [← U.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 s0))]
  have sz : ∀ U, T.L.PlaceLiesInLocalDisc p ⟨V, W.A⟩ U ↔ T.L.PlaceLiesInLocalDisc p W U := fun U => and_congr_right fun _ => forall₂_congr fun a m => exists_congr fun c => and_congr_right fun _ => imp_congr_left (lt a (aL a m))
  refine ⟨pt, ⟨un.1, (lt s un.1).2 un.2.1, fun a m o => (le _ a).2 ((h _ (div_mem m un.1)).2 ((le _ a).1 (un.2.2 a m ((lt a m).1 o))))⟩, fun a => (h3 a).trans (and_congr_right fun m => by simp only [sz, e a m]), fun a m => (h a (aL a m)).2 (h4 a m),
    fun a m => ⟨(h5 a m).1, fun o => ((h5 a m).2 ((h a m).1 o)).imp fun b q => ⟨q.1, (e _ (sub_mem m (aL b q.1))).trans_lt q.2⟩⟩, ms, φ, k1, fun a => ?_, by simpa only [sz] using k3, by simpa only [sz] using k4⟩
  rw [e a (aL a a.2)]; exact k2 a
theorem abs_eq_of_dk_of_le_one {v' : AbsoluteValue F ℝ} (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (vc' : ∀ c : Qb p, v' (algebraMap _ F c) = ‖c‖) (dk : IsDiscParameter₂ v D L W s) (h : ∀ a ∈ L, a ∈ W.W → v' a ≤ 1) : ∀ a ∈ L, v' a = v a := by
  have p1 : ‖(p : Qb p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  have p0 : 0 < ‖(p : Qb p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have le : ∀ a ∈ L, v a = 1 → v' a ≤ 1 := fun a m o => not_lt.1 fun q => by
    obtain ⟨n, e⟩ := pow_unbounded_of_one_lt ‖(p : Qb p)‖⁻¹ q
    refine (h _ (mul_mem (L.algebraMap_mem p) (pow_mem m n)) (dk.1.2.1 _ (by rwa [map_mul, map_pow, o, one_pow, mul_one, vc]))).not_gt ?_
    rwa [map_mul, map_pow, vc', ← inv_lt_iff_one_lt_mul₀' p0]
  obtain ⟨-, -, h3, -, h5, _, φ, -, k, -⟩ := dk
  have kA : ∀ a ∈ W.A, v' a = v a := fun a m => (eq_or_ne a 0).elim (fun o => by simp [o]) fun a0 => by
    obtain ⟨c, e⟩ : ∃ c : Qb p, ‖c‖ = v a := (k ⟨a, m⟩).2.1.1.elim fun _ e => ⟨_, e⟩
    have x := div_mem ((h3 a).1 m).1 (L.algebraMap_mem c)
    have y : v (a / algebraMap _ F c) = 1 := by rw [map_div₀, vc, e, div_self (v.ne_zero a0)]
    have a1 := le _ x y
    have a2 := le _ (inv_mem x) (by rw [map_inv₀, y, inv_one])
    rw [inv_div] at a2
    rw [map_div₀, vc', e] at a1 a2
    exact ((div_le_one (v.pos a0)).1 a1).antisymm ((div_le_one (v'.pos a0)).1 a2)
  intro a m
  obtain ⟨b, u, b0, w⟩ := (h5 a m).1
  exact mul_right_cancel₀ (v.ne_zero b0) (by rw [← map_mul, ← kA _ w, ← kA _ u, map_mul])
theorem mem_iff_mem_of_dk_of_inv_not_mem {V : ValuationSubring F} (dk : IsDiscParameter₂ v D L W s) (h : ∀ a ∈ W.A, a ∈ V) (k : ∀ a ∈ L, v a < 1 → a ∈ V) (o : s⁻¹ ∉ V) : ∀ a ∈ L, a ∈ V ↔ a ∈ W.W := by
  have s0 : s ≠ 0 := fun z => o (by simp [z])
  have le : ∀ a ∈ L, a ∈ W.W → a ∈ V := fun a m u => by
    obtain ⟨b, q, e⟩ := (dk.2.2.2.2.1 a m).2 u
    simpa using add_mem (k _ (sub_mem m ((dk.2.2.1 b).1 q).1) e) (h b q)
  refine fun a m => ⟨fun u => by_contra fun n => o ?_, le a m⟩
  have := dk.2.1.2.2 _ (inv_mem m) ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr (by rwa [inv_inv])))
  rw [← div_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 s0)), ← map_div₀, W.W.valuation_le_one_iff] at this
  simpa [div_eq_mul_inv, show a ≠ 0 from fun z => n (by simp [z])] using mul_mem u (le _ (div_mem (inv_mem m) dk.2.1.1) this)
theorem exists_conjugate_expansion_extension [IsGalois L F] (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (dk : IsDiscParameter₂ v D L W s) {y : F} (i : IsIntegral W.A y) (y1 : W.valuation y = 1) (H : ∀ σ : F ≃ₐ[L] F, W.valuation (σ y) = 1 → σ y = y) :
    W.valuation (aeval y (derivative (minpoly W.A y))) = 1 ∧ ∃ γ : F ≃ₐ[L] F, ∃ A' ≥ W.A, y ∈ A' ∧ y⁻¹ ∈ A' ∧ (∀ a ∈ A', v (γ a) ≤ 1) ∧ HasIsometricExpansion (v.comp (f := γ.toRingHom) γ.injective) (L⟮y⟯.restrictScalars (Qb p)) A' s := by
  obtain ⟨ms, φ₀, φs, h1⟩ := exists_expansion_hom_valuation_sub_constantCoeff_lt dk
  have ac := h1_c vc dk
  obtain ⟨V, A⟩ := W
  obtain ⟨pt, -, hA, aW, fr, -⟩ := dk
  replace fr := fun a m => (fr a m).1
  have aL : ∀ a ∈ A, a ∈ L := fun a m => ((hA a).1 m).1
  have n0 := fun a => (h1 a).1
  let E := FractionRing (integralSeriesOverFiniteExtensions p)
  have ji := IsFractionRing.injective (integralSeriesOverFiniteExtensions p) E
  let _ : Algebra A L := (A.subtype.codRestrict L fun a => aL _ a.2).toAlgebra
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).2 fun _ _ e => Subtype.ext (congrArg (fun t : L => t.1) e)
  have su : ∀ a : L, ∃ b c : A, a = algebraMap A L b / algebraMap A L c := fun a =>
    let ⟨b, m, o, k⟩ := fr a a.2; ⟨⟨_, k⟩, ⟨b, m⟩, Subtype.ext (mul_div_cancel_right₀ _ o).symm⟩
  have := IsFractionRing.of_field A L su
  have fi : Function.Injective ((algebraMap (integralSeriesOverFiniteExtensions p) E).comp φ₀) := ji.comp ((injective_iff_map_eq_zero φ₀).2 fun a e => Subtype.ext (v.eq_zero.1 (by rw [← n0, e, map_zero])))
  let _ : Algebra L E := (IsFractionRing.lift fi).toAlgebra
  have al : ∀ a : A, algebraMap L E (algebraMap A L a) = algebraMap _ E (φ₀ a) := IsFractionRing.lift_algebraMap fi
  obtain ⟨w₀, e₀⟩ := h1_val _ (isNonarchimedean_integralSeriesGaussNorm (p := p))
  obtain ⟨v', e'⟩ := h1_val _ na
  obtain ⟨w, ew⟩ : ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap _ E a) = w₀ a :=
    ⟨w₀.extendToLocalization (S := nonZeroDivisors _) (fun a m o => nonZeroDivisors.ne_zero m ((integralSeriesGaussNorm p).eq_zero.1 (by rw [← e₀, (w₀.mem_supp_iff a).1 o]; rfl))) E, fun a => Valuation.extendToLocalization_apply_map_apply ..⟩
  have wl : ∀ a : L, w (algebraMap L E a) = v' a := fun a => by
    obtain ⟨b, c, rfl⟩ := su a
    rw [map_div₀, map_div₀, al, al, ew, ew, IntermediateField.coe_div, map_div₀]
    congr 1 <;> exact NNReal.eq (by rw [e₀, e', n0]; rfl)
  have : IsScalarTower A L F := .of_algebraMap_eq' rfl
  have : IsIntegrallyClosed A := (isIntegrallyClosed_iff L).2 fun {x} o => have o' : IsIntegral A x.1 := o.map (IsScalarTower.toAlgHom A L F)
    ⟨⟨x, (hA _).2 ⟨x.2, pt.1 _ (mem_valuationSubring_of_isIntegral_subring V aW o'), fun U z => mem_valuationSubring_of_isIntegral_subring U (fun a m => ((hA a).1 m).2.2 U z) o'⟩⟩, rfl⟩
  have mp := minpoly.isIntegrallyClosed_eq_field_fractions' L i
  have iL : IsIntegral L y := i.tower_top
  have d1 : V.valuation (aeval y (derivative (minpoly A y))) = 1 := by
    classical
    have sp := (Normal.splits inferInstance y : ((minpoly L y).map (algebraMap L F)).Splits)
    have mo := (minpoly.monic iL).map (algebraMap L F)
    rw [← aeval_map_algebraMap L, ← derivative_map, ← mp, aeval_def, eval₂_eq_eval_map, ← derivative_map, sp.eval_root_derivative mo ((mem_roots mo.ne_zero).2 ((eval_map _ _).trans (minpoly.aeval L y))), map_multiset_prod]
    refine Multiset.prod_eq_one ?_
    simp only [Multiset.mem_map]
    rintro _ ⟨_, ⟨r, o, rfl⟩, rfl⟩
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable L y))).mem_erase_iff] at o
    obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' iL.isAlgebraic ((eval_map _ _).symm.trans (mem_roots'.1 o.2).2)
    exact (V.valuation.map_sub_eq_of_lt_left ((((V.valuation_le_one_iff _).2 (mem_valuationSubring_of_isIntegral_subring V aW (i.map (σ.restrictScalars A)))).lt_of_ne (mt (H σ) o.1)).trans_eq y1.symm)).trans y1
  let e : integralSeriesOverFiniteExtensions p →+* Qb p := PowerSeries.constantCoeff.comp (integralSeriesOverFiniteExtensions p).subtype
  obtain ⟨t1, t2⟩ := valuation_aeval_sub_lt_one_and_exists_root (e := e.comp φ₀) aW (fun a => (h1 a).2.2) (mem_valuationSubring_of_isIntegral_subring V aW i)
  obtain ⟨r, r0, r1⟩ := t2 _ (minpoly.monic i) (minpoly.aeval A y)
  have un : ∀ {x} {c : Qb p}, V.valuation x = 1 → V.valuation (x - algebraMap _ F c) < 1 → ‖c‖ = 1 := fun u o => (vc _).symm.trans (a0_v1 pt ((V.valuation.map_eq_of_sub_lt (by rwa [Valuation.map_sub_swap, u])).trans u))
  obtain ⟨Y, eY, Y0⟩ := hensel_exists_root_lift_of_norm_derivative_eq_one _ ((minpoly.monic i).map φ₀) (un y1 r1).le e (fun _ => rfl) (by rwa [Polynomial.map_map]) (un d1 (by
    rw [derivative_map, Polynomial.map_map, ← aeval_algebraMap_apply_eq_algebraMap_eval]; exact t1 _ r1 _))
  obtain ⟨Z, eZ⟩ := (integralSeries_isUnit_of_norm_coeff_zero Y (by rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact (congrArg _ Y0).trans (un y1 r1))).exists_right_inv
  obtain ⟨θ, hθ⟩ : ∃ θ : L⟮y⟯ →ₐ[L] E, θ (AdjoinSimple.gen L y) = algebraMap _ E Y := ⟨_, (adjoin.powerBasis iL).lift_gen _ (by
    rw [adjoin.powerBasis_gen, minpoly_gen, mp, aeval_def, eval₂_map, show (algebraMap L E).comp (algebraMap A L) = (algebraMap _ E).comp φ₀ from RingHom.ext al, ← eval₂_map, eval₂_hom, eY, map_zero])⟩
  obtain ⟨U, hU⟩ := NodalCurveReduction.exists_valuationSubring_prolongation (L⟮y⟯.val : L⟮y⟯ →+* F) (w.comap (θ : L⟮y⟯ →+* E)).valuationSubring
  obtain ⟨γ, hγ⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := L) U v'.valuationSubring (SetLike.ext fun a => (hU (algebraMap L _ a)).trans (by
    change w (θ (algebraMap L _ a)) ≤ 1 ↔ v' a ≤ 1
    rw [θ.commutes, wl]))
  have eq : (w.comap (θ : L⟮y⟯ →+* E)).IsEquiv (v'.comap (γ.toRingHom.comp (L⟮y⟯.val : L⟮y⟯ →+* F))) := Valuation.isEquiv_of_val_le_one fun x => (hU x).symm.trans (hγ _).symm
  have gc : ∀ c : Qb p, v (γ (algebraMap _ F c)) = ‖c‖ := fun c => (congrArg v (γ.commutes (algebraMap _ L c))).trans (vc c)
  let A' := ((algebraMap (integralSeriesOverFiniteExtensions p) E).range.comap (θ : L⟮y⟯ →+* E)).map (L⟮y⟯.val : L⟮y⟯ →+* F)
  have mA : ∀ a ∈ A', a ∈ L⟮y⟯ := fun _ ⟨b, _, e⟩ => e ▸ b.2
  obtain ⟨g, hg⟩ := h1_hom ((θ : L⟮y⟯ →+* E).comp (A'.subtype.codRestrict L⟮y⟯ fun a => mA _ a.2)) _ ji fun ⟨_, b, m, rfl⟩ => m
  have θA : ∀ a : A, θ (algebraMap L _ (algebraMap A L a)) = algebraMap _ E (φ₀ a) := fun a => (θ.commutes _).trans (al a)
  have le : A ≤ A' := fun a m => ⟨_, ⟨_, (θA ⟨a, m⟩).symm⟩, rfl⟩
  have gA : ∀ a m, g ⟨a, le m⟩ = φ₀ ⟨a, m⟩ := fun a m => ji ((hg _).trans (θA ⟨a, m⟩))
  have ng : ∀ a, integralSeriesGaussNorm p (g a) = v (γ a) := fun a => by
    obtain ⟨n, e, -⟩ := exists_first_norm_coeff_eq_iSup (g a)
    have := (eq.eq_iff (r := ⟨a, mA _ a.2⟩) (s := algebraMap L _ (algebraMap _ L (PowerSeries.coeff n (g a).1)))).1 (NNReal.eq (by
      change (w (θ _) : ℝ) = w (θ _)
      rw [θ.commutes, wl, e']
      exact (congrArg (fun t => (w t : ℝ)) (hg a).symm).trans (by rw [ew, e₀]; exact e.symm.trans (vc _).symm)))
    exact (e.symm.trans ((e' _).trans (gc _)).symm).trans ((congrArg NNReal.toReal this).symm.trans (e' _))
  have yA : y ∈ A' := ⟨AdjoinSimple.gen L y, ⟨Y, hθ.symm⟩, rfl⟩
  refine ⟨d1, γ, A', le, yA, ⟨(AdjoinSimple.gen L y)⁻¹, ⟨Z, (eq_inv_of_mul_eq_one_right (by rw [← map_mul, eZ, map_one])).trans ((map_inv₀ θ _).trans (congrArg _ hθ)).symm⟩, rfl⟩, fun a m => (ng ⟨a, m⟩).ge.trans (integralSeriesGaussNorm_le_one _), mA, fun c o => le (ac c o), fun a m => ?_, le ms, (integralSeriesOverFiniteExtensions p).subtype.comp g, (congrArg Subtype.val (gA s ms)).trans φs, fun a => ⟨fun c e => ?_, ?_, ?_⟩⟩
  · have : a ∈ Subfield.closure (A' : Set F) := by
      replace m : a ∈ L⟮y⟯ := m
      induction m using adjoin_induction with
      | mem _ o => exact Subfield.subset_closure (o ▸ yA)
      | algebraMap c =>
        obtain ⟨b, c, rfl⟩ := su c
        exact div_mem (Subfield.subset_closure (le b.2)) (Subfield.subset_closure (le c.2))
      | add _ _ _ _ a b => exact add_mem a b
      | inv _ _ a => exact inv_mem a
      | mul _ _ _ _ a b => exact mul_mem a b
    obtain ⟨b, mb, c, mc, rfl⟩ := Subfield.mem_closure_iff.1 this
    rw [Subring.closure_eq] at mb mc
    obtain rfl | c0 := eq_or_ne c 0
    · exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    · exact ⟨c, mc, c0, by rwa [div_mul_cancel₀ _ c0]⟩
  · obtain ⟨a, m⟩ := a
    obtain rfl : a = _ := e
    exact (congrArg Subtype.val (gA _ (ac c ((gc c).symm.trans_le ((ng ⟨_, m⟩).symm.trans_le (integralSeriesGaussNorm_le_one _)))))).trans ((h1 _).2.1 c rfl)
  · exact ⟨(exists_first_norm_coeff_eq_iSup (g a)).imp fun n e => e.1.trans (ng a), by rintro _ ⟨n, rfl⟩; exact (norm_coeff_le_integralSeriesGaussNorm (g a) n).trans_eq (ng a)⟩
  · obtain ⟨K, _, k⟩ := (g a).2.1
    exact FiniteDimensional.of_injective (inclusion (adjoin_le_iff.2 (Set.range_subset_iff.2 k))).toLinearMap (inclusion_injective (adjoin_le_iff.2 (Set.range_subset_iff.2 k)))
end ProPGrothendieck.MotivicMarkedExtensions.T1.D
