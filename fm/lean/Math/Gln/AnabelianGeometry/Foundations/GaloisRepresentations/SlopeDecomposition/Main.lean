import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.SlopeParts
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.DegreeCharacter
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands
open HE TraceDivisibilityCharacters.KOfA TraceDivisibilityCharacters.KOfC TorsionDistinctUnits DegreeCharacterDensity
namespace SlopeDecompositionMain
theorem retr (Z : Type) [CommRing Z] [IsDomain Z] [CharZero Z] [Module.Finite ℤ Z] : ∃ φ : Z →+ ℤ, φ 1 = 1 := by
  let b := Module.Free.chooseBasis ℤ Z
  let J : Ideal ℤ := LinearMap.range (LinearMap.applyₗ (R := ℤ) (M₂ := ℤ) (1 : Z))
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal J).principal
  have h1 : ∀ i, ∃ n, n * g = b.repr 1 i := fun i => Ideal.mem_span_singleton'.1 (by
    change _ ∈ Submodule.span ℤ {g}; rw [← hg]; exact ⟨b.coord i, rfl⟩)
  choose n hn using h1
  have h2 : IsUnit (algebraMap ℤ Z g) := IsUnit.of_mul_eq_one (∑ i, n i • b i) (by
    rw [← b.sum_repr 1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hn]; simp; ring)
  have h3 : (1 : ℤ) ∈ J := by
    rw [hg]; exact Ideal.mem_span_singleton'.2 (IsLocalHom.map_nonunit g h2).exists_left_inv
  obtain ⟨φ, hφ⟩ := h3
  exact ⟨φ.toAddMonoidHom, hφ⟩
theorem cyc {a : HR.Qb} (h : Cyc a) : IsIntegral ℤ a :=
  (Subring.closure_le (t := (integralClosure ℤ HR.Qb).toSubring)).2 (fun x hx => by
    obtain ⟨n, hn, hx⟩ := hx
    exact IsIntegral.of_pow (R := ℤ) hn (hx ▸ isIntegral_one)) h
variable {p : ℕ} [Fact p.Prime]
theorem nle (j : HR.Qb →+* PadicAlgCl p) {a : HR.Qb} (h : IsIntegral ℤ a) : ‖j a‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := PadicAlgCl p))).mem_of_integral (x := j a) (h.map j.toIntAlgHom).tower_top
  exact this
theorem dle (j : HR.Qb →+* PadicAlgCl p) (E : IntermediateField ℚ HR.Qb) [FiniteDimensional ℚ E] (A : Multiset HR.Qb) (h : ∀ i, A.esymm i ∈ E) (a : HR.Qb) (ha : a ∈ A) :
    (minpoly ℚ_[p] (j a)).natDegree ≤ Module.finrank ℚ E * A.card := by
  have hm : (A.map fun t => X - C t).prod.Monic := monic_multisetProd_X_sub_C A
  obtain ⟨q, q1, q2, q3⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap E HR.Qb) ((lifts_iff_coeff_lifts _).2 fun k => by
    suffices (A.map fun t => X - C t).prod.coeff k ∈ E from ⟨⟨_, this⟩, rfl⟩
    by_cases hk : k ≤ A.card
    · rw [Multiset.prod_X_sub_C_coeff A hk]; exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (h _)
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega)]; exact zero_mem _) hm
  rw [natDegree_multiset_prod_X_sub_C_eq_card] at q2
  have q4 : aeval a q = 0 := by
    rw [aeval_def, ← eval_map, q1]; exact (mem_roots hm.ne_zero).1 (by simpa using ha)
  have iE : IsIntegral E a := ⟨q, q3, q4⟩
  have := IntermediateField.adjoin.finiteDimensional iE
  have : FiniteDimensional ℚ (IntermediateField.adjoin E {a}) := Module.Finite.trans E _
  have : Module.Free E (IntermediateField.adjoin E {a}) := Module.Free.of_divisionRing _ _
  have i : IsIntegral ℚ a := isIntegral_trans a iE
  calc _ ≤ ((minpoly ℚ a).map (algebraMap ℚ ℚ_[p])).natDegree := natDegree_le_of_dvd (minpoly.dvd _ _ (by
        rw [aeval_map_algebraMap]; exact (aeval_algHom_apply j.toRatAlgHom a _).trans (by simp))) (Polynomial.map_ne_zero (minpoly.ne_zero i))
    _ = (minpoly ℚ (IntermediateField.AdjoinSimple.gen E a)).natDegree := by
        rw [natDegree_map, ← minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin E {a}) HR.Qb).injective]; rfl
    _ ≤ Module.finrank ℚ (IntermediateField.adjoin E {a}) := minpoly.natDegree_le _
    _ ≤ _ := by
        rw [← Module.finrank_mul_finrank ℚ E, IntermediateField.adjoin.finrank iE, ← q2]
        exact Nat.mul_le_mul_left _ (natDegree_le_of_dvd (minpoly.dvd _ _ q4) q3.ne_zero)
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [Fact C.p.Prime] {S : ValuationSubringSet K}
def Ine (C : CoordinateChart K) (S : ValuationSubringSet K) (e : ℕ) : Set (ConstantExtensionFixingSubgroup C e) := {g | ∃ s : ValuationSubring (Cl K), s ≠ ⊤ ∧ below s ∉ S ∧ InertAt g.1 s}
theorem exists_matrixRep_with_frobenius_roots (h : IsAdmissibleCurveCoordinates C ka S) (R : Sys C p S) {e : ℕ} (he : R.c = e) : ∃ τ : MatrixRepresentation₂ (PadicAlgCl p) (ConstantExtensionFixingSubgroup C e), τ.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p (Ine C S e)) ∧
    ∀ n, ∀ z ∈ RationalChartPoints C S n, ∀ s (g : ConstantExtensionFixingSubgroup C e), ValuationLiesOverPoint C s z → Fr C.p g.1 s (C.f * n) → R.ev n z = τ.charpolyRoots₂ g⁻¹ := by
  subst he
  obtain ⟨E, a, b⟩ := R.fin
  exact ⟨⟨R.d, R.ρ⟩, fun u v => ⟨R.cont u v, ⟨E, a, fun g => b g u v⟩, fun g ⟨s, x, y, z⟩ => by simp [R.unr s x y g z]⟩,
    fun n z hz s g hs hg => ev_eq h R hz hs g hg⟩
theorem exists_system_of_representation (h : IsAdmissibleCurveCoordinates C ka S) {e : ℕ} (he : 1 ≤ e) (τ : MatrixRepresentation₂ (PadicAlgCl p) (ConstantExtensionFixingSubgroup C e)) (hτ : τ.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p (Ine C S e))) : ∃ R : Sys C p S, R.c = e ∧
    ∀ n, ∀ z ∈ RationalChartPoints C S n, ∀ s (g : ConstantExtensionFixingSubgroup C e), ValuationLiesOverPoint C s z → Fr C.p g.1 s (C.f * n) → R.ev n z = τ.charpolyRoots₂ g⁻¹ := by
  obtain ⟨E, a, b⟩ := common (ι := Fin τ.1 × Fin τ.1) (fun z g => (τ.2 g).val z.1 z.2) fun z => hτ _ _
  let R : Sys C p S := ⟨e, τ.1, he, τ.2, fun u v => (hτ u v).1, ⟨E, a, fun g u v => b (u, v) g⟩, fun s x y g z => by
    ext u v; simpa using (hτ u v).2.2 g ⟨s, x, y, z⟩⟩
  exact ⟨R, rfl, fun n z hz s g hs hg => ev_eq h R hz hs g hg⟩
omit [Fact C.p.Prime] in
theorem okm (h : IsAdmissibleCurveCoordinates C ka S) {S' : ValuationSubringSet K} (a : S ⊆ S') (b : S'.Finite) : IsAdmissibleCurveCoordinates C ka S' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, b, fun V hV => h.2.2.2.2.2.1 V fun x => hV (a x), h.2.2.2.2.2.2⟩
omit [Fact C.p.Prime] in
theorem mem_rationalChartPoints_of_subset {S' : ValuationSubringSet K} (a : S ⊆ S') {n : ℕ} {z : ClosureCoordinateTuple C} (h : z ∈ RationalChartPoints C S' n) : z ∈ RationalChartPoints C S n :=
  ⟨h.1.imp fun _ x => ⟨x.1, fun y => x.2 (a y)⟩, h.2⟩
structure Pt (C : CoordinateChart K) (S : ValuationSubringSet K) (e : ℕ) where
  k : ℕ
  z : ClosureCoordinateTuple C
  g : ConstantExtensionFixingSubgroup C e
  s : ValuationSubring (Cl K)
  hk : 1 ≤ k
  hz : z ∈ RationalChartPoints C S (e * k)
  hs : ValuationLiesOverPoint C s z
  hg : Fr C.p g.1 s (C.f * (e * k))
def Pt.pw [CharP K C.p] {e : ℕ} (x : Pt C S e) (i : ℕ) : Pt C S e := if h : 1 ≤ i then
  ⟨x.k * i, x.z, x.g ^ i, x.s, Nat.mul_pos x.hk h, ⟨x.hz.1, fun u => by simpa [Fx, mul_assoc] using AutomorphismDegreeMod.pow_iter C.p (x.hz.2 u) i 0⟩, x.hs,
    by rw [← mul_assoc e, ← mul_assoc]; exact Nat.mul_pos x.hg.1 h, by simpa [ResiduePowerAction.Acts, ← pow_mul, mul_assoc] using InertiaFrobeniusResidue.acts_pow x.hg.2 i⟩ else x
end SlopeDecompositionMain
open SlopeDecompositionMain
theorem j8b_holds : J8b := by
  rintro ke - hDw hK ka K _ _ _ C _ S j r b e A ok he ⟨⟨E, hE, fE⟩, fA⟩ ⟨S₁, De, h, n₀, s1, s1f, gD, hRP, hh⟩
  set P := ‖(C.p : PadicAlgCl C.p)‖ with hP
  have P0 : 0 < P := norm_pos_iff.2 (by exact_mod_cast ok.1.ne_zero)
  have P1 : P < 1 := by rw [hP, ← map_natCast (algebraMap ℚ_[C.p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  let y : HR.Qbˣ →* (PadicAlgCl C.p)ˣ := Units.map j.toMonoidHom
  obtain ⟨b', hb'⟩ := ((Filter.eventually_all_finset De.coeff.support).2 fun k _ =>
    (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg P0.le e) (pow_lt_one₀ P0.le P1 (by omega))).eventually
      (gt_mem_nhds (mul_pos (pow_pos P0 (b * e)) (norm_pos_iff.2 (y k).ne_zero)))).exists
  obtain ⟨S', N, U, a, ga, s2, s2f, hU, hD⟩ := hDw ka K C S₁ j e b' h (okm ok s1 s1f) he hRP
  have ok' := okm ok (s1.trans s2) s2f
  obtain ⟨i1, i2, hf⟩ := chr ok
  have := AutomorphismDegreeMod.charP_cl (K := K) C.p
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace (ConstantExtensionFixingSubgroup C e) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (gc_open ok he)).isCompact
  choose dg d1 d2 d3 using deg ok he
  choose τ t1 t2 using fun i => exists_matrixRep_with_frobenius_roots ok' (U i) (hU i).1
  have PP : Pts dg (Ine C S' e) (fun x : Pt C S' e => x.g⁻¹) Pt.k Pt.pw :=
    ⟨fun n => ⟨d1 n, d2 n⟩, ((Homeomorph.inv _).surjective.denseRange.dense_image continuous_inv (dense ok' he)).mono (by
      rintro _ ⟨g, ⟨k, z, s, a, b, c, d⟩, rfl⟩; exact ⟨⟨k, z, g, s, a, b, c, d⟩, rfl⟩),
    fun g ⟨s, _, _, hg⟩ n => by
      have := d3 n g 0 fun x hx => by simpa using inertAt_fixes_constants ok.1 hg hx
      simpa using this,
    Pt.hk, fun x n => d3 n x.g x.k fun z ⟨M, hM, hz⟩ => AutomorphismDegreeMod.fr_apply C.p x.hg hM hz,
    fun x i hi => by simp [Pt.pw, hi], fun x i hi => by simp [Pt.pw, hi]⟩
  let Z := Algebra.adjoin ℤ (Set.range fun i => j (a i))
  have : Module.Finite ℤ Z.toSubring := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (by
    rintro _ ⟨i, rfl⟩; exact (cyc (hU i).2).map j.toIntAlgHom)
  obtain ⟨L, hL, hL'⟩ := KrasnerApproximation.bdd (p := C.p) (Module.finrank ℚ E * r)
  have ek : ∀ x : Pt C S' e, 1 ≤ e * x.k := fun x => Nat.mul_pos he x.hk
  obtain ⟨T, π, B, hB, hA⟩ := SlopeParts.main ke.2.2.2.1 hK PP Z.toSubring (retr _) De.coeff.support y De.coeff (by simpa using gD.1)
    (fun i hi k hk H => (gD.2 i hi).2 k hk (by rwa [← _root_.map_div, (Units.map_injective j.injective).isOfFinOrder_iff] at H)) (fun k hk => (gD.2 k hk).1)
    (fun x => (A (e * x.k) x.z).map j) r (P ^ (b * e)) (P ^ (b * e))⁻¹ (by positivity) (by positivity) L hL
    (fun x => by
      have hz := mem_rationalChartPoints_of_subset (s1.trans s2) x.hz
      obtain ⟨f1, -, -, f2⟩ := fA _ (ek x) _ hz
      refine ⟨by simp [f1], fun w hw => ?_⟩
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hw
      obtain ⟨v0, v1, v2⟩ := f2 v hv
      have v1 := nle j v1
      have v2 := nle j v2
      have v0 : 0 < ‖j v‖ := by simpa using v0
      simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, map_inv₀, norm_inv, ← hP, ← mul_assoc] at v1 v2
      refine ⟨hL' _ (f1 ▸ dle j E _ (fE _ (ek x) _ hz) v hv), ?_, ?_⟩
      · rwa [mul_inv_le_iff₀ v0, one_mul, pow_mul] at v2
      · rw [inv_pow, ← pow_mul, ← one_div, le_div_iff₀' (by positivity)]; exact v1)
    (fun x i hi => by
      simp only [Pt.pw, dif_pos hi, ← mul_assoc, (fA _ (ek x) _ (mem_rationalChartPoints_of_subset (s1.trans s2) x.hz)).2.2.1 i hi]
      simp)
    τ t1 (fun i => ⟨j (a i), Algebra.subset_adjoin (R := ℤ) ⟨i, rfl⟩⟩) (fun i => y (ga i)) ((P ^ e) ^ b') (by positivity) hb' n₀
    (fun x hx => by
      have := hD _ (ek x) ⟨_, rfl⟩ _ x.hz
      rw [hh _ (by nlinarith) ⟨_, rfl⟩ _ (mem_rationalChartPoints_of_subset s2 x.hz), Nat.mul_div_cancel_left _ he] at this
      have h1 : ∀ i, (U i).tr (e * x.k) x.z = (τ i).tr x.g⁻¹ := fun i => by
        rw [Sys.tr, t2 i _ _ x.hz _ _ x.hs x.hg]; simpa using (MatrixRepresentation₂.tr_pow (τ i) x.g⁻¹ 1).symm
      rw [← pow_mul, ← pow_mul, mul_left_comm]
      simpa [h1, Finsupp.sum, map_multiset_sum, y] using this)
  choose V V' v1 v2 v3 using fun t : T => hB t.1 t.2
  choose R r1 r2 using fun t => exists_system_of_representation ok' he (V t) (v1 t)
  choose R' r1' r2' using fun t => exists_system_of_representation ok' he (V' t) (v2 t)
  let q := T.equivFin.symm
  refine ⟨S', _, _, fun i => R (q i), fun i => R' (q i), fun i => π (q i), fun i => π (q i), s1.trans s2, s2f, fun i => r1 _, fun i => r1' _, ?_⟩
  rintro _ hn ⟨k, rfl⟩ z hz
  obtain ⟨s, g, hs, hg⟩ := ex_fr ok' hn hz
  let x : Pt C S' e := ⟨k, z, ⟨g, (fr_mem ok he hg).2 ⟨k, by ring⟩⟩, s, Nat.pos_of_mul_pos_left hn, hz, hs, hg⟩
  have := hA x
  rw [← Finset.sum_coe_sort, ← q.sum_comp] at this
  rw [show (A (e * k) z).map j = _ from this, ← Finset.sum_add_distrib, Nat.mul_div_cancel_left _ he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r2 _ _ _ hz s x.g hs hg, r2' _ _ _ hz s x.g hs hg, ← v3 _ x, Multiset.map_add]
end PadicSections.G.FunctionFieldLanglands
