import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part31
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CharactersAndWeights.SeriesZerosFinite

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField Finset ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.A Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.C (c7H discRadiusOfRootOfUnity discRadiusOfRootOfUnity_spec exists_one_add_eq_pow_mul_one_add_level_succ)
section
open Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {O : Subgroup Y.Q} {P : ValuationSubring T.KK → Prop} {t : T.KK} (h : ProPGrothendieck.CurveTowers.A.P.mxH T v O P t)
include h
theorem exists_mul_mem_regularAtPlacesSubring (M : Submonoid T.KK) (le : ∀ a ∈ M, a ∈ regularAtPlacesSubring P) (e : T.KK) (k : ∀ V, P V → e ∉ V → ∃ a ∈ M, V.valuation a < 1) : ∃ a ∈ M, a * e ∈ regularAtPlacesSubring P := by
  classical
  by_cases e0 : e = 0
  · exact ⟨1, one_mem _, by simp [e0]⟩
  have l1 : ∀ V, P V → ∃ a ∈ M, a * e ∈ V := fun V m => by
    by_cases o : e ∈ V
    · exact ⟨1, one_mem _, by simpa⟩
    obtain ⟨a, a1, a2⟩ := k V m o
    obtain ⟨c, c1, c2⟩ := h.t2 m
    obtain ⟨n, hn⟩ := h.dv m c2 e0
    have t0 : V.valuation (t - algebraMap _ _ c) ≠ 0 := (map_ne_zero _).2 (v.ne_zero_iff.1 (h.t1 c c1 ▸ one_ne_zero))
    refine ⟨_, pow_mem a1 n.natAbs, (V.valuation_le_one_iff _).1 ?_⟩
    rw [map_mul, map_pow, hn]
    refine (mul_le_mul_left (pow_le_pow_left' (h.ur m c2 a a2) _) _).trans ?_
    rw [← zpow_natCast, ← zpow_add₀ t0]
    exact zpow_le_one₀ (zero_lt_iff.2 t0) c2.le (by omega)
  have l2 : ∀ c : Qb p, ∃ a ∈ M, ∀ V, P V → mxE V t c → a * e ∈ V := fun c => by
    by_cases o : ∃ V, P V ∧ mxE V t c
    swap
    · exact ⟨1, one_mem _, fun V a b => absurd ⟨V, a, b⟩ o⟩
    obtain ⟨U, m, o⟩ := o
    have q : ∀ d, ∀ a ∈ M, T.af d a ∈ U := fun d a n => let ⟨V, b, c⟩ := h.mv m d; (c a).2 (le a n V b)
    obtain ⟨a, a1, a2⟩ := isCompact_univ.induction_on (p := fun s : Set Y.Q => ∃ a ∈ M, ∀ d ∈ s, T.af d (a * e) ∈ U) ⟨1, one_mem _, by simp⟩ (fun _ _ i ⟨a, b, c⟩ => ⟨a, b, fun d n => c d (i n)⟩)
      (fun _ _ ⟨a, b, c⟩ ⟨a', b', c'⟩ => ⟨a * a', mul_mem b b', fun d n => n.elim (fun n => by rw [mul_right_comm, map_mul]; exact mul_mem (c d n) (q d _ b'))
        fun n => by rw [mul_assoc, map_mul]; exact mul_mem (q d _ b) (c' d n)⟩) fun d _ => by
      obtain ⟨V, b, c⟩ := h.mv m d
      obtain ⟨a, a1, a2⟩ := l1 V b
      refine ⟨_, mem_nhdsWithin_of_mem_nhds (((T.lin.2 (a * e)).preimage (continuous_const_mul d⁻¹)).mem_nhds (by simp)), a, a1, fun d' n => ?_⟩
      rw [← mul_inv_cancel_left d d', map_mul T.af, RingAut.mul_apply, show T.af (d⁻¹ * d') (a * e) = a * e from n]
      exact (c _).2 a2
    exact ⟨a, a1, fun V b c => let ⟨d, k⟩ := h.cj m b o c; (k _).1 (a2 d trivial)⟩
  choose a a1 a2 using l2
  refine ⟨∏ c ∈ (h.fn e0).toFinset, a c, prod_mem fun c _ => a1 c, fun V m => ?_⟩
  obtain ⟨c, -, c2⟩ := h.t2 m
  by_cases o : V.valuation e = 1
  · exact mul_mem (prod_mem fun c _ => le _ (a1 c) V m) ((V.valuation_le_one_iff _).1 o.le)
  · rw [← prod_erase_mul _ _ ((h.fn e0).mem_toFinset.2 ⟨V, m, c2, o⟩), mul_assoc]
    exact mul_mem (prod_mem fun c _ => le _ (a1 c) V m) (a2 c V m c2)
theorem exists_invariant_mul_mem_regularAtPlacesSubring (e : T.KK) : ∃ β ∈ regularAtPlacesSubring P, (∀ d, T.af d β = β) ∧ v β = 1 ∧ β * e ∈ regularAtPlacesSubring P := by
  obtain ⟨β, ⟨a, b, c⟩, d⟩ := exists_mul_mem_regularAtPlacesSubring h ⟨⟨{β | β ∈ regularAtPlacesSubring P ∧ (∀ d, T.af d β = β) ∧ v β = 1}, fun a b => ⟨mul_mem a.1 b.1, fun d => by rw [map_mul, a.2.1, b.2.1], by rw [map_mul, a.2.2, b.2.2, mul_one]⟩⟩,
    one_mem _, fun d => map_one _, map_one _⟩ (fun a m => m.1) e fun V m _ => by
      obtain ⟨c, c1, c2⟩ := h.t2 m
      refine ⟨_, ⟨fun U n => sub_mem ?_ (SurfaceActionLimitTower.A.place_algebraMap_mem (h.pl n) c), fun d => by rw [map_sub, h.tM, T.lin.1], h.t1 c c1⟩, c2⟩
      exact (h.t2 n).elim fun _ k => SurfaceActionLimitTower.A.mem_place_of_valuation_sub_lt_one₃ (h.pl n) k.2
  exact ⟨β, a, b, c, d⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {τ : Y.Q →* Multiplicative ℤ_[p]}
theorem primitiveRoot_pow_eq_one_iff {ζ : Qb p} {i : ℕ} (z : IsPrimitiveRoot ζ (p ^ i)) (d : Y.Q) : ζ ^ (τ d).toAdd.appr i = 1 ↔ d ∈ OrdinaryCyclicTowerLevel τ i := by
  rw [z.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff]
  exact SetLike.ext_iff.1 (PadicInt.ker_toZModPow i) _
theorem levelSubgroup_antitone {i j : ℕ} (h : i ≤ j) : OrdinaryCyclicTowerLevel τ j ≤ OrdinaryCyclicTowerLevel τ i := fun _ m => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h) m
theorem valuation_eq_one_iff_value_ne_zero {V : ValuationSubring T.KK} (h : IsPlaceTrivialOnConstants (Qb p) V) {a : T.KK} {c : Qb p} (e : mxE V a c) : V.valuation a = 1 ↔ c ≠ 0 :=
  ⟨by rintro o rfl; simp [mxE, o] at e, fun o => ((V.valuation_le_one_iff _).2 (mem_place_of_valuation_sub_lt_one₃ h e)).eq_of_not_lt fun l => o (place_residue_unique h e (by simpa using l))⟩
end
theorem exists_smul_absValue_eq_one (c3 : ProPGrothendieck.CurveTowers.A.P.C3) : ProPGrothendieck.CurveTowers.A.P.ForAllOrdinaryCyclicData fun p _ _ T v _ x ζ τ _ _ W _ => ∀ j u y, IsOrdinaryLevelParameter T x ζ τ W j u → y ^ p ∈ OrdinaryDiscRegularFunctions T x W → y ≠ 0 → (∀ d ∈ OrdinaryLevelSet T v τ j, T.af d (y ^ p) = y ^ p) → ∃ c : Qb p, v (c • y) = 1 := by
  intro p hp Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 t1 W s co wm j u y uk my y0 e
  obtain ⟨c, -, ⟨⟨n, hn⟩, -⟩, -⟩ := (((c3 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 t1 W s co wm).2 j uk.1).2 u uk).2.2.2.2.2 _ my e
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (c n)⁻¹ hp.out.pos
  refine ⟨b, (pow_eq_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 ?_⟩
  rw [← map_pow, smul_pow, abv_smul_eq_norm_mul vc, hb, norm_inv, show ‖c n‖ = _ from hn, inv_mul_cancel₀ (v.ne_zero (pow_ne_zero _ y0))]
theorem exists_root_without_zero_on_disc (ds : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs) (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) (c3 : ProPGrothendieck.CurveTowers.A.P.C3) : ProPGrothendieck.CurveTowers.A.P.ForAllOrdinaryCyclicData fun p _ _ T v _ x ζ τ _ _ W _ => ∀ j u y, IsOrdinaryLevelParameter T x ζ τ W j u → y ∈ OrdinaryDiscRegularFunctions T x W → y ≠ 0 → (∀ d ∈ OrdinaryLevelSet T v τ j, ∃ c : Qb p, c ^ p = 1 ∧ T.af d y = c • y) →
    ∃ E, (∀ d ∈ OrdinaryLevelSet T v τ j, T.af d E = E) ∧ E * y ∈ OrdinaryDiscRegularFunctions T x W ∧ v (E * y) = 1 ∧ ∀ z, IsOrdinaryPointOver T v x W z → ‖z (E * y)‖ = 1 := by
  intro p hp Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 t1 W s co wm j u y uk my y0 ey
  classical
  have pp := hp.out
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  obtain ⟨p1, -, p3, p4⟩ := pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z W s co
  obtain ⟨s0, t, h⟩ := deriv_parameter_ne_zero_and_exists_coord ds pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z W s co
  have sc := exists_smul_absValue_eq_one c3 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 t1 W s co wm j u
  obtain ⟨q1, q2⟩ := c3 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 t1 W s co wm
  obtain ⟨-, q3, q4, q5, q6, q7⟩ := (q2 j uk.1).2 u uk
  let Z : ValuationSubring T.KK → T.KK → ℂ_[p] := fun V a => vl (algebraMap (Qb p) ℂ_[p]) a V
  have pn : ∀ V, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → IsOrdinaryDiscPoint T x W (Z V) := fun V sz => ⟨fun c => placeValue_algebraMap₄ _ sz.1 c, fun a m b n => by
    obtain ⟨c, e⟩ := h.res sz ((p3 a).1 m V sz)
    obtain ⟨c', e'⟩ := h.res sz ((p3 b).1 n V sz)
    simp only [Z, placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e, placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e', placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 (place_valuation_add_sub_lt_one e e'), placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 (place_valuation_mul_sub_lt_one sz.1 e e'), map_add, map_mul, and_self], fun a m l => by
    obtain ⟨c, e, k⟩ := sz.2 a m
    exact ((congrArg _ (placeValue_eq_of_valuation_sub_lt_one₃ _ sz.1 e)).trans (PadicComplex.norm_extends p c)).trans_lt (k l)⟩
  generalize PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W = P at *
  replace p3 : ∀ {a}, a ∈ OrdinaryDiscRegularFunctions T x W ↔ a ∈ regularAtPlacesSubring P := p3 _
  have ze : ∀ {V a} {c : Qb p}, P V → mxE V a c → Z V a = c := fun m e => placeValue_eq_of_valuation_sub_lt_one₃ _ (h.pl m) e
  have cR : ∀ c : Qb p, algebraMap _ _ c ∈ regularAtPlacesSubring P := fun c V m => place_algebraMap_mem (h.pl m) c
  have tR : t ∈ regularAtPlacesSubring P := fun V n => (h.t2 n).elim fun _ k => mem_place_of_valuation_sub_lt_one₃ (h.pl n) k.2
  have uR := p3.1 uk.2.2.1
  have ud : ∀ d, T.af d u = ζ j ^ (τ d).toAdd.appr j • u := fun d => uk.2.1.2 ⟨d, trivial⟩
  have uf : ∀ d ∈ OrdinaryLevelSet T v τ j, ∀ c : Qb p, T.af d (u - algebraMap _ _ c) = u - algebraMap _ _ c := fun d m c => by rw [map_sub, T.lin.1, ud, (primitiveRoot_pow_eq_one_iff (z j).1 d).2 m.2, one_smul]
  have d0 : D u ≠ 0 := by rintro o; simp [o] at q4
  have un : ∀ {V} {b c : Qb p}, P V → mxE V u b → mxE V t c → V.valuation (u - algebraMap _ _ b) = V.valuation (t - algebraMap _ _ c) := fun {V b c} m e e' => by
    refine (h.ur m e' _ e).eq_of_not_lt fun o => ?_
    have π1 := zero_le.trans_lt o
    have π0 := (map_ne_zero _).1 π1.ne'
    have πd : D (t - algebraMap _ _ c) = D t := by simp
    have πR := sub_mem tR (cR c)
    have πf : ∀ d, T.af d (t - algebraMap _ _ c) = t - algebraMap _ _ c := fun d => by rw [map_sub, h.tM, T.lin.1]
    have cj := fun V' n => h.cj (V' := V') m n e'
    have ur := h.ur m e'
    unfold mxE at cj e'
    generalize t - algebraMap _ _ c = π at *
    have ρR : (u ^ p ^ j - algebraMap _ _ b ^ p ^ j) / π ^ 2 ∈ regularAtPlacesSubring P := fun V' n => by
      by_cases l : V'.valuation π < 1
      · obtain ⟨d, k⟩ := cj V' n l
        obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow (⟨u, uR⟩ : regularAtPlacesSubring P) ⟨_, cR b⟩ (p ^ j)
        rw [← k, map_div₀, map_pow, πf, map_sub, map_pow, map_pow, T.lin.1, ud, smul_pow, pow_right_comm, (z j).1.pow_eq_one, one_pow, one_smul,
          show u ^ p ^ j - algebraMap _ _ b ^ p ^ j = (u - algebraMap _ _ b) * w from congrArg Subtype.val hw, mul_div_right_comm, sq, ← div_div]
        refine mul_mem ((V.valuation_le_one_iff _).1 ?_) (w.2 V m)
        rw [map_div₀, div_le_one₀ π1]
        exact ur _ (by rwa [map_div₀, div_lt_one₀ π1])
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (sub_mem (pow_mem (uR V' n) _) (pow_mem (cR b V' n) _)) (pow_mem (not_not.1 fun k => l ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr k))) _)
    have k := congrArg D (div_mul_cancel₀ (u ^ p ^ j - algebraMap _ _ b ^ p ^ j) (pow_ne_zero 2 π0))
    generalize (u ^ p ^ j - algebraMap _ _ b ^ p ^ j) / π ^ 2 = ρ at *
    simp only [D.leibniz, D.leibniz_pow, map_sub, D.map_algebraMap, smul_eq_mul, nsmul_eq_mul, πd, mul_zero, sub_zero] at k
    refine ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 e').resolve_left π0 ?_
    convert (mul_mem (mul_mem (mul_mem (cR ((p ^ j : ℕ) : Qb p)⁻¹) (pow_mem (p3.1 uk.2.2.2.1) (p ^ j - 1))) (p3.1 q3)) (add_mem (mul_mem (add_mem ρR ρR) (p3.1 (p1 t (p3.2 tR)))) (mul_mem πR (p3.1 (p1 ρ (p3.2 ρR)))))) V m using 1
    have n0 : ((p ^ j : ℕ) : T.KK) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ pp.ne_zero)
    have u0 := uk.2.1.1
    rw [map_inv₀, map_natCast, inv_pow]
    field_simp
    linear_combination -k
  obtain ⟨z₀, z1, -⟩ := (q5 1).1 (by simp)
  have me : ∀ e, (∀ V, P V → IsOrdinaryPointOver T v x W (Z V) → e ∈ V) → ∃ H, (H ∈ regularAtPlacesSubring P ∧ (∀ d ∈ DistinguishedElements T v, T.af d H = H) ∧ v H = 1 ∧ ∀ z, IsOrdinaryPointOver T v x W z → ‖z H‖ = 1) ∧ H * e ∈ regularAtPlacesSubring P := fun e k =>
    exists_mul_mem_regularAtPlacesSubring h ⟨⟨{H | H ∈ regularAtPlacesSubring P ∧ (∀ d ∈ DistinguishedElements T v, T.af d H = H) ∧ v H = 1 ∧ ∀ z, IsOrdinaryPointOver T v x W z → ‖z H‖ = 1}, fun a b => ⟨mul_mem a.1 b.1, fun d n => by rw [map_mul, a.2.1 d n, b.2.1 d n],
      by rw [map_mul, a.2.2.1, b.2.2.1, mul_one], fun z n => by rw [(n.1.2.1 _ (p3.2 a.1) _ (p3.2 b.1)).2, norm_mul, a.2.2.2 z n, b.2.2.2 z n, mul_one]⟩⟩,
      one_mem _, fun d _ => map_one _, map_one _, fun z n => by simpa using congrArg norm (n.1.1 1)⟩ (fun a m => m.1) e fun V m o => by
      have : ¬ ∀ a ∈ OrdinaryDiscRegularFunctions T x W, (∀ d ∈ DistinguishedElements T v, T.af d a = a) → W.valuation a < 1 → ‖Z V a‖ < 1 := fun l => o (k V m ⟨pn V m, l⟩)
      push Not at this
      obtain ⟨a, a1, a2, a3, a4⟩ := this
      obtain ⟨c, hc⟩ := h.res m (p3.1 a1 V m)
      have a5 := co.1.1 a ((W.valuation_le_one_iff a).1 a3.le)
      rw [ze m hc, PadicComplex.norm_extends] at a4
      have c1 := le_antisymm ((h.bd m (p3.1 a1) hc).trans a5) a4
      have a6 : ∀ z, IsOrdinaryPointOver T v x W z → ‖z (a - algebraMap _ _ c)‖ = 1 := fun z n => by
        have e : ‖((-c : Qb p) : ℂ_[p])‖ = 1 := by rw [PadicComplex.norm_extends, norm_neg, c1]
        rw [sub_eq_add_neg, ← map_neg, (n.1.2.1 _ a1 _ (p3.2 (cR _))).1, n.1.1, ← e]
        exact norm_eq_of_norm_sub_lt_norm₂ (by rw [add_sub_cancel_right, e]; exact n.2 a a1 a2 a3)
      have a7 := sub_mem (p3.1 a1) (cR c)
      exact ⟨_, ⟨a7, fun d n => by rw [map_sub, a2 d n, T.lin.1], le_antisymm (abv_sub_le_of_le_of_le na a5 ((vc c).trans_le c1.le)) ((a6 _ z1).symm.trans_le ((p4 _ z1.1).1 _ (p3.2 a7))), a6⟩, hc⟩
  have fp : ∀ E, (∀ d ∈ OrdinaryLevelSet T v τ j, T.af d E = E) → ∀ d ∈ OrdinaryLevelSet T v τ j, T.af d ((E * y) ^ p) = (E * y) ^ p := fun E k d n => by
    obtain ⟨c, c1, c2⟩ := ey d n
    rw [map_pow, map_mul, k d n, c2, mul_smul_comm, smul_pow, c1, one_smul]
  have fin : {c : Qb p | ∃ V, P V ∧ IsOrdinaryPointOver T v x W (Z V) ∧ mxE V u c ∧ V.valuation y < 1}.Finite := by
    obtain ⟨c, -, ⟨⟨n, c1⟩, c2⟩, -, c3⟩ := q7 _ (p3.2 (pow_mem (p3.1 my) p)) (by simpa using fp 1 fun _ _ => map_one _)
    refine ((NumberFieldCase₂.finite_zeros_open_disc_of_max_coeff (v.pos (pow_ne_zero p y0)) n (fun n => (c n : ℂ_[p])) (fun n => (PadicComplex.norm_extends p _).trans_le (c2 ⟨n, rfl⟩)) ((PadicComplex.norm_extends p _).trans c1)).preimage
      (f := fun b : Qb p => (b : ℂ_[p]) - 1) fun a _ b _ e => (algebraMap _ ℂ_[p]).injective (sub_left_injective e)).subset ?_
    rintro b ⟨V, m, n, e, l⟩
    have := (c3 _ n).1
    rw [ze m e, ze (c := 0) m (by simpa [mxE] using pow_lt_one₀ zero_le l pp.ne_zero)] at this
    exact ⟨(q5 _).2 ⟨_, n, ze m e⟩, by simpa using this⟩
  have cv : ∀ {V} {c : Qb p}, P V → c ≠ 0 → ∀ a, V.valuation (c • a) = V.valuation a := fun {V c} m o a => by rw [Algebra.smul_def, map_mul, (valuation_eq_one_iff_value_ne_zero (h.pl m) (c := c) (by simp [mxE])).2 o, one_mul]
  have od : ∀ b : Qb p, ∃ n : ℤ, ∀ V, P V → IsOrdinaryPointOver T v x W (Z V) → mxE V u b → V.valuation ((u - algebraMap _ _ b) ^ n * y) = 1 := fun b => by
    by_cases o : ∃ V, P V ∧ IsOrdinaryPointOver T v x W (Z V) ∧ mxE V u b
    swap
    · exact ⟨0, fun V a c d => absurd ⟨V, a, c, d⟩ o⟩
    obtain ⟨U, m, n, e⟩ := o
    obtain ⟨c, -, c1⟩ := h.t2 m
    obtain ⟨i, hi⟩ := h.dv m c1 y0
    refine ⟨-i, fun V m' n' e' => ?_⟩
    obtain ⟨c', -, c2⟩ := h.t2 m'
    obtain ⟨d, -, k⟩ := (q6 _ _ n n').2 ((ze m e).trans (ze m' e').symm)
    obtain rfl : c' = c := (algebraMap _ ℂ_[p]).injective ((ze m' c2).symm.trans ((k t (p3.2 tR)).trans (by rw [Function.comp, h.tM]; exact ze m c1)))
    obtain ⟨d, k⟩ := h.cj m m' c1 c2
    have k1 : ∀ a, U.valuation (T.af d a) < 1 ↔ V.valuation a < 1 := valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d : T.KK →+* T.KK)) k
    have k2 : ∀ a (c : Qb p), mxE U (T.af d a) c ↔ mxE V a c := fun a c => by rw [mxE, mxE, ← k1, map_sub (T.af d), T.lin.1]
    have k3 : Z U ∘ T.af d = Z V := funext fun a => congrArg (fun Q : Qb p → Prop => if h : ∃ c, Q c then algebraMap _ ℂ_[p] h.choose else 0) (funext fun c => propext (k2 a c))
    have b0 : b ≠ 0 := by rintro rfl; simpa using (q5 _).2 ⟨_, n, ze m e⟩
    have dI : d ∈ OrdinaryLevelSet T v τ j := ⟨((q1 _ n.1).2 n d).1 (k3 ▸ n'), (primitiveRoot_pow_eq_one_iff (z j).1 d).1 (mul_eq_right₀ b0 |>.1 (place_residue_unique (h.pl m) (place_valuation_mul_sub_lt_one (h.pl m) (x := algebraMap _ _ (ζ j ^ (τ d).toAdd.appr j)) (by rw [sub_self, map_zero]; exact zero_lt_one) e) (by rw [← Algebra.smul_def, ← ud]; exact (k2 _ _).2 e')))⟩
    obtain ⟨ξ, x1, x2⟩ := ey d dI
    have : U.valuation (T.af d ((u - algebraMap _ _ b) ^ (-i) * y)) = 1 := by
      rw [map_mul, map_zpow₀, uf d dI, x2, mul_smul_comm, cv m (by rintro rfl; simp [pp.ne_zero] at x1), map_mul, map_zpow₀, un m e c1, zpow_neg, ← hi, inv_mul_cancel₀ ((map_ne_zero _).2 y0)]
    exact ((V.valuation_le_one_iff _).2 ((k _).1 ((U.valuation_le_one_iff _).1 this.le))).eq_of_not_lt fun l => ((k1 _).2 l).ne this
  choose n hn using od
  have E1 : ∀ V, P V → IsOrdinaryPointOver T v x W (Z V) → V.valuation ((∏ b ∈ fin.toFinset, (u - algebraMap _ _ b) ^ n b) * y) = 1 := fun V m o => by
    obtain ⟨c, hc⟩ := h.res m (uR V m)
    have : ∀ S : Finset (Qb p), c ∉ S → V.valuation (∏ b ∈ S, (u - algebraMap _ _ b) ^ n b) = 1 := fun S l => by
      rw [map_prod]
      exact prod_eq_one fun b i => by rw [map_zpow₀, (valuation_eq_one_iff_value_ne_zero (h.pl m) (c := c - b) (by simpa [mxE] using hc)).2 (sub_ne_zero.2 (by rintro rfl; exact l i)), one_zpow]
    by_cases l : c ∈ fin.toFinset
    · rw [← prod_erase_mul _ _ l, mul_assoc, map_mul, this _ (notMem_erase _ _), hn c V m o hc, one_mul]
    · rw [map_mul, this _ l, one_mul]
      exact ((V.valuation_le_one_iff _).2 (p3.1 my V m)).eq_of_not_lt fun k => l (fin.mem_toFinset.2 ⟨V, m, o, hc, k⟩)
  have E2 : ∀ d ∈ OrdinaryLevelSet T v τ j, T.af d (∏ b ∈ fin.toFinset, (u - algebraMap _ _ b) ^ n b) = ∏ b ∈ fin.toFinset, (u - algebraMap _ _ b) ^ n b := fun d m => by simp only [map_prod, map_zpow₀, uf d m]
  have E0 : ∏ b ∈ fin.toFinset, (u - algebraMap _ _ b) ^ n b ≠ 0 := prod_ne_zero_iff.2 fun b _ => zpow_ne_zero _ fun o => d0 (by simp [sub_eq_zero.1 o])
  generalize ∏ b ∈ fin.toFinset, (u - algebraMap _ _ b) ^ n b = E at *
  obtain ⟨H, ⟨h1, h2, h3, h4⟩, h5⟩ := me _ fun V m o => (V.valuation_le_one_iff _).1 (E1 V m o).le
  rw [← mul_assoc] at h5
  have h6 : ∀ d ∈ OrdinaryLevelSet T v τ j, T.af d (H * E) = H * E := fun d m => by rw [map_mul, h2 d m.1, E2 d m]
  obtain ⟨c, hc⟩ := sc _ uk (p3.2 (pow_mem h5 p)) (mul_ne_zero (mul_ne_zero (v.ne_zero_iff.1 (h3 ▸ one_ne_zero)) E0) y0) (fp _ h6)
  have yR : c • (H * E * y) ∈ regularAtPlacesSubring P := by rw [Algebra.smul_def]; exact mul_mem (cR c) h5
  obtain ⟨H', ⟨-, -, g3, g4⟩, g5⟩ := me (c • (H * E * y))⁻¹ fun V m o => by
    obtain ⟨b, hb⟩ := h.res m (h1 V m)
    rw [← V.valuation_le_one_iff, map_inv₀, cv m (by rintro rfl; simp at hc), mul_assoc, map_mul, E1 V m o, (valuation_eq_one_iff_value_ne_zero (h.pl m) hb).2 (by rintro rfl; simpa [ze m hb] using h4 _ o), mul_one, inv_one]
  rw [← smul_mul_assoc] at yR hc g5
  refine ⟨_, fun d m => by rw [fieldAction_smul, h6 d m], p3.2 yR, hc, fun z o => (((p4 z o.1).1 _ (p3.2 yR)).trans_eq hc).eq_of_not_lt fun l => ?_⟩
  have := (o.1.2.1 _ (p3.2 g5) _ (p3.2 yR)).2
  rw [inv_mul_cancel_right₀ (v.ne_zero_iff.1 (hc ▸ one_ne_zero))] at this
  refine (mul_lt_one_of_nonneg_of_lt_one_right (((p4 z o.1).1 _ (p3.2 g5)).trans_eq (by rw [map_mul, map_inv₀, hc, g3]; simp)) (norm_nonneg _) l).ne ?_
  rw [← norm_mul, ← this, g4 z o]
theorem c7_of (ls : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists) (ds : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs) (pt : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma) (_ : ProPGrothendieck.CurveTowers.A.P.SheetsOfOneRadius) (_ : ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist) (_ : ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscEquivariance) (_ : ProPGrothendieck.CurveTowers.A.P.C2) (c3 : ProPGrothendieck.CurveTowers.A.P.C3) : ProPGrothendieck.CurveTowers.A.P.C7 := by
  intro p hp Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 t1 W s co wm P k j u ε kj uk hε ⟨a, aI, aτ, aε⟩
  have pp := hp.out
  obtain ⟨p1, -, p3, -⟩ := pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z W s co
  obtain ⟨s0, t, h⟩ := deriv_parameter_ne_zero_and_exists_coord ds pt p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z W s co
  have sc := exists_smul_absValue_eq_one c3 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 t1 W s co wm j u
  have un := exists_root_without_zero_on_disc ds pt c3 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 t1 W s co wm j u
  obtain ⟨-, q2⟩ := c3 p Y T v D x auxiliaryFullCondition na vc mx dx ζ O gd vi z τ T₀ m oy lg ld t0 t1 W s co wm
  obtain ⟨-, -, f2, f3, -⟩ := oy
  obtain ⟨r, rt, rk, -⟩ := f3 ⊤ fun q => ⟨q, trivial, by simp [DistinguishedElements]⟩
  obtain ⟨l1, l2⟩ := ls p Y T v D ζ r x na vc z rt vi (Set.ext_iff.1 rk) gd.1 dx
  generalize PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W = S at *
  replace p3 : ∀ {a}, a ∈ OrdinaryDiscRegularFunctions T x W ↔ a ∈ regularAtPlacesSubring S := p3 _
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  let J : ℕ → Subgroup Y.Q := fun i => r.ker ⊓ OrdinaryCyclicTowerLevel τ i
  have hJ : ∀ {i d}, d ∈ J i ↔ d ∈ OrdinaryLevelSet T v τ i := and_congr_left' (Set.ext_iff.1 rk _)
  have hL : ∀ {i a}, a ∈ fx (Qb p) T.af (J i) ↔ ∀ d ∈ OrdinaryLevelSet T v τ i, T.af d a = a := (tower_mem_fixedField_iff T _ _).trans (forall_congr' fun _ => imp_congr_left hJ)
  have mo : ∀ {A B : Subgroup Y.Q}, A ≤ B → fx (Qb p) T.af B ≤ fx (Qb p) T.af A := fun l a n => (tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 n d (l o)
  have mJ : ∀ {i i'}, i ≤ i' → J i' ≤ J i := fun l => inf_le_inf_left _ (levelSubgroup_antitone l)
  have km : ∀ {i w}, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) i w → w ∈ fx (Qb p) T.af (J i) := fun {i w} o => hL.2 fun d n => (o.2 ⟨d, trivial⟩).trans ((congrArg (· • w) ((primitiveRoot_pow_eq_one_iff (z i).1 d).2 n.2)).trans (one_smul _ _))
  have H : ∀ i w, IsOrdinaryLevelParameter T x ζ τ W i w → c7H v D (fx (Qb p) T.af (J i)) (regularAtPlacesSubring S) w (IsOrdinaryPointOver T v x W) := fun i w o => by
    obtain ⟨-, q3, -, q5, -, q7⟩ := (q2 i o.1).2 w o
    refine ⟨fun z n => ⟨by simpa [PadicComplex.coe_eq] using n.1.1 1, fun a b c d => n.1.2.1 a (p3.2 b) c (p3.2 d)⟩, q5, fun a b c => (q7 a (p3.2 b) (hL.1 c)).imp fun _ k => ⟨k.1, k.2.1, k.2.2.2⟩, fun a b c => ⟨?_,
      hL.2 fun d n => by rw [map_div₀, ← l1, ← l1, hL.1 c d n, hL.1 (km o.2.1) d n]⟩, fun e _ => (exists_invariant_mul_mem_regularAtPlacesSubring h e).imp fun _ k => ⟨k.1, hL.2 fun d _ => k.2.1 d, k.2.2⟩⟩
    rw [← div_mul_div_cancel₀ s0]
    exact mul_mem (p3.1 (p1 a (p3.2 b))) (p3.1 q3)
  obtain ⟨u1, -, u2, -⟩ := (q2 j uk.1).2 u uk
  have kp : ∀ i e, i + e = j → Km T ζ (τ.comp (⊤ : Subgroup _).subtype) i (u ^ p ^ e) := fun i e o => ⟨pow_ne_zero _ uk.2.1.1, fun d => by
    have : ∀ e, ζ (i + e) ^ p ^ e = ζ i := fun e => by
      induction e with
      | zero => simp
      | succ e ih => rw [pow_succ', pow_mul, ← add_assoc, (z _).2, ih]
    rw [map_pow, uk.2.1.2, smul_pow, pow_right_comm, ← o, this, pow_appr_eq_pow_of_toZModPow_eq (z i).1.pow_eq_one ((PadicInt.cast_toZModPow i _ (Nat.le_add_right i e) _).symm.trans (ZMod.cast_natCast (pow_dvd_pow _ (Nat.le_add_right i e)) _))]⟩
  let St : T.KK → OpenSubgroup Y.Q := fun a => ⟨(MulAction.stabilizer _ a).comap T.af, T.lin.2 a⟩
  have sm : ∀ i e, i + e = j → ∀ b ∈ fx (Qb p) T.af (J i), ∃ L ≤ fx (Qb p) T.af (J i), b ∈ L ∧ IsSmoothWithCoordinate v D L (u ^ p ^ e) := fun i e o b n => by
    have le := mo (show J i ≤ (St b ⊓ St (u ^ p ^ e)).toSubgroup from fun d l => ⟨(tower_mem_fixedField_iff T _ _).1 n d l, (tower_mem_fixedField_iff T _ _).1 (km (kp i e o)) d l⟩)
    obtain ⟨w, hw⟩ := (l2 (St b ⊓ St (u ^ p ^ e))).1
    have w1 : v (u ^ p ^ e) = 1 := by rw [map_pow, u1, one_pow]
    have w2 := (tower_mem_fixedField_iff T (St b ⊓ St (u ^ p ^ e)).toSubgroup _).2 fun d l => l.2
    obtain ⟨-, k1, k2⟩ := (s0_holds p _ v D _ Y.odd na vc w hw).2 _ w2
    refine ⟨_, le, (tower_mem_fixedField_iff T _ _).2 fun d l => l.1, k2 ((k1 w1.le).2 (le_antisymm (by simpa [u1] using (hw.2.2.2.2 _ w2).2) ?_))⟩
    have d1 : v (D (u ^ p ^ e)) = v (p ^ e * D u) := by simp [u1]
    obtain rfl | i0 := eq_or_ne i 0
    · rw [d1, ← zero_add e, o, u2]
      refine le_trans ?_ hw.1.2.1
      simpa [dx] using ((f2 (St w) fun d l => hL.1 (le hw.1.1) d ⟨l, by simp [OrdinaryCyclicTowerLevel]⟩).1.2.2.2.2 w ((tower_mem_fixedField_iff T _ _).2 fun _ l => l)).2
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (⟨u, by simpa using add_mem ((W.valuation_le_one_iff _).1 uk.2.2.2.2.le) (one_mem W)⟩ : W) 1 (p ^ e)
    have U : IsOrdinaryLevelParameter T x ζ τ W i (u ^ p ^ e) := ⟨i0, kp i e o, p3.2 (pow_mem (p3.1 uk.2.2.1) _), p3.2 (inv_pow u _ ▸ pow_mem (p3.1 uk.2.2.2.1) _), by
      rw [one_pow] at hc
      rw [show u ^ p ^ e - 1 = (u - 1) * c from congrArg Subtype.val hc, map_mul]
      exact (mul_le_of_le_one_right' (W.valuation_le_one c)).trans_lt uk.2.2.2.2⟩
    have := ((H i _ U).d1 na (le hw.1.1)).trans hw.1.2.1
    rwa [map_div₀, div_le_one (v.pos (by rintro l; simpa [l, -Derivation.leibniz_pow] using ((q2 i i0).2 _ U).2.2.1))] at this
  have xp : ∀ d ∈ J k, d ∈ P → ζ 1 ^ ε d = 1 := fun d n o => (z1.pow_eq_one_iff_dvd _).2 ((hε d (hJ.1 n)).1 o)
  have xm : ∀ d ∈ J k, ∀ d' ∈ J k, ζ 1 ^ ε (d * d') = ζ 1 ^ ε d * ζ 1 ^ ε d' := fun d n d' n' => by
    rw [← pow_add, pow_eq_pow_mod _ z1.pow_eq_one, (hε d (hJ.1 n)).2 d' (hJ.1 n'), ← pow_eq_pow_mod _ z1.pow_eq_one]
  choose i i1 π i2 i3 using fun d : ↥(J k ⊔ P.toSubgroup) => Subgroup.mem_sup_of_normal_right.1 d.2
  have xe : ∀ d, ∀ b ∈ J k, b⁻¹ * d.1 ∈ P → ζ 1 ^ ε (i d) = ζ 1 ^ ε b := fun d b n o => by
    rw [← mul_inv_cancel_left b (i d), xm _ n _ (mul_mem (inv_mem n) (i1 d)), xp _ (mul_mem (inv_mem n) (i1 d)) (by simpa [← i3 d, mul_assoc] using mul_mem o (inv_mem (i2 d))), mul_one]
  have x1 := xp 1 (one_mem _) (one_mem _)
  obtain ⟨y₀, y0, y1⟩ := exists_ne_zero_resolvent_act_eq_smul T ⟨J k ⊔ P.toSubgroup, Subgroup.isOpen_mono le_sup_right P.isOpen⟩ ⟨⟨fun d => ζ 1 ^ ε (i d), (xe 1 1 (one_mem _) (by simp)).trans x1⟩, fun d d' =>
      (xe _ _ (mul_mem (i1 d) (i1 d')) (show _ ∈ P.toSubgroup by simpa [← i3 d, ← i3 d', mul_assoc] using mul_mem (P.isNormal'.conj_mem' _ (i2 d) (i d')) (i2 d'))).trans (xm _ (i1 d) _ (i1 d'))⟩
    (Subgroup.isOpen_mono (H₁ := P.toSubgroup.subgroupOf _) (fun d n => (xe d 1 (one_mem _) (by rw [inv_one, one_mul]; exact n)).trans x1) (P.isOpen.preimage continuous_subtype_val))
  obtain ⟨β, -, b1, b2, b3⟩ := exists_invariant_mul_mem_regularAtPlacesSubring h y₀
  have ei : ∀ i, k ≤ i → ∀ E, (∀ d ∈ OrdinaryLevelSet T v τ i, T.af d E = E) → (∀ d ∈ OrdinaryLevelSet T v τ i, T.af d (E * y₀) = ζ 1 ^ ε d • (E * y₀)) ∧ (E * y₀) ^ p ∈ fx (Qb p) T.af (J i) := fun i l E o =>
    have e : ∀ d ∈ OrdinaryLevelSet T v τ i, T.af d (E * y₀) = ζ 1 ^ ε d • (E * y₀) := fun d n => by
      have n' := mJ l (hJ.2 n)
      rw [map_mul, o d n, ← mul_smul_comm, ← xe ⟨d, le_sup_left (a := J k) n'⟩ d n' (by simp)]
      exact congrArg _ (y1 ⟨d, _⟩)
    ⟨e, hL.2 fun d n => by rw [map_pow, e d n, smul_pow, pow_right_comm, z1.pow_eq_one, one_pow, one_smul]⟩
  have b0 := mul_ne_zero (v.ne_zero_iff.1 (b2 ▸ one_ne_zero)) y0
  obtain ⟨c, hc⟩ := sc _ uk (p3.2 (pow_mem b3 p)) b0 (hL.1 (ei j (by omega) β fun d _ => b1 d).2)
  obtain ⟨E, E1, E2, E3, E4⟩ := un _ uk (p3.2 b3) b0 fun d n => ⟨_, by rw [pow_right_comm, z1.pow_eq_one, one_pow], (ei j (by omega) β fun d _ => b1 d).1 d n⟩
  obtain ⟨r0, r1, -⟩ := discRadiusOfRootOfUnity_spec z1
  have ch : ∀ e e', k + e + e' = j → ∃ g ∈ fx (Qb p) T.af (J (k + e)), ∃ Z ∈ fx (Qb p) T.af (J (k + e)), (c • (β * y₀)) ^ p = g ^ p * (1 + Z) ∧ v g = 1 ∧ v Z ≤ discRadiusOfRootOfUnity (ζ 1) e ^ p := fun e => by
    induction e with
    | zero => exact fun _ _ => ⟨1, one_mem _, _, sub_mem (show (c • (β * y₀)) ^ p ∈ _ by rw [smul_pow]; exact smul_mem _ (ei k le_rfl β fun d _ => b1 d).2) (one_mem _), by simp, map_one _,
        (abv_sub_le_of_le_of_le na (by rw [map_pow, hc, one_pow]) v.map_one.le).trans r0⟩
    | succ e ih =>
      intro e' o
      obtain ⟨g, g1, Z, g2, g3, g4, g5⟩ := ih (e' + 1) (by omega)
      obtain ⟨L, le, mZ, k1⟩ := sm _ (e' + 1) (by omega) Z g2
      have le' := mo (mJ (show k + e ≤ k + (e + 1) by omega))
      rw [pow_succ, pow_mul] at k1
      obtain ⟨g', k2, Z', k3, k4, k5, k6⟩ := exists_one_add_eq_pow_mul_one_add_level_succ na vc s0_holds Y.odd (le.trans le') k1 (km (kp _ _ o)) (by rw [map_pow, u1, one_pow]) mZ (by simpa [hc, g4] using (congrArg v g3).symm) (r1 e).1.le g5
      exact ⟨_, mul_mem (le' g1) k2, Z', k3, by rw [g3, k4, mul_pow, mul_assoc], by rw [map_mul, g4, k5, mul_one], (r1 e).2.1 ▸ k6⟩
  obtain ⟨e, rfl⟩ : ∃ e, j = k + (e + 2) := ⟨j - k - 2, by omega⟩
  obtain ⟨g₀, g1, G₀, g2, g3, g4, g5⟩ := ch (e + 2) 0 rfl
  obtain ⟨E5, E6⟩ := ei (k + (e + 2)) (by omega) (E * β) fun d n => by rw [map_mul, E1 d n, b1]
  rw [mul_assoc] at E5 E6
  have c0 : c ≠ 0 := by rintro rfl; simp at hc
  have e1 : E * (β * y₀) = c⁻¹ • E * c • (β * y₀) := by rw [smul_mul_smul_comm, inv_mul_cancel₀ c0, one_smul]
  have e2 : v (c⁻¹ • E) = 1 := by rwa [e1, map_mul, hc, mul_one] at E3
  have e3 : (E * (β * y₀)) ^ p = (c⁻¹ • E * g₀) ^ p * (1 + G₀) := by rw [e1, mul_pow, g3, mul_pow, mul_assoc]
  generalize E * (β * y₀) = y at *
  have y2 := v.ne_zero_iff.1 (E3 ▸ one_ne_zero)
  obtain ⟨L, le, mf, k1⟩ := sm _ 0 rfl _ E6
  rw [pow_zero, pow_one] at k1
  obtain ⟨g, k2, G, k3, η, k4, k5, rfl | ⟨k6, k7, k8⟩⟩ := kummerNormalForm_holds p _ v D L Y.odd na vc u _ k1 z1 _ mf (pow_ne_zero _ y2)
  · have g0 : g ≠ 0 := by rintro rfl; simp [pp.ne_zero, y2] at k4
    have aJ : a ∈ OrdinaryLevelSet T v τ (k + (e + 2)) := ⟨aI, by simp [OrdinaryCyclicTowerLevel, aτ]⟩
    have := a5_et na (z1.map_of_injective (algebraMap _ T.KK).injective) (by rw [← map_one (algebraMap (Qb p) T.KK), ← map_sub, vc]; exact (norm_sub_one_pos_and_lt_one z1).2) k5 (y := y / g)
      (by rw [div_pow, k4, mul_div_cancel_left₀ _ (pow_ne_zero _ g0), Algebra.smul_def]; simp) (T.af a) (T.lin.1 a _) (hL.1 (div_pow y g p ▸ div_mem E6 (pow_mem (le k2) p)) a aJ) aI
    rw [RingHom.coe_coe, map_div₀, hL.1 (le k2) a aJ, E5 a aJ, div_left_inj' g0] at this
    exact absurd ((z1.pow_eq_one_iff_dvd _).1 (smul_left_injective _ y2 (this.trans (one_smul _ _).symm))) aε
  have k9 : v (η ^ p • G) ≤ ‖η‖ ^ p := by rw [abv_smul_eq_norm_mul vc, norm_pow]; exact mul_le_of_le_one_right (by positivity) k5
  have G1 : v (1 + η ^ p • G) = 1 := by
    rcases k7.eq_or_lt with o | o
    · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-(η ^ p)⁻¹) pp.pos
      refine le_antisymm (abv_add_le_of_le_of_le na v.map_one.le (k9.trans (pow_le_one₀ (norm_nonneg _) k7))) ((k8.2.2 _ (L.algebraMap_mem b)).trans_eq ?_)
      rw [← one_mul (v _), ← one_pow p, ← o, ← norm_pow, ← abv_smul_eq_norm_mul vc, ← map_pow, hb, map_neg, sub_neg_eq_add, smul_add, Algebra.algebraMap_eq_smul_one, smul_inv_smul₀ (pow_ne_zero _ (norm_ne_zero_iff.1 (o ▸ one_ne_zero))), add_comm]
    · exact (abv_eq_of_abv_sub_lt₂ na (by simpa using k9.trans_lt (pow_lt_one₀ (norm_nonneg _) o pp.ne_zero))).trans v.map_one
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
  obtain ⟨g', a', n, A1, A2⟩ := (H _ u uk).nf na z1 (p3.1 E2) E6 E3 E4 (r1 e).2.2.2 ⟨mul_mem (smul_mem _ (hL.2 E1)) g1, g2, by rw [map_mul, e2, g4, mul_one], e3⟩
    ⟨le k2, smul_mem _ (le k3), (pow_eq_one_iff_of_nonneg (v.nonneg _) pp.ne_zero).1 (by simpa [E3, G1] using (congrArg v k4).symm), k4⟩ (g5.trans_eq (r1 _).2.2.1) k6 k9 (by
      rw [D.map_smul, map_div₀, abv_smul_eq_norm_mul vc, (((s0_holds p _ v D _ Y.odd na vc u k1).2 G k3).2.1 k5).1 k8, mul_div_cancel_right₀ _ (v.ne_zero k1.2.2.2.1), norm_pow])
  exact ⟨y, g', a', n, ⟨E2, E5, A1⟩, A2.1, A2.2.trans_eq (congrArg _ (by rw [inv_pow]; field_simp; ring))⟩
end ProPGrothendieck.CurveTowers.A.P
