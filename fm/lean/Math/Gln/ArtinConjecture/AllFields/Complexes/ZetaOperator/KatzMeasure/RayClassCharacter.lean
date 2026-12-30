import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.HeckeSeries
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.TateIntegral
noncomputable section
open scoped Classical Pointwise
open NumberField Filter Topology WithZero
namespace ArtinAllFields.Zeta.ZetaKatzMeasure
open ArtinAllFields.Cx Lc RankOneMeasure
open Kron (IsTest IsDist)
open Kron.KroneckerKatzMeasure (dot val_dot ev_dot testOf IsUnitFn padicEmbeddingNorm int1)
open ArtinSoluble.Z.K (Witt CMTypeData)
open ArtinSoluble.Z.K.Ad (val val_eq val_alg ev_idem ev_ext)
open ArtinSoluble.C.Zeta (UnitsAt ord)
open ArtinSoluble.C.Zeta.MixedLevelCochains (Setup IsFund GlobalUnits)
variable {K A Y : Type} [Field K] [NumberField K] [CommGroup A] {P T : Set (Pl K)} {a : (Af K)ˣ} {y : Af K} {ρ : (Af K)ˣ →* A}

open ArtinSoluble.C.Zeta.MixedLevelCochains NumberField.Units in
theorem isFund : IsFund (fundUnit K) := by
  refine ⟨⟨fun i v _ => mem_units_iff_exists.2 ⟨_, rfl⟩ v trivial, fun y hy => ?_⟩, fun m => ?_, fun c hc => ?_⟩
  all_goals
    have u (i) : fundUnit K i = toU (fundSystem K i) := rfl
    have inj : Function.Injective (toU (K := K)) := Units.map_injective RingOfIntegers.coe_injective
  · obtain ⟨y, rfl⟩ := mem_units_iff_exists.1 fun v _ => hy v id
    obtain ⟨z, e, uq⟩ := exist_unique_eq_mul_prod K y
    simp only [u, ← map_zpow, ← map_prod, ← map_div, inj.isOfFinOrder_iff]
    exact ⟨z.2, by rw [e]; simp only [mul_div_cancel_right]; exact z.1.2, fun n hn => congrArg Prod.snd (uq (⟨_, hn⟩, n) (div_mul_cancel _ _).symm)⟩
  · let e : torsion K × (Fin (rank K) → Multiplicative ℤ) →* (𝓞 K)ˣ :=
      (torsion K).subtype.coprod (.mk' (fun n => ∏ i, fundSystem K i ^ (n i).toAdd) (by simp [zpow_add, Finset.prod_mul_distrib]))
    have bij : Function.Bijective e := (Function.bijective_iff_existsUnique _).2 fun y => (existsUnique_congr fun _ => eq_comm).1 (exist_unique_eq_mul_prod K y)
    convert Subgroup.relIndex_map_map_of_injective (f := toU.comp e)
      (.prod ⊥ (.pi .univ fun _ => (AddSubgroup.zmultiples (m : ℤ)).toSubgroup)) ⊤ (inj.comp bij.1) using 1
    · congr 1 <;> ext x
      · have (n : Fin (rank K) → ℤ) : toU.comp e (1, fun i => .ofAdd (n i * m)) = ∏ i, (fundUnit K i ^ m) ^ n i := by
          change toU (1 * ∏ i, fundSystem K i ^ (n i * m)) = _
          simp [u, zpow_mul']
        rw [Subgroup.mem_closure_range_iff_of_fintype]
        refine ⟨fun ⟨n, h⟩ => ⟨(1, fun i => .ofAdd (n i * m)), ⟨rfl, fun i _ => ⟨n i, rfl⟩⟩, (this n).trans h.symm⟩, ?_⟩
        rintro ⟨z, ⟨h1, h2⟩, rfl⟩
        choose n hn using fun i => h2 i trivial
        exact ⟨n, .trans (congrArg (toU.comp e) (a₁ := z) (a₂ := (1, fun i => .ofAdd (n i * m))) (Prod.ext h1 (funext hn).symm)) (this n)⟩
      · rw [mem_units_iff_exists, bij.2.exists]; exact exists_congr fun _ => by simp
    · simp [Subgroup.index_prod, Subgroup.index_pi, torsionOrder]
  · refine Fintype.linearIndependent_iff.1 (isMaxRank_fundSystem K) c (funext fun w => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, dirichletUnitTheorem.logEmbedding_component, smul_eq_mul, mul_left_comm (c _),
      ← Finset.mul_sum, ← InfinitePlace.norm_embedding_eq]
    exact mul_eq_zero_of_right _ (hc _)

theorem ev_cl' (x : (Af K)ˣ) (v) : ev v (cl P x).val = if v ∈ P then ev v x.val else (ev v x.val)⁻¹ := by
  rw [← val_evalUnits, evU_cl]; split_ifs <;> simp [val_evalUnits]

theorem val_cl' (x : (Af K)ˣ) (v) : val v (cl P x).val = if v ∈ P then val v x.val else (val v x.val)⁻¹ := by
  rw [val_eq, ev_cl']; split_ifs <;> simp [val_eq]

theorem coe_princ (x : Kˣ) : (princ x).val = algebraMap K _ x.val := rfl

def ideleOfNegDivisor (a : Pl K →₀ ℤ) : (Af K)ˣ := a.prod fun v n => (unif v)⁻¹ ^ n

theorem val_zpow (x : (Af K)ˣ) (n : ℤ) (v) : val v (x ^ n).val = val v x.val ^ n := map_zpow ((val v).toMonoidHom.comp (Units.coeHom _)) x n

theorem val_idl_eq_exp (a : Pl K →₀ ℤ) (v) : val v (ideleOfNegDivisor a).val = exp (a v) := by
  simp only [ideleOfNegDivisor, Finsupp.prod, Units.coe_prod, map_prod, val_zpow, map_units_inv, valuation_unif]
  rw [Finset.prod_eq_single v (fun w _ n => by simp [n.symm]) (by simp +contextual), if_pos rfl, ← exp_neg, ← exp_zsmul]; simp

open ArtinSoluble.C.Zeta.KoszulCochains (Reps lv) in
theorem existsUnique_reps_isSUnit_div_idl {R} (h : Reps P ∅ R) (x : (Af K)ˣ) : ∃! a : R, ∃ γ, IsSUnit ∅ (x * princ γ / cl P (ideleOfNegDivisor a.1)) := by
  obtain ⟨b, e⟩ : ∃ b : Pl K →₀ ℤ, ∀ v, val v x.val = exp (b v) :=
    ⟨.ofSupportFinite (fun v => log (val v x.val)) ((finite_val x).subset fun v n e => n (by simp [e])), fun v => (exp_log (val_ne x)).symm⟩
  have (a : R) (γ) : IsSUnit ∅ (x * princ γ⁻¹ / cl P (ideleOfNegDivisor a.1)) ↔ ∀ v ∉ (∅ : Set _), lv γ v = a.1 v - (-b) v := forall₂_congr fun v _ => by
    rw [div_eq_mul_inv, Units.val_mul, Units.val_mul, map_mul, map_mul, map_inv, map_units_inv, map_units_inv, e, coe_princ, val_alg, ArtinSoluble.C.Zeta.KoszulCochains.val_eq, val_cl', val_idl_eq_exp,
      ite_eq_right_iff.2 fun m => by simp [h.prime _ a.2 v (.inl m)], inv_inv, ← exp_neg, ← exp_add, ← exp_add, exp_eq_one, Finsupp.neg_apply]
    omega
  refine (existsUnique_congr fun a => inv_surjective.exists.trans (exists_congr (this a))).2 ?_
  obtain ⟨a, m, γ, k⟩ := h.surj (-b)
  refine ⟨⟨a, m⟩, ⟨γ, k⟩, fun c ⟨δ, l⟩ => Subtype.ext (h.inj _ c.2 _ m (δ / γ) fun v n => exp_injective ?_)⟩
  rw [← ArtinSoluble.C.Zeta.KoszulCochains.val_eq, Units.val_div_eq_div_val, map_div₀, ArtinSoluble.C.Zeta.KoszulCochains.val_eq, ArtinSoluble.C.Zeta.KoszulCochains.val_eq, k v n, l v n, ← exp_sub, sub_sub_sub_cancel_right]

theorem coe_glue (h : y ∈ shell T a) : (glue T a y).val = idem T * y + idem Tᶜ * a.val := by rw [glue, dif_pos (isUnit_glue a fun v => (h v).2)]; rfl

theorem ev_shell (h : y ∈ shell T a) (v) : ev v (glue T a y).val = if v ∈ T then ev v y else ev v a.val := ev_glue (isUnit_glue a fun v => (h v).2) v

theorem val_shell (h : y ∈ shell T a) (v) : val v (glue T a y).val = val v a.val := by
  rw [val_eq, ev_shell h]; split_ifs with m; exacts [(h v).2 m, rfl]

variable (P T a) in
def fn [Zero Y] (la : (Af K)ˣ → Y) : Af K → Y := (shell T a).indicator fun y => la (cl P (glue T a y))

theorem class_comp {Z : Type} {la : (Af K)ˣ → Y} (h : IsClassFn T la) (f : Y → Z) : IsClassFn T fun x => f (la x) :=
  ⟨h.1.comp f, fun _ _ => by rw [h.2], fun _ _ u => by rw [h.3 _ _ u]⟩

theorem class_unr {la : (Af K)ˣ → Y} (h : IsClassFn T la) (x) {u : (Af K)ˣ} (o : ∀ v ∈ T, ev v u.val = 1) (k : IsSUnit T u) : la (x * u) = la x := by
  rw [← h.3 x u k, show part Tᶜ u = u from Units.ext (ev_ext fun v => by simp +contextual [ev_part, o])]

theorem loc_unr (h : IsClassFn T ρ) {v} (n : v ∉ T) (x : (Af K)ˣ) : ρ (part {v} x) = ρ (part {v} (unif v)) ^ (-log (val v x.val)) := by
  rw [zpow_neg, eq_inv_iff_mul_eq_one, ← map_zpow, ← map_zpow, ← map_mul, ← map_mul, ← one_mul (part _ _), class_unr h _ (fun w m => ?_) fun w _ => ?_, map_one]
  · rw [ev_part, if_neg fun e : w ∈ ({v} : Set _) => n (e ▸ m)]
  · rw [valuation_part, ite_eq_right_iff]; rintro rfl
    rw [Units.val_mul, map_mul, val_zpow, valuation_unif, if_pos rfl, ← exp_zsmul]; simp [exp_log, exp_neg, -WithZero.inv_exp]

variable (fin : T.Finite)
include fin

theorem exists_lvl {la : (Af K)ˣ → Y} (h : IsClassFn T la) (x) : ∃ n, ∀ u ∈ lvl n T, la (x * u) = la x :=
  (eventually_lvl fin (H := {u | la (x * u) = la x}) (h.1.comp_continuous (continuous_const_mul x) {la x}) fun _ m o =>
    class_unr h x (fun v m => congrArg Units.val (o v m)) fun v _ => (m v).1).exists

theorem isTest_shell (a) : IsTest .univ (shell T a) := by
  rw [show shell T a = a • ball 0 ∅ T by ext; simp [mem_mul_ball, shell]]
  exact test_mul (test_ball Set.finite_empty fin) a

theorem isSch_fn_of_level_invariant [AddCommGroup Y] {la : (Af K)ˣ → Y} (h : ∀ x, ∃ n, ∀ u ∈ lvl n T, la (x * u) = la x) : IsSch .univ (fn P T a la) := by
  have t := isTest_shell fin a
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, .intro t.1 fun _ n => if_neg n, Set.subset_univ _⟩
  by_cases m : y ∈ shell T a
  swap; · exact (t.1.isClosed.isOpen_compl.eventually_mem m).mono fun z n => (if_neg n).trans (if_neg m).symm
  obtain ⟨n, k⟩ := h (cl P (glue T a y))
  filter_upwards [t.2.mem_nhds m, ((test_ball (n := n) fin Set.finite_empty).2.preimage (f := fun z => (glue T a y)⁻¹.val * (idem T * z + idem Tᶜ * a.val))
    (by fun_prop)).mem_nhds (x := y) (by rw [Set.mem_preimage, ← coe_glue m, Units.inv_mul]; exact one_mem_ball)] with z hz b
  rw [Set.mem_preimage, ← coe_glue hz] at b
  simpa [fn, m, hz] using k _ (cl_mem (x := (glue T a y)⁻¹ * glue T a z) (fun v => ⟨by simp [val_shell m, val_shell hz], (b v).2.1⟩) P)

theorem unitFn_fn {la : (Af K)ˣ → ℂ} (h : IsClassFn T la) (ne : P.Nonempty) (lt : P ⊂ T) (one : ∀ v ∈ P, val v a.val = 1) : IsUnitFn P (fn P T a la) := by
  refine ⟨(isSch_fn_of_level_invariant fin (exists_lvl fin h)).1, (isSch_fn_of_level_invariant fin (exists_lvl fin h)).2, fun y n => ?_, fun g u y => ?_⟩
  · have m := Set.mem_of_indicator_ne_zero n
    have {Q : Set (Pl K)} {v} (t : v ∈ T) (q : v ∈ Q) : idem Q • y ≠ 0 := fun e => val_ne (v := v) a <| by
      rw [← (m v).2 t, val_eq]; simpa [ev_idem, q] using congrArg (ev v) e
    obtain ⟨v, t, q⟩ := Set.exists_of_ssubset lt
    exact ⟨⟨this (lt.1 ne.some_mem) ne.some_mem, this t q⟩, fun v k => ((m v).2 (lt.1 k)).trans (one v k)⟩
  replace u (v) := u v trivial
  have e : dot P g⁻¹.val g * y ∈ shell T a ↔ y ∈ shell T a := by simp [shell, val_dot, apply_ite, u]
  by_cases m : y ∈ shell T a
  swap; · exact (if_neg (e.not.2 m)).trans (if_neg m).symm
  rw [fn, Set.indicator_of_mem m, Set.indicator_of_mem (e.2 m), ← h.2 _ g, eq_comm, ← h.3 _ (princ g) fun v _ => (val_alg _).trans (u v)]
  refine congrArg la (Units.ext (ev_ext fun v => ?_))
  have g0 := (map_ne_zero (algebraMap K (v.adicCompletion K))).2 g.ne_zero
  simp only [Units.val_mul, map_mul, ev_cl', ev_shell m, ev_shell (e.2 m), ev_part, ev_dot, coe_princ, ev_alg, Set.mem_compl_iff]
  by_cases k : v ∈ P
  · simp only [k, lt.1 k, not_true, ↓reduceIte, map_units_inv]; field_simp
  · by_cases l : v ∈ T <;> simp only [k, l, not_true, not_false_iff, ↓reduceIte]; field_simp

variable (h : IsClassFn T ρ)
include h

theorem prod_loc (Q : Set (Pl K)) (x : (Af K)ˣ) : ρ (part Q x) = ∏ᶠ v ∈ Q, ρ (part {v} x) := by
  obtain ⟨B, hB⟩ := (fin.union (finite_val x)).exists_finset
  have cut (Q : Set (Pl K)) : ρ (part Q x) = ∏ v ∈ B with v ∈ Q, ρ (part {v} x) := by
    rw [← map_prod, eq_comm, ← class_unr h _ (u := part (Q \ B) x) (fun v m => by simp [ev_part, hB, m]) fun v _ => by simp +contextual [valuation_part, hB]]
    refine congrArg ρ (Units.ext (ev_ext fun v => ?_))
    by_cases a : v ∈ B <;> simp [ev_part, a]
  refine (cut Q).trans (finprod_cond_eq_prod_of_cond_iff _ fun {v} n => ?_).symm
  have : v ∈ B := by_contra fun k => n ((cut _).trans (Finset.prod_eq_one fun w m => by simp at m; exact (k (m.2 ▸ m.1)).elim))
  simp [this]

def ray : ArtinSoluble.C.Zeta.Ray T A where
  loc v := (ρ.comp (part {v})).comp princ
  frob v := ρ (part {v} (unif v))
  unr v n x := (loc_unr h n _).trans (by rw [coe_princ, val_alg]; rfl)
  prod x := by simpa using (prod_loc fin h .univ (princ x)).symm.trans (by simpa using h.2 1 x : ρ (part (K := K) .univ (princ x)) = 1)
  smooth v := by
    obtain ⟨n, k⟩ := exists_lvl fin h 1
    obtain ⟨M, pos, le⟩ := ArtinSoluble.C.Zeta.KoszulCochains.exists_nat (.single v (-n - 1))
    refine ⟨M, by omega, fun x near => ?_⟩
    have : RankOneMeasure.Near n (ev v (princ x).val) := by
      have := ((val_alg _).trans_le (near v rfl)).trans (le v)
      rwa [Finsupp.single_eq_same, val_eq, map_sub, map_sub, map_one, map_one] at this
    simpa using k (part {v} (princ x)) fun w => by
      rw [val_eq, ev_part]; split_ifs with e
      · subst e; exact ⟨this.val, fun _ => this⟩
      · simp

theorem test_ray (le : P ⊆ T) {a : Pl K →₀ ℤ} (z : ∀ v ∈ P, a v = 0) (ne : (T \ P).Nonempty) (f : A → ℂ) :
    (ray fin h).test P f a = testOf P (fn P T (ideleOfNegDivisor a) fun x => f (ρ x)) := by
  ext ⟨l, y⟩
  have e : dot P (y.1 : K)⁻¹ l ∈ shell T (ideleOfNegDivisor a) ↔ l ≠ 0 ∧ ∀ v ∉ P, 0 ≤ ord v l + a v ∧ (v ∈ T → ord v l + a v = 0) := by
    obtain rfl | l0 := eq_or_ne l 0
    · obtain ⟨v, t, n⟩ := ne
      exact iff_of_false (fun m => by simpa [val_dot, n] using ((m v).2 t).symm) (by simp)
    refine (forall_congr' fun v => ?_).trans (and_iff_right l0).symm
    by_cases m : v ∈ P
    · simp [val_dot, m, val_idl_eq_exp, z, y.2 v m]
    rw [val_dot, if_neg m, val_idl_eq_exp, ← exp_log ((v.valuation K).ne_zero_iff.2 l0), exp_le_exp, exp_inj, ord]
    simp only [m, not_false_iff, true_imp_iff, neg_add_eq_zero, le_neg_add_iff_add_le, add_zero]
  rw [ArtinSoluble.C.Zeta.Ray.test]; split_ifs with c
  swap; · exact (if_neg (e.not.2 c)).symm
  have m := e.2 c
  refine (congrArg f ?_).trans (if_pos m).symm
  simp only [ray, MonoidHom.comp_apply, ← prod_loc fin h]
  rw [← (prod_loc fin h Tᶜ (ideleOfNegDivisor a)⁻¹).trans (finprod_mem_congr (g := fun v => ρ (part {v} (unif v)) ^ a v) rfl fun v n => by rw [loc_unr h n]; simp [val_idl_eq_exp]),
    ← map_div, ← map_div]
  refine congrArg ρ (Units.ext (ev_ext fun v => ?_))
  simp only [div_eq_mul_inv, Units.val_mul, map_mul, map_units_inv, ev_part, ev_cl', ev_shell m, ev_dot, coe_princ, ev_alg]
  by_cases k : v ∈ P
  · simp [k, le k]
  · by_cases t : v ∈ T <;> simp [k, t]

end ArtinAllFields.Zeta.ZetaKatzMeasure
