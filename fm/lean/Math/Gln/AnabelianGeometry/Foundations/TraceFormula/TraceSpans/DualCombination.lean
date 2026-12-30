import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.TwistedTraces
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.DimensionBound
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
def traceSpanOfSystems {N : ℕ} (T : Fin N → Sys C l S) (p : Fin N → Prop) (n : ℕ) : Submodule (PadicAlgCl l) (ClosureCoordinateTuple C → PadicAlgCl l) where
  carrier := {f | ∃ μ : Fin N → PadicAlgCl l, (∀ ρ, ¬ p ρ → μ ρ = 0) ∧ ∀ x ∈ RationalChartPoints C S n, f x = ∑ ρ, μ ρ * (T ρ).tr n x}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨μ, a, b⟩ ⟨ν, c, d⟩
    exact ⟨μ + ν, fun ρ h => by simp [a ρ h, c ρ h], fun x hx => by simp [b x hx, d x hx, add_mul, Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c f ⟨μ, a, b⟩
    exact ⟨c • μ, fun ρ h => by simp [a ρ h], fun x hx => by simp [b x hx, Finset.mul_sum, mul_assoc]⟩
abbrev traceSpanOfDvdDegree {N : ℕ} (T : Fin N → Sys C l S) (n : ℕ) := traceSpanOfSystems T (fun ρ => (T ρ).c ∣ n) n
theorem mem_traceSpanOfSystems_congr {N : ℕ} {T : Fin N → Sys C l S} {p n f g} (h : f ∈ traceSpanOfSystems T p n) (e : ∀ x ∈ RationalChartPoints C S n, g x = f x) : g ∈ traceSpanOfSystems T p n :=
  let ⟨μ, a, b⟩ := h; ⟨μ, a, fun x hx => (e x hx).trans (b x hx)⟩
theorem tr_mem_traceSpanOfSystems {N : ℕ} (T : Fin N → Sys C l S) {p : Fin N → Prop} (n : ℕ) {ρ} (h : p ρ) : (T ρ).tr n ∈ traceSpanOfSystems T p n :=
  ⟨Pi.single ρ 1, fun ρ' x => Pi.single_eq_of_ne (by rintro rfl; exact x h) _, fun x _ => by simp [Pi.single_apply]⟩
theorem sum_mul_mem_traceSpanOfSystems {N : ℕ} {T : Fin N → Sys C l S} {p n} {ι : Type} (s : Finset ι) (c : ι → PadicAlgCl l) (f : ι → ClosureCoordinateTuple C → PadicAlgCl l)
    (h : ∀ i ∈ s, f i ∈ traceSpanOfSystems T p n) : (fun x => ∑ i ∈ s, c i * f i x) ∈ traceSpanOfSystems T p n :=
  mem_traceSpanOfSystems_congr (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ (c i) (h i hi)) fun x _ => by simp
theorem tr_mem_traceSpanOfDvdDegree (av : PointsAndPlaces l ka C S) {N : ℕ} (T : Fin N → Sys C l S) {n : ℕ} (hn : 1 ≤ n) (ρ) : (T ρ).tr n ∈ traceSpanOfDvdDegree T n := by
  by_cases x : (T ρ).c ∣ n
  · exact tr_mem_traceSpanOfSystems T n x
  · exact mem_traceSpanOfSystems_congr (zero_mem _) fun y hy => tr_eq_zero_of_not_dvd av _ hn hy x
theorem system_ev_degree_zero (R : Sys C l S) (z) : R.ev 0 z = 0 := by
  rw [Sys.ev, dif_neg]; rintro ⟨g, s, -, h, -⟩; simp at h
theorem pure_of_forall_norm_ev_eq_one (R : Sys C l S) (h : ∀ (io : PadicAlgCl l →+* ℂ) n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, ∀ a ∈ R.ev n z, ‖io a‖ = 1) : R.Pure := by
  intro io n z hz a ha
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [system_ev_degree_zero] at ha
  · exact h io n hn z hz a ha
theorem frobeniusTwist_mem_rationalChartPoints (av : PointsAndPlaces l ka C S) {n : ℕ} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) (i : ℕ) : th C i z ∈ RationalChartPoints C S n := by
  induction i with
  | zero => convert hz; ext i; simp [th]
  | succ i ih => rw [← frobeniusTwist_frobeniusTwist]; exact ((av.1 n hn).2 _ ih).1
theorem exists_simple_pure_tr_eq_tr_frobeniusTwist (xi : ConjugateInductionRestriction) (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p) (av : PointsAndPlaces l ka C S) (R : Sys C l S) (hR : R.Simple ∧ R.Pure) (i : ℕ) :
    ∃ R' : Sys C l S, (R'.Simple ∧ R'.Pure) ∧ R'.c = R.c ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, R'.tr n z = R.tr n (th C i z) := by
  induction i with
  | zero => exact ⟨R, hR, rfl, fun n _ z _ => by congr 1; ext i; simp [th]⟩
  | succ i ih =>
    obtain ⟨R', a, b, c⟩ := ih
    obtain ⟨U, u1, -, u2, u3⟩ := (xi l ka K C S h hl R').1
    refine ⟨U, ⟨u2 a.1, pure_of_forall_norm_ev_eq_one _ fun io n hn z hz => ?_⟩, u1.trans b, fun n hn z hz => ?_⟩
    · rw [u3 n hn z hz]; exact a.2 io n _ (frobeniusTwist_mem_rationalChartPoints av hn hz 1)
    · rw [Sys.tr, u3 n hn z hz, add_comm, ← frobeniusTwist_frobeniusTwist, ← c n hn _ (frobeniusTwist_mem_rationalChartPoints av hn hz 1)]; rfl
variable (C l) in
def eventuallyInPureSimpleTraceSpan (f : ℕ → ClosureCoordinateTuple C → PadicAlgCl l) : Prop := ∃ (S' : ValuationSubringSet K) (N : ℕ) (R : Fin N → Sys C l S'), S'.Finite ∧ (∀ i, (R i).Simple ∧ (R i).Pure) ∧
  ∀ᶠ n in atTop, f n ∈ traceSpanOfSystems R (fun _ => True) n
theorem eventuallyInPureSimpleTraceSpan_of_tr_eq (hS : S.Finite) (R : Sys C l S) (hR : R.Simple ∧ R.Pure) (f) (e : ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, R.tr n z = f n z) : eventuallyInPureSimpleTraceSpan C l f :=
  ⟨S, 1, fun _ => R, hS, fun _ => hR, (eventually_ge_atTop 1).mono fun n hn => mem_traceSpanOfSystems_congr (tr_mem_traceSpanOfSystems (fun _ => R) n (ρ := 0) trivial) fun x hx => (e n hn x hx).symm⟩
theorem exists_common_list_mem_traceSpanOfDvdDegree (am : ∀ S', S ⊆ S' → S'.Finite → PointsAndPlaces l ka C S' ∧ Mrg l C S') (hS : S.Finite) {ι : Type} [Fintype ι] (f : ι → ℕ → ClosureCoordinateTuple C → PadicAlgCl l) (hf : ∀ i, eventuallyInPureSimpleTraceSpan C l (f i)) :
    ∃ (S' : ValuationSubringSet K) (N : ℕ) (T : Fin N → Sys C l S'), S ⊆ S' ∧ S'.Finite ∧ IsSimplePureDistinctList T ∧ ∀ᶠ n in atTop, ∀ i, f i n ∈ traceSpanOfDvdDegree T n := by
  choose S₂ N₂ R₂ q2 q3 q5 using hf
  obtain ⟨S', s1, s2, s3⟩ : ∃ S' : ValuationSubringSet K, S'.Finite ∧ S ⊆ S' ∧ ∀ i, S₂ i ⊆ S' :=
    ⟨S ∪ ⋃ i, S₂ i, hS.union (Set.finite_iUnion q2), Set.subset_union_left, fun i => (Set.subset_iUnion S₂ i).trans Set.subset_union_right⟩
  obtain ⟨av, mg⟩ := am S' s2 s1
  obtain ⟨M, T, o, κ, t1, t2⟩ := exists_twist_class_representatives av mg (ι := Σ i, Fin (N₂ i)) (fun r => restrictSystemToLargerSet (R₂ r.1 r.2) (s3 _))
    fun r => ⟨(q3 _ r.2).1, fun io n z hz => (q3 _ r.2).2 io n z (XQ_antitone (s3 _) hz)⟩
  refine ⟨S', M, T, s2, s1, t1, eventually_all.2 fun i => ?_⟩
  filter_upwards [q5 i, eventually_ge_atTop 1] with n ⟨μ, _, b⟩ hn
  refine mem_traceSpanOfSystems_congr (sum_mul_mem_traceSpanOfSystems Finset.univ μ (fun r => (R₂ i r).tr n) fun r _ => ?_) fun x hx => b x (XQ_antitone (s3 i) hx)
  exact mem_traceSpanOfSystems_congr (Submodule.smul_mem _ _ (tr_mem_traceSpanOfDvdDegree av T hn _)) ((t2 ⟨i, r⟩).2 n hn)
theorem geoEq_symm {R R' : Sys C l S} (h : R.GeoEq R') : R'.GeoEq R := fun g hg g' e =>
  (h g' (by unfold Sys.geo at *; rw [Set.mem_ofPred_eq, ← e]; exact hg) g e.symm).symm
theorem exists_list_starting_with_traceSpan_le (av : PointsAndPlaces l ka C S) (mg : Mrg l C S) {N : ℕ} (T : Fin N → Sys C l S) (hT : IsSimplePureDistinctList T) (W : Sys C l S) (hW : W.Simple ∧ W.Pure) (c1 : W.c = 1) :
    ∃ (M : ℕ) (U : Fin (M + 1) → Sys C l S), IsSimplePureDistinctList U ∧ U 0 = W ∧ ∀ n, 1 ≤ n → traceSpanOfDvdDegree T n ≤ traceSpanOfDvdDegree U n := by
  let e := Fintype.equivFin {ρ // ¬ (T ρ).GeoEq W}
  refine ⟨_, Fin.cons W fun i => T (e.symm i), ⟨fun i => Fin.cases hW (fun i => hT.1 _) i, fun i j => ?_⟩, rfl, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro x
    · rfl
    · exact absurd (geoEq_symm x) (e.symm j).2
    · exact absurd x (e.symm i).2
    · rw [show i = j from e.symm.injective (Subtype.ext (hT.2 _ _ x))]
  rintro n hn f ⟨μ, -, b⟩
  refine mem_traceSpanOfSystems_congr (sum_mul_mem_traceSpanOfSystems Finset.univ μ (fun r => (T r).tr n) fun r _ => ?_) b
  by_cases x : (T r).GeoEq W
  · by_cases y : (T r).c ∣ n
    · obtain ⟨κ, hκ⟩ := mg.2.1 _ _ (hT.1 r).1 hW.1 x
      refine mem_traceSpanOfSystems_congr (Submodule.smul_mem _ (κ ^ n) (tr_mem_traceSpanOfDvdDegree av _ hn 0)) fun z hz => ?_
      rw [Sys.tr, hκ n hn y (c1 ▸ one_dvd _) z hz, Multiset.sum_map_mul_left]; simp [Sys.tr]
    · exact mem_traceSpanOfSystems_congr (zero_mem _) fun z hz => tr_eq_zero_of_not_dvd av _ hn hz y
  · convert tr_mem_traceSpanOfDvdDegree av _ hn (e ⟨r, x⟩).succ
    simp
theorem exists_combination_eq_ite_card_le {X Om ι : Type} [Nonempty X] [Field Om] [Fintype ι] (a : ι → X → Om) (i₀ : ι) (t : Set X) (h : ∀ w : ι → Om, (∀ y ∈ t, ∑ i, w i * a i y = 0) → w i₀ = 0) :
    ∃ (s : Finset (ι → Om)) (y : (ι → Om) → X) (c : (ι → Om) → Om), s.card ≤ Fintype.card ι ∧ (∀ v ∈ s, y v ∈ t) ∧ ∀ i, ∑ v ∈ s, c v * a i (y v) = if i = i₀ then 1 else 0 := by
  have : Pi.single i₀ 1 ∈ Submodule.span Om ((fun y i => a i y) '' t) := by
    by_contra x
    obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem x inferInstance
    refine f1 (h (fun i => f (Pi.single i 1)) fun y hy => ?_)
    have : f (fun i => a i y) ∈ Submodule.map f (Submodule.span Om ((fun y i => a i y) '' t)) := Submodule.mem_map_of_mem (Submodule.subset_span ⟨y, hy, rfl⟩)
    rw [f2, Submodule.mem_bot, LinearMap.pi_apply_eq_sum_univ] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]; congr 2; ext j; simp [Pi.single_apply, eq_comm]
  obtain ⟨c, c1, c2, c3⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.1 this
  choose! y y1 y2 using fun v (hv : v ∈ c.support) => c2 hv
  refine ⟨c.support, y, c, c1.trans ((Submodule.finrank_le _).trans (by simp)), y1, fun i => ?_⟩
  have := congrFun c3 i
  rw [Finsupp.sum, Finset.sum_apply, Pi.single_apply] at this
  rw [← this]
  exact Finset.sum_congr rfl fun v hv => by rw [show a i (y v) = v i from congrFun (y2 v hv) i]; rfl
end PadicSections.G.FunctionFieldLanglands
