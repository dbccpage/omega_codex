import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalMatching.PairAsymptotics
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.SimpleSystemsOnChart
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Induction
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands.ConjugateConstituents
open HE HR DegreeCharacterDensity ArtinSchreierMonodromy GeometricEquivalenceCharacter SystemDescentIntertwiner SystemDescent 
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
def cj (R : Sys C l S) (σ : GK K) : Sys C l S := ⟨R.c, R.d, R.hc, R.ρ.comp (MulAut.conjNormal σ).toMonoidHom, fun i j => (R.cont i j).comp (continuous_conjNormal_galois σ _),
  R.fin.imp fun E a => ⟨a.1, fun g => a.2 _⟩, fun s hs hb g hg => by exact InductionUnramifiedTrace.unr R σ g hs hb hg _⟩
def HasFiniteDeterminant₂ (R : Sys C l S) : Prop := (Set.range fun g => Matrix.GeneralLinearGroup.det (R.ρ g)).Finite
def HasInducedTraces (W T : Sys C l S) : Prop := W.c = 1 ∧ ∀ n, 1 ≤ n → ∀ z ∈ RationalChartPoints C S n, W.tr n z = ∑ i ∈ Finset.range T.c, T.tr n (th C i z)
theorem Fd_cj₂ {R : Sys C l S} (a : HasFiniteDeterminant₂ R) (σ) : HasFiniteDeterminant₂ (cj R σ) := a.subset (by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩)
theorem geo {E : Type} [Field E] {w : E} {k : ℕ} (hw : IsPrimitiveRoot w k) (n : ℕ) : ∑ a ∈ Finset.range k, (w ^ a) ^ n = if k ∣ n then (k : E) else 0 := by
  simp only [pow_right_comm w _ n]
  split_ifs with x
  · simp [(hw.pow_eq_one_iff_dvd n).2 x]
  · have := mul_geom_sum (w ^ n) k
    rw [pow_right_comm, hw.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero, hw.pow_eq_one_iff_dvd] at this
    exact this.resolve_left x
theorem fd1 {R : Sys C l S} (a : HasFiniteDeterminant₂ R) : ∃ M, 1 ≤ M ∧ ∀ n z, (R.ev n z).prod ^ M = 1 := by
  let H := (Matrix.GeneralLinearGroup.det.comp R.ρ).range
  have : Finite H := a
  refine ⟨Nat.card H, Nat.card_pos, fun n z => ?_⟩
  unfold Sys.ev; split_ifs with u
  · rw [← Matrix.det_eq_prod_roots_charpoly]
    exact congrArg (fun x : H => x.1.val) (pow_card_eq_one' (x := (⟨_, u.choose⁻¹, rfl⟩ : H)))
  · simp
variable [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
def HasMinimalFieldOfDefinition (F : GK K) (T : Sys C l S) : Prop := ∀ b, F ^ b ∈ FunctionStabilizerSubgroup (chi h T) → T.c ∣ b
theorem simple_cj {R : Sys C l S} (hR : R.Simple) (σ) : (cj R σ).Simple := by
  rw [simple_iff h] at hR ⊢
  exact ⟨hR.1, (congrArg _ ((MulAut.conjNormal σ).surjective.range_comp fun w => (pi h R w).val)).trans hR.2⟩
theorem conjugate_eigenvalues_eq (R : Sys C l S) {F} (hF : HasDegreeOnConstants C F 1) (b) {n} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) : (cj R (F ^ b)).ev n z = R.ev n (th C b z) := by
  by_cases hd : R.c ∣ n
  · obtain ⟨s, g, hs, hg⟩ := ex_g h R.hc hn hd hz
    rw [ev_eq h (cj R _) hz hs g hg, InductionUnramifiedTrace.ev_th h R (by simpa using hF.pow b) hz hs hg ((nG _).conj_mem _ (inv_mem g.2) (F ^ b))]; rfl
  · rw [InductionUnramifiedTrace.ev0 h (cj R _) hd, InductionUnramifiedTrace.ev0 h R hd]
theorem conjugate_pow_inj_of_hasMinimalFieldOfDefinition {T : Sys C l S} {F} (m : HasMinimalFieldOfDefinition h F T) (a b : Fin T.c) (e : (cj T (F ^ (a : ℕ))).GeoEq (cj T (F ^ (b : ℕ)))) : a = b := by
  wlog w : a ≤ b generalizing a b
  · exact (this b a (geoEq_symm e) (le_of_not_ge w)).symm
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Fin.le_def.1 w)
  have := Nat.eq_zero_of_dvd_of_lt (m k fun w => ?_) (by omega)
  · omega
  obtain ⟨w, rfl⟩ := (MulAut.conjNormal (F ^ (a : ℕ))).surjective w
  rw [← MulAut.mul_apply, ← map_mul, ← pow_add, ← hk]
  exact (congrFun ((geoEq_iff_character_eq h _ _).1 e) w).symm
theorem hasMinimalFieldOfDefinition_iff (hl : l ≠ C.p) {T : Sys C l S} (hT : T.Simple) {F} (hF : HasDegreeOnConstants C F 1) : HasMinimalFieldOfDefinition h F T ↔ ∀ T' : Sys C l S, T'.Simple → T.GeoEq T' → T.c ∣ T'.c := by
  refine ⟨fun m T' _ e => m _ ((geoEq_iff_character_eq h _ _).1 e ▸ st_c h T' hF), fun m b hb => ?_⟩
  obtain ⟨U, a, u, -, d, -⟩ := core h hl T hT hF
  exact (m U u ((geoEq_iff_character_eq h _ _).2 d)).trans (a b hb)
theorem fd2 (av : PointsAndPlaces l ka C S) (T : Sys C l S) {M c : ℕ} (hM : 1 ≤ M) (hc : 1 ≤ c) (H : ∀ n, 1 ≤ n → c ∣ n → ∀ z ∈ RationalChartPoints C S n, (T.ev n z).prod ^ M = 1) : HasFiniteDeterminant₂ T := by
  have := Continuous.ext_on (dense h T.hc) (f := fun g => (T.ρ g⁻¹).val.det ^ (c * M)) (g := fun _ => 1) (((ct T).comp continuous_inv).matrix_det.pow _) continuous_const (by
    rintro g ⟨j, z, s, hj, hz, hs, hg⟩
    have hn := Nat.mul_pos T.hc hj
    dsimp only
    rw [Matrix.det_eq_prod_roots_charpoly, ← ev_eq h T hz hs g hg, ← H _ (Nat.mul_pos hn hc) (dvd_mul_left _ _) z (((av.1 _ hn).2 z hz).2.1 c),
      (((av.2.2.2.2 T).1 _ hn z hz).1 (dvd_mul_right _ _)).2.2.2 c hc, pow_mul, Multiset.prod_map_pow, Multiset.map_id'])
  refine Set.Finite.of_finite_image ((fin_roots (Nat.mul_pos hc hM)).subset ?_) Units.val_injective.injOn
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  simpa using congrFun this g⁻¹
omit h in
theorem in_ev (av : PointsAndPlaces l ka C S) {W T : Sys C l S} (I : HasInducedTraces W T) {n} (hn : 1 ≤ n) (d : T.c ∣ n) {z} (hz : z ∈ RationalChartPoints C S n) : W.ev n z = ∑ i ∈ Finset.range T.c, T.ev n (th C i z) := by
  obtain ⟨-, r0, -, rp⟩ := ((av.2.2.2.2 W).1 _ hn z hz).1 (I.1 ▸ one_dvd _)
  have t := fun i => ((av.2.2.2.2 T).1 _ hn _ (frobeniusTwist_mem_rationalChartPoints av hn hz i)).1 d
  refine (localSystem_roots_holds _ _ _ r0 (by simp [Multiset.mem_sum, fun i => (t i).2.1])).2 1 fun i hi => ?_
  have := I.2 (n * i) (Nat.mul_pos hn hi) z (((av.1 _ hn).2 z hz).2.1 _)
  simp only [Sys.tr, rp i hi, fun j => (t j).2.2.2 i hi] at this
  rw [this, ← Multiset.coe_mapAddMonoidHom, ← Multiset.coe_sumAddMonoidHom, map_sum, map_sum]
theorem in_fd (av : PointsAndPlaces l ka C S) {W T : Sys C l S} (I : HasInducedTraces W T) (a : HasFiniteDeterminant₂ T) : HasFiniteDeterminant₂ W := by
  obtain ⟨M, m1, m2⟩ := fd1 a
  exact fd2 h av W m1 T.hc fun n hn d z hz => by rw [in_ev av I hn d hz, Multiset.prod_sum, ← Finset.prod_pow]; simp [m2]
theorem per (T : Sys C l S) {n} (hn : 1 ≤ n) {z} (hz : z ∈ RationalChartPoints C S n) (k : ℕ) : ∑ i ∈ Finset.range (T.c * k), T.tr n (th C i z) = k * ∑ i ∈ Finset.range T.c, T.tr n (th C i z) := by
  obtain ⟨F, hF⟩ := exF h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases d : T.c ∣ n
    · rw [add_comm, ← frobeniusTwist_frobeniusTwist, Sys.tr, SimpleSystemsOnChart.per h T hn d (dvd_mul_right _ _) (frobeniusTwist_mem_rationalChartPoints_of_degree (by simpa using hF.pow i) hz), Sys.tr]
    · simp [Sys.tr, InductionUnramifiedTrace.ev0 h T d]
theorem ind (xm : SimpleSystemTraceIndependence) (hl : l ≠ C.p) {ι : Type} [Fintype ι] (U : ι → Sys C l S) (hU : ∀ i, (U i).Simple) (i₀ : ι) (h0 : ∀ j, (U j).GeoEq (U i₀) → j = i₀)
    (w : ℕ → ι → PadicAlgCl l) (H : ∀ᶠ n in atTop, w n i₀ ≠ 0 ∧ ∀ z ∈ RationalChartPoints C S n, ∑ j, w n j * (U j).tr n z = 0) : False := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range fun i => chi h (U i))
  choose r hr using fun x : Fin N => (e.symm x).2
  let o : ι → Fin N := fun i => e ⟨_, i, rfl⟩
  have g : ∀ i, chi h (U i) = chi h (U (r (o i))) := fun i => ((hr _).trans (by simp [o])).symm
  choose κ hκ using fun i => Merging₂.two h _ _ (hU i) (hU _) ((geoEq_iff_character_eq h _ _).2 (g i))
  obtain ⟨n₀, G⟩ := xm l ka K C S h hl S N (fun x => U (r x)) subset_rfl h.2.2.2.2.1 (fun _ => hU _) fun x y u =>
    e.symm.injective (Subtype.ext ((hr x).symm.trans (((geoEq_iff_character_eq h _ _).1 u).trans (hr y))))
  obtain ⟨n₁, H1⟩ := eventually_atTop.1 (H.and ((eventually_ge_atTop n₀).and (eventually_ge_atTop 1)))
  obtain ⟨⟨w0, m⟩, y, hn⟩ := H1 ((∏ ρ, (U ρ).c) * n₁) (Nat.le_mul_of_pos_left _ (Finset.prod_pos fun ρ _ => (U ρ).hc))
  have d : ∀ i, (U i).c ∣ (∏ ρ, (U ρ).c) * n₁ := fun ρ => (Finset.dvd_prod_of_mem (fun ρ => (U ρ).c) (Finset.mem_univ ρ)).mul_right _
  generalize (∏ ρ, (U ρ).c) * n₁ = n at *
  obtain ⟨z, z1, z2⟩ := G _ y fun i => d _
  have r0 : r (o i₀) = i₀ := h0 _ ((geoEq_iff_character_eq h _ _).2 (g _).symm)
  refine z2 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun x => ∑ j with o j = x, w n j * if j = i₀ then 1 else κ j ^ n, fun y => w0 ?_, funext fun j => ?_⟩)
  · have := congrFun y (o i₀)
    rw [Finset.sum_eq_single_of_mem i₀ (by simp) fun j hj x => (x (h0 j ((geoEq_iff_character_eq h _ _).2 (by rw [g j, (Finset.mem_filter.1 hj).2, r0])))).elim] at this
    simpa using this
  · rw [Pi.zero_apply, ← m _ (z1 j).1, ← Finset.sum_fiberwise Finset.univ o]
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => ?_
    obtain rfl := (Finset.mem_filter.1 hi).2
    split_ifs with u
    · rw [u, r0, mul_one]
    · rw [Sys.tr, Sys.tr, hκ i n hn (d _) (d _) _ (z1 j).1, Multiset.sum_map_mul_left, Multiset.map_id', mul_assoc]
theorem hit (xm : SimpleSystemTraceIndependence) (hl : l ≠ C.p) {W T : Sys C l S} (I : HasInducedTraces W T) (hT : T.Simple) {F} (hF : HasDegreeOnConstants C F 1) (m : HasMinimalFieldOfDefinition h F T) {ι : Type} [Fintype ι] (U : ι → Sys C l S) (hU : ∀ i, (U i).Simple)
    (H : ∀ᶠ n in atTop, ∃ w : ι → PadicAlgCl l, ∀ z ∈ RationalChartPoints C S n, W.tr n z = ∑ j, w j * (U j).tr n z) : ∃ j, T.GeoEq (U j) := by
  by_contra! x
  obtain ⟨w, hw⟩ := Filter.Eventually.choice H
  refine ind h xm hl (Sum.elim (fun a : Fin T.c => cj T (F ^ (a : ℕ))) U) (by rintro (a | a); exacts [simple_cj h hT _, hU a]) (.inl ⟨0, T.hc⟩) ?_ (fun n => Sum.elim (-1) (w n)) ?_
  · rintro (a | a) u
    · rw [conjugate_pow_inj_of_hasMinimalFieldOfDefinition h m _ _ u]
    · refine (x a ((geoEq_iff_character_eq h _ _).2 (Eq.trans (funext fun w => ?_) ((geoEq_iff_character_eq h _ _).1 u).symm))).elim
      show _ = chi h T (MulAut.conjNormal (F ^ 0) w)
      simp
  · filter_upwards [hw, eventually_ge_atTop 1] with n a hn
    refine ⟨by simp, fun z hz => ?_⟩
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← a z hz, I.2 n hn z hz, Finset.sum_range]
    simp [Sys.tr, conjugate_eigenvalues_eq h T hF _ hn hz]
end PadicSections.G.FunctionFieldLanglands.ConjugateConstituents
