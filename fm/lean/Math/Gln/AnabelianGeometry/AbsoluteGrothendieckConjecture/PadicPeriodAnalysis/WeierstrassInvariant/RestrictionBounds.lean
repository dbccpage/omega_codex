import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem consIndex_eq_finsupp_cons (e n : ℕ) (J : Fin e →₀ ℕ) : consIndex e n J = Finsupp.cons n J := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [consIndex]

theorem consIndex_injective (e n : ℕ) : Function.Injective (consIndex e n) := by
  intro J K h
  rw [consIndex_eq_finsupp_cons, consIndex_eq_finsupp_cons] at h
  simpa using congrArg Finsupp.tail h

theorem polydisc_rad_pos (S : W4Base p Cp G) (i : Fin S.g) : 0 < S.rad i := by
  refine Fin.cases ?_ ?_ i
  · simpa [W4Base.rad] using S.baseElementNeZero
  · intro l; simpa [W4Base.rad] using S.vr'_ne l

theorem radPow_cons (S : W4Base p Cp G) (n : ℕ) (J : Fin S.e →₀ ℕ) :
    (consIndex S.e n J).prod (S.rad · ^ ·) = ‖S.vr‖ ^ n * ∏ l, ‖S.vr' l‖ ^ (J l) := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rw [show (∏ i : Fin S.g, S.rad i ^ (consIndex S.e n J) i) =
      ∏ i : Fin (S.e + 1), S.rad i ^ (consIndex S.e n J) i from rfl, Fin.prod_univ_succ, consIndex_eq_finsupp_cons]
  simp [W4Base.rad]

def specializationTerm (S : W4Base p Cp G) (u0 : Fin S.e → Cp) (h : S.PS) (n : ℕ) (J : Fin S.e →₀ ℕ) :
    Cp :=
  coeff (consIndex S.e n J) h * ∏ l, u0 l ^ J l

def gaussIndexWeight (S : W4Base p Cp G) (h : S.PS) (I : Fin S.g →₀ ℕ) : ℝ :=
  ‖coeff I h‖ * I.prod (S.rad · ^ ·)

theorem coeff_specializeSeries (S : W4Base p Cp G) (u0 : Fin S.e → Cp) (h : S.PS) (t : Fin 1 →₀ ℕ) :
    coeff t (specializeSeries S u0 h) = S.vr ^ (t 0) * ∑' J, specializationTerm S u0 h (t 0) J := rfl

theorem gaussIndexWeight_nonneg (S : W4Base p Cp G) (h : S.PS) (I : Fin S.g →₀ ℕ) : 0 ≤ gaussIndexWeight S h I :=
  mul_nonneg (norm_nonneg _) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradius_prod_pow_pos₂ (polydisc_rad_pos S) I).le

theorem specializationTerm_le (S : W4Base p Cp G) {u0 : Fin S.e → Cp} (hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖)
    (h : S.PS) (n : ℕ) (J : Fin S.e →₀ ℕ) :
    ‖S.vr‖ ^ n * ‖specializationTerm S u0 h n J‖ ≤ gaussIndexWeight S h (consIndex S.e n J) := by
  unfold specializationTerm gaussIndexWeight
  rw [radPow_cons, norm_mul, norm_prod]
  have hp : ∏ l, ‖u0 l ^ J l‖ ≤ ∏ l, ‖S.vr' l‖ ^ J l := by
    refine Finset.prod_le_prod₀ (fun l _ => norm_nonneg _) (fun l _ => ?_)
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hu l) _
  have h2 : 0 ≤ ‖S.vr‖ ^ n := by positivity
  calc ‖S.vr‖ ^ n * (‖coeff (consIndex S.e n J) h‖ * ∏ l, ‖u0 l ^ J l‖)
      ≤ ‖S.vr‖ ^ n * (‖coeff (consIndex S.e n J) h‖ * ∏ l, ‖S.vr' l‖ ^ J l) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) h2
    _ = _ := by ring

theorem specializationTerm_tendsto (S : W4Base p Cp G) {u0 : Fin S.e → Cp}
    (hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖) {h : S.PS} (hr : IsRestricted S.rad h) (n : ℕ) :
    Tendsto (specializationTerm S u0 h n) cofinite (𝓝 0) := by
  have hvr : 0 < ‖S.vr‖ ^ n := pow_pos (norm_pos_iff.mpr S.baseElementNeZero) n
  have hw : Tendsto (fun J => gaussIndexWeight S h (consIndex S.e n J) / ‖S.vr‖ ^ n) cofinite (𝓝 0) := by
    have := (hr.comp (consIndex_injective S.e n).tendsto_cofinite).div_const (‖S.vr‖ ^ n)
    simpa [gaussIndexWeight, Function.comp_def] using this
  refine squeeze_zero_norm (fun J => ?_) hw
  rw [le_div_iff₀ hvr, mul_comm]
  exact specializationTerm_le S hu h n J

theorem specializationTerm_summable (S : W4Base p Cp G) {u0 : Fin S.e → Cp}
    (hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖) {h : S.PS} (hr : IsRestricted S.rad h) (n : ℕ) :
    Summable (specializationTerm S u0 h n) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (specializationTerm_tendsto S hu hr n)

theorem norm_tsum_specializationTerm_le (S : W4Base p Cp G) {u0 : Fin S.e → Cp} (hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖)
    (h : S.PS) (n : ℕ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ J, gaussIndexWeight S h (consIndex S.e n J) ≤ M) :
    ‖S.vr‖ ^ n * ‖∑' J, specializationTerm S u0 h n J‖ ≤ M := by
  have hvr : 0 < ‖S.vr‖ ^ n := pow_pos (norm_pos_iff.mpr S.baseElementNeZero) n
  rw [mul_comm, ← le_div_iff₀ hvr]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hM hvr.le) (fun J => ?_)
  rw [le_div_iff₀ hvr, mul_comm]
  exact (specializationTerm_le S hu h n J).trans (hb J)

theorem norm_coeff_specializeSeries_le_gauss (S : W4Base p Cp G) {u0 : Fin S.e → Cp} (hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖)
    {h : S.PS} (hr : IsRestricted S.rad h) (t : Fin 1 →₀ ℕ) :
    ‖coeff t (specializeSeries S u0 h)‖ ≤ S.gauss h := by
  rw [coeff_specializeSeries, norm_mul, norm_pow]
  exact norm_tsum_specializationTerm_le S hu h (t 0) (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _)
    (fun J => AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hr _)

theorem finsupp_prod_one_pow_eq_one₂ (t : Fin 1 →₀ ℕ) : t.prod (fun _ k => (1 : ℝ) ^ k) = 1 := by
  simp [Finsupp.prod]

theorem ev_restr (S : W4Base p Cp G) {u0 : Fin S.e → Cp} (hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖)
    {h : S.PS} (hr : IsRestricted S.rad h) :
    IsRestricted (fun _ : Fin 1 => (1 : ℝ)) (specializeSeries S u0 h) := by
  unfold IsRestricted
  simp only [finsupp_prod_one_pow_eq_one₂, mul_one]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_norm]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfin : {I | ¬ gaussIndexWeight S h I < ε / 2}.Finite :=
    Filter.eventually_cofinite.mp (hr.eventually (gt_mem_nhds (half_pos hε)))
  have hN' : {t : Fin 1 →₀ ℕ | t 0 ∈ (fun I : Fin S.g →₀ ℕ => I 0) '' {I | ¬ gaussIndexWeight S h I < ε / 2}}.Finite :=
    (hfin.image _).preimage (fun a _ b _ hab => Finsupp.ext fun i => by
      rw [Subsingleton.elim i 0]; exact hab)
  refine Filter.eventually_cofinite.mpr (hN'.subset ?_)
  intro t ht
  simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, abs_norm] at ht ⊢
  by_contra hn
  apply ht
  have : ‖coeff t (specializeSeries S u0 h)‖ ≤ ε / 2 := by
    rw [coeff_specializeSeries, norm_mul, norm_pow]
    refine norm_tsum_specializationTerm_le S hu h (t 0) (by linarith) (fun J => ?_)
    by_contra hJ
    exact hn ⟨consIndex S.e (t 0) J, not_lt.mpr (not_le.mp hJ).le, by simp [consIndex_eq_finsupp_cons]⟩
  linarith

theorem tsum_mem_subfield_of_isClosed {ι : Type*} {F : Subfield Cp} (hF : IsClosed (F : Set Cp)) {f : ι → Cp}
    (hf : ∀ i, f i ∈ F) : ∑' i, f i ∈ F := by
  by_cases hs : Summable f
  · exact hF.mem_of_tendsto hs.hasSum (Eventually.of_forall fun s => sum_mem fun i _ => hf i)
  · rw [tsum_eq_zero_of_not_summable hs]; exact zero_mem F

theorem mem_OP {S : W4Base p Cp G} {F : Subfield Cp} {h : S.PS} (hh : h ∈ S.PolydiscTateAlgebra F) :
    IsRestricted S.rad h ∧ ∀ I, coeff I h ∈ F :=
  ⟨(Subring.mem_inf.mp hh).1, (Subring.mem_inf.mp hh).2⟩

theorem mem_subfield_of_mem_base_field (S : W4Base p Cp G) {F : Subfield Cp} (hF : S.F' ≤ F) {x : Cp} (hx : x ∈ S.K') :
    x ∈ F :=
  hF (S.C_le_F' (S.K'_le_C hx))

theorem ev_coeff_mem (S : W4Base p Cp G) {F : Subfield Cp} (hF : IsClosed (F : Set Cp))
    (hFF : S.F' ≤ F) {u0 : Fin S.e → Cp} (hu : ∀ l, u0 l ∈ S.K') {h : S.PS}
    (hc : ∀ I, coeff I h ∈ F) (t : Fin 1 →₀ ℕ) : coeff t (specializeSeries S u0 h) ∈ F := by
  rw [coeff_specializeSeries]
  refine mul_mem (pow_mem (mem_subfield_of_mem_base_field S hFF S.varrho_mem) _) (tsum_mem_subfield_of_isClosed hF fun J => ?_)
  exact mul_mem (hc _) (prod_mem fun l _ => pow_mem (mem_subfield_of_mem_base_field S hFF (hu l)) _)

theorem unitGaussNormOneVar_specializeSeries_le (S : W4Base p Cp G) {u0 : Fin S.e → Cp} (hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖)
    {h : S.PS} (hr : IsRestricted S.rad h) : unitGaussNormOneVar (specializeSeries S u0 h) ≤ S.gauss h := by
  unfold unitGaussNormOneVar
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _) (fun t => ?_)
  rw [finsupp_prod_one_pow_eq_one₂, mul_one]
  exact norm_coeff_specializeSeries_le_gauss S hu hr t

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
