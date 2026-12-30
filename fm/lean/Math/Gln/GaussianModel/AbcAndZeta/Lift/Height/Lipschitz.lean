import Gln.ForMathlib.ValuedLattice.RealFiltration.LimitLattice
import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.Rules
import Gln.GaussianModel.AbcAndZeta.Lift.Height.Limit
import Gln.GaussianModel.AbcAndZeta.Lift.FibreHeight.Limit
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone EuclideanCone.Ultralimit ModP Filter FastGrowingBounds
  Topology ParabolicBundle Finset
open scoped NNReal RealInnerProductSpace House

noncomputable section

open RealFiltration in
theorem AdelicModel.IsDefinableFiltration.truncate {F : Type} [Field F] [NumberField F]
    {A : AdelicModel F} {y : A.M.Filtration} {r h : ℝ} (hy : A.IsDefinableFiltration y r h)
    (R : ℝ≥0) :
    A.IsDefinableFiltration (y.truncate R) R h := by
  obtain ⟨𝒟, finite_𝒟, top, bot, steps⟩ := hy.isFinite.exists_stepsIn
  have finite : (y.truncate R).IsFinite := (steps.truncate top bot R).isFinite finite_𝒟
  refine ⟨finite, y.isBounded_truncate R,
    hy.stepsIn.truncate A.degree.top_mem A.bot_mem_definableSubspaces R, hy.height_le.trans' ?_⟩
  have deg_le (a) : A.deg (y.step a) ≤ A.deg ((y.truncate R).step a) := by
    rw [step_truncate]
    split_ifs <;> simp [A.degree.deg_top, A.degree.deg_bot, A.deg_nonpos]
  exact neg_le_neg <| MeasureTheory.integral_mono
    (hy.isFinite.integrable_layerCakeIntegrand _)
    (finite.integrable_layerCakeIntegrand _) fun a => sub_le_sub_right (deg_le a) _

namespace FiltrationCone

variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F} {c c' : ℝ} {Λ Λ' G R : ℝ≥0}
  {T : A → ℝ} {x y ξ : A} {ι : Type} [Fintype ι] {b : ι → OnePoint (𝓞 F)} {s : 𝓞 F}
  {μ : ι ↪ OnePoint F} (integral : ∀ v, μ v = (b v).map (algebraMap _ F))
  (off : ↑(s : F) ∉ Set.range μ)

theorem isBoundedDefinableLimit_truncate (mem : (ξ, c) ∈ limitHeightBounds A) (R : ℝ≥0) :
    IsBoundedDefinableLimit R c (ξ.truncate R) :=
  let ⟨_, _, b, hy, hb, word⟩ := mem
  ⟨_, b, hy.truncate R, hb, fun k => (word k).truncate R⟩

theorem zero_mem_limitHeightBounds : (0, 0) ∈ limitHeightBounds A :=
  ⟨0, _, _, .zero, tendsto_const_nhds, fun _ => by simpa using .zero⟩

instance : Nonempty (limitHeightBounds A) := ⟨_, zero_mem_limitHeightBounds⟩

variable (Λ T x) in
def lipschitzHeight : ℝ := ⨅ q : limitHeightBounds A, q.1.2 - T q.1.1 + Λ * dist q.1.1 x

theorem le_lipschitzHeight {g : A → ℝ} (lipschitz : LipschitzWith Λ g)
    (le : ∀ ξ c, (ξ, c) ∈ limitHeightBounds A → g ξ ≤ c - T ξ) : g x ≤ lipschitzHeight Λ T x :=
  le_ciInf fun ⟨⟨ξ, c⟩, mem⟩ => by grw [← le ξ c mem, lipschitz.le_add_mul x ξ, dist_comm]

theorem IsLocalSum.lipschitzWith (hT : IsLocalSum G T) : LipschitzWith G T :=
  .of_le_add_mul G fun ξ η => sub_le_iff_le_add'.1 (hT.sub_le ξ η)

section Moved

variable [hT : IsLocalSum Λ T]

local notation "H" => lipschitzHeight Λ T

theorem lipschitzHeight_le (mem : (ξ, c) ∈ limitHeightBounds A) : H x ≤ c - T ξ + Λ * dist ξ x :=
  ciInf_le ⟨-T x, Set.forall_mem_range.2 fun q => by
    linarith [q.2.choose_spec.nonneg, hT.sub_le q.1.1 x]⟩ (⟨_, mem⟩ : limitHeightBounds A)

theorem lipschitzHeight_le_add_dist : H x ≤ H y + Λ * dist x y := by
  refine sub_le_iff_le_add.1 (le_ciInf fun ⟨⟨ξ, c⟩, mem⟩ => ?_)
  grw [lipschitzHeight_le mem, dist_triangle_right ξ x y]
  exact le_of_eq (by ring)

theorem lipschitzWith_lipschitzHeight : LipschitzWith Λ H :=
  .of_le_add_mul Λ fun _ _ => lipschitzHeight_le_add_dist

@[fun_prop]
theorem continuous_lipschitzHeight : Continuous H := lipschitzWith_lipschitzHeight.continuous

theorem lipschitzHeight_map_le {f : A → A} {t : ℝ≥0}
    (dist_le : ∀ ξ, dist (f ξ) (f x) ≤ t * dist ξ x) (eq : ∀ ξ, T (f ξ) = t * T ξ)
    (maps : ∀ ξ c, (ξ, c) ∈ limitHeightBounds A → (f ξ, t * c) ∈ limitHeightBounds A) :
    H (f x) ≤ t * H x := by
  refine (le_ciInf fun ⟨⟨ξ, c⟩, mem⟩ => ?_).trans_eq (Real.mul_iInf_of_nonneg t.coe_nonneg _).symm
  grw [lipschitzHeight_le (maps ξ c mem), dist_le, eq]
  exact le_of_eq (by ring)

theorem lipschitzHeight_smul (t : ℝ≥0) : H (t • x) = t * H x := by
  have le (t : ℝ≥0) (x : A) : H (t • x) ≤ t * H x :=
    lipschitzHeight_map_le (f := (t • ·)) (fun _ => (dist_smul_smul ..).le) (hT.map_smul t)
      fun _ _ ⟨_, bounded⟩ => ⟨_, bounded.smul t⟩
  refine (le t x).antisymm ?_
  obtain rfl | pos := eq_zero_or_pos t
  ·
    have double : H 0 ≤ 2 * H 0 := by simpa using le 2 0
    rw [EuclideanCone.zero_smul, NNReal.coe_zero]
    linarith
  · calc t * H x = t * H (t⁻¹ • t • x) := by rw [inv_smul_smul₀ pos.ne']
      _ ≤ t * (t⁻¹ * H (t • x)) := by grw [le t⁻¹]
      _ = H (t • x) := by simp [pos.ne']

theorem lipschitzHeight_zero : H 0 = 0 := by simpa using lipschitzHeight_smul (x := 0) 0

theorem lipschitzHeight_localPerm_smul_le {g : LocalPerm} (invariant : ∀ ξ, T (g • ξ) = T ξ) :
    H (g • x) ≤ H x := by
  simpa using lipschitzHeight_map_le (f := (g • ·)) (t := 1) (by simp) (by simpa)
    fun _ _ ⟨R, _, b, hy, hb, word⟩ =>
      ⟨R, _, b, hy.group_smul g, by simpa, fun k => (word k).renaming_smul g⟩

include integral off in
theorem lipschitzHeight_harderNarasimhanFibre_le_of_poleDiscs [DecidableEq ι] {σ : Option ι → ℝ≥0}
    (discs : PoleDiscs (Option.elim · (.some s) b) σ) {z : ι → A} {c : ι → ℝ}
    (hz : ∀ v, (z v, c v) ∈ closure (limitHeightBounds A)) :
    letI h := harderNarasimhanFibre μ z (s : F)
    H h ≤ ∑ v : ι, (c v - T (z v) + Real.log (σ v) / 2 * ‖z v‖ ^ 2) +
      Real.log (σ none) / 2 * ‖h‖ ^ 2 := by
  let r (w) := Real.log (σ w) / 2
  let Φ (q : ι → A × ℝ) := harderNarasimhanFibre μ (q · |>.1) (s : F)
  let f (q) := ∑ v : ι, ((q v).2 - T (q v).1 + r v * dist (q v).1 0 ^ 2) + r none * dist (Φ q) 0 ^ 2
  suffices ∀ q ∈ Set.univ.pi fun _ => limitHeightBounds A, H (Φ q) ≤ f q by
    have continuous := hT.lipschitzWith.continuous
    have limit := le_on_closure this (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop))
    exact limit (x := fun v => (z v, c v)) (mem_closure_pi.2 fun v _ => hz v)
  intro q hq
  let e := ∑ v : ι, (r v * ‖(q v).1‖ ^ 2 - T (q v).1) + (r none * ‖Φ q‖ ^ 2 + T (Φ q))
  suffices (Φ q, ∑ v, (q v).2 + e) ∈ limitHeightBounds A from
    (lipschitzHeight_le this).trans_eq (by simp [e, f, sum_add_distrib, norm_def]; ring)
  obtain ⟨_, bounded⟩ :=
    (eventually_all.2 fun v => eventually_isBoundedDefinableLimit (hq v trivial)).exists
  refine ⟨_, isBoundedDefinableLimit_harderNarasimhanFibre integral off isCoprime_one_right one_ne_zero
    (div_one _) bounded fun D model point ranges => ?_⟩
  obtain ⟨C, le⟩ := discs.exists_height_harderNarasimhanAt_le A.toAdelicModel
  obtain ⟨I, x, limit⟩ := hT.exists_tendsto
  let w (k) := (D k).weightedFlag
  let y (k) := (D k).harderNarasimhanAt (s : F)
  let ρ (k) : ℝ := (D k).totalJumpBound
  let β (k u) := A.lattices.pair I u (x k)
  let g (k) := ∑ v : ι, (r v * ‖w k v‖ ^ 2 - β k (w k v)) + (r none * ‖y k‖ ^ 2 + β k (y k)) +
    C * (ρ k * √(ρ k))
  have law (k) : A.height (y k) ≤ ∑ v, A.height (w k v) + g k := by
    have bound : A.height (y k) - β k (y k) ≤ ∑ v : ι, (A.height (w k v) - β k (w k v) +
        r v * ‖w k v‖ ^ 2) + r none * ‖y k‖ ^ 2 + C * (ρ k * √(ρ k)) := le (point k) I (x k)
    simp only [g, sum_add_distrib, sum_sub_distrib] at bound ⊢
    linarith
  refine ⟨fun k => g k / dyadicScale k ^ 2, ?_, fun k => by simpa [NeZero.ne] using law k⟩
  have norms {u : ℕ → _} {ζ : A} (hu : Represents (fun k => (dyadicScale k)⁻¹ • u k) ζ) (a : ℝ) :
      Tendsto (fun k => a * ‖u k‖ ^ 2 / dyadicScale k ^ 2) (hyperfilter ℕ) (𝓝 (a * ‖ζ‖ ^ 2)) := by
    simpa [EuclideanCone.norm_smul, inv_mul_eq_div, div_pow, mul_div_assoc] using
      (hu.tendsto_norm.pow 2).const_mul a
  have pairs {u : ℕ → _} {ζ} (hu : Represents (fun k => (dyadicScale k)⁻¹ • u k) ζ) :
      Tendsto (fun k => β k (u k) / dyadicScale k ^ 2) (hyperfilter ℕ) (𝓝 (T ζ)) := by
    simpa [GlobalLattices.pair, BusemannPairing.smul_left, inv_mul_eq_div, ← mul_div_assoc,
      ← sum_div, div_div, sq] using! limit hu
  have fibres := model.represents_harderNarasimhanAt (s : F)
  simp only [g, add_div, sub_div, sum_div]
  refine add_zero e ▸ ((tendsto_finsetSum _ fun v _ => ?weights).add ?fibre).add ?error
  case weights => exact (norms (model.represents v) _).sub (pairs (model.represents v))
  case fibre => exact (norms fibres _).add (pairs fibres)
  case error =>
    refine (((ranges.mul ranges.sqrt).const_mul C).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_dyadicScale_hyperfilter)).congr fun k => ?_
    simp [ρ, div_mul_div_comm, div_div, mul_assoc, mul_div_assoc, sq]

theorem lipschitzHeight_coneAdd_le : H (x ∔ y) ≤ H x + H y := by
  refine le_ciInf_add_ciInf fun ⟨⟨ξ, c⟩, _, hξ⟩ ⟨⟨η, c'⟩, _, hη⟩ =>
    le_of_forall_pos_le_add fun ε pos => ?_
  let b : Fin 2 → OnePoint (𝓞 F) := ![.some 0, .infty]
  obtain ⟨σ, ⟨discs⟩⟩ : ∃ σ, Nonempty (PoleDiscs (Option.elim · (.some 1) b) fun _ => σ) :=
    ⟨_, PoleDiscs.nonempty_of_injective (by simp [Function.Injective, Option.forall, b]) le_rfl
      (by simp [Option.forall, b, house])⟩
  let r := Real.log σ / 2
  let E := r * (‖ξ‖ ^ 2 + ‖η‖ ^ 2 + ‖ξ ∔ η‖ ^ 2)
  obtain ⟨t, t_pos, small⟩ := exists_pos_mul_lt pos E
  lift t to ℝ≥0 using t_pos.le
  have scaled := calc t * H (ξ ∔ η)
    _ = H (t • ξ ∔ t • η) := by rw [← smul_coneAdd, lipschitzHeight_smul]
    _ ≤ t * c - T (t • ξ) + r * ‖t • ξ‖ ^ 2 + (t * c' - T (t • η) + r * ‖t • η‖ ^ 2) +
          r * ‖t • ξ ∔ t • η‖ ^ 2 := by
        simpa [harderNarasimhanFibre_fin_two] using lipschitzHeight_harderNarasimhanFibre_le_of_poleDiscs
          (μ := ⟨![.some 0, .infty], by simp⟩) (by simp [b]) (by simp) discs (z := ![t • ξ, t • η])
          (c := ![t * c, t * c'])
          (Fin.forall_fin_two.2 ⟨subset_closure ⟨_, hξ.smul t⟩, subset_closure ⟨_, hη.smul t⟩⟩)
    _ = t * (c - T ξ + (c' - T η) + E * t) := by
        simp only [← smul_coneAdd, hT.map_smul, EuclideanCone.norm_smul]
        ring
  calc H (x ∔ y) ≤ H (ξ ∔ η) + Λ * (dist ξ x + dist η y) := by
        grw [lipschitzHeight_le_add_dist (y := ξ ∔ η), dist_comm, dist_coneAdd_coneAdd_le]
    _ ≤ _ := by linarith [le_of_mul_le_mul_left scaled t_pos]

theorem lipschitzHeight_coneSum_le {ι} (s : Finset ι) (y : ι → _) :
    H (coneSum s y) ≤ ∑ i ∈ s, H (y i) :=
  coneSum_induction_on (P := fun t u => H u ≤ ∑ i ∈ t, H (y i)) _ lipschitzHeight_zero.le
    fun _ _ _ _ _ ih => by grw [lipschitzHeight_coneAdd_le, ih, sum_cons]

theorem lipschitzHeight_condProj_le {Z : SampleSpace → α} (y : A)
    (invariant : ∀ g : LocalPerm, g • Z = Z → ∀ ξ, T (g • ξ) = T ξ := by exact fun _ _ _ => rfl) :
    H (condProj Z y) ≤ H y := by
  have convex : IsConvex {ζ | H ζ ≤ H y} := fun ζ hζ ζ' hζ' a b hab =>
    calc H (a • ζ ∔ b • ζ')
      _ ≤ a * H y + b * H y := by
        grw [lipschitzHeight_coneAdd_le, lipschitzHeight_smul,
          lipschitzHeight_smul, hζ.out, hζ'.out]
      _ = _ := by rw [← add_mul, ← NNReal.coe_add, hab, NNReal.coe_one, one_mul]
  exact condProj_mem convex (isClosed_le (by fun_prop) continuous_const)
    (fun g hg _ => (lipschitzHeight_localPerm_smul_le (invariant g hg)).trans) (le_refl (H y))

theorem lipschitzHeight_inf_add_sup_le [IsLocalSum Λ' T] :
    H (x ⊓ y) + lipschitzHeight Λ' T (x ⊔ y) ≤
      lipschitzHeight (Λ + Λ') T x + lipschitzHeight (Λ + Λ') T y := by
  refine le_ciInf_add_ciInf fun ⟨⟨ξ, c⟩, hξ⟩ ⟨⟨η, c'⟩, hη⟩ => ?_
  obtain ⟨a, a', inf, sup, sum : a + a' + (T ξ + T η - T (ξ ⊔ η) - T (ξ ⊓ η)) = c + c'⟩ :=
    hT.exists_height_inf_add_height_sup_eq hξ hη
  grw [lipschitzHeight_le inf, lipschitzHeight_le sup, IsSortingLattice.dist_inf_le,
    IsSortingLattice.dist_sup_le, NNReal.coe_add]
  linarith

end Moved

local notation "H" => lipschitzHeight Λ 0

theorem IsLocalSum.lipschitzHeight_sub_le (hT : IsLocalSum G T) :
    H x - T x ≤ lipschitzHeight (Λ + G) T x :=
  le_lipschitzHeight (lipschitzWith_lipschitzHeight.sub hT.lipschitzWith) fun ξ _ mem => by
    simpa using lipschitzHeight_le (T := 0) (x := ξ) mem

theorem IsLocalSum.lipschitzHeight_le_sub (hT : IsLocalSum G T) (le : Λ' + G + G ≤ Λ) :
    lipschitzHeight (Λ' + G) T x ≤ H x - T x :=
  le_sub_iff_add_le.2 <| le_lipschitzHeight
    ((lipschitzWith_lipschitzHeight.add hT.lipschitzWith).weaken le) fun ξ _ mem => by
      simpa [← le_sub_iff_add_le] using lipschitzHeight_le (T := T) (x := ξ) mem

theorem lipschitzHeight_nonneg : 0 ≤ H x :=
  le_lipschitzHeight (.const' 0) fun _ _ mem => sub_nonneg.2 mem.choose_spec.nonneg

theorem lipschitzHeight_mul_le {t : ℝ≥0} (one_le : 1 ≤ t) :
    lipschitzHeight (t * Λ) 0 x ≤ t * H x := by
  refine (le_ciInf fun ⟨⟨ξ, c⟩, mem⟩ => ?_).trans_eq (Real.mul_iInf_of_nonneg t.coe_nonneg _).symm
  grw [lipschitzHeight_le mem]
  simpa [mul_add, mul_assoc] using le_mul_of_one_le_left mem.choose_spec.nonneg one_le

theorem lipschitzHeight_add_le_two_mul {Λ₁ Λ₂ : ℝ≥0} (mean : (Λ₁ + Λ₂ : ℝ) = 2 * Λ) :
    lipschitzHeight Λ₁ 0 x + lipschitzHeight Λ₂ 0 x ≤ 2 * H x := by
  refine (le_ciInf fun ⟨⟨ξ, c⟩, mem⟩ => ?_).trans_eq (Real.mul_iInf_of_nonneg zero_le_two _).symm
  grw [lipschitzHeight_le mem, lipschitzHeight_le mem]
  linear_combination dist ξ x * mean

theorem exists_add_mul_dist_lt (lt : H x < c') :
    ∃ ξ c, (ξ, c) ∈ limitHeightBounds A ∧ c + Λ * dist ξ x < c' := by
  simpa using exists_lt_of_ciInf_lt lt

theorem exists_isBoundedDefinableLimit (lt : H x < c') (R : ℝ≥0) :
    ∃ ξ c, IsBoundedDefinableLimit R c ξ ∧ c + Λ * dist ξ x ≤ c' + Λ * dist x (x.truncate R) := by
  obtain ⟨ξ, c, mem, le⟩ := exists_add_mul_dist_lt lt
  refine ⟨_, c, isBoundedDefinableLimit_truncate mem R, ?_⟩
  grw [← le, dist_triangle_right _ x (x.truncate R), dist_truncate_le, mul_add, add_assoc]

theorem lipschitzHeight_inf_le : H (x ⊓ y) ≤ H x + H y := by
  simpa using (le_add_of_nonneg_right lipschitzHeight_nonneg).trans
    (lipschitzHeight_inf_add_sup_le (Λ' := 0))

theorem lipschitzHeight_sup_le : H (x ⊔ y) ≤ H x + H y := by
  simpa using (le_add_of_nonneg_left lipschitzHeight_nonneg).trans
    (lipschitzHeight_inf_add_sup_le (Λ := 0) (Λ' := Λ))

theorem lipschitzHeight_ofConst_le (y : A.M.Filtration) : H (ofConst _ y) ≤ 0 := by
  have closed : IsClosed {y : A.M.Filtration | H (ofConst _ y) ≤ 0} :=
    isClosed_le (continuous_lipschitzHeight.comp isConeEmbedding_ofConst.isometry.continuous)
      continuous_const
  have dense :
      Dense {y : A.M.Filtration | y.IsFinite ∧ y.StepsIn A.definableLattice ∧ ∃ R, y.IsBounded R} :=
    RealFiltration.dense_isFinite_and_stepsIn (A.isGenerated.dense Unit) A.degree.top_mem
      A.bot_mem_definableSubspaces
  refine dense.induction (fun y ⟨finite, steps, R, bounded⟩ => ?_) closed y
  let b (k : ℕ) : ℝ := A.height y / dyadicScale k
  have word (k) : A.IsDefinableFiltration y R (b k * dyadicScale k) :=
    ⟨finite, bounded, steps, by simp [b, NeZero.ne]⟩
  have vanishes : Tendsto b (hyperfilter ℕ) (𝓝 0) := tendsto_dyadicScale_hyperfilter.const_div_atTop _
  set ξ : A := ofConst _ y
  have mem : (ξ, 0) ∈ limitHeightBounds A := ⟨R, fun _ => y, b, .const y, vanishes, word⟩
  calc H ξ ≤ 0 - 0 + Λ * dist ξ ξ := lipschitzHeight_le mem
    _ = 0 := by simp

theorem lipschitzHeight_translate_le (c : ℝ) : H (x.translate c) ≤ H x :=
  lipschitzHeight_coneAdd_le.trans (add_le_of_nonpos_right (lipschitzHeight_ofConst_le _))

theorem lipschitzHeight_smul_info (t : ℝ≥0) (Z : SampleSpace → α) : H (t • info A Z) = 0 :=
  have free : H (info A Z) ≤ 0 :=
    (lipschitzHeight_condProj_le _).trans (lipschitzHeight_ofConst_le _)
  ((lipschitzHeight_smul t).trans_le (mul_nonpos_of_nonneg_of_nonpos t.2 free)).antisymm
    lipschitzHeight_nonneg

theorem _root_.ModP.IsOppositeInfo.lipschitzHeight_eq_zero {Z : SampleSpace → α} {o : A}
    (h : IsOppositeInfo Z o) : H o = 0 :=
  h.elim fun _ ⟨_, _, eq⟩ => eq ▸ ((lipschitzHeight_localPerm_smul_le fun _ => rfl).trans
    (lipschitzHeight_ofConst_le _)).antisymm lipschitzHeight_nonneg

include integral off in
theorem lipschitzHeight_harderNarasimhanFibre_le {N : ℝ≥0} (one_le : 1 ≤ N)
    (le : ∀ v : Option ι, ‖(v.elim (.some s) b).elim 0 id‖₊ ≤ N) (z : ι → A) (M : ℝ≥0) :
    lipschitzHeight M 0 (harderNarasimhanFibre μ z (s : F)) ≤ ∑ v, lipschitzHeight M 0 (z v) +
      4 * ((Fintype.card ι + 1) ^ 2 + 3) * Real.log (2 * N) * (∑ v, ‖z v‖) ^ 2 := by
  classical
  have injective : Function.Injective (Option.elim · (.some s) b) := by
    refine Function.Injective.of_comp (f := OnePoint.map (algebraMap _ F)) ?_
    rintro (_ | v) (_ | w) <;> simp_all [← integral, eq_comm]
  obtain ⟨Λ⟩ := PoleDiscs.nonempty_of_injective injective one_le le
  set σ := (2 * N) ^ (Fintype.card (Option ι) ^ 2 + 3)
  have log_nonneg : 0 ≤ Real.log σ := Real.log_nonneg (Λ.one_le_size none)
  refine le_of_forall_pos_le_add fun δ pos => ?_
  obtain ⟨ε, ε_pos, small⟩ := exists_pos_mul_lt pos (Fintype.card ι)
  have witness (v) : ∃ η e, (η, e) ∈ limitHeightBounds A ∧ dist η (z v) ≤ ‖z v‖ ∧
      e + M * dist η (z v) ≤ lipschitzHeight M 0 (z v) + ε := by
    obtain ⟨ξ, c, mem, lt⟩ :=
      exists_add_mul_dist_lt (Λ := M) (x := z v) (lt_add_of_pos_right _ ε_pos)
    obtain near | far := le_total (dist ξ (z v)) (dist 0 (z v))
    · exact ⟨ξ, c, mem, near.trans_eq (dist_comm ..), lt.le⟩
    · exact ⟨0, 0, zero_mem_limitHeightBounds, (dist_comm ..).le,
        (add_le_add mem.choose_spec.nonneg (by grw [far])).trans lt.le⟩
  choose η e mem near bound using witness
  have short (v) : ‖η v‖ ≤ 2 * ‖z v‖ := by
    grw [norm_def, dist_triangle _ (z v), near, ← norm_def, two_mul]
  let h := harderNarasimhanFibre μ η (s : F)
  have nonneg (x : A) := EuclideanCone.norm_nonneg x
  have fibre_le : ‖h‖ ≤ ∑ v, ‖η v‖ :=
    (LimitBundleFiltration.norm_fibre_le ..).trans (norm_harderNarasimhanFiltration₂_le ..)
  have energy_le := calc ∑ v, Real.log σ / 2 * ‖η v‖ ^ 2 + Real.log σ / 2 * ‖h‖ ^ 2
    _ ≤ Real.log σ * (∑ v, ‖η v‖) ^ 2 := by
        grw [← mul_sum, fibre_le, sum_sq_le_sq_sum_of_nonneg fun v _ => nonneg _,
          ← add_mul, add_halves]
        exact nonneg h
    _ ≤ Real.log σ * (2 * ∑ v, ‖z v‖) ^ 2 := by
        grw [short, mul_sum]
        exact (nonneg h).trans fibre_le
  have witnesses : lipschitzHeight M 0 h ≤ ∑ v, e v + Real.log σ * (2 * ∑ v, ‖z v‖) ^ 2 := by
    grw [lipschitzHeight_harderNarasimhanFibre_le_of_poleDiscs integral off Λ (subset_closure <| mem ·),
      ← energy_le]
    simp [h, sum_add_distrib, add_assoc]
  calc lipschitzHeight M 0 (harderNarasimhanFibre μ z (s : F))
    _ ≤ ∑ v, (e v + M * dist (η v) (z v)) + Real.log σ * (2 * ∑ v, ‖z v‖) ^ 2 := by
        grw [lipschitzHeight_le_add_dist (y := h), dist_comm, dist_harderNarasimhanFibre_le, witnesses,
          sum_add_distrib, ← mul_sum, add_right_comm]
    _ ≤ _ := by
        grw [bound, ← small]
        simp [σ, sum_add_distrib]
        linarith

end FiltrationCone
