import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Basic.WeakGaussianDegrees

noncomputable section

namespace ExactProducts.IsThinFamily

section

open NumberField IsDedekindDomain ValuedModule RankModule Discrete Filter Topology PlaceModule
  MetricLattice Matrix Gaussian

variable {K ρ κ : Type} [Field K] [NumberField K] [Fintype ρ] [Fintype κ]
  {J : LabelledMatrixFun K (PartitionProfile × ℝ)}
  {Δ : HeightOneSpectrum (𝓞 K) → LabelledMatrixFun (𝓞 (AlgebraicClosure K)) _}
  (h : IsThinFamily J Δ)

section

variable (𝔭 : HeightOneSpectrum (𝓞 K))

def defect (v : Matrix ρ κ (𝓞 K)) (p : κ → PartitionProfile × ℝ) (n : ℕ) (d : ρ → ℕ) : ℝ :=
  residueLength (.box (h.step <| p ·)) (v.mapAlgebraMap K) n d -
    residueLength (.box ((h.isConvexDegree 𝔭).step <| p ·)) (v.mapAlgebraMap _) n d

theorem abs_sum_defect_le (s : Finset _) (v : Matrix ρ κ (𝓞 K)) (p) {n d} (le : ∀ j, d j ≤ n) :
    |∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * h.defect 𝔭 v p n d| ≤
      Fintype.card κ * Real.log 2 + v.hadamardSize := by
  classical
  let q (ξ : NNReal) : κ ⊕ ρ → PartitionProfile × ℝ := Sum.elim (ξ • p) (0, -d ·)
  let D (u : Matrix ρ κ (𝓞 K)) (ξ) := ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm *
    (borderedDegree J (fromRows 1 (u.mapAlgebraMap K)) (q ξ) -
      borderedDegree (Δ 𝔭) (fromRows 1 (u.mapAlgebraMap _)) (q ξ))
  have unit : (1 : Matrix κ κ (𝓞 K)).hadamardSize = Fintype.card κ * Real.log 2 := by
    simp [hadamardSize, one_add_one_eq_two]
  have bounds (u ξ) : 0 ≤ D u ξ ∧ D u ξ ≤ Fintype.card κ * Real.log 2 + u.hadamardSize := by
    let w : Matrix (κ ⊕ ρ) κ (𝓞 K) := fromRows 1 u
    have onto := w.bordered_mulVec_surjective
    have size : w.hadamardSize = Fintype.card κ * Real.log 2 + u.hadamardSize := by
      simp [w, ← unit, hadamardSize, rowNorm]
    rw [← size]
    refine ⟨s.sum_nonneg fun 𝔭 _ => mul_nonneg 𝔭.normalizedLogNorm_pos.le ?below, ?hadamard⟩
    case below => simpa [w, borderedDegree, fromCols_map, fromRows_map] using h.le 𝔭 onto _
    case hadamard =>
      simpa [w, fromCols_map, fromRows_map, -Fintype.sum_sum_type] using! h.sum_defect_le s w _
  have limit : Tendsto (fun ξ => D v ξ - D 0 ξ) atTop
      (𝓝 (∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * h.defect 𝔭 v p n d)) := by
    have over_K := h.tendsto_residueLength (v.mapAlgebraMap K) p le
    have at_prime (𝔭) := (h.isConvexDegree 𝔭).tendsto_residueLength (v.mapAlgebraMap _) p le
    refine (tendsto_finsetSum s fun 𝔭 _ => (over_K.sub (at_prime 𝔭)).const_mul _).congr fun ξ => ?_
    simp [D, q, ← mul_sub, ← Finset.sum_sub_distrib, sub_sub_sub_comm]
  have zero (ξ) : D 0 ξ ≤ Fintype.card κ * Real.log 2 := by
    simpa [hadamardSize] using (bounds 0 ξ).2
  refine le_of_tendsto' limit.abs fun ξ => abs_le.2 ?_
  constructor <;> linarith [bounds v ξ, bounds 0 ξ, zero ξ, v.hadamardSize_nonneg]

theorem dim_span_step_eq' (v : Matrix ρ κ (𝓞 K)) (p : κ → PartitionProfile × ℝ) :
    dim (Sub.span (v.mapAlgebraMap _) fun i => (h.isConvexDegree 𝔭).step (p i)) =
      dim (Sub.span (v.mapAlgebraMap K) fun i => h.step (p i)) := by
  let δ (m : ℕ) := h.defect 𝔭 v p m fun _ => m
  let C := (Fintype.card κ * Real.log 2 + v.hadamardSize) / 𝔭.normalizedLogNorm
  have pos := 𝔭.normalizedLogNorm_pos
  have near (m) : |δ m| ≤ C := by
    simpa [C, le_div_iff₀' pos, abs_of_pos pos] using h.abs_sum_defect_le {𝔭} v p fun _ => le_refl m
  have rates : Tendsto (fun m => δ m / m) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => by simp [div_le_div_of_nonneg_right, near])
      (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [eq_comm, ← sub_eq_zero]
  exact tendsto_nhds_unique ((tendsto_residueLength_div ..).sub (tendsto_residueLength_div ..))
    (rates.congr fun _ => sub_div ..)

end

variable [Fact h.HasTails] (𝔭 : HeightOneSpectrum (𝓞 K))

theorem dim_span_step_eq (v : Matrix ρ κ (𝓞 K)) (p : κ → PartitionProfile × ℝ) :
    dim (Sub.span (v.mapAlgebraMap _) fun i => (h.isConvexDegree 𝔭).step (p i)) =
      dim (Sub.span (v.mapAlgebraMap K) fun i => h.model.step (p i)) := by
  rw [h.dim_span_step, h.dim_span_step_eq']

theorem exists_integralStructure :
    ∃ L : (h.isConvexDegree 𝔭).place.IntegralStructure (𝓞 K) h.model.M,
      L.IsEquivariant h.model.action (h.isConvexDegree 𝔭).action.genericFibre ∧
        ∀ p, L.app (h.model.step p) = (h.isConvexDegree 𝔭).step p := by
  obtain ⟨r, hr⟩ := exists_reduction GaussianModel.IsGenerated.dense h.model.bot_mem_range_step _
    (h.dim_span_step_eq 𝔭) (fun g p => (g • p.1, p.2)) h.model.step_smul
    (h.isConvexDegree 𝔭).step_smul
  exact ⟨⟨r⟩, hr⟩

def localLattices : LocalLattices h.model.action 𝔭 where
  place := (h.isConvexDegree 𝔭).place
  toIntegralStructure := (h.exists_integralStructure 𝔭).choose
  isValuedBy := ⟨fun a => mod_cast 𝔭.ord_algebraMap_nonneg a,
    fun a => (h.isConvexDegree 𝔭).smul_mem_hom (h.hasOrderGE 𝔭 a)⟩
  placeAction := (h.isConvexDegree 𝔭).action
  isEquivariant := (h.exists_integralStructure 𝔭).choose_spec.1

theorem localLattices_step (p : PartitionProfile × ℝ) :
    (h.localLattices 𝔭).app (h.model.step p) = (h.isConvexDegree 𝔭).step p :=
  (h.exists_integralStructure 𝔭).choose_spec.2 p

end

open NumberField IsDedekindDomain ValuedModule RankModule Discrete Gaussian PlaceModule Matrix
  Finset GlobalLattices MetricLattice

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
  {K : Type} [Field K] [NumberField K] {J : LabelledMatrixFun K (PartitionProfile × ℝ)} {Δ}
  (h : IsThinFamily J Δ) [Fact h.HasTails]

theorem defect_add_truncatedIndex_le (𝔭) (v : Matrix ρ κ (𝓞 K)) (a) {φ d} (le : ∀ j, d j ≤ φ)
    (p : Matrix ι κ (𝓞 K)) {n} (ne : n ≠ 0) :
    letI Z := (Sub.box (h.model.step <| a ·)).infKer (v.mapAlgebraMap K)
    h.defect 𝔭 v a φ d + (h.localLattices 𝔭).truncatedIndex p Z n ≤
      h.defect 𝔭 (v.fromRows p) a (n + φ) (Sum.elim (n + d ·) fun _ => n) := by
  set U := Sub.box (h.model.step <| a ·)
  set Z := U.infKer (v.mapAlgebraMap K)
  set L := h.localLattices 𝔭
  set d' := Sum.elim (n + d ·) fun _ : ι => n
  let w := v.fromRows p
  let V := Sub.box (h.step <| a ·)
  have over_K : n * dim (U.map (w.mapAlgebraMap K)) ≤
      residueLength V (w.mapAlgebraMap K) (n + φ) d' - residueLength V (v.mapAlgebraMap K) φ d := by
    simpa only [w, V, fromRows_map, h.residueLength_eq_mul _ _ ne, ← h.dim_span_step] using!
      (residueLength_fromRows_sub_mem_Icc (A := V) bot_le le (p.mapAlgebraMap K) n).1
  have solves : L.app Z ≤ (L.app U).infKer (v.mapAlgebraMap _) := by
    simpa only [Reduction.app_bot] using! L.isLax.le_infComap U v ⊥
  have at_prime : residueLength (L.app U) (w.mapAlgebraMap _) (n + φ) d' -
      residueLength (L.app U) (v.mapAlgebraMap _) φ d ≤
        n * (dim U - dim Z) + residueLength (L.app Z) (p.mapAlgebraMap _) n := by
    simpa only [w, fromRows_map, L.dim_app] using
      (residueLength_fromRows_sub_mem_Icc solves le (p.mapAlgebraMap _) n).2
  have index : L.truncatedIndex p Z n =
      n * dim (Z.map (p.mapAlgebraMap K)) - residueLength (L.app Z) (p.mapAlgebraMap _) n := by
    simp only [IntegralStructure.truncatedIndex, residueLength, L.val_lattice, ← ball_eq_box,
      val_ball]
    linarith!
  have rank : dim (U.map (w.mapAlgebraMap K)) =
      dim U - dim Z + dim (Z.map (p.mapAlgebraMap K)) := by
    simp [w, Z, fromRows_map, dim_map_infKer, ← dim_map_add_dim_infKer (v.mapAlgebraMap K) U]
  have steps : L.app U = .box ((h.isConvexDegree 𝔭).step <| a ·) :=
    (L.app_box _).trans (congrArg _ (funext fun _ => h.localLattices_step ..))
  rw [steps] at at_prime
  rw [rank] at over_K
  unfold defect
  linarith!

attribute [local simp] Sub.ext_iff Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim
  Sub.mem_map_selectionMatrix selectionMatrix_map onTuples_mul Sum.elim_eq_iff

theorem hadamardBound : HadamardBound h.localLattices (Set.range h.model.step) := by
  let U {μ} [Fintype μ] (a : μ → _) := Sub.box (h.model.step <| a ·)
  let Claim {κ} [Fintype κ] (A : h.model.M.Sub κ) (x : ℝ) :=
    ∀ {μ ρ} [Fintype μ] [Fintype ρ] a (v : Matrix ρ μ (𝓞 K)) w φ d, (∀ j, d j ≤ φ) →
      A = ((U a).infKer (v.mapAlgebraMap K)).map (selectionMatrix K w) →
      ∀ᶠ s in .atTop, ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * h.defect 𝔭 v a φ d ≤
        Fintype.card μ * Real.log 2 + v.hadamardSize + x
  suffices all : ∀ {κ} [Fintype κ] {A : h.model.M.Sub κ} {x}, IsBuiltFrom _ _ ⊥ A x → Claim A x by
    intro x built
    obtain ⟨s, le⟩ :=
      (all built Empty.elim (0 : Matrix Empty _ _) id 0 0 nofun (Subsingleton.elim ..)).exists
    simpa [hadamardSize] using (neg_le_of_abs_le (h.abs_sum_defect_le s _ _ nofun)).trans le
  intro κ _ A x built
  induction built with
  | refl =>
    exact fun a v _ _ _ le _ => .of_forall fun s => by
      simpa using le_of_abs_le (h.abs_sum_defect_le s v a le)
  | map f _ eq claim =>
    rintro μ ρ _ _ a v w φ d le rfl
    exact claim a v (w ∘ f) φ d le (by simp [eq, Function.comp_assoc])
  | @box _ μ' _ _ _ V _ mem _ claim =>
    rintro μ ρ _ _ a v w φ d le rfl
    choose a' eq using mem
    let v' : Matrix ρ (μ ⊕ μ') (𝓞 K) := v.fromCols 0
    have form : (((U a).infKer (v.mapAlgebraMap K)).map (selectionMatrix K w)).directSum (.box V) =
        ((U (Sum.elim a a')).infKer (v'.mapAlgebraMap K)).map
          (selectionMatrix K (Sum.map w id)) := by
      simp [U, v', fromCols_map, onTuples_fromCols, Sum.elim_comp_map, eq]
      grind
    have same (𝔭) : h.defect 𝔭 v' (Sum.elim a a') φ d = h.defect 𝔭 v a φ d := by
      simp [v', defect, fromCols_map, residueLength_fromCols_zero]
    have size : v'.hadamardSize = v.hadamardSize := by simp [v', hadamardSize]
    filter_upwards [claim _ v' _ φ d le form] with s bound
    simp only [same, size, Fintype.card_sum, Nat.cast_add] at bound
    linarith
  | @infKer _ ι _ _ _ p s n x y _ price claim =>
    rintro μ ρ _ _ a v w φ d le rfl
    set Z := (U a).infKer (v.mapAlgebraMap K)
    let p' := p * selectionMatrix (𝓞 K) w
    let m := n + 1
    let d' := Sum.elim (m + d ·) fun _ : ι => m
    have form : (Z.map (selectionMatrix K w)).infKer (p.mapAlgebraMap K) =
        ((U a).infKer ((v.fromRows p').mapAlgebraMap K)).map (selectionMatrix K w) := by
      simp [Z, p', fromRows_map, onTuples_fromRows, Sum.elim_eq_zero_iff]
      grind
    have size : (v.fromRows p').hadamardSize = v.hadamardSize + p'.hadamardSize := by
      simp [hadamardSize, rowNorm]
    filter_upwards [claim a _ w (m + φ) d' (by simpa [d']) form, Filter.eventually_ge_atTop s]
      with s' bound subset
    have grows : ∑ 𝔭 ∈ s', 𝔭.normalizedLogNorm * h.defect 𝔭 v a φ d +
        index h.localLattices s n p' Z ≤
          ∑ 𝔭 ∈ s', 𝔭.normalizedLogNorm * h.defect 𝔭 (v.fromRows p') a (m + φ) d' := by
      grw [index_mono _ subset n.le_succ, index, ← sum_add_distrib]
      refine sum_le_sum fun 𝔭 _ => (mul_add ..).ge.trans ?_
      exact mul_le_mul_of_nonneg_left (h.defect_add_truncatedIndex_le 𝔭 v a le p' n.succ_ne_zero)
        𝔭.normalizedLogNorm_pos.le
    linarith [hadamardSize_mul_add_index_le (L := h.localLattices) Z w p s n]

end ExactProducts.IsThinFamily
