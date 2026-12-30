import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LevelStatements
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLaws
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.LevelEstimates


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open PP PeriodBoundConeSystems
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {ι κ μ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [Fintype μ] [Nonempty μ]
theorem block_filtration_ext {x y : IndexedFiltrationSpace W ι} (h : ∀ c, x.step c () = y.step c ()) : x = y := Fil.ext (funext fun c => funext fun _ => h c)
theorem ch {f : ℝ → W.M.Sub ι} {y : IndexedFiltrationSpace W ι} (h : ∀ c, y.step c () = f c) :
    (if h : ∃ y : IndexedFiltrationSpace W ι, ∀ c, y.step c () = f c then h.choose else 0) = y := by
  have e : ∃ y : IndexedFiltrationSpace W ι, ∀ c, y.step c () = f c := ⟨y, h⟩
  rw [dif_pos e]; exact block_filtration_ext fun c => (e.choose_spec c).trans (h c).symm
theorem mass_tupleModel_eq_one : mass (Tm W ι) = 1 := by
  refine (val_eq_inv_card_mul_length _).trans ?_
  change _ * lg (⊤ : W.M.Sub ι) = 1
  rw [length_top_eq, W.mass, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero)]
theorem exists_map_inducing_directSum (ι) [Fintype ι] [Nonempty ι] : ∃ e : LengthPreservingMonotoneMap (FamT (weightAux ι) ι (W.M.Sub Unit)) (Tm W ι), e.Inf ∧ (∀ x, e.f x () = HarderNarasimhan.directSumSub x) ∧
    ∀ z, ds z = e.fil (FamT.toFil _ z) :=
  let ⟨e, a, b⟩ := (rational_lattice_laws K W ι).ds; ⟨e, a, b, fun _ => ch fun _ => b _⟩
theorem directSum_step (z : ι → W.M.F) (c) : (ds z).step c () = HarderNarasimhan.directSumSub fun a => (z a).step c :=
  let ⟨_, _, b, h⟩ := exists_map_inducing_directSum (W := W) ι; h z ▸ b _
theorem dist_sq_directSum (z z' : ι → W.M.F) : dist (ds z) (ds z') ^ 2 = (∑ a, dist (z a) (z' a) ^ 2) / card ι := by
  obtain ⟨_, a, _, h⟩ := exists_map_inducing_directSum (W := W) ι
  rw [h, h, (LengthPreservingMonotoneMap.iso a).1.dist_eq, FamT.dist_toFil, div_eq_inv_mul]; rfl
theorem directSum_filtration_zero : ds (fun _ : ι => (0 : W.M.F)) = 0 := block_filtration_ext fun c => by
  rw [directSum_step]; simp only [Fil.zero_step]; split_ifs; exacts [HarderNarasimhan.directSumSub_top, HarderNarasimhan.directSumSub_bot]
theorem directSum_smul_comm (c : ℝ≥0) (z : ι → W.M.F) : ds (fun a => c • z a) = c • ds z := by
  rcases eq_or_ne c 0 with rfl | n
  · simp only [HCone.zero_smul, directSum_filtration_zero]
  · exact block_filtration_ext fun a => by simp only [Fil.smul_step n, directSum_step]
omit [Nonempty ι] [Nonempty κ] in
theorem Bij.inv [DecidableEq ι] [DecidableEq κ] {θ : Matrix κ ι K} (h : Bij θ) : ∃ s : Matrix ι κ K, s * θ = 1 ∧ θ * s = 1 := by
  let e := LinearEquiv.ofBijective (toLin' θ) h
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩ <;> refine toLin'.injective ?_ <;> rw [toLin'_mul, toLin'_toMatrix', toLin'_one]
  exacts [e.symm_comp, e.comp_symm]
omit [Nonempty ι] [Nonempty κ] in
theorem bij_of [DecidableEq ι] [DecidableEq κ] {θ : Matrix κ ι K} {s : Matrix ι κ K} (a : s * θ = 1) (b : θ * s = 1) : Bij θ :=
  Function.bijective_iff_has_inverse.2 ⟨s.mulVec, fun x => by rw [mulVec_mulVec, a, one_mulVec], fun x => by rw [mulVec_mulVec, b, one_mulVec]⟩
omit [Nonempty ι] [Nonempty κ] in
theorem Bij.card {θ : Matrix κ ι K} (h : Bij θ) : card ι = card κ := by
  simpa using (LinearEquiv.ofBijective θ.mulVecLin h).finrank_eq
omit [Nonempty ι] [Nonempty κ] [Nonempty μ] [Fintype μ] in
theorem Bij.mul {θ' : Matrix μ κ K} {θ : Matrix κ ι K} (h' : Bij θ') (h : Bij θ) : Bij (θ' * θ) := by
  have := h'.comp h
  rwa [show θ'.mulVec ∘ θ.mulVec = (θ' * θ).mulVec from funext fun x => mulVec_mulVec _ _ _] at this
omit [Nonempty ι] [Nonempty κ] in
theorem Bij.lg {θ : Matrix κ ι K} (h : Bij θ) (S : W.M.Sub ι) : lg (S.map θ : W.M.Sub κ) = lg S :=
  let ⟨_, a, _⟩ := h.inv; length_map_of_ker (Sub.ker_eq_bot a) S
theorem exists_map_inducing_operator {θ : Matrix κ ι K} (h : Bij θ) : ∃ e : LengthPreservingMonotoneMap (Tm W ι) (Tm W κ), e.Inf ∧ (∀ x, e.f x () = (x ()).map θ) ∧ op θ = e.fil := by
  obtain ⟨s, a, b⟩ := h.inv
  refine ⟨⟨⟨fun x _ => (x ()).map θ, fun _ _ l _ => Sub.map_mono _ (l ())⟩, fun x => ?_, funext fun _ => Sub.map_top b⟩,
    inf_of_sup fun x y => funext fun _ => Sub.map_sup _ _ _, fun _ => rfl, funext fun x => ch fun _ => rfl⟩
  rw [val_eq_inv_card_mul_length, val_eq_inv_card_mul_length, h.card]; exact congrArg _ (h.lg _)
theorem op_step {θ : Matrix κ ι K} (h : Bij θ) (x : IndexedFiltrationSpace W ι) (c) : (op θ x).step c () = (x.step c ()).map θ :=
  let ⟨_, _, b, e⟩ := exists_map_inducing_operator (W := W) h; e ▸ b _
theorem rn_step (g : Ren) (x : IndexedFiltrationSpace W ι) (c) : (rn g x).step c () = PeriodBoundConeSystems.rn g (x.step c ()) := by
  change Sub.map (un 1) _ = _
  rw [invertibleReplacement_eq_of_isUnit isUnit_one, Sub.map_one]
theorem operator_directSum {θ : Matrix κ ι K} {z : ι → W.M.F} {z'} (h : Bij θ) (e : ∀ a' a, θ a' a ≠ 0 → z' a' = z a) : op θ (ds z) = ds z' := by
  have : ∃ σ : ι ≃ κ, ∀ a, θ (σ a) a ≠ 0 := by
    obtain ⟨s, a, -⟩ := h.inv
    let u := equivOfCardEq h.card
    have d : (θ.submatrix u id).det ≠ 0 := det_ne_zero_of_left_inverse (B := s.submatrix id u) (by rw [submatrix_mul_equiv, a]; rfl)
    rw [det_apply] at d
    obtain ⟨σ, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero d
    exact ⟨σ.trans u, fun a => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_smul n) a (Finset.mem_univ _)⟩
  obtain ⟨σ, n⟩ := this
  refine block_filtration_ext fun c => ?_
  rw [op_step h, directSum_step, directSum_step]
  refine ValLat.eq_of_le_of_val_le (directSum_map_le fun a' a k => by rw [e _ _ k]) ?_
  rw [val_eq_length, val_eq_length, h.lg, HarderNarasimhan.length_directSumSub, HarderNarasimhan.length_directSumSub, ← σ.sum_comp]
  exact (Finset.sum_congr rfl fun a _ => by rw [e _ _ (n a)]).le
theorem clip_eq_self_of_within {L : Type} [RkLat L] {x : Fil L} {R : ℝ≥0} (h : x.Within R) : x.clip R = x := Fil.ext (funext fun a => by
  rw [Fil.step_clip_eq_ite]; split_ifs with u v
  exacts [(h.1 a u).symm, rfl, (h.2 a (not_le.1 v)).symm])
theorem operator_clip {θ : Matrix κ ι K} (h : Bij θ) (c) (x : IndexedFiltrationSpace W ι) : op θ (x.clip c) = (op θ x).clip c :=
  let ⟨_, _, _, e⟩ := exists_map_inducing_operator (W := W) h; e ▸ Fil.mapVal_clip_comm _ _ _ _ _
omit [Nonempty ι] [Nonempty κ] in
theorem length_sup_map_le_add_rank (t t' : Matrix κ ι K) (S : W.M.Sub ι) : lg (S.map t ⊔ S.map t' : W.M.Sub κ) ≤ lg (S.map t' : W.M.Sub κ) + (t - t').rank := by
  have := map_add_le t' (t - t') S
  rw [add_sub_cancel] at this
  obtain ⟨a, c, e⟩ := rank_fac (t - t')
  have k := (length_map_le₆ a _).trans (subobject_length_le_card (W := W) (S.map c))
  rw [Sub.map_map, ← e, Fintype.card_fin] at k
  exact ((PeriodBoundConeSystems.subobject_length_mono (sup_le this le_sup_left)).trans (PeriodBoundConeSystems.subobject_length_sup_le _ _)).trans (by linarith)
theorem nr {θ θ' : Matrix κ ι K} {x : IndexedFiltrationSpace W ι} {R : ℝ≥0} {η : ℝ} (h : Bij θ) (h' : Bij θ') (w : x.Within R)
    (r : (θ - θ').rank ≤ η * card ι) : dist (op θ x) (op θ' x) ≤ 4 * R * √η := by
  have c0 : (0 : ℝ) < card ι := Nat.cast_pos.2 card_pos
  have η0 : 0 ≤ η := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans r) c0
  have := PeriodBoundJetGap.Gap.Gd.lev (op θ x) (op θ' x) x mass_tupleModel_eq_one (fun b => by rw [val_eq_inv_card_mul_length, val_eq_inv_card_mul_length, op_step h, op_step h', h.lg, h'.lg])
    (α := 2 * η) R le_rfl le_rfl fun b => by
      have m := length_modular₂ (M := W.M) ((x.step b ()).map θ) ((x.step b ()).map θ')
      have n := length_sup_map_le_add_rank θ θ' (x.step b ())
      rw [h'.lg] at m n
      rw [h.lg] at m
      rw [zero_mul, add_zero, ValLat.d1, val_eq_inv_card_mul_length, val_eq_inv_card_mul_length, ← mul_sub, ← h.card, inv_mul_le_iff₀ c0]
      change lg ((op θ x).step b () ⊔ (op θ' x).step b ()) - lg ((op θ x).step b () ⊓ (op θ' x).step b ()) ≤ _
      rw [op_step h, op_step h']; linarith
  rw [← operator_clip h, ← operator_clip h', clip_eq_self_of_within w] at this
  refine (abs_le_of_sq_le_sq' (this.trans_eq ?_) (by positivity)).2
  rw [mul_pow, Real.sq_sqrt η0]; ring1
def piV : LengthPreservingMonotoneMap (FamT (weightAux κ) κ (Tm W ι)) (Tm W (ι × κ)) where
  f := ⟨fun x _ => Sub.pi fun k => x k (), fun _ _ h _ => Sub.pi_mono fun k => h k ()⟩
  hv x := by
    rw [val_eq_inv_card_mul_length, FamT.val_def]
    change _ * lg (Sub.pi fun k => x k () : W.M.Sub _) = _
    simp only [val_eq_inv_card_mul_length, length_pi₂, ← Finset.mul_sum, weightAux, card_prod, Nat.cast_mul, mul_inv]; ring1
  ht := funext fun _ => Sub.pi_top
theorem pi_eq (x : κ → IndexedFiltrationSpace W ι) : pi x = piV.fil (FamT.toFil _ x) := ch fun _ => rfl
theorem pi_step (x : κ → IndexedFiltrationSpace W ι) (c) : (pi x).step c () = Sub.pi fun k => (x k).step c () := by rw [pi_eq]; rfl
theorem pi_dist (x y : κ → IndexedFiltrationSpace W ι) : dist (pi x) (pi y) ^ 2 = (∑ k, dist (x k) (y k) ^ 2) / card κ := by
  rw [pi_eq, pi_eq, (LengthPreservingMonotoneMap.iso (e := piV) fun x y => funext fun _ => Sub.pi_inf (fun k => x k ()) fun k => y k ()).1.dist_eq, FamT.dist_toFil,
    div_eq_inv_mul]; rfl
theorem pi_op [DecidableEq μ] (θ : μ → Matrix κ ι K) (x : μ → IndexedFiltrationSpace W ι) (h : ∀ k, Bij (θ k)) :
    Bij (blockDiagonal θ) ∧ op (blockDiagonal θ) (pi x) = pi fun k => op (θ k) (x k) := by
  choose s a b using fun k => (h k).inv
  have B : Bij (blockDiagonal θ) := bij_of (s := blockDiagonal s) (by rw [← blockDiagonal_mul, funext a]; exact blockDiagonal_one)
    (by rw [← blockDiagonal_mul, funext b]; exact blockDiagonal_one)
  refine ⟨B, block_filtration_ext fun c => ?_⟩
  rw [op_step B, pi_step, pi_step]
  refine ValLat.eq_of_le_of_val_le ?_ (by simp only [val_eq_length, B.lg, length_pi₂, op_step (h _), (h _).lg, le_refl])
  rintro _ ⟨v, hv, rfl⟩
  refine Sub.mem_pi.2 fun k => ?_
  rw [op_step (h k)]
  exact ⟨_, Sub.mem_pi.1 hv k, funext fun i => by simp [act_apply, blockDiagonal_apply, Fintype.sum_prod_type, ite_smul]⟩

end JetModuleSystems.U
