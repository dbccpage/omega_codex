import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.BigCell.JacquetModule
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.AffineAction
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.SmoothCochainsDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
open Topology Filter Function Sh _root_.ArtinAllFields.Cx Lc
open Matrix
open Face hiding nu
attribute [-simp] coe_units_inv
variable {p M : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K] {V : Set (Pl K)} {v : Pl K} {a b c : GA K (M + M)}

variable (M V) in
abbrev Nil := supportedOnPlaces (Fin M × Fin M) V
variable (M V) in
abbrev Half := up (M + M) M V

def un : AddChar (Nil M V) (GA K (M + M)) := ⟨fun n => rad true n.1, rad_zero _, fun _ _ => rad_add ..⟩
theorem unipotentEmbedding_apply (n : Nil M V) : un n = rad true n.1 := rfl
@[fun_prop] theorem continuous_unipotentEmbedding : Continuous (un : Nil M V → _) := (Face.continuous_rad _).comp continuous_subtype_val

theorem evG_un_of_notMem (h : v ∉ V) (n : Nil M V) : evG v (un n) = 1 := by rw [unipotentEmbedding_apply, ← mem_supportedOnPlaces.1 n.2, ← Face.part_rad, evalGL_part, if_neg h]
theorem nil_ext_of_evG_un_eq {n m : Nil M V} (h : ∀ v ∈ V, evG v (un n) = evG v (un m)) : n = m :=
  Subtype.ext <| Face.rad_injective true <| ga_ext fun v => (em (v ∈ V)).elim (h v) fun k => (evG_un_of_notMem k n).trans (evG_un_of_notMem k m).symm

variable (M V) in
def yy : GA K (M + M) := part V (.mkOfMulEqOne (blk (fromBlocks 0 1 1 0)) (blk (fromBlocks 0 1 1 0)) (by simp [← map_mul, fromBlocks_multiply]))

theorem continuous_cell : Continuous fun n : Nil M V => un n * yy M V := continuous_unipotentEmbedding.mul_const _
theorem evG_yy_of_not_mem (h : v ∉ V) : evG v (yy M V) = 1 := by simp [yy, h]
theorem bl_evG_yy_eq_fromBlocks (h : v ∈ V) : bl (evG v (yy M V)) = fromBlocks 0 1 1 0 := by
  rw [yy, evalGL_part, if_pos h, evG, toBlockMatrix_map, bl]; simp [fromBlocks_map]
@[simp] theorem yy_inv_eq_self : (yy M V)⁻¹ = yy M V := (map_inv ..).symm
@[simp] theorem yy_mul_self : yy M V * yy M V = 1 := mul_eq_one_iff_eq_inv.2 yy_inv_eq_self.symm
@[simp] theorem yy_mul_yy_mul : yy M V * (yy M V * a) = a := by simp [← mul_assoc]

theorem mem_half : a ∈ Half M V ↔ ∀ v ∈ V, (bl (evG v a)).toBlocks₂₁ = 0 := mem_up.trans <| forall₂_congr fun v _ =>
  ⟨fun h => Matrix.ext fun i j => h (.natAdd M i) (.castAdd M j) j.2 (Nat.le_add_right ..), fun h i j x y =>
    (show Fin.natAdd M ⟨i - M, by omega⟩ = i from Fin.ext (Nat.add_sub_cancel' y)) ▸ congrFun₂ h _ ⟨j, x⟩⟩

theorem un_mem_half (n : Nil M V) : un n ∈ Half M V := mem_half.2 (by simp [unipotentEmbedding_apply])

theorem split_half (q : Half M V) : part V q.1 = rad true (split true (part V q.1)).1 * levi (split true (part V q.1)).2 := by
  obtain ⟨w, m, e⟩ := (Face.exists_rad_levi_iff (b := true) (γ := part V q.1)).2 <| mat_ext fun v => by
    rw [Matrix.map_zero _ (map_zero _)]
    change (bl (evG v (part V q.1))).toBlocks₂₁ = 0
    rw [evalGL_part]; split_ifs with h
    exacts [mem_half.1 q.2 v h, by simp [bl, ← fromBlocks_one]]
  rw [e, Face.split_eq]

def lev : Half M V →* LeviGroup M M (Af K) := .mk' (fun q => (split true (part V q.1)).2) fun q r => by
  rw [Subgroup.coe_mul, map_mul, split_half q, split_half r, Face.par_mul]; simp only [Face.split_eq]
def adj : Half M V →* GL (Fin M × Fin M) (Af K) := (ad true).comp lev
def org (q : Half M V) : Nil M V := toSupportedOnPlaces V (split true (part V q.1)).1

theorem evG_half (h : v ∈ V) (q : Half M V) : evG v q.1 = evG v (un (org q) * levi (lev q)) := by
  simpa [h, unipotentEmbedding_apply, org, lev, val_toPl_eq_idem_smul, Face.ev_idem_smul] using congrArg (evG v) (split_half q)

theorem un_adj_smul_mul (q : Half M V) (n : Nil M V) : un (adj q • n) * q.1 = q.1 * un n := ga_ext fun v => by
  by_cases h : v ∈ V
  · rw [map_mul, map_mul, evG_half h, ← map_mul, ← map_mul, ← mul_assoc, ← AddChar.map_add_eq_mul, add_comm (_ • n), AddChar.map_add_eq_mul, mul_assoc, mul_assoc,
      unipotentEmbedding_apply n, Face.levi_rad]; rfl
  · simp [evG_un_of_notMem h]

theorem origin_mul₂ (q r : Half M V) : org (q * r) = org q + adj q • org r := nil_ext_of_evG_un_eq fun v h => by
  have := evG_half h (q * r)
  rw [Subgroup.coe_mul, map_mul, evG_half h, evG_half h, ← map_mul, unipotentEmbedding_apply, unipotentEmbedding_apply, Face.par_mul, map_mul lev, map_mul (evG v), map_mul (evG v)] at this
  exact (mul_right_cancel this).symm

theorem org_un_and_adj_un (n : Nil M V) : org ⟨_, un_mem_half n⟩ = n ∧ adj ⟨_, un_mem_half n⟩ = 1 := by
  simp [org, adj, lev, unipotentEmbedding_apply, Face.part_rad, Subtype.ext_iff, val_toPl_eq_idem_smul, mem_supportedOnPlaces.1 n.2]

theorem continuous_unrad : Continuous (radicalCoordinate true : GA K (M + M) → _) := continuous_pi fun _ => continuous_toBlockMatrix.matrix_elem _ _

theorem continuous_frame : Continuous fun q : Half M V => (org q, adj q) := by
  have c : Continuous fun q : Half M V => part V q.1 := by fun_prop
  have e (q : Half M V) : (bl (part V q.1)).toBlocks₁₁ = (lev q).1.val ∧ (bl (part V q.1)).toBlocks₂₂ = (lev q).2.val := by rw [split_half q]; exact diagonalBlocks_radical_mul_levi ..
  have l : Continuous (lev : Half M V → _) := continuous_prodMk.2
    ⟨continuous_of_val (f := (MonoidHom.fst ..).comp lev) (((continuous_toBlockMatrix.comp c).matrix_submatrix .inl .inl).congr fun q => (e q).1),
      continuous_of_val (f := (MonoidHom.snd ..).comp lev) (((continuous_toBlockMatrix.comp c).matrix_submatrix .inr .inr).congr fun q => (e q).2)⟩
  refine .prodMk (continuous_toPl_supportedOnPlaces.comp ((continuous_unrad.comp (c.mul (Face.continuous_levi.comp l).inv)).congr fun q => ?_)) (continuous_of_val (continuous_matrix fun i j =>
    ((Units.continuous_val.comp l.fst).matrix_elem i.1 j.1).mul ((Units.continuous_coe_inv.comp l.snd).matrix_elem j.2 i.2)))
  exact (congrArg (radicalCoordinate true) (mul_inv_eq_of_eq_mul (split_half q))).trans (unrad_rad _)

variable (M V) in
theorem exists_adic_nil (X : Side p K) : ∃ e : Nil M V →+ Fin (M * M * ∑ᶠ v ∈ V, locDeg p v) → ℚ_[p], IsAdic p e ∧ (∀ x, e x = 0 ↔ idem (wild p K) • x = 0) ∧
    ∀ g : GL (Fin M × Fin M) (Af K), ActsOnOrientationBy e (DistribSMul.toAddMonoidHom _ g) (eps p V ℤ_[p] g.det⁻¹) := by
  obtain ⟨e, h, k, o⟩ := exists_adic (p := p) (g := M * M * ∑ᶠ v ∈ V, locDeg p v) (fun _ => V) (Nil M V) (fun x => mem_supportedOnPlaces.trans funext_iff) (by simp)
  refine ⟨e, h, k, fun g => ?_⟩
  convert o (part V g) (DistribSMul.toAddMonoidHom _ g) (fun x => ⟨(g.val - 1) *ᵥ x, by simp [val_part', add_mulVec, smul_mulVec]⟩) (fun x => ?_) using 2
  · have : GeneralLinearGroup.det (part V g) = part V g.det := Units.ext <| ArtinSoluble.Z.K.Ad.ev_ext fun v => by
      simp only [ev_part, GeneralLinearGroup.val_det_apply, RingHom.map_det]
      rw [val_part, map_add]
      by_cases h : v ∈ V <;> simp [map_idem_smul, h]
    simp only [this, map_inv, eps, MonoidHom.comp_apply, part_univ]
  · rw [val_part', add_mulVec, smul_mulVec, ← mulVec_smul, mem_supportedOnPlaces.1 x.2, sub_mulVec, add_sub_cancel]; rfl

section
variable {Q : Subgroup (GA K (M + M))} (mem : ∀ n : Nil M V, un n ∈ Q)

def unipotentInclusion : AddChar (Nil M V) Q := ⟨fun n => ⟨_, mem n⟩, Subtype.ext (AddChar.map_zero_eq_one un), fun _ _ => Subtype.ext (AddChar.map_add_eq_mul un ..)⟩

theorem isRad (cl : IsClosed (Q : Set (GA K (M + M)))) (le : Q ≤ Half M V) : SmoothCohomology.IsRad p (unipotentInclusion mem) := by
  have dv {n : ℕ} (h : n ≠ 0) (x : Nil M V) : n • algebraMap K (Af K) (n : K)⁻¹ • x = x := by
    rw [← Nat.cast_smul_eq_nsmul (Af K), smul_smul, ← map_natCast (algebraMap K _), ← map_mul, mul_inv_cancel₀ (by simpa), map_one, one_smul]
  obtain ⟨U, t⟩ : ∃ U : ℕ → Subgroup (GA K (M + M)), Ind.Tower U := ⟨_, BorelIwasawa.tower⟩
  refine ⟨⟨fun O o => ?_⟩, ⟨(U 0).subgroupOf Q, (t.isOpen 0).preimage continuous_subtype_val, cl.isClosedEmbedding_subtypeVal.isCompact_preimage (t.isCompact 0)⟩,
    ⟨fun n h x y (e : n • x = n • y) => by rw [← dv h x, smul_comm, e, smul_comm, dv h]⟩, fun _ _ e => nil_ext_of_evG_un_eq fun v _ => congrArg (evG v ·.1) e,
    fun q n => ⟨_, Subtype.ext (eq_mul_inv_of_mul_eq (un_adj_smul_mul ⟨_, le q.2⟩ n))⟩, fun O o => ?_⟩
  · obtain ⟨O', o, s⟩ := (mem_nhds_subtype ..).1 o
    obtain ⟨n, h⟩ := t.small O' o
    exact ⟨⟨(U n).subgroupOf Q, (t.isOpen n).preimage continuous_subtype_val⟩, fun x m => s (h x m)⟩
  · let f (q : Q) : Nil M V := toSupportedOnPlaces V fun i => algebraMap K (Af K) (p : K)⁻¹ * radicalCoordinate true q.1 i
    have e (n) : f (unipotentInclusion mem n) = algebraMap K (Af K) (p : K)⁻¹ • n := by
      simp only [f, show (unipotentInclusion mem n).1 = rad true n.1 from rfl, unrad_rad]; exact toPl_val_eq_self (algebraMap K (Af K) (p : K)⁻¹ • n)
    have c : Continuous fun q => unipotentInclusion mem (f q) := continuous_induced_rng.2 (continuous_unipotentEmbedding.comp (continuous_toPl_supportedOnPlaces.comp
      (continuous_const.mul (continuous_unrad.comp continuous_subtype_val))))
    exact ⟨_, mem_map.1 (c.tendsto' 1 1 (by rw [← (unipotentInclusion mem).map_zero_eq_one, e, smul_zero]) o), fun n m => ⟨_, m, by rw [e, dv hp.out.ne_zero]⟩⟩
end

variable (V a) in
def IsBig : Prop := ∀ v ∈ V, (bl (evG v a)).toBlocks₂₁.det ≠ 0

variable (v a) in
theorem exists_blocks : ∃ A B C D, bl (evG v a) = fromBlocks A B C D := ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩

theorem big_of_mul (hb : b ∈ Half M V) (hc : c ∈ Half M V) (h : IsBig V (b * a * c)) : IsBig V a := fun v m z => h v m <| by
  rw [map_mul, map_mul, toBlockMatrix_mul, toBlockMatrix_mul, ← fromBlocks_toBlocks (bl (evG v a)), ← fromBlocks_toBlocks (bl (evG v b)), ← fromBlocks_toBlocks (bl (evG v c))]
  simp [mem_half.1 hb v m, mem_half.1 hc v m, fromBlocks_multiply, z]

theorem big_left (h : b ∈ Half M V) : IsBig V (b * a) ↔ IsBig V a :=
  ⟨fun _ => big_of_mul h (one_mem _) (by simpa), fun _ => big_of_mul (inv_mem h) (one_mem _) (by simpa)⟩
theorem big_right (h : b ∈ Half M V) : IsBig V (a * b) ↔ IsBig V a :=
  ⟨fun _ => big_of_mul (one_mem _) h (by simpa), fun _ => big_of_mul (one_mem _) (inv_mem h) (by simpa)⟩
theorem big_cell (n : Nil M V) (h : b ∈ Half M V) : IsBig V (un n * yy M V * b) := (big_right h).2 ((big_left (un_mem_half n)).2 fun v m => by simp [bl_evG_yy_eq_fromBlocks m])

variable (fin : V.Finite)
include fin

variable (M) in
theorem exists_coords : ∃ x : Nil M V ≃ₜ ∀ k : V × Fin M × Fin M, k.1.1.adicCompletion K, ∀ n k, x n k = ev k.1.1 (n.1 k.2) := by
  choose s c e z using BruhatCochains.BruhatPeriod.exists_single (K := K)
  have := fin.fintype
  let f (x : ∀ k : V × Fin M × Fin M, k.1.1.adicCompletion K) : Nil M V := toSupportedOnPlaces V fun i => ∑ v : V, s v (x (v, i))
  have k (x) (v : V) (i) : ev v.1 ((f x).1 i) = x (v, i) := by
    simp only [f, val_toPl_eq_idem_smul, Pi.smul_apply, smul_eq_mul, map_mul, ArtinSoluble.Z.K.Ad.ev_idem, v.2, if_true, one_mul, map_sum]
    refine (Fintype.sum_eq_single v fun w n => ?_).trans (e ..)
    rw [← e w (x (w, i)), z]; simp [ArtinSoluble.Z.K.Ad.ev_idem, Subtype.coe_ne_coe.2 n.symm]
  exact ⟨⟨⟨fun n k => ev k.1.1 (n.1 k.2), f, fun n => nil_ext_of_evG_un_eq fun v m => by simp only [unipotentEmbedding_apply, Face.localComponent_unipotentRadical, comp_def, k _ ⟨v, m⟩], fun x => funext fun _ => k ..⟩,
    continuous_pi fun k => (ArtinSoluble.Z.K.Ad.continuous_ev _).comp ((continuous_apply k.2).comp continuous_subtype_val),
    continuous_toPl_supportedOnPlaces.comp (continuous_pi fun i => continuous_finsetSum _ fun v _ => (c _).comp (continuous_apply (v, i)))⟩, fun _ _ => rfl⟩

variable (M) in
theorem exists_coord : ∃ z : GA K (M + M) → Nil M V, ∀ a, IsBig V a → ContinuousAt z a ∧ ∀ n, (un n * yy M V)⁻¹ * a ∈ Half M V ↔ z a = n := by
  obtain ⟨x, e⟩ := exists_coords M fin
  refine ⟨fun a => x.symm fun k => ((bl (evG k.1.1 a)).toBlocks₁₁ * (bl (evG k.1.1 a)).toBlocks₂₁⁻¹) k.2.1 k.2.2, fun a h =>
    ⟨x.symm.continuous.continuousAt.comp (continuousAt_pi.2 fun k => ?_), fun n => ?_⟩⟩
  · have c := (continuous_toBlockMatrix (n := M) (n' := M)).comp (continuous_evalGL k.1.1)
    have i : ContinuousAt (fun a => (bl (evG k.1.1 a)).toBlocks₂₁⁻¹) a :=
      (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (h _ k.1.2))).comp (c.matrix_submatrix .inr .inl).continuousAt
    exact (continuous_id.matrix_elem k.2.1 k.2.2).continuousAt.comp ((c.matrix_submatrix .inl .inl).continuousAt.mul i)
  rw [x.symm_apply_eq, mem_half, funext_iff, Prod.forall, Subtype.forall]
  refine forall₂_congr fun v m => ?_
  have := invertibleOfIsUnitDet _ (h v m).isUnit
  refine .trans ?_ ((mul_inv_eq_iff_eq_mul_of_invertible (bl (evG v a)).toBlocks₂₁ (bl (evG v a)).toBlocks₁₁ (mat (ev v ∘ n.1))).symm.trans (by simp [← Matrix.ext_iff, e]))
  obtain ⟨A, B, C, D, k⟩ := exists_blocks v a
  simp [unipotentEmbedding_apply, map_inv (evG v), ← Face.rad_neg (B := v.adicCompletion K), bl_evG_yy_eq_fromBlocks m, k, fromBlocks_multiply, add_neg_eq_zero]

theorem IsBig.exists_cell (h : IsBig V a) : ∃ n : Nil M V, ∃ q ∈ Half M V, un n * yy M V * q = a :=
  let ⟨_, k⟩ := exists_coord M fin; ⟨_, _, ((k a h).2 _).2 rfl, mul_inv_cancel_left ..⟩

theorem exists_ext {D : Type} [AddCommGroup D] {F : Nil M V → D} (h : IsSch .univ F) :
    ∃ F', OnQuot (Half M V) F' ∧ (∀ n, F' (un n * yy M V) = F n) ∧ ∀ a, ¬ IsBig V a → F' a = 0 := by
  obtain ⟨z, k⟩ := exists_coord M fin
  refine ⟨fun a => if IsBig V a then F (z a) else 0, ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_, fun a q m => ?_⟩, fun n => ?_, fun _ => (if_neg ·)⟩
  · by_cases b : IsBig V a
    · have o : ∀ᶠ x in 𝓝 a, IsBig V x := fin.eventually_all.2 fun v m =>
        ((continuous_toBlockMatrix.comp (continuous_evalGL v)).matrix_submatrix .inr .inl).matrix_det.continuousAt.eventually_ne (b v m)
      filter_upwards [o, (k a b).1.eventually (h.smooth.eventually_eq _)] with x c e
      simp [b, c, e]
    · have cl := (isClosed_up (M := M) (T := V)).mul_left_of_isCompact (h.compact.image continuous_cell)
      filter_upwards [cl.compl_mem_nhds (x := a) (by rintro ⟨_, ⟨n, -, rfl⟩, q, m, rfl⟩; exact b (big_cell n m))] with x m
      rw [if_neg b, ite_eq_right_iff]
      exact fun c => by_contra fun n => m ⟨_, ⟨_, subset_tsupport F n, rfl⟩, _, ((k x c).2 _).2 rfl, mul_inv_cancel_left ..⟩
  · exact if_ctx_congr (big_right m) (fun b => congrArg F (((k _ ((big_right m).2 b)).2 _).1 (mul_assoc _ a q ▸ mul_mem (((k a b).2 _).2 rfl) m))) fun _ => rfl
  · have b := mul_one (un n * yy M V) ▸ big_cell n (one_mem _)
    exact (if_pos b).trans (congrArg F (((k _ b).2 n).1 (by rw [inv_mul_cancel]; exact one_mem _)))

variable (M) in
theorem exists_cut [NeZero M] (ne : V.Nonempty) : ∃ u : Nil M V → GA K (M + M), Continuous u ∧ Tendsto u (cocompact _) (𝓝 1) ∧ ∀ n, ¬ IsBig V (u n * (un n * yy M V)) := by
  obtain ⟨x, hx⟩ := exists_coords M fin
  choose s c e z using BruhatCochains.BruhatPeriod.exists_single (K := K)
  have := fin.fintype; have := ne.to_subtype
  choose sel top using Finite.exists_max (α := V × Fin M × Fin M) (β := ℝ)
  let h (n k) := max 1 ‖x n k‖
  let low (k : V × Fin M × Fin M) (t) : GA K (M + M) := rad false (Pi.single k.2 (-s k.1 t))
  have cx (k) : Continuous (x · k) := (continuous_apply k).comp x.continuous
  have cl (k) : Continuous (low k) := (Face.continuous_rad _).comp ((continuous_single k.2).comp (c _).neg)
  have lc (n) : ∀ᶠ m in 𝓝 n, h m = h n := by
    simp only [funext_iff]
    refine eventually_all.2 fun k => (Metric.tendsto_nhds.1 ((cx k).tendsto n) 1 one_pos).mono fun m d => ?_
    have l {m n} (d : dist (x m k) (x n k) < 1) : h m k ≤ h n k := max_le (le_max_left ..) <| by
      rw [dist_eq_norm] at d
      exact sub_add_cancel (x m k) (x n k) ▸ (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max d.le le_rfl)
    exact (l d).antisymm (l (by rwa [dist_comm]))
  have nz {n k} (l : 1 < h n k) : x n k ≠ 0 := fun z => by simp [h, z] at l
  let U (H : _ → ℝ) (n) := if 1 < H (sel H) then low (sel H) (x n (sel H))⁻¹ else (un n * yy M V)⁻¹
  refine ⟨fun n => U (h n) n, continuous_iff_continuousAt.2 fun n => .congr (f := U (h n)) ?_ ((lc n).mono fun m e => congrArg (U · m) e.symm), fun O o => ?_, fun n => ?_⟩
  · unfold U; split_ifs with l
    exacts [(cl _).continuousAt.comp ((cx _).continuousAt.inv₀ (nz l)), continuous_cell.fun_inv.continuousAt]
  · have far (k) : ∀ᶠ r in atTop, ∀ t, ‖t‖ = r → low k t⁻¹ ∈ O := by
      rw [← eventually_comap, comap_norm_atTop]
      exact ((cl k).tendsto' 0 1 (by simp [low, show s k.1 0 = 0 by simpa using z k.1 0])).comp tendsto_inv₀_cobounded o
    obtain ⟨r, hr⟩ := eventually_atTop.1 ((eventually_gt_atTop 1).and (eventually_all.2 far))
    refine mem_map.2 (mem_of_superset (x.isCompact_preimage.2 (isCompact_pi_infinite fun _ => isCompact_closedBall 0 r)).compl_mem_cocompact fun n m => ?_)
    obtain ⟨k, m⟩ := not_forall.1 m
    obtain ⟨l, f⟩ := hr _ ((le_max_of_le_right (le_of_not_ge (mt mem_closedBall_zero_iff.2 m))).trans (top (h n) k))
    simp only [Set.mem_preimage, U, if_pos l]
    exact f _ _ (max_eq_right ((lt_max_iff.1 l).resolve_left (lt_irrefl _)).le).symm
  · simp only [U]
    obtain ⟨v, i, j⟩ := sel (h n)
    split_ifs with l <;> refine fun b => b v v.2 (det_eq_zero_of_column_eq_zero j fun r => ?_)
    · have := nz l
      rw [hx] at this
      by_cases k : r = j <;> simp [low, unipotentEmbedding_apply, bl_evG_yy_eq_fromBlocks v.2, fromBlocks_multiply, Matrix.mul_apply, Pi.single_apply, k, apply_ite (ev v.1), e, hx, this]
    · rw [inv_mul_cancel]; simp [bl, toBlocks₂₁]

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
