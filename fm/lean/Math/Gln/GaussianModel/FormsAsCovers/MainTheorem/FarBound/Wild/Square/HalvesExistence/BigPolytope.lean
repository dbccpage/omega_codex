import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ShtukaTotalSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.FibredCompositum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeSlopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SurfaceModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.GenericPlaces

noncomputable section

namespace FormsAsCovers.Summit.Total

open Filter Topology Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period NumberField Robustness.Polytopes Counted
open GaussianFoundations (Lin World)
open GaussianTensorProducts.Product.Transfer (top)
open scoped Grand.Volume

theorem _root_.FormsAsCovers.Summit.Counted.IsGood.box_pos {P Q ι : Type} {d n : ℕ} [Meets d P] [Divisors Q] {W : Counted P} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n]
    {𝓖 : Grand.Setting L n} [Fintype ι] {H : W.Fibres 𝓖 ι} {C A} (good : IsGood Q H C A) (Y R) :
    0 < H.base.numbers.num (.of (fun G => (good.fibred Y R).cube (G.comp C.V.subtype.toAddMonoidHom)) ^ 2) := by
  have cube : IsPolytope (E := C.V) _ := (good.fibred Y R).isPolytope_cube
  have big := lt_of_lt_of_eq (good.fibred Y R).vol_box ((C.chart.map (C.change H.hom)).vol_eq cube)
  rwa [div_pos_iff_of_pos_right (by positivity), show (C.chart.map _).numbers = _ from C.numbers, Numbers.comap_num, map_pow, Chow.map_of _ cube.toric] at big

theorem _root_.FormsAsCovers.Summit.Counted.IsGood.box_le {P Q ι : Type} {d n : ℕ} [Meets d P] [Divisors Q] {W : Counted P} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n]
    {𝓖 : Grand.Setting L n} [Fintype ι] {H : W.Fibres 𝓖 ι} {C A} (good : IsGood Q H C A) (Y : A.Places Q) (R) {v : Q → ℝ}
    (h : ∀ ψ, ∃ M, ∀ p, |Y.val p (H.hom.exp ψ)| ≤ M * v p) : ∃ M : ℝ, (good.fibred Y R).Z ≤ M • v := by
  choose M h using h
  exact ⟨∑ i, M ((good.fibred Y R).box i).1, fun p => (Finset.sum_le_sum fun _ _ => (max_le (le_abs_self _) (abs_nonneg _)).trans (h _ p)).trans_eq (Finset.sum_mul ..).symm⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S} (full : T.IsFull)

local notation "𝔠" => fun p => Pair.chain (Prod.fst (place T p))

theorem exists_legs_polytope : ∃ Z, IsPolytope Z ∧ 0 ≤ Z ∧ (fun p => Z ((T.val p).comp full.hom.exp)) = Real.log 2 • Robustness.Polytopes.legs 𝔠 := by
  have seg (c : Chain (Graph.base n)) : max (-c.val (anomalyExponent (JointVariety.two _))) 0 = Real.log 2 * c.z := by
    rw [Chain.z, mul_div_cancel₀ _ (by positivity)]; simp [JointVariety.val_two, Chain.anomaly]
  refine ⟨Toric.seg (-T.lowExp full (anomalyExponent (JointVariety.two _)) 0) + Toric.seg (-T.lowExp full (anomalyExponent (JointVariety.two _)).exponentFieldMirror 0), by fun_prop,
    fun _ => add_nonneg (le_max_right ..) (le_max_right ..), funext fun p => ?_⟩
  have := seg (T.place p).1.det.fieldMirror
  rw [Chain.fieldMirror_val, z_eq_of_fieldAnomaly (Pair.second _), Chain.fieldMirror_z] at this
  simp only [Pi.add_apply, Toric.seg, map_neg]
  erw [val_lowExp T full, val_lowExp T full]
  simp only [map_zero, add_zero, seg, this]
  simp [z_eq_of_fieldAnomaly (Pair.first _), Robustness.Polytopes.legs, mul_add]

variable {full} {C : full.fibres.base.Small} {A : T.counted.Atlas}

theorem exists_isBig (good : IsGood (W := T.counted) T.P full.fibres C A) (R : Split (W := T.counted) full.fibres C A) {m Q} (q : IsPolytope Q) (z : 0 ≤ Q)
    (pos : 0 < volOn (point 𝔠) (Q ∘ A.model.val m)) : ∃ K : ℝ, A.model.IsBig (Q ∘ A.model.val m + K • (good.fibred A.places R).Z) := by
  have := T.rank
  have dim : 2 * frank n - 1 + 1 = 2 + (2 * frank n - 2) := by omega
  have p := q.comp (A.piece m).V.subtype.toAddMonoidHom
  obtain ⟨c, lim⟩ : ∃ c, ∀ {Z}, IsPolytope Z → 0 ≤ Z → Tendsto (fun t : ℕ => A.model.vol (Q ∘ A.model.val m + (t : ℝ) • fun p => Z ((T.val p).comp full.hom.exp)) / t ^ 2)
      atTop (𝓝 (c * full.source.numbers.num (.of Z ^ 2))) := by
    obtain ⟨c, e⟩ := full.covers.exists_eq (Square.pow_mem_degree ⟨_, p, fun _ => z _, rfl⟩ _) dim
    refine ⟨(2 * frank n - 1 + 1).choose 2 * c / (2 * frank n - 1 + 1).factorial, fun {Z} a b => ?_⟩
    convert (full.covers.tendsto dim ⟨Z, a, b, rfl⟩ ⟨_, p, fun _ => z _, rfl⟩).div_const (2 * frank n - 1 + 1).factorial using 2 with t
    swap; rw [← map_pow, e]; ring
    have r := (a.comp full.hom.exp).natCast_smul t
    have := T.counted.computes (j := 2 * frank n - 1 + 1) fun _ => (p.add r).toric
    simp only [Fin.prod_const] at this
    rw [div_right_comm, top, Chow.map_of _ a.toric, ← Rat.cast_natCast (α := ℝ) t, ← Chow.of_smul (a.comp _).toric, Rat.cast_natCast, add_comm (Chow.of _)]
    erw [← Chow.of_add p.toric r.toric]
    exact congrArg (· / _ / _) this
  obtain ⟨Z, a, b, e⟩ := exists_legs_polytope full
  have log : 0 < Real.log 2 := by positivity
  have ne : c * _ = _ := tendsto_nhds_unique (lim a b) (((((T.isShtukas A).tendsto_vol (Q ∘ A.model.val m)).comp (tendsto_natCast_atTop_atTop.atTop_mul_const log)).mul_const
    (Real.log 2 ^ 2)).congr fun t => by rw [e, smul_smul, Function.comp_apply, mul_pow, ← div_div, div_mul_cancel₀ _ (by positivity)])
  let B := (good.fibred A.places R).toFibration
  have cube : IsPolytope (E := C.V) _ := B.isPolytope_cube
  have big := good.box_pos A.places R
  obtain ⟨t, k⟩ := ((lim (cube.comp C.V.subtype.toAddMonoidHom) fun _ => Lower.cube_nonneg (E := C.V) B.box _).eventually_ne
    (mul_ne_zero (left_ne_zero_of_mul (ne.trans_ne (by positivity))) big.ne')).exists
  have cv := Divisors.add_mem (A.model.isConvex q) (B.isConvex_Z t)
  exact ⟨t, cv, add_nonneg (fun _ => z _) (smul_nonneg t.cast_nonneg B.Z_nonneg), (Free.vol_nonneg _ cv).lt_of_ne' (by
    simpa only [Finset.sum_apply] using! (div_ne_zero_iff.1 k).1)⟩

end FormsAsCovers.Summit.Total
