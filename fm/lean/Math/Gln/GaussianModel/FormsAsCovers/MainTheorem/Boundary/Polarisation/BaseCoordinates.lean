import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.Pencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.ChartApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.InscribedPolytopes
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.SiuInequality

namespace FormsAsCovers.Summit
open Grand Grand.Limit FormsAsCovers.Graph Filter NumberField FormsAsCovers.Period Finset
open GaussianFoundations (Lin World)
open Twin (π)

section
variable {P ι β : Type} [Fintype ι] {d m : ℕ} [Meets d P] {f a : P → ℝ} {X : Model P (d + 1)}

theorem deg_prod_le_volume {u : ι → P → ℝ} (c : ∀ i, IsConvex (u i)) (e : Fintype.card ι = d + 1) : deg (∏ i, cl (u i)) / (d + 1).factorial ≤ Tests.volume (∑ i, u i) :=
  div_le_div_of_nonneg_right (e ▸ sum_fn univ u ▸ prod_le_pow deg (fun _ => Made.deg_nonneg') c) (by simp)

namespace Cover.ArePencils
variable (h : ArePencils f a)
include h

theorem exists_product : ∃ U, IsConvex U ∧ ∃ c > (0 : ℝ), ∀ N : ℕ, ∃ u : Fin (d + 1) → P → ℝ,
    (∀ j, IsConvex (u j)) ∧ ∑ j, u j = U + (N : ℝ) • (f + a) ∧ deg (∏ j, cl (u j)) = c * N ^ 2 := by
  obtain ⟨g, cv, pos⟩ := h.pos
  obtain _ | e := d
  · exact (pos.ne' (by simpa using Meets.graded ![f, a] (by simp))).elim
  refine ⟨_, Model.convex_natCast e cv, _, pos, fun N => ⟨Matrix.vecCons ((N : ℝ) • f) (Matrix.vecCons ((N : ℝ) • a) fun _ => g),
    Fin.cons (Model.convex_natCast N h.1.1) (Fin.cons (Model.convex_natCast N h.1.2) fun _ => cv), ?_, ?_⟩⟩
  · ext; simp [Fin.sum_univ_succ]; ring
  · simp [Fin.prod_univ_succ, mul_assoc]; ring

theorem spans (vol : X.vol = Tests.volume) : X.Spans 2 (f + a) := by
  obtain ⟨U, cv, c, pos, k⟩ := h.exists_product
  refine ⟨U, cv, c / (d + 1).factorial, by positivity, fun N => ?_⟩
  obtain ⟨u, cu, sum, eq⟩ := k N
  rw [vol, ← sum, div_mul_eq_mul_div, ← eq]; exact deg_prod_le_volume cu (by simp)

theorem spans_square {b : P → β} {S : Square b m} (O : S.Over X) : O.model.Spans 2 ((f + a) ∘ π 0) := by
  obtain ⟨⟨U, cv, c, pos, k⟩, K, poly, big⟩ := And.intro h.exists_product S.fibre_pos
  refine ⟨_, Model.convex_add (Twin.convex cv 0) (Model.convex_natCast m (Twin.convex poly.convex 1)), (S.fibre fun _ => K) * c / (d + m + 1).factorial, by positivity, fun N => ?_⟩
  obtain ⟨u, cu, sum, eq⟩ := k N
  rw [O.vol, div_mul_eq_mul_div, mul_assoc, ← eq, ← S.product (i := 0) (k := 1) (by simp) (cu · |>.isDivisor) fun _ => poly.convex.isDivisor]
  convert deg_prod_le_volume (u := fun j => S.ext (Sum.elim (u · ∘ π 0) (fun _ : Fin m => K ∘ π 1) j))
    (Sum.rec (fun j => S.convex (Twin.convex (cu j) 0)) fun _ => S.convex (Twin.convex poly.convex 1)) (by simp; omega) using 2
  · rw [Fintype.prod_sum_type]; rfl
  rw [← map_sum]; congr 1; ext x
  have := congrFun sum (π 0 x)
  simp at this ⊢; linarith

end Cover.ArePencils
end

theorem Model.IsGrid.swap {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {f a : P → ℝ} (G : X.IsGrid f ![a]) (h : ∃ u, X.InChart u ∧ u ⊔ 0 = a) : X.IsGrid a ![f] :=
  ⟨G.inscribes, h, by simpa using G.first, by simpa [add_comm] using G.spans, by simpa [add_comm] using G.theta⟩

namespace Total
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S) {u : T.P → ℝ}

theorem eventually_inChart (m : u ∈ units T.P) : ∀ᶠ A in T.counted.models, A.model.InChart u :=
  let ⟨ψ, e⟩ := (T.mem_units u).1 m; (T.counted.eventually_mem ψ).mono fun _ h => let ⟨k, i⟩ := h.exists; ⟨k, ⟨ψ, i⟩, e⟩

theorem eventually_leg {c : T.P → Chain (Graph.base n)} (m : ∀ φ, (fun p => (c p).G φ) ∈ units T.P) :
    ∀ᶠ A in T.counted.models, ∃ u, A.model.InChart u ∧ u ⊔ 0 = fun p => (c p).z :=
  (T.eventually_inChart (Submodule.smul_mem _ (Real.log 2)⁻¹ (neg_mem (show (fun p => (c p).anomaly 2) ∈ _ from m _)))).mono fun _ h =>
    ⟨_, h, funext fun p => by simp [Chain.z, div_eq_inv_mul, mul_max_of_nonneg _ _ (show 0 ≤ (Real.log 2)⁻¹ by positivity)]⟩

set_option quotPrecheck false
local notation "𝐟" => fun p => (T.place p).1.det.z
local notation "𝐬" => fun p => (T.place p).1.det.mirror.z

theorem poles_eq_add : T.poles = 𝐟 + 𝐬 := funext fun _ => (congrArg₂ (· + ·) (Infinity.Pole.legs_det _).1 (Infinity.Pole.legs_det _).2).symm

theorem eventually_isGrid : ∀ᶠ A in T.counted.models, (A.model.IsGrid 𝐟 ![𝐬] ∧ A.model.IsGrid 𝐬 ![𝐟]) ∧
    ∀ {h : T.HasSquare} {B} (k : h.Above A B), k.model.IsGrid (𝐟 ∘ π 0) ![𝐬 ∘ π 0] ∧ k.model.IsGrid (𝐬 ∘ π 0) ![𝐟 ∘ π 0] := by
  have dets := T.places.dets
  filter_upwards [T.eventually_inscribes, T.eventually_leg dets.unit, T.eventually_leg (FormsAsCovers.Boundary.Good.units_mirror ⟨dets.unit, dets.bound⟩).1] with A ins fast slow
  have seg : A.model.IsSegment 𝐬 := let ⟨_, m, e⟩ := slow; e ▸ Model.isSegment_pos m.mem
  have G : A.model.IsGrid 𝐟 ![𝐬] := ⟨ins, fast, Fin.forall_fin_one.2 seg, Fin.sum_univ_one ![𝐬] ▸ T.arePencils.spans rfl,
    by rw [Fin.sum_univ_one]; exact T.poles_eq_add ▸ hasTheta A⟩
  refine ⟨⟨G, G.swap slow⟩, fun k => ?_⟩
  have up {z} : (∃ u, A.model.InChart u ∧ u ⊔ 0 = z) → ∃ u, k.model.InChart u ∧ u ⊔ 0 = z ∘ π 0 := fun ⟨_, m, e⟩ => ⟨_, m.pull (k.over.hom 0), e ▸ rfl⟩
  have G' : k.model.IsGrid (𝐟 ∘ π 0) ![𝐬 ∘ π 0] := ⟨k.over.inscribes ins rfl, up fast, Fin.forall_fin_one.2 (seg.pull (k.over.hom 0)),
    by rw [Fin.sum_univ_one]; exact T.arePencils.spans_square k.over, by rw [Fin.sum_univ_one]; exact (T.poles_eq_add ▸ k.hasTheta :)⟩
  exact ⟨G', G'.swap (up slow)⟩

end Total
end FormsAsCovers.Summit
