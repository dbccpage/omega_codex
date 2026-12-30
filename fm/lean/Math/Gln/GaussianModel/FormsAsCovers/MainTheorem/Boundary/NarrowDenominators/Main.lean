import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.TotalSpaceTheta
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.DenominatorBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.BoundaryDecomposition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.GenericPlaces

namespace FormsAsCovers.Summit.Total
open Grand Grand.Limit FormsAsCovers.Graph Filter NumberField FormsAsCovers.Period
open _root_.FormsAsCovers.Summit.Boundary (moduli baseUnits)
open GaussianFoundations (Lin World)
open Twin (π)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S) {u : T.P → ℝ}

noncomputable def poles (p : T.P) : ℝ := (T.place p).1.chain.z + (T.place p).1.chain.mirror.z

theorem poles_nonneg : 0 ≤ T.poles := fun _ => add_nonneg (Chain.z_nonneg _) (Chain.z_nonneg _)

theorem poles_twin (x : Twin T.under) (i j) : T.poles (π i x) = T.poles (π j x) := by
  simp only [poles, ← (Infinity.Pole.legs_det _).1, ← (Infinity.Pole.legs_det _).2]
  exact congrArg (fun b => b.1.z + b.1.mirror.z) (x.base i j)

variable {T} (A : T.counted.Atlas)

theorem negligible_unit : u ∈ baseUnits T.place → A.model.Negligible T.poles |u| := fun ⟨φ, e⟩ => e ▸ T.negligible_base A φ.1 φ.2

theorem negligible_moduli (m : u ∈ moduli (baseUnits T.place)) : 0 ≤ u ∧ A.model.Negligible T.poles u :=
  Model.negligible_moduli T.poles_nonneg (fun _ => negligible_unit A) m

theorem negligible_bands (m : u ∈ Boundary.base (T.place · |>.1)) : 0 ≤ u ∧ A.model.Negligible T.poles u := by
  induction m using Submodule.span_induction with
  | zero => exact ⟨le_rfl, .zero T.poles_nonneg⟩
  | add _ _ _ _ x y => exact ⟨add_nonneg x.1 y.1, x.2.add y.2⟩
  | smul c _ _ x => exact ⟨smul_nonneg c.2 x.1, x.2.smul T.poles_nonneg x.1 c⟩
  | mem _ m =>
    obtain rfl | ⟨N, rfl⟩ | ⟨N, rfl⟩ := m <;> refine ⟨fun _ => le_max_right .., ?_⟩
    · exact (negligible_unit A ⟨(thetaUnit _ 0, 0), rfl⟩).mono fun p => by simp [FormsAsCovers.Boundary.thetaProfileOrder, Over.val, Pair.val, le_abs_self]
    · exact .mono ((T.isShtukas A).atMost (T.isUnits_chain.isConvex_zp₂ N).isDivisor .zero fun p g => by simp [Chain.zp, g.anomaly])
        fun p => le_max_of_le_left (sub_zero _).ge
    · exact .mono ((T.isShtukas A).atMost (T.isUnits_chain.mirror.isConvex_zp₂ N).isDivisor .zero fun p g => by simp [Chain.zp, g.anomaly'])
        fun p => le_max_of_le_left (sub_zero _).ge

theorem hasTheta : A.model.HasTheta T.poles := hasTheta_of_base T.poles_nonneg fun _ => negligible_unit A

variable {A} in
theorem HasSquare.Above.hasTheta {h : T.HasSquare} {B} (k : h.Above A B) : k.model.HasTheta (T.poles ∘ π 0) :=
  (k.hasTheta_of_base T.poles_nonneg fun _ => negligible_unit A).trans
    (.of_le (c := 2) (fun _ => T.poles_nonneg _) (.of_nonneg fun x => by simp [T.poles_twin x 1 0, two_mul]))
    (fun _ => add_nonneg (T.poles_nonneg _) (T.poles_nonneg _)) fun _ => T.poles_nonneg _

end FormsAsCovers.Summit.Total
