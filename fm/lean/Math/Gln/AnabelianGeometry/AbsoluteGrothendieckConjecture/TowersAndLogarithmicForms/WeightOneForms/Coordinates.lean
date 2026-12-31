import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.SenMatrix.FreeBasisDense
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.Interpolation.CharacterOrthogonality

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def IsDualCoordinates {X : Ctx p} (V : Subgroup X.F) {R : ℕ} (b : Fin R → X.F) (P0 : X.F → Fin R → ℤ_[p]) : Prop :=
  (∀ j, b j ∈ V) ∧ (∀ i, IsHom p V fun v => P0 v i) ∧ ∀ w : X.F → ℂ_[p], ContinuousOn w V →
    (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') → ∀ v ∈ V, w v = form (fun j => w (b j)) (P0 v)

theorem continuous_zc_weightOneForms : Continuous (GaussFieldAbelConverse.zc p) :=
  (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val

theorem zc_injective_weightOneForms : Function.Injective (GaussFieldAbelConverse.zc p) :=
  (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective

theorem exists_isDualCoordinates₄ (hX : GenusZeroDataExist p) (X : Ctx p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ (R : ℕ) (b : Fin R → X.F) (P0 : X.F → Fin R → ℤ_[p]), IsDualCoordinates V b P0 := by
  classical
  obtain ⟨M, rfl, -⟩ := (hX.2.2.2 X).1 V hV
  have hF := M.ex.2.1
  obtain ⟨f, hf, hfg⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.BB.exists_dual_coordinates_of_isFreeProPBasis p hV hF
  let P0 : X.F → Fin M.R → ℤ_[p] := fun v i => if h : v ∈ M.V then f i ⟨v, h⟩ else 0
  have hP : ∀ (v : M.V) i, P0 v i = f i v := fun v i => dif_pos v.2
  refine ⟨M.R, fun j => M.b j, P0, fun j => (M.b j).2, fun i => ⟨?_, fun x hx y hy => ?_⟩, fun w hc ha v hv => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact (hf i).1.congr fun v => (hP v i).symm
  · exact (hP (⟨x, hx⟩ * ⟨y, hy⟩) i).trans (((hf i).2 _ _).trans
      (congrArg₂ (· + ·) (hP ⟨x, hx⟩ i).symm (hP ⟨y, hy⟩ i).symm))
  · let φ : M.V →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun v => Multiplicative.ofAdd
      (w v - ∑ i, GaussFieldAbelConverse.zc p (f i v) * w (M.b i))) fun x y => by
        rw [← ofAdd_add, Subgroup.coe_mul, ha _ x.2 _ y.2]
        simp only [(hf _).2, map_add, add_mul, Finset.sum_add_distrib]
        congr 1; ring
    have hcl : IsClosed (φ.ker : Set M.V) := by
      have e : (φ.ker : Set M.V) = {v : M.V | w v - ∑ i, GaussFieldAbelConverse.zc p (f i v) * w (M.b i) = 0} := rfl
      rw [e]
      refine isClosed_eq (Continuous.sub (continuousOn_iff_continuous_restrict.1 hc) ?_) continuous_const
      exact continuous_finset_sum _ fun i _ => (continuous_zc_weightOneForms.comp (hf i).1).mul continuous_const
    have h1 := AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix.mem_of_isClosed_of_isFreeProPBasis p X.hyp.1.2.2.1 hV hF φ.ker hcl (fun j => by
      show w (M.b j) - ∑ i, GaussFieldAbelConverse.zc p (f i (M.b j)) * w (M.b i) = 0
      simp [hfg, apply_ite (GaussFieldAbelConverse.zc p)]) ⟨v, hv⟩
    have h2 : w v - ∑ i, GaussFieldAbelConverse.zc p (f i ⟨v, hv⟩) * w (M.b i) = 0 := h1
    rw [sub_eq_zero] at h2
    rw [h2, form]
    exact Finset.sum_congr rfl fun i _ => by rw [← hP ⟨v, hv⟩ i]

theorem isHom_eq_sum_dualCoordinates {X : Ctx p} {V : Subgroup X.F} {R : ℕ} {b : Fin R → X.F} {P0 : X.F → Fin R → ℤ_[p]}
    (h : IsDualCoordinates V b P0) (l : X.F → ℤ_[p]) (hl : IsHom p V l) (v : X.F) (hv : v ∈ V) :
    l v = ∑ j, P0 v j * l (b j) := by
  apply zc_injective_weightOneForms
  rw [h.2.2 (fun v => GaussFieldAbelConverse.zc p (l v)) (continuous_zc_weightOneForms.comp_continuousOn hl.1)
    (fun x hx y hy => by rw [hl.2 x hx y hy, map_add]) v hv]
  simp [form]

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
