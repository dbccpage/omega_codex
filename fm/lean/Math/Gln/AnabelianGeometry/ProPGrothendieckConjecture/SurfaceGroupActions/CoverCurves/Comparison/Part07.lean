import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.VertexUnit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.Pullback
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.BihomogeneousMap

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise Matrix Classical
theorem symplectic_single_inl {D : Type} [Field D] {h : ℕ} (l : Fin h) (α : Ix h → D) : sy (Pi.single (Sum.inl l) 1 : Ix h → D) α = α (.inr l) := by
  simp [sy, Pi.single_apply]
theorem symplectic_comb_single_elim {D : Type} [Field D] {h : ℕ} (a b : Fin h → D) : sy (cb (fun l => (Pi.single (Sum.inl l) 1 : Ix h → D)) a) (Sum.elim 0 b) = ∑ l, b l * a l := by
  simp [sy, cb, Pi.single_apply, Finset.sum_apply, mul_comm]
theorem cf_of_symplectic_transport {D J : Type} [Field D] {h : ℕ} {F F' : MvPolynomial (Ix h ⊕ Ix h) D} {y y' : J → Ix h → D} {E L : J → J → Prop} (T : (Ix h → D) → Ix h → D) (c : D)
    (bi : IsSymmetricBihomogeneous (2 * h - 2) F) (hy : ∀ z α, sy (y z) α = sy (y' z) (T α)) (hF : ∀ α β, e2 F α β = c * e2 F' (T α) (T β)) (H : IsChowFormOf F' y' E L) : IsChowFormOf F y E L := by
  refine ⟨⟨bi, ?_⟩, fun α z a b d => ?_⟩
  · rintro _ ⟨z, rfl⟩ α β a b
    rw [hF, H.1.2 _ ⟨z, rfl⟩ _ _ (hy z α ▸ a) (hy z β ▸ b), mul_zero]
  · simp only [hy] at a d
    obtain ⟨c', e⟩ := H.2 _ z a b d
    exact ⟨c * c', fun β => by simp only [hF, e, Function.comp, hy, mul_assoc]⟩

theorem dc7_of_dc1_dc2_dc6 : FunctionAndNormValues₂ → DualisingSheafSections → PeriodStatement → ChowFormUnique → DeepLayerStatement → NodalLayerPointsFunctions → NodalLayerDegrees → NodalLayerChowForm → NodalLayerPeriodChowForm := by
  intro _ _ _ chu deep d1 d2 d6 p _ _ Q G _ _ _ _ _ _ _ g h r x hp ly S L y _ F yv _ ⟨_, ρ, F₀, A, cz, am, _, ⟨m, hm⟩, c, pu⟩
  obtain ⟨ω, rfl, bs, ch⟩ := (d6 p Q G g h r x hp ly S L).2 _ _ _ cz
  obtain ⟨su, -, -, d⟩ := d1 p Q G g h r x hp ly S L
  have ad := (d2 p Q G g h r x hp ly S L).1
  have dp := ly.2.2.2.2
  have h2 : 2 ≤ h := by
    have := dp.2.2.2.2.1
    omega
  have li : LinearIndependent ℂ_[p] fun l : Fin h => (Pi.single (Sum.inl l) 1 : Ix h → ℂ_[p]) :=
    (Pi.linearIndependent_single_one (Ix h) ℂ_[p]).comp Sum.inl Sum.inl_injective
  have H := (chu (Qb p) ℂ_[p] (algebraMap _ _) L.X L.B h ω _ _ F₀ _ ad (deep _ p L.X G L.A ad.1 (ad.2.2.1 ▸ dp)).1 h2 bs li (fun _ _ => rfl) ch).2 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  refine cf_of_symplectic_transport (fun α => Sum.elim 0 (A *ᵥ α)) c (bi_of_e2_eq_mul_e2_mulVec A _ F c (bi_map _ ch.1) ?_ pu) (fun ⟨z, o⟩ α => ?_) (fun α β => ?_) H
  · rintro rfl
    simp at hm
  · obtain ⟨f, v, V, P, rfl⟩ := su z
    obtain ⟨-, -, -, -, e1, e2⟩ := d f v V P
    have hV := e1.1 o
    refine mul_left_cancel₀ (zC_u_ne_zero (S := S) v) ?_
    rw [yv f v V hV, am α f v V hV, symplectic_comb_single_elim, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have k := fn_mem_of_sc_mem L P ((((cz.sp _).2 (Submodule.subset_span ⟨l, rfl⟩)).1 f v).2.2.1 V hV)
    rw [e2 _ k, Function.comp, sc_eq_vertexUnit_mul_fn, place_ev_c_mul P _ k, PadicComplex.coe_eq, map_mul, vertexUnit_z]
    ring
  · rw [pu, e2_pb]
    simp only [symplectic_single_inl, Sum.elim_inr]
end ProPGrothendieck.NodalCurveReduction
