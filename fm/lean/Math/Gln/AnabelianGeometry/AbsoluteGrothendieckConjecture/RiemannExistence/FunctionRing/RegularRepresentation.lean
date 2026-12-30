import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.FieldStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PolynomialGrowth.PolynomialExtension

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingProperties
open Polynomial Filter Topology AbsoluteGrothendieck.RiemannExistenceFunctionRing
noncomputable section

theorem as_inv : Inv_Cut := by
  intro G _ m a g f hf hc
  classical
  obtain ⟨h1, k, C, h2⟩ := hf
  have hD : ∀ u : ℂ, u ∉ Finset.univ.image a ↔ u ∉ Set.range a := fun u => by simp
  have hcl : IsOpen (Set.range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  obtain ⟨r, hr⟩ := CurveFundamentalGroupGenerators.PolynomialGrowth.exists_polynomial_eq_off_finset_of_growth (Finset.univ.image a) (fun u : ℂ => f u 1) (fun u0 hu0 => by
    have h0 := (hD u0).1 hu0
    refine ((h1 u0 h0 1).congr ?_).differentiableAt
    filter_upwards [hcl.mem_nhds h0] with u hu
    split_ifs
    · rfl
    · exact hc u hu _ _) C k (fun u hu => h2 u ((hD u).1 hu) 1)
  exact ⟨r, fun u hu x => (hc u hu x 1).trans (hr u ((hD u).2 hu))⟩

def reg (G : Type) [Group G] : G →* ((G → ℂ) →L[ℂ] (G → ℂ)) where
  toFun g := ContinuousLinearMap.pi fun x : G => ContinuousLinearMap.proj (g⁻¹ * x)
  map_one' := by ext v x; simp
  map_mul' g h := by ext v x; simp [mul_assoc]

theorem reg_single {G : Type} [Group G] [DecidableEq G] (g x : G) :
    reg G g (Pi.single x 1) = Pi.single (g * x) 1 := by
  ext y
  show (Pi.single x (1 : ℂ) : G → ℂ) (g⁻¹ * y) = _
  by_cases h : y = g * x
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne]
    intro e; apply h; rw [← e, mul_inv_cancel_left]

theorem as_sep : Sol_Cut → Sep_Cut := by
  intro hS G _ _ m a g δ ha hδ
  classical
  letI : Fintype G := Fintype.ofFinite G
  obtain ⟨Ph, k, C, h1, u, hu, hU⟩ := hS ((G → ℂ) →L[ℂ] (G → ℂ)) G (reg G) m a g ha
  have hne : Ph u (Pi.single δ 1) ≠ Ph u (Pi.single 1 1) := by
    intro e
    obtain ⟨w, hw⟩ := hU
    have e2 := congrArg (fun v : G → ℂ => ((w⁻¹ : _ˣ) : (G → ℂ) →L[ℂ] (G → ℂ)) v) e
    simp only [← hw, ← ContinuousLinearMap.mul_apply, Units.inv_mul, ContinuousLinearMap.one_apply] at e2
    have e3 := congrFun e2 δ
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hδ] at e3
    exact one_ne_zero e3
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hne
  refine ⟨fun u x => Ph u (Pi.single x 1) y, u, 1, ⟨fun u0 h0 x => ?_, k, C, fun v hv x => ?_⟩, hu, by rwa [one_mul]⟩
  · let ℓ : ((G → ℂ) →L[ℂ] (G → ℂ)) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj y).comp (ContinuousLinearMap.apply ℂ (G → ℂ) (Pi.single x 1))
    refine ((ℓ.analyticAt _).comp (h1 u0 h0).1).congr (Eventually.of_forall fun v => ?_)
    simp only [Function.comp_apply]
    split_ifs
    · rfl
    · show Ph v (reg G _ (Pi.single x 1)) y = _
      rw [reg_single]
  · refine le_trans ?_ (h1 v hv).2
    refine (norm_le_pi_norm _ y).trans (((Ph v).le_opNorm _).trans ?_)
    rw [Pi.norm_single, norm_one, mul_one]

theorem as_ex : Rot_Cut → Fld_Cut → RiemannExistenceForLine := by
  intro hR hF m a G _ _ g ha hg
  obtain ⟨L, i1, i2, i3, i4, i5, i6, h1, h2⟩ := hF G (Set.range a) (hR G m a g ha hg)
  exact ⟨L, i1, i2, i3, i4, i5, i6, h1, fun c V δ hc => h2 c V δ fun ⟨i, hi⟩ => hc i hi⟩

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingProperties
