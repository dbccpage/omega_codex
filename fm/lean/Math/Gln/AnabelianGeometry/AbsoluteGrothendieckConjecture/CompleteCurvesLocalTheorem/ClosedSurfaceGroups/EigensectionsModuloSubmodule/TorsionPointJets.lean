import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.EigensectionsModuloSubmodule.DerivedSection

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {xs : Fin R → CC}
  {ws : Fin R → Fin R → PowerSeries CC}
  {E : Matrix (Fin R) (Fin m) (PowerSeries CC)} {W : Matrix (Fin R) (Fin q) (PowerSeries CC)}
  {La : Matrix (Fin m) (Fin R) (PowerSeries CC)} {La' : Matrix (Fin q) (Fin R) (PowerSeries CC)}
  {g : PowerSeries CC} {Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)
local notation "∂" => PowerSeries.derivative (R := CC)
variable {v : PowerSeries CC → CC}

theorem sc_v_der (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) {a b : PowerSeries CC} (ha : Hol β a) (hb : Hol β b) :
    v (∂ (a * b)) = v a * v (∂ b) + v b * v (∂ a) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, V.add (H.mul ha (H.der hb)) (H.mul hb (H.der ha)),
    V.mul ha (H.der hb), V.mul hb (H.der ha)]

theorem value_derivative_mulVec (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) {n n' : ℕ} {A : Matrix (Fin n) (Fin n') (PowerSeries CC)}
    (hA : ∀ i j, Hol β (A i j)) {u : Fin n' → PowerSeries CC} (hu : ∀ j, Hol β (u j)) (h0 : ∀ j, v (u j) = 0)
    (i : Fin n) : v (∂ (A.mulVec u i)) = ∑ j, v (A i j) * v (∂ (u j)) := by
  rw [show A.mulVec u i = ∑ j, A i j * u j from rfl, map_sum,
    torsionValue_sum H V _ fun j => H.der (H.mul (hA i j) (hu j))]
  exact Finset.sum_congr rfl fun j _ => by rw [sc_v_der H V (hA i j) (hu j), h0, zero_mul, add_zero]

theorem value_exp_ne_zero (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) {y : CC} (hy : Hol β (es y)) : v (es y) ≠ 0 := by
  have h1 := hol_exp_sub H (y := 0) (by rw [expSeries_zero₅]; exact hol_one_of_closure H) hy
  rw [zero_sub] at h1
  have h2 := V.mul h1 hy
  rw [expSeries_neg_mul_expSeries, ← map_one PowerSeries.C, V.C] at h2
  exact right_ne_zero_of_mul_eq_one h2.symm

theorem derivative_equation_of_isEig {x : CC} {w : Fin R → PowerSeries CC} (hw : IsEig β T x w) (r : Fin R) :
    s * (∂ (w r) - PowerSeries.C x * w r) = w r - T.mulVec w r := by
  have := hw.2 r
  simp only [ThetaConnection] at this
  linear_combination this

theorem sc_v_T (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) (hT : ∀ i j, Hol β (T i j)) {x : CC} {w : Fin R → PowerSeries CC}
    (hw : IsEig β T x w) (r : Fin R) : ∑ r', v (T r r') * v (w r') = v (w r) := by
  have := congrArg v (derivative_equation_of_isEig hw r)
  rw [V.mul H.X (hol_sub_of_closure H (H.der (hw.1 r)) (H.mul (H.C _) (hw.1 r))), V.X, zero_mul,
    torsionValue_sub H V (hw.1 r) (hol_mulVec_of_closure H hT hw.1 r), v_mv H V hT hw.1] at this
  exact (sub_eq_zero.1 this.symm).symm

theorem sc_phi_zero (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) (hS : IsSubconnectionModEigensections p β T E W La La' g Γ) (hg : v g ≠ 0)
    {x : CC} {w : Fin R → PowerSeries CC} (hw : IsEigensectionInSpan p β T E W La La' g x w) (j : Fin m) :
    v (La.mulVec w j) = 0 := by
  have hφ := hol_mulVec_of_closure H hS.2.2.2.1 hw.1.1
  have h1 := congrFun (sc_e0 hS hw) j
  have h3 : g * La.mulVec w j = s * (g * ∂ (La.mulVec w j) + Γ.mulVec (La.mulVec w) j -
      (∂ g + g * PowerSeries.C x) * La.mulVec w j) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    linear_combination -h1
  have h4 := congrArg v h3
  rw [V.mul hS.2.1 (hφ j), V.mul H.X (hol_sub_of_closure H (H.add (H.mul hS.2.1 (H.der (hφ j)))
    (hol_mulVec_of_closure H hS.2.2.2.2.2.1 hφ j)) (H.mul (H.add (H.der hS.2.1) (H.mul hS.2.1 (H.C x))) (hφ j))), V.X,
    zero_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_left hg

theorem sc_jet (H : holomorphicClosureProperties₂ β) (V : torsionValueProperties β v) (hT : ∀ i j, Hol β (T i j)) (hS : IsSubconnectionModEigensections p β T E W La La' g Γ)
    (hg : v g ≠ 0) {a : Fin q → CC} (ha : ∀ j, IsEig β T (a j) fun r => W r j)
    {x : CC} {w : Fin R → PowerSeries CC} (hw : IsEigensectionInSpan p β T E W La La' g x w)
    (h0 : ∀ j, v (∂ (La.mulVec w j)) = 0) :
    ∃ t : Fin q → CC, ∀ r, v (w r - ∑ j, PowerSeries.C (t j) * W r j) = 0 ∧
      v (∂ (w r) - PowerSeries.C x * w r -
        ∑ j, PowerSeries.C (t j) * (∂ (W r j) - PowerSeries.C (a j) * W r j)) = 0 := by
  have hφ := hol_mulVec_of_closure H hS.2.2.2.1 hw.1.1
  have hφ0 := sc_phi_zero H V hS hg hw
  have hκ := hol_mulVec_of_closure H hS.2.2.2.2.1 hw.1.1
  have hW : ∀ r j, Hol β (W r j) := fun r j => (ha j).1 r
  let t : Fin q → CC := fun j => v (La'.mulVec w j) / v g
  let κ : Fin q → PowerSeries CC := fun j => La'.mulVec w j - g * PowerSeries.C (t j)
  have hκH : ∀ j, Hol β (κ j) := fun j => hol_sub_of_closure H (hκ j) (H.mul hS.2.1 (H.C _))
  have hκ0 : ∀ j, v (κ j) = 0 := fun j => by
    rw [torsionValue_sub H V (hκ j) (H.mul hS.2.1 (H.C _)), V.mul hS.2.1 (H.C _), V.C, mul_div_cancel₀ _ hg, sub_self]
  let u : Fin R → PowerSeries CC := fun r => w r - ∑ j, PowerSeries.C (t j) * W r j
  have huH : ∀ r, Hol β (u r) := fun r => hol_sub_of_closure H (hw.1.1 r) (hol_sum_of_closure H _ fun j => H.mul (H.C _) (hW r j))
  have hu : ∀ r, g * u r = E.mulVec (La.mulVec w) r + W.mulVec κ r := fun r => by
    have h1 := congrFun hw.2 r
    have h2 : W.mulVec κ r = W.mulVec (La'.mulVec w) r - g * ∑ j, PowerSeries.C (t j) * W r j := by
      show ∑ j, W r j * κ j = ∑ j, W r j * La'.mulVec w j - _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [κ]; ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp only [u]
    linear_combination h1 - h2
  have a1 := hol_mulVec_of_closure H hS.2.2.1 hφ
  have a2 := hol_mulVec_of_closure H hW hκH
  have hu0 : ∀ r, v (u r) = 0 := fun r => by
    have := congrArg v (hu r)
    rw [V.mul hS.2.1 (huH r), V.add (a1 r) (a2 r), v_mv H V hS.2.2.1 hφ, v_mv H V hW hκH] at this
    simpa [hφ0, hκ0, hg] using this
  have hu1 : ∀ r, v g * v (∂ (u r)) = ∑ j, v (W r j) * v (∂ (κ j)) := fun r => by
    have := congrArg (fun f => v (∂ f)) (hu r)
    simp only [map_add] at this
    rw [sc_v_der H V hS.2.1 (huH r), V.add (H.der (a1 r)) (H.der (a2 r)), value_derivative_mulVec H V hS.2.2.1 hφ hφ0,
      value_derivative_mulVec H V hW hκH hκ0] at this
    simpa [h0, hu0] using this
  have hu2 : ∀ r, ∑ r', v (T r r') * v (∂ (u r')) = v (∂ (u r)) := fun r => by
    apply mul_left_cancel₀ hg
    simp only [Finset.mul_sum, mul_left_comm (v g), hu1, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, fun j => sc_v_T H V hT (ha j) r]
  refine ⟨t, fun r => ⟨hu0 r, ?_⟩⟩
  set D := ∂ (w r) - PowerSeries.C x * w r -
    ∑ j, PowerSeries.C (t j) * (∂ (W r j) - PowerSeries.C (a j) * W r j) with hD
  have hDH : Hol β D := hol_sub_of_closure H (hol_sub_of_closure H (H.der (hw.1.1 r)) (H.mul (H.C _) (hw.1.1 r)))
    (hol_sum_of_closure H _ fun j => H.mul (H.C _) (hol_sub_of_closure H (H.der (hW r j)) (H.mul (H.C _) (hW r j))))
  have e : s * D = u r - T.mulVec u r := by
    have e1 : u = w - ∑ j, PowerSeries.C (t j) • fun r => W r j := by
      funext r; simp only [u, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hD, mul_sub, derivative_equation_of_isEig hw.1, Finset.mul_sum, e1]
    simp only [mul_left_comm s, fun j => derivative_equation_of_isEig (ha j) r, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub (PowerSeries.C (t _)) (W r _),
      Finset.sum_sub_distrib]
    ring
  have := congrArg (fun f => v (∂ f)) e
  simp only [map_sub] at this
  rw [sc_v_der H V H.X hDH, V.X, PowerSeries.derivative_X, ← map_one PowerSeries.C, V.C,
    torsionValue_sub H V (H.der (huH r)) (H.der (hol_mulVec_of_closure H hT huH r)), value_derivative_mulVec H V hT huH hu0, hu2] at this
  simpa using this

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.EigensectionsModuloSubmodule
