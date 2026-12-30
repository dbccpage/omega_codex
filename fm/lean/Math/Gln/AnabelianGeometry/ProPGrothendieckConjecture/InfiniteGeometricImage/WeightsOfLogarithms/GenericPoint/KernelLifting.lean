import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.BoundedMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.TorsionPointKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeavesPreserved.Sl2Triple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafWeights.FunctionsOnFlats

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime]
theorem exists_point_bordered_system_lifts {n J : Type} [Fintype n] [Fintype J] (c : J → ℂ_[p]) (M : J → Matrix n n (MvPowerSeries Unit ℤ_[p])) (ξ δ : n → MvPowerSeries Unit ℤ_[p]) : ∃ η ∈ FiniteOrderCharacters₂ p (Multiplicative (Unit → ℤ_[p])), η (.ofAdd (Pi.single () 1)) ≠ 1 ∧
    ∀ ε : MvPowerSeries Unit ℤ_[p] →+* ℂ_[p]⟦X⟧, Continuous ε → 1 + constantCoeff (ε (MvPowerSeries.X ())) = η (.ofAdd (Pi.single () 1)) → ∀ (v : n → ℂ_[p]⟦X⟧) a, (∀ e, constantCoeff (∑ j, c j • ((M j).map ε *ᵥ v) e + a * ε (ξ e)) = 0) →
      constantCoeff ((ε ∘ δ) ⬝ᵥ v) = 0 → ∃ (w : n → ℂ_[p]⟦X⟧) (g : _), (∀ e, constantCoeff (w e) = constantCoeff (v e)) ∧ (∀ e, ∑ j, c j • ((M j).map ε *ᵥ w) e + g * ε (ξ e) = 0) ∧ (ε ∘ δ) ⬝ᵥ w = 0 := by
  have g1 : VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 fun η : Multiplicative (Unit → ℤ_[p]) →* ℂ_[p] => η (.ofAdd (Pi.single () 1)) ≠ 1 :=
    ⟨{.ofAdd (Pi.single () 1)}, fun y m o => by simpa using congrFun (congrArg Multiplicative.toAdd ((Finset.mem_singleton.1 m).symm.trans o)) (), fun η _ _ o => o _ (Finset.mem_singleton_self _)⟩
  obtain ⟨η, ch, a1, a2⟩ := exists_of_holdsOffFinitelyManyWalls (B := {1}) (fun y o => ⟨(Pi.evalAddMonoidHom (fun _ : Unit => ℤ_[p]) ()).toMultiplicative, continuous_apply (), fun e => o (funext fun _ => e), fun b m => (congrArg _ m).trans (map_one _)⟩)
    (holdsOffFinitelyManyWalls_and g1 (rk_holds p Unit (Option n) (Option J) (·.elim 1 c) fun j => .of fun e e' => j.elim (e.elim (e'.elim 0 δ) fun e => e'.elim (ξ e) 0) fun j => e.elim 0 fun e => e'.elim 0 (M j e)))
  refine ⟨η, ch, a1, fun ε k q v a h1 h2 => ?_⟩
  obtain ⟨w, w1, w2⟩ := a2 ε k (fun i => by convert q) (fun e => constantCoeff (e.elim a v)) (funext fun e => by
    cases e with
    | none => simpa [mulVec, dotProduct, Matrix.sum_apply] using h2
    | some e => simpa [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum, Finset.sum_comm (γ := n), mul_assoc, smul_eq_C_mul, add_comm, mul_comm (constantCoeff a)] using h1 e)
  refine ⟨w ∘ some, w none, fun e => w1 (some e), fun e => ?_, by simpa [mulVec, dotProduct, Matrix.sum_apply] using congrFun w2 none⟩
  simpa [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.smul_sum, Finset.sum_comm (γ := n), add_comm, mul_comm (w none)] using congrFun w2 (some e)
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {U : Subgroup Q} {h : ℕ} {z : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h} {ψ : U →* ℂ_[p]} {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]⟦X⟧}
theorem continuous_constantCoeff_padicComplex : Continuous (constantCoeff : ℂ_[p]⟦X⟧ →+* ℂ_[p]) := (le_cc 0).congr fun f => coeff_zero_eq_constantCoeff_apply f
theorem constantCoeff_cocycle_eq_of_generators (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter z χ) {Ψ : U →* ℂ_[p]⟦X⟧} (q : ∀ y, constantCoeff (Ψ y) = ψ y) {c} (m : c ∈ ContinuousTwistedCocycles ψ) {b} (n : b ∈ ContinuousTwistedCocycles Ψ) (a : ∀ e, constantCoeff (b (z e)) = c (z e)) (y) : constantCoeff (b y) = c y := by
  have w := le_map n continuous_constantCoeff_padicComplex
  rw [show (constantCoeff : ℂ_[p]⟦X⟧ →+* ℂ_[p]).toMonoidHom.comp Ψ = ψ from MonoidHom.ext q] at w
  exact congrFun (congrArg Subtype.val (le_inj (ub_of_uv hQ u) ψ (a₁ := ⟨_, w⟩) (a₂ := ⟨c, m⟩) (funext a))) y
theorem cocycle_lift_powerSeries (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter z χ) (ke : Continuous ev) (q : ∀ y, constantCoeff (ev (χ y)) = ψ y) (n1 : ψ ≠ 1) {c} (m : c ∈ ContinuousTwistedCocycles ψ) : ∃ b : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), ∀ y, constantCoeff (b.1 y) = c y := by
  obtain ⟨i, hi⟩ : ∃ i, constantCoeff (ev (leD p h i)) ≠ 0 := by
    by_contra! a
    have c : Continuous ψ := (continuous_constantCoeff_padicComplex.comp (ke.comp u.2.2.1)).congr q
    have := le_inj (ub_of_uv hQ u) ψ (a₁ := ⟨_, sub_one_mem_cocycles c⟩) (a₂ := 0) (funext fun e => by
      have := a e.swap
      show ψ (z e) - 1 = 0
      rw [← q, u.2.2.2, map_add, map_add, map_one, map_one, add_sub_cancel_left]
      cases e <;> simpa [leD] using this)
    exact n1 (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun (congrArg Subtype.val this) y))
  have d0 : constantCoeff ((ev ∘ leD p h) ⬝ᵥ fun e => C (c (z e))) = 0 := by
    have := fox_dotProduct_eq_zero_iff_exists_cocycle p2 hQ u (ev := (constantCoeff : ℂ_[p]⟦X⟧ →+* ℂ_[p]).comp ev) (continuous_constantCoeff_padicComplex.comp ke) (c ∘ z)
    rw [show ((constantCoeff : ℂ_[p]⟦X⟧ →+* ℂ_[p]).comp ev).toMonoidHom.comp χ = ψ from MonoidHom.ext q] at this
    simpa only [dotProduct, map_sum, map_mul, constantCoeff_C, Function.comp_apply, RingHom.comp_apply] using this.2 ⟨⟨c, m⟩, rfl⟩
  generalize hs : ((ev ∘ leD p h) ⬝ᵥ fun e => C (c (z e))) = s at d0
  obtain ⟨b, hb⟩ := (fox_dotProduct_eq_zero_iff_exists_cocycle p2 hQ u ke ((fun e => C (c (z e))) - Pi.single i ((ev (leD p h i))⁻¹ * s))).1 (by
    rw [dotProduct_sub, dotProduct_single, Function.comp_apply, ← mul_assoc, PowerSeries.mul_inv_cancel _ hi, one_mul, hs, sub_self])
  exact ⟨b, constantCoeff_cocycle_eq_of_generators hQ u q m b.2 fun e => by
    rw [show b.1 (z e) = _ from congrFun hb e, Pi.sub_apply, map_sub, Pi.single_apply, apply_ite constantCoeff, map_mul, d0, mul_zero, map_zero, ite_self, sub_zero, constantCoeff_C]⟩
theorem exists_kernel_lift (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter z χ) (ke : Continuous ev) (q : ∀ y, constantCoeff (ev (χ y)) = ψ y) (n1 : ψ ≠ 1) {d : MulAut Q →₀ ℂ_[p]} (B : (Fin h ⊕ Fin h → ℂ_[p]⟦X⟧) → Fin h ⊕ Fin h → ℂ_[p]⟦X⟧)
    (fm : ∀ b : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), ∃ (b' : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) (f : ℂ_[p]⟦X⟧), (∀ i, lec b'.1 i = lw d (lec b.1 i)) ∧ ∀ e, b'.1 (z e) = B (b.1 ∘ z) e + f * ev (MvPowerSeries.X e))
    (rk : ∀ v (a : ℂ_[p]⟦X⟧), (∀ e, constantCoeff (B v e + a * ev (MvPowerSeries.X e)) = 0) → constantCoeff ((ev ∘ leD p h) ⬝ᵥ v) = 0 →
      ∃ (w : _ → ℂ_[p]⟦X⟧) (g : ℂ_[p]⟦X⟧), (∀ e, constantCoeff (w e) = constantCoeff (v e)) ∧ (∀ e, B w e + g * ev (MvPowerSeries.X e) = 0) ∧ (ev ∘ leD p h) ⬝ᵥ w = 0)
    {c} (m : c ∈ ContinuousTwistedCocycles ψ) (o : lw d (Function.extend Subtype.val c (0 : Q → ℂ_[p])) ∘ Subtype.val ∈ TwistedCoboundaries ψ) :
    ∃ b ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), ∃ F : ℂ_[p]⟦X⟧, (∀ y, constantCoeff (b y) = c y) ∧ ∀ i (y : U), coeff i (F * (ev.toMonoidHom.comp χ y - 1)) = lw d (lec b i) y := by
  have e1 : ∀ e, ev (MvPowerSeries.X e) = ev.toMonoidHom.comp χ (z e) - 1 := fun e => by
    show _ = ev (χ (z e)) - 1
    rw [u.2.2.2, map_add, map_one, add_sub_cancel_left]
  obtain ⟨b, b0⟩ := cocycle_lift_powerSeries p2 hQ u ke q n1 m
  have fx := fox_dotProduct_eq_zero_iff_exists_cocycle p2 hQ u ke
  have cΨ : Continuous (ev.toMonoidHom.comp χ) := ke.comp u.2.2.1
  replace q : ∀ y, constantCoeff (ev.toMonoidHom.comp χ y) = ψ y := q
  generalize ev.toMonoidHom.comp χ = Ψ at *
  have lx : ∀ (r : U → ℂ_[p]⟦X⟧) i (y : U), lec r i y = coeff i (r y) := fun r i y => lex_in (fun t => coeff i (r t)) y
  obtain ⟨b', f, f1, f2⟩ := fm b
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 o
  have l0 : lec b.1 0 = Function.extend Subtype.val c 0 := congrArg lex (funext fun y => (coeff_zero_eq_constantCoeff_apply _).trans (b0 y))
  obtain ⟨w, g, w1, w2, w3⟩ := rk (b.1 ∘ z) (f - C a) (fun e => by
    have := congrFun (f1 0) (z e)
    rw [lx, l0, coeff_zero_eq_constantCoeff_apply] at this
    rw [sub_mul, ← add_sub_assoc, ← f2, map_sub, this, map_mul, constantCoeff_C, e1, map_sub, map_one, q]
    exact sub_eq_zero.2 (congrFun ha (z e)).symm) (by rw [(fx (b.1 ∘ z)).2 ⟨b, rfl⟩, map_zero])
  obtain ⟨r, hr⟩ := (fx w).1 w3
  obtain rfl : r.1 ∘ z = w := hr
  obtain ⟨r', f', g1, g2⟩ := fm r
  have := congrArg Subtype.val (le_inj (ub_of_uv hQ u) Ψ (a₁ := r') (a₂ := (f' - g) • ⟨_, sub_one_mem_cocycles cΨ⟩) (funext fun e => by
    show r'.1 (z e) = (f' - g) * (Ψ (z e) - 1)
    rw [g2, ← e1]
    linear_combination w2 e))
  refine ⟨r, r.2, f' - g, constantCoeff_cocycle_eq_of_generators hQ u q m r.2 fun e => (w1 e).trans (b0 _), fun i y => ?_⟩
  rw [← g1, lx, this]
  rfl
end ProPGrothendieck.SO.F
