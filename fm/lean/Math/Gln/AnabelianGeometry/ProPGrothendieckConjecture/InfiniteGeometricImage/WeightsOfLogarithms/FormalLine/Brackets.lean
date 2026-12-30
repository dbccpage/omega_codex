import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LogarithmsOnLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.UnipotentCommutators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.FormalLine.EulerOperator

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem logarithm_exists_on_polynomial_functions {k : MulAut Y.Q} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) : leG p k := fun φ ⟨c, N, n, cr, h⟩ => by
  obtain ⟨d, F, L, -, f, t, -⟩ := P.exists_logarithms_on_level_span_nilpotent (E := Unit) (κ := 1) U.proP_surfaceGroup₂ Y.sf continuous_snd (fun _ => ⟨continuous_id, fun _ => .rfl, fun u _ => ⟨1, trivial, fun l z => by
    have := (z.2.2.2 1 trivial 1 trivial).2
    simp at this
    simp [this]⟩⟩) s (Subgroup.mem_normalizer_iff.2 fun h => by simp [MonoidHom.range_one, Subgroup.mem_bot]) cr n fun _ => ⟨1, one_ne_zero, 1, fun f _ => by simp [LinearMap.funLeft_id]⟩
  obtain ⟨x, rfl⟩ := (f φ).1 ⟨c, h⟩
  have e : lg k (F x) = F (L k x) := funext fun y => (t k s x y).limUnder_eq
  exact ⟨e ▸ ((f _).2 ⟨_, rfl⟩).1, fun y => e ▸ t k s x y⟩
theorem exists_le_cr_of_isOpen_subgroup (O : Subgroup Y.Q) (o : IsOpen (O : Set Y.Q)) : ∃ N ≤ O, IsOpenCharacteristicSubgroup N := exists_characteristic_le_of_isProPSurfaceGroup U.proP_surfaceGroup₂ Y.sf O o
theorem continuous_powerSeries_of_continuous_coeff {T : Type} [TopologicalSpace T] {f : T → ℂ_[p]⟦X⟧} (h : ∀ d, Continuous fun t => coeff d (f t)) : Continuous f :=
  continuous_iff_continuousAt.2 fun a => powerSeries_tendsto_of_tendsto_coeff fun d => (h d).tendsto a
theorem eulerOperator_rescale_exp (e a : ℂ_[p]) : ulD e (rescale a (exp ℂ_[p])) = (e * a) • (X * rescale a (exp ℂ_[p])) := by
  ext d
  rcases d with _ | d
  · simp
  · rw [coeff_eulerOperator₂, map_smul, coeff_succ_X_mul, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp, smul_eq_mul]
    have : (d.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have : (d : ℂ_[p]) + 1 ≠ 0 := by exact_mod_cast d.succ_ne_zero
    simp only [one_div, map_inv₀, map_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one]
    field_simp
    ring
theorem lw_single_one₂ {Q : Type} [Group Q] (k : MulAut Q) (f : Q → ℂ_[p]) : lw (.single k 1) f = lg k f := by simp [lw]
theorem lg_eq_zero_of_pow_invariant {Q : Type} [Group Q] {k : MulAut Q} {f : Q → ℂ_[p]} (h : ∀ (n : ℕ) y, f ((k ^ n) y) = f y) : lg k f = 0 :=
  funext fun y => (tendsto_const_nhds.congr fun n => by simp [h]).limUnder_eq
def coeffExtendByZero₂ {U : Subgroup Y.Q} (d : ℕ) : (U → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]] Y.Q → ℂ_[p] := Function.ExtendByZero.linearMap _ Subtype.val ∘ₗ (PowerSeries.coeff d : ℂ_[p]⟦X⟧ →ₗ[ℂ_[p]] ℂ_[p]).compLeft U
theorem lec_eq_ulc {U : Subgroup Y.Q} (d : ℕ) (c : U → ℂ_[p]⟦X⟧) : lec c d = coeffExtendByZero₂ d c := rfl
section
variable {U : Subgroup Y.Q} (cU : IsOpenCharacteristicSubgroup U) {x : Y.Q → ℂ_[p]} (hx : IsZeroExtendedHom U x) {Ψ : U →* ℂ_[p]⟦X⟧} (hΨ : ∀ t, Ψ t = (1 : U →* ℂ_[p]) t • rescale (x t) (exp ℂ_[p]))
include cU hx hΨ
theorem exists_end_coeff_eq_log_coeff {k : MulAut Y.Q} (gk : leG p k) (hk : lg k x = 0) : ∃ E : Module.End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ), ∀ c d, lec (E c).1 d = lg k (lec c.1 d) :=
  (le_op cU.1 exists_le_cr_of_isOpen_subgroup (.const 1) (θ := .single k 1) (fun _ m => Finset.mem_singleton.1 (Finsupp.support_single_subset m) ▸ gk) hx hΨ ((lw_single_one₂ k x).trans hk)).imp fun _ h c d => (h c d).trans (lw_single_one₂ _ _)
theorem exists_semilinear_operator_cocycles {s : MulAut Y.Q} (gs : leG p s) {e : ℂ_[p]} (es : lg s x = -e • x) :
    ∃ T : Module.End ℂ_[p] (ContinuousTwistedCocycles Ψ), (∀ c d, lec (T c).1 d = lg s (lec c.1 d) + ((d : ℂ_[p]) * e) • lec c.1 d) ∧ ∀ (r : ℂ_[p]⟦X⟧) c, T (r • c) = ulD e r • c + r • T c := by
  have g : ∀ k ∈ (Finsupp.single s (1 : ℂ_[p])).support, leG p k := fun k m => Finset.mem_singleton.1 (Finsupp.support_single_subset m) ▸ gs
  have c0 := le_c0 hΨ
  have o := fun c : ContinuousTwistedCocycles Ψ => le_out cU.1 exists_le_cr_of_isOpen_subgroup (.const 1) g c0 c.2
  have l := fun c c' : ContinuousTwistedCocycles Ψ => leafAction_smul_add cU.1 exists_le_cr_of_isOpen_subgroup (.const 1) g c0 c.2 c'.2
  have hD : ∀ u, ulD e (Ψ u) = (e * x u) • (X * Ψ u) := fun u => by rw [hΨ]; simp [eulerOperator_rescale_exp]
  let T0 : ContinuousTwistedCocycles Ψ → ContinuousTwistedCocycles Ψ := fun c => ⟨fun t => leL (.single s 1) c.1 t + ulD e (c.1 t), mem_Zc_iff_continuous_cocycle.2 ⟨((o c).1.comp continuous_subtype_val).add (continuous_powerSeries_of_continuous_coeff fun d => by
      simpa using ((le_cc d).comp (mem_Zc_iff_continuous_cocycle.1 c.2).1).const_mul ((d : ℂ_[p]) * e)), fun u v => by
      have := le_lb cU.1 exists_le_cr_of_isOpen_subgroup (.const 1) g hx hΨ c.2 u v
      rw [lw_single_one₂, es] at this
      rw [Subgroup.coe_mul, this, (mem_Zc_iff_continuous_cocycle.1 c.2).2, eulerOperator_add, eulerOperator_mul₂, hD]
      simp only [Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, map_mul, map_neg]
      ring⟩⟩
  have G : ∀ (r : ℂ_[p]⟦X⟧) (c c' : ContinuousTwistedCocycles Ψ), T0 (r • c + c') = ulD e r • c + r • T0 c + T0 c' := fun r c c' => Subtype.ext (funext fun y => by
    show leL _ (r • c.1 + c'.1) y + ulD e (r * c.1 y + c'.1 y) = ulD e r * c.1 y + r * (leL _ c.1 y + ulD e (c.1 y)) + (leL _ c'.1 y + ulD e (c'.1 y))
    rw [l, eulerOperator_add, eulerOperator_mul₂]; ring)
  have D1 : ulD e (1 : ℂ_[p]⟦X⟧) = 0 := by rw [← map_one C, eulerOperator_C]
  have G' : ∀ (r : ℂ_[p]⟦X⟧) (c : ContinuousTwistedCocycles Ψ), T0 (r • c) = ulD e r • c + r • T0 c := fun r c => by
    have := G (r - 1) c c
    rw [sub_smul, one_smul, sub_add_cancel, eulerOperator_sub, D1, sub_zero, sub_smul, one_smul] at this
    rw [this]; abel
  refine ⟨⟨⟨T0, fun c c' => by simpa [D1] using G 1 c c'⟩, fun a c => ?_⟩, fun c d => lex_ext _ (fun y => ?_) fun y m => ?_, G'⟩
  · show T0 (a • c) = a • T0 c
    rw [← algebraMap_smul ℂ_[p]⟦X⟧ a c, G', ← algebraMap_smul ℂ_[p]⟦X⟧ a (T0 c)]
    simp [eulerOperator_C]
  · show _ = coeff d (leL _ c.1 y + ulD e (c.1 y))
    simp [leL, lw_single_one₂, lec, lex_in]
  · have := congrFun ((o c).2 d) y
    rw [lw_single_one₂, lec, lex_out _ m] at this
    rw [Pi.add_apply, Pi.smul_apply, ← this, show lec c.1 d y = 0 from lex_out _ m]; simp
omit cU hx hΨ in
theorem foldr_bracket_lec_eq_lec_foldr_bracket {s : MulAut Y.Q} {e : ℂ_[p]} {T : Module.End ℂ_[p] (ContinuousTwistedCocycles Ψ)} (hT : ∀ c d, lec (T c).1 d = lg s (lec c.1 d) + ((d : ℂ_[p]) * e) • lec c.1 d) {𝔄 : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]} {A : Module.End ℂ_[p] (ContinuousTwistedCocycles Ψ)}
    (h : ∀ c d, 𝔄 (lec c.1 d) = lec (A c).1 d) (L : List ℂ_[p]) (c d) : L.foldr (fun κ A => br A (lg s) - κ • A) 𝔄 (lec c.1 d) = lec ((L.foldr (fun κ a => a * T - T * a - κ • a) A) c).1 d := by
  induction L generalizing c with
  | nil => exact h c d
  | cons κ L i =>
    have a : lg s (lec c.1 d) = lec (T c - ((d : ℂ_[p]) * e) • c).1 d := by
      rw [lec_eq_ulc d (T c - _).1]
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, map_sub, map_smul, ← lec_eq_ulc, hT]
      abel
    simp only [List.foldr_cons, Pi.sub_apply, Pi.smul_apply, br]
    rw [a, i, i, eq_sub_of_add_eq (hT _ d).symm]
    simp only [lec_eq_ulc, ← map_sub, ← map_smul, ← Submodule.coe_sub, ← Submodule.coe_smul_of_tower]
    congr 2
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, map_sub, map_smul]
    abel
end
end ProPGrothendieck.SO.F
