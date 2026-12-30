import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafWeights.TwoPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.TraceFormKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.FittingDecomposition

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology PowerSeries Module Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
set_option maxHeartbeats 400000 in
theorem leafWeights_of_ranksBoundedByWeights (gr : NilpotentLiftRankLowerBound) (hl : LogarithmsOnPolynomialFunctions) (s2 : S2) (_ : LeafTranslationRingHom) (la : LA) (mk : FiniteOrderZerosOnWalls) (wr : RanksBoundedByWeights) : LF := by
  intro p hp Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 e f U hs op K le B ζ ch x nm s3 sa ku hx xB xe j x0 hj
  by_cases ng : HoldsOffFinitelyManyWalls B ζ fun _ => False
  · exact holdsOffFinitelyManyWalls_imp ng fun _ _ _ => False.elim
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U op
  have ub := ub_of_uv h2 u
  have le' := fun l (o : IsZeroExtendedHom U l) t (c : t ∈ FiniteOrderCharacters₂ p U) => le_ev ub (o.1.comp continuous_subtype_val) (fun a b : U => o.2.2 _ a.2 _ b.2) c
  have tp t ct tb := normalizing_triple_on_cocycles hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 e f U hs op K le t ct nm s3 (ku t ct tb).1 (ku t ct tb).2 (.of_injective _ (le_inj ub _))
  have iw : lfW K e f := fun S q => by
    obtain ⟨W, r, _, A, C, w1, -, -, rfl, w3, w4, -, w6, w7, -⟩ := normalizing_triple_on_polynomial_functions hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 e f K le S hs nm s3 q
    exact ⟨W, _, A, C, w1, fun k => w3 _, w4, w6, w7⟩
  have lG := leafAction_condition_of_nodalCurveReduction hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7
  have lB := AH_lfB_of_LG hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 e f U hs op
  replace la := fun R n c y => la p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U h z χ x R n c y u hx
  have kc : ∀ k ∈ K, Continuous k := fun k m => (le m).elim fun j o => o ▸ (h7 j).1
  have cr := exists_characteristic_le_of_isProPSurfaceGroup h2 h3
  generalize κ.range = G at *
  clear h5 h6 h7 s3 nm hl
  have kx : ∀ k ∈ K, ∀ y : U, x (k y) = x y := fun k m y => by
    obtain ⟨w, w1, -⟩ := (ku ζ ch fun _ _ => rfl).1 k m y
    have : w * y⁻¹ ∈ B := by_contra fun n => ng ⟨{w * y⁻¹}, by simpa, fun t ct tb o => by
      obtain ⟨w', w2, w3⟩ := (ku t ct tb).1 k m y
      exact o _ (Finset.mem_singleton_self _) (by rw [map_mul, Subtype.ext (w1.trans w2.symm), w3, ← map_mul, mul_inv_cancel, map_one])⟩
    simpa [xB _ this, w1, show x (k y * (y : Q)⁻¹) = 0 from w1 ▸ xB _ this] using hx.2.2 _ (w * y⁻¹).2 _ y.2
  have := Nonempty.intro (le' x hx ζ ch).choose
  choose! ev hev using le' x hx
  replace la := fun t s => exists_field_identifying_two_leaf_points h2 u hx la ev hev (t := t) (s := s) fun k m => hs k (Finset.mem_union_left _ m)
  choose r r1 _ using fun k : K => (ku ζ ch fun _ _ => rfl).1 _ k⁻¹.2
  obtain ⟨N, hN⟩ : ∃ N, ζ ^ (N + 1) = 1 := exists_pow_succ_eq_one_of_finiteOrder h2 u ch
  have χ1 : (fun t => χ t - 1) ∈ ContinuousTwistedCocycles χ := Submodule.subset_span ⟨u.2.2.1.sub continuous_const, fun a b => by simp; ring⟩
  suffices key : ∀ i, HoldsOffFinitelyManyWalls B ζ fun t => (z (Sum.swap i) ∈ B → ζ (z i.swap) ≠ 1) → ∀ s ∈ FiniteOrderCharacters₂ p U, ∀ a b : ℤ, (∀ y : U, x y = 0 → s y = 1) → ix e f t = a → ix e f (t * s) = b → ((t * s) (z i.swap) ≠ 1 ∨ t * s = 1 ∧ x (z i.swap) ≠ 0) →
      a + (if t * s = 1 then 2 * (j : ℤ) ^ 2 else 0) ≤ b from holdsOffFinitelyManyWalls_imp (Gw_forall_of_fintype key) fun t ct tb k s cs a b sx ha hb => by
    obtain ⟨i, o⟩ : ∃ i, (t * s) (z i) ≠ 1 ∨ t * s = 1 ∧ x (z i) ≠ 0 := by
      by_contra! n
      have q : t * s = 1 := MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ ub ((t * s).eqLocus 1) (isClosed_eq (IsLocallyConstant.mul ct cs).continuous continuous_const) fun i => (n i).1)
      have := le_inj ub (1 : U →* ℂ_[p]) (a₁ := ⟨fun y => x y, Submodule.subset_span ⟨hx.1.comp continuous_subtype_val, fun a b => by simp [hx.2.2]⟩⟩) (a₂ := 0) (funext fun i => (n i).2 q)
      exact x0 (funext fun y => (em (y ∈ U)).elim (fun m => congrFun (congrArg Subtype.val this) ⟨y, m⟩) (hx.2.1 y))
    rw [← i.swap_swap] at o
    exact k i.swap (fun m => o.elim (fun o => by rwa [MonoidHom.mul_apply, sx _ (xB _ m), mul_one, tb _ m] at o) fun o => (o.2 (xB _ m)).elim) s cs a b sx ha hb o
  intro i
  by_cases hi : z i.swap ∈ B → ζ (z i.swap) ≠ 1
  swap
  · exact ⟨∅, by simp, fun _ _ _ _ o => (hi o).elim⟩
  obtain ⟨n, ε, he⟩ := exists_enumeration_complement_of_pair i
  obtain ⟨c, cz, hc⟩ : ∃ c : Fin n → U → SurfacePowerSeriesRing p h, (∀ m, c m ∈ ContinuousTwistedCocycles χ) ∧ ∀ m, c m ∘ z = lfK i ε (χ ∘ z - 1) m := by
    choose c hc using fun l => ((lfF_comp_continuous_ringHom h2 u h1 (ev := .id _) continuous_id).2 _).1 (intersectionForm_section_eq_zero i ε (χ ∘ z - 1) l)
    exact ⟨(c · |>.1), (c · |>.2), hc⟩
  let η t := ev t ∘ (χ ∘ z - 1)
  have pk : ∀ t ∈ FiniteOrderCharacters₂ p U, (∀ b ∈ B, t b = ζ b) → (t (z i.swap) ≠ 1 ∨ t = 1 ∧ x (z i.swap) ≠ 0) → ∃ (ρ : K →* Matrix (Fin n) (Fin n) ℂ_[p]⟦X⟧) (E H : Matrix (Fin n) (Fin n) ℂ_[p]⟦X⟧), lfM (η t) (Pi.single i 1) ≠ 0 ∧
      (∀ k l m, lfM (η t) (Pi.single i 1) ^ 2 * ρ k l m = intersectionMinor i (η t) (ev t ∘ c m ∘ r k ∘ z) (ε l)) ∧ (∀ l m, lfM (η t) (Pi.single i 1) ^ 2 * E l m = intersectionMinor i (η t) (fun a => leL e (ev t ∘ c m) (z a)) (ε l)) ∧
      ((∀ k, E * ρ k - ρ k * E ∈ Submodule.span ℂ_[p]⟦X⟧ (Set.range ρ)) ∧ (∀ k, lfD j H (ρ k) ∈ Submodule.span ℂ_[p]⟦X⟧ (Set.range ρ)) ∧ lfD j H E ∈ Submodule.span ℂ_[p]⟦X⟧ (Set.range ρ)) ∧
      (∃ w : Fin n → ℤ, (H.map constantCoeff).charpoly = ∏ i, (Polynomial.X - Polynomial.C (w i : ℂ_[p])) ∧ ix e f t = (∑ i, (w i ^ 2 + w i) + if t = 1 then 2 * (j : ℤ) ^ 2 else 0 : ℤ)) ∧
      (t ≠ 1 → ∃ f₀, isNormalizingTriple ℂ_[p] (constantCoeff.mapMatrix.toMonoidHom.comp ρ) (E.map constantCoeff) f₀ ∧ H.map constantCoeff = E.map constantCoeff * f₀ - f₀ * E.map constantCoeff) := fun t ct tb o => by
    obtain ⟨k, q⟩ := hev t ct
    have F₀ := lfF_comp_continuous_ringHom h2 u h1 (ev := constantCoeff.comp (ev t)) ((MvPowerSeries.WithPiTopology.continuous_constantCoeff _).comp k)
    rw [show (constantCoeff.comp (ev t)).toMonoidHom.comp χ = t from MonoidHom.ext (le_c0 (Ψ := (ev t).toMonoidHom.comp χ) q)] at F₀
    obtain ⟨Ψ, q, F, cΨ, e1, c', e2, e3⟩ : ∃ Ψ : U →* ℂ_[p]⟦X⟧, (∀ y, Ψ y = t y • rescale (x y) (exp ℂ_[p])) ∧ lfF z Ψ ∧ Continuous Ψ ∧ η t = Ψ ∘ z - 1 ∧ ∃ c' : Fin n → ContinuousTwistedCocycles Ψ, (∀ m, cocycleValuesOnGenerators z Ψ (c' m) = lfK i ε (η t) m) ∧ ∀ m, ev t ∘ c m = (c' m).1 :=
      ⟨(ev t).toMonoidHom.comp χ, q, lfF_comp_continuous_ringHom h2 u h1 k, k.comp u.2.2.1, funext fun a => by simp [η], fun m => ⟨_, le_map (cz m) k⟩, fun m => (congrArg (ev t ∘ ·) (hc m)).trans (ringHom_comp_lfK ..), fun _ => rfl⟩
    obtain ⟨κ, v, ξ, κ0, hξ, hv, ξ0⟩ := exists_comp_sub_one_eq_smul_unimodular q o
    obtain ⟨ρ, E, H, a1, a2, t1, t2, t3, a3⟩ := leafWeight_o op cr ct hx q F cΨ he κ0 hξ hv lB iw (fun k m => lG k (hs k (Finset.mem_union_left _ m))) hj xe (ku t ct tb).1 kc kx _ rfl
    obtain ⟨σ, A, C, ih, s1, s3⟩ := tp t ct tb
    replace e1 := e1.trans hξ
    refine ⟨ρ, E, H, ?_, fun g l m => sq_mul_entry_eq_intersectionMinor he e1 hv (by rw [← e2, ← Function.comp_assoc, e3]; exact a1 g _ (r g ∘ z) fun a => r1 g _) l, fun l m => sq_mul_entry_eq_intersectionMinor he e1 hv (by rw [← e2, e3]; exact a2 _) l, a3,
      exists_weights_at_point q op cr u.2.1.2.1 lB (fun l o => (le' l o 1 (IsLocallyConstant.const 1)).elim fun v o => ⟨v.toMonoidHom.comp χ, o.2, lfF_comp_continuous_ringHom h2 u h1 o.1⟩) s2 ct hx (fun k m => lG k (hs k m)) hj F he κ0 hξ hv ξ0 F₀ ih s1 s3 t1 t2 t3⟩
    rw [e1, map_smul, LinearMap.smul_apply]
    exact mul_ne_zero κ0 (right_ne_zero_of_mul_eq_one hv)
  let T := {t // t ∈ FiniteOrderCharacters₂ p U ∧ (∀ b ∈ B, t b = ζ b) ∧ t (z i.swap) ≠ 1}
  have t1 : ∀ t : T, t.1 ≠ 1 := fun t o => t.2.2.2 (by rw [o]; rfl)
  choose ρ E H p0 p1 p2 p3 p4 p5 using fun t : T => pk t.1 t.2.1 t.2.2.1 (.inl t.2.2.2)
  have hT : HoldsOffFinitelyManyWalls B ζ fun t => ∃ a : T, a.1 = t := (em (z i.swap ∈ B)).elim (fun m => ⟨∅, by simp, fun t ct tb _ => ⟨⟨t, ct, tb, tb _ m ▸ hi m⟩, rfl⟩⟩) fun m => ⟨{z i.swap}, by simpa, fun t ct tb o => ⟨⟨t, ct, tb, o _ (by simp)⟩, rfl⟩⟩
  obtain ⟨un, dd⟩ := dim_on_leaf_eq_dim_at_general_point secondAuxiliaryStatement_holds ng Subtype.val hT _ (eq_zero_or_ne_zero_at_general_points ub sa mk ch hN xB ev hev Subtype.val fun a : T => ⟨a.2.1, a.2.2.1⟩) (n := fun a => lfM (η a.1) (Pi.single i 1))
    (Algebra.subset_adjoin ⟨_, funext fun a => (intersectionForm_comp_single ..).symm⟩) p0 ρ (fun k l m => Algebra.subset_adjoin ⟨_, funext fun a => (map_intersectionMinor ..).trans (p1 a k l m).symm⟩) fun a => (p5 a (t1 a)).elim fun _ o => o.1.1
  refine holdsOffFinitelyManyWalls_imp (holdsOffFinitelyManyWalls_and hT dd) fun _ _ _ ⟨⟨t, q⟩, d⟩ _ s cs a b sx ha hb o => ?_
  subst q
  obtain ⟨ρ', E', H', -, q1, q2, q3, ⟨w', q4, q5⟩, -⟩ := pk _ (IsLocallyConstant.mul t.2.1 cs) (fun b m => by rw [MonoidHom.mul_apply, sx _ (xB _ m), mul_one, t.2.2.1 b m]) o
  obtain ⟨Ω, _, ι, ι', k, l⟩ := la _ s t.2.1 cs sx
  obtain ⟨w, w1, w2'⟩ := p4 t
  obtain ⟨f₀, ih, f1⟩ := p5 t (t1 t)
  have e1 : ι ∘ η t.1 = ι' ∘ η (t.1 * s) := funext fun a => (l _ χ1 (z a)).1
  have := sum_sq_add_weights_le_of_charpoly wr w2_holds gr ι ι' k (ρ t) ρ' (E t) E' H' f₀ _ w w' (fun g => Matrix.ext fun a b => map_eq_of_sq_mul_eq_intersectionMinor k (p0 t) (p1 t g a b) (q1 g a b) e1 (funext fun a => (l _ (cz b) _).1))
    (Matrix.ext fun a b => map_eq_of_sq_mul_eq_intersectionMinor k (p0 t) (p2 t a b) (q2 a b) e1 (funext fun a => (l _ (cz b) _).2)) (un t) (d t rfl Ω ι k) (p3 t).1 _ _ rfl rfl rfl (fun g => (ih.2.1 g).2) ih.2.2.1 ih.2.2.2 (f1 ▸ w1) q3.2.1 q3.2.2 q4
  rw [if_neg (t1 t), add_zero, ha, Int.cast_inj] at w2'
  rw [hb, Int.cast_inj] at q5
  rw [w2', q5]
  exact add_le_add_left this _
end ProPGrothendieck.VirtuallySolubleAction
