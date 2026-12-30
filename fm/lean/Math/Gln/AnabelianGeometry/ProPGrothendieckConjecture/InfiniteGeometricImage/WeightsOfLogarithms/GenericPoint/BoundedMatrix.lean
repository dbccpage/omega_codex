import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.RationalLineDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.GenericPoint.CharacterDerivative

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {Ψ : V →* R}
theorem cocycle_comp_mem {κ : V →* V} (c : Continuous κ) (e : ∀ y, Ψ (κ y) = Ψ y) {b} (m : b ∈ ContinuousTwistedCocycles Ψ) : b ∘ κ ∈ ContinuousTwistedCocycles Ψ :=
  Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp c, fun u v => by simp only [Function.comp_apply, map_mul, (continuous_and_cocycle_of_mem_Zc₂ m).2, e]⟩
theorem exists_cocycle_end_pow_eq_iterate {κ : V →* V} (c : Continuous κ) (e : ∀ y, Ψ (κ y) = Ψ y) (τ : R) : ∃ n : Module.End R (ContinuousTwistedCocycles Ψ), ∀ j b, ((n ^ j) b).1 = (twistedDifferenceAlong τ κ)^[j] b.1 := by
  refine ⟨τ • (LinearMap.funLeft R R κ).restrict (fun b m => cocycle_comp_mem c e m) - 1, fun j => ?_⟩
  induction j with
  | zero => exact fun _ => rfl
  | succ j i => exact fun b => by rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← i]; rfl
omit [TopologicalSpace V] in
theorem map_mem_commutator_self (κ : V →* V) {y} (m : y ∈ commutator V) : κ y ∈ commutator V :=
  ((Subgroup.map_commutator ⊤ ⊤ κ).le.trans (Subgroup.commutator_mono le_top le_top)) (Subgroup.mem_map_of_mem κ m)
theorem sub_one_mem_cocycles (c : Continuous Ψ) : (fun y => Ψ y - 1) ∈ ContinuousTwistedCocycles Ψ := Submodule.subset_span ⟨c.sub continuous_const, fun u v => by simp only [map_mul]; ring⟩
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {x : Q → ℂ_[p]}
theorem character_eq_of_hom_eq (hx : IsZeroExtendedHom U x) {ψ : U →* ℂ_[p]} (l : ∀ y : U, x y = 0 → ψ y = 1) {a b : U} (e : x a = x b) : ψ a = ψ b := by
  have := hx.2.2 _ (a * b⁻¹).2 _ b.2
  rw [show ((a * b⁻¹ : U) : Q) * b = a by simp, e] at this
  rw [← inv_mul_cancel_right a b, map_mul, l _ (by simpa using this), one_mul]
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {h : ℕ} {z : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h} {ψ : U →* ℂ_[p]} {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]⟦X⟧}
theorem curve_bounded_matrix_mod_boundaries (gn : GNl) (gl : GLg) (gs : GSg) (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter z χ) (cr : ∀ O : Subgroup Q, IsOpen (O : Set Q) → ∃ N ≤ O, IsOpenCharacteristicSubgroup N) (ke : Continuous ev) (q : ∀ y, ev (χ y) = ψ y • rescale (x y) (exp ℂ_[p]))
    (ch : ψ ∈ FiniteOrderCharacters₂ p U) (hx : IsZeroExtendedHom U x) (x0 : x ≠ 0) (l : ∀ y : U, x y = 0 → ψ y = 1) (n1 : ψ ≠ 1) {G : Subgroup (MulAut Q)} {θ d : MulAut Q →₀ ℂ_[p]} {m : ℕ} (H : AdK p G) (lG : ∀ k ∈ G, leG p k) (kU : ∀ k ∈ G, ∀ y, k y ∈ U ↔ y ∈ U)
    (su : ∀ k ∈ θ.support ∪ d.support, k ∈ G) (tx : lw θ x = -x) (dx : lw d x = 0) (wn : ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), ∀ i, ∀ y ∈ commutator U, ad θ d 0 1 (m + 1) (lec c i) y = 0)
    (κ : d.support → U →* U) (t : d.support → U) (J : d.support → Matrix _ _ (SurfacePowerSeriesRing p h)) (k1 : ∀ a, Continuous (κ a)) (k2 : ∀ a y, (κ a y : Q) = a.1 y) (k3 : ∀ a (y : U), x (κ a y) = x y)
    (k4 : ∀ a (ψ' : U →* ℂ_[p]) A, Continuous ψ' → (∀ y : U, x y = 0 → ψ' y = 1) → IsActionOnCohomology ψ' (κ a) A → ψ' = 1 ∨ IsNilpotent (A - ψ' (t a) • 1)) (hJ : ∀ a i, IsSurfaceFoxVector z χ (κ a (z i)) (J a i)) (b : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) :
    ∃ (b' : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) (f : ℂ_[p]⟦X⟧), (∀ i, lec b'.1 i = lw d (lec b.1 i)) ∧ ∀ e, b'.1 (z e) =
      ∑ a : d.support × Fin (2 * h), (d a.1 * ((-1) ^ a.2.1 / (a.2.1 + 1))) • (((χ (t a.1)⁻¹ • J a.1 - 1) ^ (a.2.1 + 1)).map ev *ᵥ (b.1 ∘ z)) e + f * ev (MvPowerSeries.X e) := by
  have dG : ∀ k ∈ d.support, leG p k := fun k o => lG k (su k (Finset.mem_union_right _ o))
  obtain ⟨E, hE⟩ := le_op u.1 cr ch (Ψ := ev.toMonoidHom.comp χ) dG hx q dx
  replace gn := gn p Q U h z χ ψ x ev p2 hQ u cr ke q ch hx x0 l
  replace gl := gl p Q U h z χ ψ x ev p2 hQ u cr ke q ch hx x0 l
  replace gs := gs p Q U h z χ ψ x ev p2 hQ u cr ke q ch hx x0 l G θ d m H lG kU su tx dx wn
  choose n hn using fun a => exists_cocycle_end_pow_eq_iterate (Ψ := ev.toMonoidHom.comp χ) (k1 a) (fun y => (q _).trans (by rw [k3, character_eq_of_hom_eq hx l (k3 a y)]; exact (q y).symm)) (ev.toMonoidHom.comp χ (t a)⁻¹)
  have nl := fun a => gn (κ a) (t a) (k1 a) (k3 a) (k4 a)
  have fm : ∀ c : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), ∀ y ∈ commutator U, leL d c.1 y = (∑ a : d.support, d a * x (t a)) • (X * c.1 y) + ∑ a : d.support, ∑ i ∈ Finset.range (2 * h), (d a * ((-1) ^ i / (i + 1))) • ((n a ^ (i + 1)) c).1 y := fun c y o => by
    rw [le_sum, ← Finset.sum_coe_sort, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [gl a (κ a) (t a) _ (dG a a.2) (k2 a) c c.2 (nl a c c.2) y o, smul_add, Finset.smul_sum, smul_smul]
    simp only [smul_smul, hn]
  have s0 := gs d.support n (fun a i => d a * ((-1) ^ i / (i + 1))) (2 * h) _ (fun a c o y w => by
    have := congrFun (hn a 1 c) y
    rw [pow_one] at this
    rw [this]
    show _ * c.1 (κ a y) - c.1 y = 0
    rw [o _ (map_mem_commutator_self _ w), o _ w, mul_zero, sub_zero]) (fun a c y w => (congrFun (hn a _ c) y).trans (nl a c c.2 y w)) fm
  have vl : ∀ a j, ((n a ^ j) b).1 ∘ z = ((χ (t a)⁻¹ • J a - 1) ^ j).map ev *ᵥ (b.1 ∘ z) := fun a j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]; rfl
    | succ j i =>
      rw [pow_succ', pow_succ', Matrix.map_mul, ← mulVec_mulVec, ← i, Module.End.mul_apply]
      generalize (n a ^ j) b = c
      funext e
      have := congrFun (hn a 1 c) (z e)
      rw [pow_one] at this
      rw [Function.comp_apply, this]
      show ev (χ (t a)⁻¹) * c.1 (κ a (z e)) - c.1 (z e) = _
      rw [hJ a e _ ev ke c c.2]
      simp [mulVec, dotProduct, sub_mul, Finset.mul_sum, mul_assoc, one_apply, apply_ite ev, -Fintype.sum_sum_type]
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 n1
  have un : constantCoeff (ev.toMonoidHom.comp χ v - 1) ≠ 0 := by rw [map_sub, le_c0 (Ψ := ev.toMonoidHom.comp χ) q, map_one]; exact sub_ne_zero.2 hv
  obtain ⟨r, hr⟩ : ∃ r : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), ∀ y, r.1 y = (E b).1 y - ∑ a : d.support, ∑ i ∈ Finset.range (2 * h), (d a * ((-1) ^ i / (i + 1))) • ((n a ^ (i + 1)) b).1 y :=
    ⟨E b - ∑ a : d.support, ∑ i ∈ Finset.range (2 * h), C (d a * ((-1) ^ i / (i + 1))) • (n a ^ (i + 1)) b, fun y => by simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul]⟩
  have ab := cocycle_symm_of_vanish_on_commutator _ (continuous_and_cocycle_of_mem_Zc₂ r.2).2 (fun y o => by
    rw [hr, show (E b).1 y = leL d b.1 y from PowerSeries.ext fun i => (lex_in (fun t => coeff i ((E b).1 t)) y).symm.trans ((congrFun (hE b i) y).trans (coeff_mk i fun i => lw d (lec b.1 i) y).symm), fm b y o, s0 b y o, zero_add, sub_self]) v
  refine ⟨E b, r.1 v * (ev.toMonoidHom.comp χ v - 1)⁻¹, hE b, fun e => ?_⟩
  have e1 : ev (MvPowerSeries.X e) = ev.toMonoidHom.comp χ (z e) - 1 := by
    show _ = ev (χ (z e)) - 1
    rw [u.2.2.2, map_add, map_one, add_sub_cancel_left]
  rw [e1, mul_right_comm, ← ab, mul_assoc, PowerSeries.mul_inv_cancel _ un, mul_one, hr, Fintype.sum_prod_type]
  simp only [← vl, Function.comp_apply, Finset.sum_range, add_sub_cancel]
end ProPGrothendieck.SO.F
