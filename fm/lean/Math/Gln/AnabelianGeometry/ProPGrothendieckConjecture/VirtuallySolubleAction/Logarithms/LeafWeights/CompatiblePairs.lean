import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafWeights.InvariantForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LogarithmAction

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology PowerSeries Module Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
def lfR {C A B M : Type} [Field C] [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] [Module C A] [Module C B] [Module C M] (α : A →ₗ[C] M) (β : B →ₗ[C] M) : Subalgebra C (End C A × End C B) where
  carrier := {s | ∀ a b, α a = β b → α (s.1 a) = β (s.2 b)}
  mul_mem' s t a b h := s _ _ (t a b h)
  add_mem' s t a b h := by simp [s a b h, t a b h]
  algebraMap_mem' c a b h := by simp [h]
theorem commutator_mem_span_range {C B I : Type} [Field C] [Ring B] [Algebra C B] (L : I → B) (h : ∀ k k', L k * L k' - L k' * L k ∈ Submodule.span C (Set.range L)) {E F} (e : E ∈ Submodule.span C (Set.range L)) (f : F ∈ Submodule.span C (Set.range L)) :
    E * F - F * E ∈ Submodule.span C (Set.range L) :=
  (Submodule.span_le (p := Submodule.comap (LinearMap.mulRight C F - LinearMap.mulLeft C F) (Submodule.span C (Set.range L)))).2 (Set.range_subset_iff.2 fun k =>
    (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft C (L k) - LinearMap.mulRight C (L k)) (Submodule.span C (Set.range L)))).2 (Set.range_subset_iff.2 (h k)) f) e
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} (e f : MulAut Q →₀ ℂ_[p])
def lfB : Prop := ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ θ : MulAut Q →₀ ℂ_[p], (∀ k ∈ θ.support, leG p k) ∧ ∀ φ ∈ S, br (lw e) (lw f) φ = lw θ φ
theorem AH_lfB_of_LG (hl : LogarithmsOnPolynomialFunctions) : ForAllGroupRingPairs fun _ _ _ _ _ _ _ e f _ => lfB e f := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 e f U hs _ S pq
  have lG := leafAction_condition_of_nodalCurveReduction hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7
  obtain ⟨W, ρ, L, w1, -, -, w4, w5, -⟩ := hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 S pq
  generalize κ.range = G at *
  have lw' : ∀ θ : MulAut Q →₀ ℂ_[p], (∀ k ∈ θ.support, k ∈ G) → ∃ T ∈ Submodule.span ℂ_[p] (Set.range L), ∀ φ, (T φ).1 = lw θ φ.1 := fun θ s =>
    ⟨∑ k ∈ θ.support.attach, θ k • L ⟨k, s k k.2⟩, sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun φ => by
      rw [lw, Finsupp.sum, ← Finset.sum_attach θ.support]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, fun k => (w4 k φ).2.1]⟩
  obtain ⟨E, e2, e1⟩ := lw' e fun k m => hs k (Finset.mem_union_left _ m)
  obtain ⟨F, f2, f1⟩ := lw' f fun k m => hs k (Finset.mem_union_right _ m)
  obtain ⟨θ, t⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (commutator_mem_span_range L (fun k k' => Submodule.span_le_restrictScalars ℚ_[p] ℂ_[p] _ (w5 k k')) e2 f2)
  refine ⟨θ.mapDomain (↑), fun k m => ?_, fun φ m => ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
    exact lG _ k.2
  · lift φ to W using w1 φ m
    rw [br, ← f1, ← e1, ← e1, ← f1, lw, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    rw [← Submodule.coe_sub, ← End.mul_apply, ← End.mul_apply, ← LinearMap.sub_apply, ← t]
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, fun k => (w4 k φ).2.1]
theorem powerSeries_eq_zero_of_forall_X_pow_dvd {a : ℂ_[p]⟦X⟧} (h : ∀ n, X ^ n ∣ a) : a = 0 := PowerSeries.ext fun d => X_pow_dvd_iff.1 (h (d + 1)) d d.lt_succ_self
theorem coeff_natCast_mul_X_mul_derivative (a : ℂ_[p]⟦X⟧) (j d : ℕ) : coeff d ((j : ℂ_[p]⟦X⟧) * X * derivative (R := _) a) = j * d * coeff d a := by
  rw [mul_assoc, ← nsmul_eq_mul, map_nsmul]
  cases d
  · simp
  · simp [coeff_succ_X_mul, coeff_derivative]; ring
def cocycleCoeffLinearMap (Ψ : U →* ℂ_[p]⟦X⟧) (d : ℕ) : ContinuousTwistedCocycles Ψ →ₗ[ℂ_[p]] Q → ℂ_[p] := Function.ExtendByZero.linearMap ℂ_[p] (↑) ∘ₗ (coeff d).compLeft U ∘ₗ (ContinuousTwistedCocycles Ψ).subtype.restrictScalars _
theorem cocycleCoeffLinearMap_apply {Ψ : U →* ℂ_[p]⟦X⟧} (d c) : cocycleCoeffLinearMap Ψ d c = lec c.1 d := rfl
variable {e f} [IsTopologicalGroup Q] (o : IsOpen (U : Set Q)) (cr : ∀ O : Subgroup Q, IsOpen (O : Set Q) → ∃ N ≤ O, IsOpenCharacteristicSubgroup N) {ψ : U →* ℂ_[p]} (z : ψ ∈ FiniteOrderCharacters₂ p U)
include o cr z
theorem logAction_classFunction_and_coboundary_eq_zero {θ : MulAut Q →₀ ℂ_[p]} (g : ∀ k ∈ θ.support, leG p k) {φ : Q → ℂ_[p]} (q : IsPolynomialAlongLayer φ) : ((∀ u v : U, φ (u * v) = φ (v * u)) → ∀ u v : U, lw θ φ (u * v) = lw θ φ (v * u)) ∧ (φ = lex (⇑ψ - 1) → lw θ φ = 0) := by
  obtain ⟨N, n, w⟩ := le_ker o cr z
  simp only [lw, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h u v => Finset.sum_congr rfl fun k t => congrArg (θ k • ·) (tendsto_nhds_unique ((g k t _ q).2 _) (((g k t _ q).2 _).congr' ?_)),
    fun h => Finset.sum_eq_zero fun k t => smul_eq_zero_of_right _ (funext fun y => tendsto_nhds_unique ((g k t _ q).2 y) (tendsto_const_nhds.congr' ?_))⟩
  · filter_upwards [le_nr (g k t) n u, le_nr (g k t) n v] with i a b
    rw [h, map_mul, map_mul, h ⟨_, (mul_mem_cancel_right (inv_mem v.2)).1 (w _ b).1⟩ ⟨_, (mul_mem_cancel_right (inv_mem u.2)).1 (w _ a).1⟩]
  · filter_upwards [le_nr (g k t) n y] with i a
    obtain ⟨w, w1, w2⟩ : ∃ w : U, ψ w = 1 ∧ (k ^ p ^ i) y = w * y := ⟨_, (w _ a).2, by simp⟩
    rw [w2, h]
    by_cases m : y ∈ U
    · lift y to U using m
      rw [← Subgroup.coe_mul, lex_in, lex_in]; simp [w1]
    · simp [lex_out _ m, lex_out _ (mt (mul_mem_cancel_left w.2).1 m)]
variable {Ψ : U →* ℂ_[p]⟦X⟧} {x : Q → ℂ_[p]} (hx : IsZeroExtendedHom U x) (h : ∀ t, Ψ t = ψ t • rescale (x t) (exp ℂ_[p])) (b : lfB e f) {j : ℕ} (hj : br (lw e) (lw f) x = j • x)
include hx h b hj
theorem exists_euler_corrected_bracket_on_cocycles : ∃ H : End ℂ_[p] (ContinuousTwistedCocycles Ψ), (∀ c d, lec (H c).1 d = br (lw e) (lw f) (lec c.1 d) - (j * d : ℂ_[p]) • lec c.1 d) ∧ (∀ (a : ℂ_[p]⟦X⟧) c, H (a • c) = a • H c - ((j : ℂ_[p]⟦X⟧) * X * derivative (R := _) a) • c) ∧
    ∀ c, (∀ u v, c.1 (u * v) = c.1 (v * u)) → ∀ u v, (H c).1 (u * v) = (H c).1 (v * u) := by
  have h0 := le_c0 h
  let D (c : ContinuousTwistedCocycles Ψ) (y : Q) : ℂ_[p]⟦X⟧ := mk fun d => br (lw e) (lw f) (lec c.1 d) y
  have l : ∀ (T : Finset (ContinuousTwistedCocycles Ψ)) n, ∃ θ : MulAut Q →₀ ℂ_[p], (∀ k ∈ θ.support, leG p k) ∧ lw θ x = j • x ∧ ∀ c ∈ T, (∀ d < n, br (lw e) (lw f) (lec c.1 d) = lw θ (lec c.1 d)) ∧ ∀ y, X ^ n ∣ D c y - leL θ c.1 y := fun T n => by
    obtain ⟨θ, g, t⟩ := b (insert x ((T ×ˢ Finset.range n).image fun a => lec a.1.1 a.2)) fun φ m => by
      rcases Finset.mem_insert.1 m with rfl | m
      · exact le_ho o cr hx
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 m
        exact cocycle_coeff_polynomial o cr z h0 a.1.2 _
    refine ⟨θ, g, (t x (by simp)).symm.trans hj, fun c m => ?_⟩
    have := fun d (n : d < n) => t (lec c.1 d) (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(c, d), by simpa using ⟨m, n⟩, rfl⟩))
    exact ⟨this, fun y => X_pow_dvd_iff.2 fun d n => by simp [D, leL, this d n]⟩
  have li : ∀ (c c' : ContinuousTwistedCocycles Ψ) (a : ℂ_[p]⟦X⟧) y, D (a • c + c') y = a * D c y + D c' y := fun c c' a y => sub_eq_zero.1 (powerSeries_eq_zero_of_forall_X_pow_dvd fun n => by
    obtain ⟨θ, g, -, t⟩ := l {c, c', a • c + c'} n
    convert ((t (a • c + c') (by simp)).2 y).sub ((((t c (by simp)).2 y).mul_left a).add ((t c' (by simp)).2 y)) using 1
    rw [Submodule.coe_add, Submodule.coe_smul, leafAction_smul_add o cr z g h0 c.2 c'.2]; ring)
  have l0 y : D 0 y = 0 := by simpa using li 0 0 1 y
  have dΨ : ∀ u, derivative (R := _) (Ψ u) = x u • Ψ u := fun u => PowerSeries.ext fun n => by
    simp only [coeff_derivative, h, map_smul, coeff_rescale, coeff_exp, Nat.factorial_succ, smul_eq_mul, map_div₀, map_one, map_natCast]
    push_cast; field_simp [Nat.cast_add_one_ne_zero]; ring
  let H (c : ContinuousTwistedCocycles Ψ) (y : U) := D c y - (j : ℂ_[p]⟦X⟧) * X * derivative (R := _) (c.1 y)
  have k : ∀ c d, lec (H c) d = br (lw e) (lw f) (lec c.1 d) - (j * d : ℂ_[p]) • lec c.1 d := fun c d => lex_ext _ (fun y => by simp [H, D, coeff_natCast_mul_X_mul_derivative, lec, lex_in]) fun y m => by
    obtain ⟨θ, g, -, t⟩ := l {c} (d + 1)
    rw [(t c (by simp)).1 d d.lt_succ_self, ← (le_out o cr z g h0 c.2).2]; simp [lec, lex_out _ m]
  have k' : ∀ c d (y : U), coeff d (H c y) = _ := fun c d y => (lex_in _ y).symm.trans (congrFun (k c d) y)
  have m : ∀ c, H c ∈ ContinuousTwistedCocycles Ψ := fun c => Submodule.subset_span ⟨continuous_iff_continuousAt.2 fun y => powerSeries_tendsto_of_tendsto_coeff fun d => by
      obtain ⟨θ, g, -, t⟩ := l {c} (d + 1)
      simp only [H, map_sub, coeff_natCast_mul_X_mul_derivative, D, coeff_mk, (t c (by simp)).1 d d.lt_succ_self]
      exact ((((le_cc d).comp ((le_out o cr z g h0 c.2).1.comp continuous_subtype_val)).congr fun y => by simp [leL]).sub (((le_cc d).comp (continuous_and_cocycle_of_mem_Zc₂ c.2).1).const_mul _)).continuousAt,
    fun u v => sub_eq_zero.1 (powerSeries_eq_zero_of_forall_X_pow_dvd fun n => by
      obtain ⟨θ, g, s, t⟩ := l {c} n
      replace t := (t c (by simp)).2
      convert (t (u * v)).sub ((t u).add ((t v).mul_left (Ψ u))) using 1
      simp only [H, le_lb o cr z g hx h c.2, s, (continuous_and_cocycle_of_mem_Zc₂ c.2).2, map_add, Derivation.leibniz, dΨ, smul_eq_mul, Pi.smul_apply, nsmul_eq_mul, smul_eq_C_mul, map_mul, map_natCast, Subgroup.coe_mul]
      ring)⟩
  have s : ∀ (a : ℂ_[p]⟦X⟧) c, H (a • c) = a • H c - ((j : ℂ_[p]⟦X⟧) * X * derivative (R := _) a) • c.1 := fun a c => funext fun y => by
    have := li c 0 a y
    rw [add_zero, l0, add_zero] at this
    simp only [H, this, Submodule.coe_smul, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Derivation.leibniz]; ring
  refine ⟨⟨⟨fun c => ⟨H c, m c⟩, fun c c' => Subtype.ext (funext fun y => ?_)⟩, fun a c => Subtype.ext ?_⟩, k, fun a c => Subtype.ext (s a c), fun c n u v => PowerSeries.ext fun d => ?_⟩
  · have := li c c' 1 y
    rw [one_smul, one_mul] at this
    simp only [H, this, Submodule.coe_add, Pi.add_apply, map_add]; ring
  · have := s (algebraMap _ _ a) c
    rwa [Derivation.map_algebraMap, mul_zero, zero_smul, sub_zero, algebraMap_smul, algebraMap_smul] at this
  · obtain ⟨θ, g, -, t⟩ := l {c} (d + 1)
    have n : ∀ u v : U, lec c.1 d (u * v) = lec c.1 d (v * u) := fun u v => by simp only [← Subgroup.coe_mul, lec, lex_in, n u]
    refine (k' c d _).trans (.trans ?_ (k' c d _).symm)
    simp only [(t c (by simp)).1 d d.lt_succ_self, Subgroup.coe_mul, Pi.sub_apply, Pi.smul_apply, n u, (logAction_classFunction_and_coboundary_eq_zero o cr z g (cocycle_coeff_polynomial o cr z h0 c.2 d)).1 n u]
omit o cr z hx b hj [IsTopologicalGroup Q] in
theorem exists_cocycle_action_preserving_classFunction {K : Subgroup (MulAut Q)} (kp : PreservesCharacter K ψ) (kc : ∀ k ∈ K, Continuous k) (kx : ∀ k ∈ K, ∀ y : U, x (k y) = x y) : ∃ ρ : K →* End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ),
    (∀ k c (y y' : U), (y' : Q) = k.1⁻¹ y → (ρ k c).1 y = c.1 y') ∧ (∀ k c d, lec (ρ k c).1 d = lec c.1 d ∘ ⇑k.1⁻¹) ∧ ∀ k c, (∀ u v, c.1 (u * v) = c.1 (v * u)) → ∀ u v, (ρ k c).1 (u * v) = (ρ k c).1 (v * u) := by
  choose r r1 r2 using fun k : K => kp _ k⁻¹.2
  have r3 : ∀ k u v, r k (u * v) = r k u * r k v := fun k u v => Subtype.ext (by simp [r1])
  let ρ (k : K) : End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ) := (LinearMap.funLeft _ _ (r k)).restrict fun c m => Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp (continuous_induced_rng.2 (((kc _ k⁻¹.2).comp continuous_subtype_val).congr fun y => (r1 k y).symm)),
    fun u v => by simp only [LinearMap.funLeft_apply, r3, (continuous_and_cocycle_of_mem_Zc₂ m).2, h, r1, r2, kx _ k⁻¹.2]⟩
  refine ⟨⟨⟨ρ, LinearMap.ext fun c => Subtype.ext (funext fun y => congrArg c.1 (Subtype.ext (by simp [r1])))⟩, fun k l => LinearMap.ext fun c => Subtype.ext (funext fun y => congrArg c.1 (Subtype.ext (by simp [r1])))⟩,
    fun k c y y' q => congrArg c.1 (Subtype.ext ((r1 k y).trans q.symm)), fun k c d => lex_ext _ (fun y => (congrArg _ (r1 k y).symm).trans (lex_in _ _)) fun y m => lex_out (U := U) (y := k.1⁻¹ y) (fun t => coeff d (c.1 t)) fun n => m ?_, fun k c n u v => ?_⟩
  · simpa [r1] using (r k⁻¹ ⟨_, n⟩).2
  · change c.1 (r k _) = c.1 (r k _)
    rw [r3, r3, n]
end ProPGrothendieck.VirtuallySolubleAction
