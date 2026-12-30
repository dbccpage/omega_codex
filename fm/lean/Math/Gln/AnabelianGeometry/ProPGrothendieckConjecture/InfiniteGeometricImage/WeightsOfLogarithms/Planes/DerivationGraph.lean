import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LimitsOfSolutions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.PolynomialFunctionOperators

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
attribute [local instance 2000] tR
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] {U : Subgroup Q} {x : Q → ℂ_[p]} (a : Q → Polynomial ℂ_[p]) (t : U →* ℂ_[p])
theorem t4_c0 {k : Type} [Field k] (f g : PolynomialPowerSeries k⟦X⟧) (i n) : cf i n 0 (C (constantCoeff f) * g) = cf i n 0 (f * g) := by simp [cf]
theorem t4_e0 (y) : PlaneCharacter x 0 t y = C (constantCoeff (PlaneCharacter x a t y)) := polynomialPowerSeries_coeff_ext fun i n j => by
  cases j with
  | zero => rw [← mul_one (C _), t4_c0, mul_one, cf_Ex_eq, cf_Ex_eq, pow_zero, pow_zero]
  | succ j => rw [cf_Ex_eq]; simp [cf]
end
theorem t4_ev (hl : LogarithmsOnPolynomialFunctions) : VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ (U : Subgroup Q) (x : Q → ℂ_[p]) (a : Q → Polynomial ℂ_[p]) N, IsZeroExtendedHom U x → (∀ n, IsZeroExtendedHom U fun y => (a y).coeff n) → (∀ y, (a y).natDegree ≤ N) → ∀ h (z : _ → U) (χ : _ →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter z χ → ∀ t ∈ FiniteOrderCharacters₂ p U,
    ∀ k ∈ G, ∀ y : U, ∃ A : _ → PolynomialPowerSeries ℂ_[p]⟦X⟧, (∀ e i n, cf i (n + 1) 0 (A e) = 0) ∧ (∀ c ∈ ContinuousTwistedCocycles t, lg k (Function.extend (↑) c 0) y = ∑ e, cf 0 0 0 (A e) * c (z e)) ∧
      (∀ c ∈ PlaneCocycles (PlaneCharacter x a t), ∀ i n j, lg k (xt i n j c) y = cf i n j (∑ e, A e * c (z e))) ∧ ∀ c ∈ PlaneCocycles (PlaneCharacter x 0 t), ∀ i n, lg k (xt i n 0 c) y = cf i n 0 (∑ e, A e * c (z e)) := by
  rintro p _ Q _ _ _ _ _ _ g a' b' G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U x a N hx ha hN h z χ u t ht k m y
  have H := ad_k hl p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7
  obtain ⟨ev, e1, e2, e3⟩ := ev_ex hx ha ht hN (ub_of_uv h2 u)
  have ze : PlaneCocycles (PlaneCharacter x a t) = ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := congrArg (Submodule.span _) (Set.ext fun c => and_congr continuous_iff_continuous_cf.symm (forall_congr' fun y => e1 y ▸ .rfl))
  have pq := fun a c => coeff_planeCocycle_polynomial (x := x) (a := a) (c := c) ht u.1 fun O o => (H.2 O o).1
  choose F hF using fun y : U => show ∃ α, IsSurfaceFoxVector z χ y α from ((t_conj_range_of_uv foxVectorStatement_holds h1 h2 u).1 ⟨y, trivial⟩).imp fun α o R _ _ _ _ ev c d m => o.1 R ev c (fun y => d y.1) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ m).1.comp continuous_subtype_val, fun a b => (continuous_and_cocycle_of_mem_Zc₂ m).2 a.1 b.1⟩)
  let ε : PolynomialPowerSeries ℂ_[p]⟦X⟧ →+* ℂ_[p] := ⟨⟨⟨cf 0 0 0, by simp [cf]⟩, fun _ _ => by simp [polynomialPowerSeries_coeff_mul]⟩, polynomialPowerSeries_coeff_zero, fun _ _ => polynomialPowerSeries_coeff_add⟩
  have f0 : ∀ c ∈ ContinuousTwistedCocycles t, ∀ y, c y = ∑ e, cf 0 0 0 (ev (F y e)) * c (z e) := fun c m y => hF y _ (ε.comp ev) ((continuous_cf₂ 0 0 0).comp e2) c (by
    rwa [show (ε.comp ev).toMonoidHom.comp χ = t from MonoidHom.ext fun y => (congrArg (cf 0 0 0) (e1 y)).trans (by simp [cf_Ex_eq])])
  have f1 : ∀ c ∈ PlaneCocycles (PlaneCharacter x 0 t), ∀ y i n, cf i n 0 (c y) = cf i n 0 (∑ e, ev (F y e) * c (z e)) := fun c m y i n => by
    rw [hF y _ ((C.comp constantCoeff).comp ev) (continuous_iff_continuous_cf.2 fun i n j => by
      cases j with
      | zero => exact ((continuous_cf₂ i n 0).comp e2).congr fun f => by simp [cf]
      | succ j => exact continuous_const.congr fun f => show 0 = cf i n (j + 1) (C _) by simp [cf]) c (Submodule.subset_span ⟨(mem_planeCocycles_iff.1 m).1, fun y w => by rw [(mem_planeCocycles_iff.1 m).2, t4_e0 a, ← e1]; rfl⟩), polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_sum]
    exact Finset.sum_congr rfl fun e _ => t4_c0 ..
  choose Y hY using fun n : ℕ => show ∃ y' : U, (k ^ p ^ n) y * y.1⁻¹ ∈ U → (k ^ p ^ n) y = y' from (em _).elim (fun o => ⟨⟨_, (mul_mem_cancel_right (inv_mem y.2)).1 o⟩, fun _ => rfl⟩) fun o => ⟨y, (o · |>.elim)⟩
  obtain ⟨B, b1, b2⟩ := exists_solution_of_tendsto_coeff (S := (PlaneCocycles (PlaneCharacter x a t) × ℕ × ℕ × ℕ ⊕ ContinuousTwistedCocycles t) ⊕ PlaneCocycles (PlaneCharacter x 0 t) × ℕ × ℕ) (N := N) (fun n e => ((p : ℂ_[p]) ^ n)⁻¹ • (ev (F (Y n) e) - ev (F y e))) (fun m e i n j o => by simp [e3 _ _ _ _ o])
    (Sum.elim (Sum.elim (fun s e => s.1.1 (z e)) fun c e => c.1 (z e) • 1) fun s e => s.1.1 (z e)) (Sum.elim (Sum.elim (·.2.1) 0) (·.2.1)) (Sum.elim (Sum.elim (·.2.2.1) 0) (·.2.2)) (Sum.elim (Sum.elim (·.2.2.2) 0) 0)
    (Sum.elim (Sum.elim (fun s => lg k (xt s.2.1 s.2.2.1 s.2.2.2 s.1.1) y) fun c => lg k (Function.extend (↑) c.1 0) y) fun s => lg k (xt s.2.1 s.2.2 0 s.1.1) y) (Sum.forall.2 ⟨Sum.forall.2 ⟨fun s => by
      simp only [Sum.elim_inl, smul_mul_assoc, sub_mul, ← Finset.smul_sum, Finset.sum_sub_distrib, ← hF _ _ ev e2 _ (ze.le s.1.2), polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_sub]
      exact (ad_tend H m (pq _ _ s.1.2 _ _ _) y).congr' ((ad_ev H m u.1 y).mono fun n o => by simp only [hY n o, extendByZero_apply_coe₂]), fun c => by
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_sub, polynomialPowerSeries_coeff_sum, mul_smul_comm (c.1 _), mul_one, mul_comm (c.1 _)]
      exact (ad_tend H m (indexOperator_aux_le_of_finiteOrder H u.1 ht (ad_ex u.1 c.2)) y).congr' ((ad_ev H m u.1 y).mono fun n o => by simp only [hY n o, ad_e1, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← f0 _ c.2])⟩, fun s => by
      simp only [Sum.elim_inr, Pi.zero_apply, smul_mul_assoc, sub_mul, ← Finset.smul_sum, Finset.sum_sub_distrib, polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_sub, ← f1 _ s.1.2]
      exact (ad_tend H m (pq _ _ s.1.2 _ _ _) y).congr' ((ad_ev H m u.1 y).mono fun n o => by simp only [hY n o, extendByZero_apply_coe₂])⟩)
  exact ⟨B, fun e i n => b1 e i _ 0 (by simp), fun c m => (b2 (.inl (.inr ⟨c, m⟩))).trans (by simp [mul_comm]), fun c m i n j => b2 (.inl (.inl (⟨c, m⟩, i, n, j))), fun c m i n => b2 (.inr (⟨c, m⟩, i, n))⟩
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} {U : Subgroup Q} {θ d : MulAut Q →₀ ℂ_[p]} {f g f' g' x : Q → ℂ_[p]} {a a' : Q → Polynomial ℂ_[p]} {t : U →* ℂ_[p]}
theorem t4_p : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem t4_lb {u v : ℕ → ℂ_[p]} {a b a' b' : ℂ_[p]} (s : Tendsto (fun n => ((p : ℂ_[p]) ^ n)⁻¹ * (u n - a)) atTop (𝓝 a')) (r : Tendsto (fun n => ((p : ℂ_[p]) ^ n)⁻¹ * (v n - b)) atTop (𝓝 b')) :
    Tendsto (fun n => ((p : ℂ_[p]) ^ n)⁻¹ * (u n * v n - a * b)) atTop (𝓝 (a' * b + a * b')) := by
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one t4_p).mul r).add_const b
  simp only [mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : ℂ_[p]) ≠ 0)), sub_add_cancel, zero_mul, zero_add] at this
  exact ((s.mul this).add (r.const_mul a)).congr fun n => by ring
variable (θ) in
def t4G : Submodule ℂ_[p] ((Q → ℂ_[p]) × (Q → ℂ_[p])) where
  carrier := {f | ∃ F : MulAut Q → Q → ℂ_[p], (∀ k ∈ θ.support, ∀ y, Tendsto (fun n => ((p : ℂ_[p]) ^ n)⁻¹ * (f.1 ((k ^ p ^ n) y) - f.1 y)) atTop (𝓝 (F k y))) ∧ f.2 = θ.sum fun k a => a • F k}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := fun ⟨F, a, b⟩ ⟨F', a', b'⟩ => ⟨F + F', fun k m y => ((a k m y).add (a' k m y)).congr fun n => by simp only [Prod.fst_add, Pi.add_apply]; ring, by simp [b, b', Finsupp.sum, Finset.sum_add_distrib]⟩
  smul_mem' := fun c _ ⟨F, a, b⟩ => ⟨c • F, fun k m y => ((a k m y).const_mul c).congr fun n => by simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul]; ring, by simp [b, Finsupp.sum, Finset.smul_sum, smul_comm c]⟩
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem t4_g1 (m : (f, f') ∈ t4G θ) : lw θ f = f' := let ⟨_, a, b⟩ := m; (Finset.sum_congr rfl fun k o => congrArg (θ k • ·) (funext fun y => (a k o y).limUnder_eq)).trans b.symm
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem t4_gm (m : (f, f') ∈ t4G θ) (n : (g, g') ∈ t4G θ) : (f * g, f' * g + f * g') ∈ t4G θ := by
  obtain ⟨F, a, rfl : f' = _⟩ := m
  obtain ⟨F', a', rfl : g' = _⟩ := n
  exact ⟨fun k => F k * g + f * F' k, fun k o y => t4_lb (a k o y) (a' k o y), by simp [Finsupp.sum, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]⟩
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem coeff_pow_mem_derivation_graph (h : ∀ n, (fun y => (a y).coeff n, fun y => (a' y).coeff n) ∈ t4G θ) (j n : ℕ) : (fun y => (a y ^ j).coeff n, fun y => (j * a y ^ (j - 1) * a' y).coeff n) ∈ t4G θ := by
  induction j generalizing n with
  | zero => exact ⟨0, by simp, funext fun y => by simp⟩
  | succ j i =>
    convert sum_mem fun c (_ : c ∈ Finset.HasAntidiagonal.antidiagonal n) => t4_gm (i c.1) (h c.2) using 1
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;> simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.mul_apply, Pi.add_apply, Finset.sum_add_distrib, ← Polynomial.coeff_mul, ← Polynomial.coeff_add, pow_succ]
    congr 1
    cases j
    · simp
    · simp; ring
variable (H : AdK p G) (m : ∀ k ∈ θ.support, k ∈ G) (o : IsOpen (U : Set Q))
include H m
theorem t4_g2 (q : IsPolynomialAlongLayer f) : (f, lw θ f) ∈ t4G θ := ⟨fun k => lg k f, fun k o => ad_tend H (m k o) q, rfl⟩
include o
theorem extend_character_zero_mem_derivation_graph (c : t ∈ FiniteOrderCharacters₂ p U) : (Function.extend Subtype.val t 0, 0) ∈ t4G θ := ⟨0, fun k j y => tendsto_const_nhds.congr' ((ad_ev H (m k j) (isOpen_map_ker_of_finiteOrderCharacter o c) y).mono fun n ⟨u, a, b⟩ => by
  show 0 = _ * (Function.extend _ _ _ _ - Function.extend _ _ _ _)
  rw [eq_mul_of_mul_inv_eq b.symm]
  by_cases w : y ∈ U
  · lift y to U using w
    rw [show U.subtype u * y = (u * y : U) from rfl, ad_e1, ad_e1, map_mul, show t u = 1 from a, one_mul, sub_self, mul_zero]
  · rw [ad_e0 _ w, ad_e0 (y := U.subtype u * y) _ (mt (mul_mem_cancel_left u.2).1 w), sub_self, mul_zero]), by simp⟩
omit m in
theorem t4_ho (h : IsZeroExtendedHom U f) : IsPolynomialAlongLayer f := indexOperator_aux_le_of_finiteOrder H o (ψ := 1) (IsLocallyConstant.const 1) ⟨h.1, h.2.1, fun u v => by simpa using h.2.2 _ u.2 _ v.2⟩
theorem t4_ex (c : t ∈ FiniteOrderCharacters₂ p U) (hx : IsZeroExtendedHom U x) (ha : ∀ n, IsZeroExtendedHom U fun y => (a y).coeff n) (e : ∀ n, lw θ (fun y => (a y).coeff n) = fun y => (a' y).coeff n) (i n j) (y : U) :
    lw θ (xt i n j (PlaneCharacter x a t - 1)) y = t y / j.factorial * (i * x y ^ (i - 1) * lw θ x y / i.factorial * (a y ^ j).coeff n + x y ^ i / i.factorial * (j * a y ^ (j - 1) * a' y).coeff n) := by
  have g1 := coeff_pow_mem_derivation_graph (θ := θ) (a := fun y => .C (x y)) (a' := fun y => .C (lw θ x y)) (fun n => by
    cases n
    · simpa using t4_g2 H m (t4_ho H o hx)
    · simp only [Polynomial.coeff_C_succ]; exact zero_mem (t4G θ)) i 0
  have := t4_g1 (f := _ - _) (f' := _ - _) (sub_mem (Submodule.smul_mem _ ((j.factorial : ℂ_[p])⁻¹ * (i.factorial : ℂ_[p])⁻¹) (t4_gm (t4_gm (extend_character_zero_mem_derivation_graph H m o c) g1) (coeff_pow_mem_derivation_graph (fun n => e n ▸ t4_g2 H m (t4_ho H o (ha n))) j n)))
    (Submodule.smul_mem _ (cf i n j (1 : PolynomialPowerSeries ℂ_[p]⟦X⟧)) (extend_character_zero_mem_derivation_graph H m o (t := 1) (IsLocallyConstant.const 1))))
  refine (congrArg (lw θ · y) (funext fun w => ?_)).trans ((congrFun this y).trans ?_)
  · by_cases u : w ∈ U
    · lift w to U using u
      simp [extendByZero_apply_coe₂, cf_Ex_eq, ← map_pow]; ring
    · simp [extendByZero_apply_of_not_mem₂ _ _ _ u, ad_e0 _ u]
  simp [← map_pow]; ring
omit o in
theorem t4_cs {I : Type} (S : Finset I) {g h : I → Q → ℂ_[p]} (s : ∀ k ∈ G, ∀ y ∈ U, k y ∈ U) (q : IsPolynomialAlongLayer f) (q1 : ∀ e, IsPolynomialAlongLayer (g e)) (q2 : ∀ e, IsPolynomialAlongLayer (h e)) (r : ∀ y ∈ U, ∀ w ∈ U, f (y * w) = f y + f w + ∑ e ∈ S, g e y * h e w) {y w} (a : y ∈ U) (b : w ∈ U) :
    lw θ f (y * w) = lw θ f y + lw θ f w + (∑ e ∈ S, lw θ (g e) y * h e w + ∑ e ∈ S, g e y * lw θ (h e) w) := by
  have key : ∀ k ∈ G, lg k f (y * w) = lg k f y + lg k f w + ∑ e ∈ S, (lg k (g e) y * h e w + g e y * lg k (h e) w) := fun k k1 =>
    tendsto_nhds_unique (ad_tend H k1 q _) ((((ad_tend H k1 q y).add (ad_tend H k1 q w)).add (tendsto_finsetSum S fun e _ => t4_lb (ad_tend H k1 (q1 e) y) (ad_tend H k1 (q2 e) w))).congr fun N => by
      rw [map_mul, r _ a _ b, r _ (s _ (pow_mem k1 _) _ a) _ (s _ (pow_mem k1 _) _ b), ← Finset.mul_sum, Finset.sum_sub_distrib]
      ring)
  simp only [lw, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := S), Finset.sum_comm (s := S)]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k o => by simp only [key k (m k o), mul_add, Finset.mul_sum, mul_assoc, mul_left_comm (θ k)]
omit o in
theorem t4_co {E c c' E' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧} (s : ∀ k ∈ G, ∀ y ∈ U, k y ∈ U) (z : c ∈ PlaneCocycles E) (q : IsCoefficientwiseImage (lw θ) c c') (q' : IsCoefficientwiseImage (lw θ) (E - 1) E') (y w) : c' (y * w) = c' y + c' w + (E' y * c w + (E - 1) y * c' w) := polynomialPowerSeries_coeff_ext fun i n j => by
  obtain ⟨S, hS⟩ : ∃ S : Finset ((ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ), ∀ f g : PolynomialPowerSeries ℂ_[p]⟦X⟧, cf i n j (f * g) = ∑ e ∈ S, cf e.2.2.1 e.2.1.1 e.1.1 f * cf e.2.2.2 e.2.1.2 e.1.2 g :=
    ⟨Finset.HasAntidiagonal.antidiagonal j ×ˢ Finset.HasAntidiagonal.antidiagonal n ×ˢ Finset.HasAntidiagonal.antidiagonal i, fun f g => by simp only [Finset.sum_product, polynomialPowerSeries_coeff_mul]⟩
  have r : ∀ y ∈ U, ∀ w ∈ U, xt i n j c (y * w) = xt i n j c y + xt i n j c w + ∑ e ∈ S, xt e.2.2.1 e.2.1.1 e.1.1 (E - 1) y * xt e.2.2.2 e.2.1.2 e.1.2 c w := fun y a w b => by
    lift y to U using a
    lift w to U using b
    simp only [← Subgroup.coe_mul, extendByZero_apply_coe₂, ← hS, ← polynomialPowerSeries_coeff_add, (mem_planeCocycles_iff.1 z).2]
    congr 1; simp [sub_mul]
  simp only [polynomialPowerSeries_coeff_add, hS, ← extendByZero_apply_coe₂, (q _ _ _).2, (q' _ _ _).2]
  exact t4_cs H m S s (q i n j).1 (fun _ => (q' _ _ _).1) (fun _ => (q _ _ _).1) r y.2 w.2
end ProPGrothendieck.SO.F
