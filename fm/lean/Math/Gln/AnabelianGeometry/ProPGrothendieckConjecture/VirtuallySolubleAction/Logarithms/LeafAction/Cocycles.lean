import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology PowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q}
theorem exists_characteristic_le_of_isProPSurfaceGroup [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {g} {a b : Fin g → Q} (hQ : ProP p Q) (sf : IsProPSurfaceGroup p a b) (O : Subgroup Q) (oO : IsOpen (O : Set Q)) : ∃ N ≤ O, IsOpenCharacteristicSubgroup N := by
  have := O.quotient_finite_of_isOpen oO
  have := Subgroup.finiteIndex_of_finite_quotient (H := O)
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (O.isClosed_of_isOpen oO))
  have := QuotientGroup.discreteTopology o
  let H := {t : Q →* Q ⧸ O.normalCore // Continuous t}
  have : Finite H := Finite.of_injective (fun t : H => t.1 ∘ Sum.elim a b) fun t t' e => Subtype.ext (MonoidHom.ext (SurfaceGroupOuterActions.M.mk_dense hQ sf (t.1.eqLocus t'.1) (isClosed_eq t.2 t'.2) (congrFun e)))
  exact ⟨⨅ t : H, t.1.ker, fun u m => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff u).1 (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩)),
    by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => (isOpen_discrete {1}).preimage q.2, fun κ c u m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ.toMonoidHom, t.2.comp c⟩⟩
def lex {A : Type} [Zero A] (c : U → A) : Q → A := Function.extend (↑) c 0
def lec (c : U → ℂ_[p]⟦X⟧) (d : ℕ) : Q → ℂ_[p] := lex fun t => coeff d (c t)
def leL (θ : MulAut Q →₀ ℂ_[p]) (c : U → ℂ_[p]⟦X⟧) (y : Q) : ℂ_[p]⟦X⟧ := mk fun d => lw θ (lec c d) y
variable (p) in
def leG (k : MulAut Q) : Prop := ∀ φ : Q → ℂ_[p], IsPolynomialAlongLayer φ → Continuous (lg k φ) ∧ ∀ y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (φ ((k ^ p ^ n) y) - φ y)) atTop (𝓝 (lg k φ y))
theorem leafAction_condition_of_nodalCurveReduction (h : LogarithmsOnPolynomialFunctions) : ForAllFrattiniTrivialCompactGroups fun p _ _ _ _ _ G => ∀ k ∈ G, leG p k := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 k m φ q
  obtain ⟨W, ρ, L, s, -, w, r, -⟩ := h p Q g a b G h1 h2 h3 h4 h5 E κ h6 h7 {φ} (by simpa)
  obtain ⟨-, r1, r2⟩ := r ⟨k, m⟩ ⟨φ, s φ (by simp)⟩
  exact ⟨r1 ▸ (w _ (L _ _).2).1, r2⟩
section
omit [TopologicalSpace Q]
variable {A : Type} [Zero A] (c : U → A)
theorem lex_in (y : U) : lex c y = c y := Subtype.val_injective.extend_apply ..
theorem lex_out {y} (h : y ∉ U) : lex c y = 0 := Function.extend_apply' _ _ _ fun ⟨z, e⟩ => h (e ▸ z.2)
theorem lex_ext {f : Q → A} (a : ∀ y : U, f y = c y) (b : ∀ y ∉ U, f y = 0) : lex c = f := funext fun y => (em (y ∈ U)).elim (fun m => (lex_in c ⟨y, m⟩).trans (a _).symm) fun m => (lex_out c m).trans (b _ m).symm
theorem lec_eq_coeff_lex (c : U → ℂ_[p]⟦X⟧) (d) : lec c d = fun y => coeff d (lex c y) := lex_ext _ (fun y => by rw [lex_in]) fun y m => by rw [lex_out _ m, map_zero]
end
theorem le_cc (d : ℕ) : Continuous (coeff d : ℂ_[p]⟦X⟧ → ℂ_[p]) := MvPowerSeries.WithPiTopology.continuous_coeff _ _
theorem powerSeries_tendsto_of_tendsto_coeff {α : Type} {F : Filter α} {f : α → ℂ_[p]⟦X⟧} {a} (h : ∀ d, Tendsto (fun n => coeff d (f n)) F (𝓝 (coeff d a))) : Tendsto f F (𝓝 a) :=
  (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).2 h
theorem le_lim {A : Type} [TopologicalSpace A] [AddCommGroup A] [Module ℂ_[p] A] [ContinuousSMul ℂ_[p] A] {f : ℕ → A} {a} (h : Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • f n) atTop (𝓝 a)) : Tendsto f atTop (𝓝 0) := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (zC p), SenTheoryCharts.norm_zC₂]; simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)
  simpa [smul_smul, p0] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one p1).smul h
variable [IsTopologicalGroup Q] (o : IsOpen (U : Set Q))
theorem le_nr {k : MulAut Q} (g : leG p k) {N : Subgroup Q} (n : IsOpenCharacteristicSubgroup N) (y) : ∀ᶠ i : ℕ in atTop, (k ^ p ^ i) y * y⁻¹ ∈ N := by
  have := le_lim (p := p) (A := ℂ_[p]) ((g (fun t => lex (fun _ : N => 1) (t * y⁻¹)) ⟨?_, N, 1, n, fun l e m => ?_⟩).2 y)
  · filter_upwards [this.eventually_ne (by simp : (0 : ℂ_[p]) ≠ -1)] with i e
    by_contra m
    simp [lex_out _ m, lex_in (U := N) _ 1 |> (OneMemClass.coe_one N ▸ ·)] at e
  · rw [lex_ext (f := Set.indicator N 1) _ (by simp) (by simp +contextual)]
    exact (IsClopen.continuous_indicator ⟨N.isClosed_of_isOpen n.1, n.1⟩ continuous_one).comp (by fun_prop)
  · obtain ⟨u, rfl⟩ := List.length_eq_one_iff.1 e
    rw [lex_ext (f := Set.indicator N 1) _ (by simp) (by simp +contextual)]
    funext t
    simp [IteratedDifference₂, Set.indicator, mul_assoc, mul_mem_cancel_left (m u (by simp))]
include o
theorem continuous_extension_by_zero {A : Type} [Zero A] [TopologicalSpace A] {c : U → A} (h : Continuous c) : Continuous (lex c) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases m : y ∈ U
  · exact (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, m⟩)).1 (h.congr fun z => (lex_in c z).symm).continuousAt
  · exact continuousAt_const.congr (((U.isClosed_of_isOpen o).isOpen_compl.eventually_mem m).mono fun z n => (lex_out c n).symm)
variable (cr : ∀ O : Subgroup Q, IsOpen (O : Set Q) → ∃ N ≤ O, IsOpenCharacteristicSubgroup N) {ψ : U →* ℂ_[p]} (z : ψ ∈ FiniteOrderCharacters₂ p U)
include cr z
omit [IsTopologicalGroup Q] in
theorem le_ker : ∃ N, IsOpenCharacteristicSubgroup N ∧ ∀ y ∈ N, ∃ m : y ∈ U, ψ ⟨y, m⟩ = 1 := by
  obtain ⟨N, l, n⟩ := cr (ψ.ker.map U.subtype) (o.isOpenMap_subtype_val _ (z {1}))
  exact ⟨N, n, fun y m => by obtain ⟨t, a, rfl⟩ := l m; exact ⟨t.2, a⟩⟩
variable {Ψ : U →* ℂ_[p]⟦X⟧}
theorem cocycle_coeff_polynomial (h : ∀ t, constantCoeff (Ψ t) = ψ t) {c} (m : c ∈ ContinuousTwistedCocycles Ψ) (d) : IsPolynomialAlongLayer (lec c d) := by
  obtain ⟨N, n, k⟩ := le_ker o cr z
  have ⟨c1, c2⟩ := continuous_and_cocycle_of_mem_Zc₂ m
  refine ⟨continuous_extension_by_zero o ((le_cc d).comp c1), N, d + 2, n, fun l e m => ?_⟩
  have : ∃ a b : ℂ_[p]⟦X⟧, X ^ l.length ∣ X * a ∧ X ^ l.length ∣ b ∧ IteratedDifference₂ l (lec c d) = lec (fun t => a + b * c t) d := by
    clear e
    induction l with
    | nil => exact ⟨0, 1, by simp [IteratedDifference₂]⟩
    | cons u l i =>
      obtain ⟨a, b, -, s, e⟩ := i fun y a => m y (by simp [a])
      obtain ⟨u1, u2⟩ := k u (m u (by simp))
      refine ⟨b * c ⟨u, u1⟩, b * (Ψ ⟨u, u1⟩ - 1), by rw [List.length_cons, pow_succ']; exact mul_dvd_mul_left _ (s.mul_right _), mul_dvd_mul s (X_dvd_iff.2 (by simp [h, u2])), (lex_ext _ (fun y => ?_) fun y n => ?_).symm⟩
      · simp only [IteratedDifference₂, e]
        rw [lec, lex_in, show u * y = ↑(⟨u, u1⟩ * y : U) from rfl, lex_in, ← map_sub, c2]
        congr 1; ring
      · simp only [IteratedDifference₂, e]
        rw [lec, lex_out _ n, lex_out _ (mt (mul_mem_cancel_left u1).1 n), sub_zero]
  obtain ⟨a, b, s, t, q⟩ := this
  rw [e, pow_succ'] at s t
  rw [q]
  exact lex_ext _ (fun y => (X_pow_dvd_iff.1 (((mul_dvd_mul_iff_left X_ne_zero).1 s).add ((dvd_of_mul_left_dvd t).mul_right _)) d d.lt_succ_self).symm) fun _ _ => rfl
omit z in
theorem le_ho {x : Q → ℂ_[p]} (hx : IsZeroExtendedHom U x) : IsPolynomialAlongLayer x := by
  have := cocycle_coeff_polynomial o cr (ψ := 1) (IsLocallyConstant.const 1) (Ψ := 1) (by simp) (c := fun t => C (x t))
    (Submodule.subset_span ⟨MvPowerSeries.WithPiTopology.continuous_C.comp (hx.1.comp continuous_subtype_val), fun u v => by simp [hx.2.2]⟩) 0
  rwa [lec, lex_ext (f := x) _ (by simp) hx.2.1] at this
theorem le_t1 (h : ∀ t, constantCoeff (Ψ t) = ψ t) {c} (m : c ∈ ContinuousTwistedCocycles Ψ) {k} (g : leG p k) (y) :
    Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (lex c ((k ^ p ^ n) y) - lex c y)) atTop (𝓝 (mk fun d => lg k (lec c d) y)) :=
  powerSeries_tendsto_of_tendsto_coeff fun d => by simpa [lec_eq_coeff_lex] using (g _ (cocycle_coeff_polynomial o cr z h m d)).2 y
omit o cr z [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem le_sum (θ : MulAut Q →₀ ℂ_[p]) (c : U → ℂ_[p]⟦X⟧) (y) : leL θ c y = ∑ k ∈ θ.support, θ k • mk fun d => lg k (lec c d) y :=
  PowerSeries.ext fun d => by simp [leL, lw, Finsupp.sum, Finset.sum_apply]
variable {θ : MulAut Q →₀ ℂ_[p]} (g : ∀ k ∈ θ.support, leG p k)
include g
theorem le_out (h : ∀ t, constantCoeff (Ψ t) = ψ t) {c} (m : c ∈ ContinuousTwistedCocycles Ψ) : Continuous (leL θ c) ∧ ∀ d, lec (U := U) (fun t => leL θ c t) d = lw θ (lec c d) := by
  obtain ⟨N, n, q⟩ := le_ker o cr z
  refine ⟨continuous_iff_continuousAt.2 fun y => powerSeries_tendsto_of_tendsto_coeff fun d => ?_, fun d => lex_ext _ (by simp [leL]) fun y s => ?_⟩
  · simp only [leL, coeff_mk, lw, Finsupp.sum, Finset.sum_apply]
    exact (continuous_finsetSum _ fun k s => (g k s _ (cocycle_coeff_polynomial o cr z h m d)).1.const_smul (θ k)).continuousAt
  · simp only [lw, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k t => smul_eq_zero_of_right (θ k) (tendsto_nhds_unique ((g k t _ (cocycle_coeff_polynomial o cr z h m d)).2 y) (tendsto_const_nhds.congr' ?_))
    filter_upwards [le_nr (g k t) n y] with i e
    rw [lec, lex_out _ s, lex_out _ fun a => s (by simpa using (mul_mem_cancel_left a).1 (q _ e).1), sub_self, mul_zero]
theorem leafAction_smul_add (h : ∀ t, constantCoeff (Ψ t) = ψ t) {c c'} (m : c ∈ ContinuousTwistedCocycles Ψ) (m' : c' ∈ ContinuousTwistedCocycles Ψ) (r : ℂ_[p]⟦X⟧) (y) : leL θ (r • c + c') y = r * leL θ c y + leL θ c' y := by
  simp only [le_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mul_smul_comm, ← smul_add]
  refine Finset.sum_congr rfl fun k t => congrArg _ (tendsto_nhds_unique (le_t1 o cr z h (add_mem (Submodule.smul_mem _ r m) m') (g k t) y)
    ((((le_t1 o cr z h m (g k t) y).const_mul r).add (le_t1 o cr z h m' (g k t) y)).congr fun n => ?_))
  rw [lex_ext (r • c + c') (f := r • lex c + lex c') (by simp [lex_in]) (by simp +contextual [lex_out])]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul]
  ring
variable {x : Q → ℂ_[p]} (hx : IsZeroExtendedHom U x) (h : ∀ t, Ψ t = ψ t • rescale (x t) (exp ℂ_[p]))
include h
omit g o cr z [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem le_c0 (t) : constantCoeff (Ψ t) = ψ t := by simp [h, ← coeff_zero_eq_constantCoeff_apply]
include hx
theorem le_lb {c} (m : c ∈ ContinuousTwistedCocycles Ψ) (u v : U) : leL θ c (u * v) = leL θ c u + Ψ u * leL θ c v + lw θ x u • (X * Ψ u * c v) := by
  obtain ⟨N, n, q⟩ := le_ker o cr z
  simp only [le_sum, lw, Finsupp.sum, Finset.sum_apply, Finset.sum_smul, Pi.smul_apply, smul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib, mul_smul_comm, ← smul_add]
  refine Finset.sum_congr rfl fun k t => congrArg _ ?_
  have a := le_t1 o cr z (le_c0 h) m (g k t)
  have b := (g k t x (le_ho o cr hx)).2 u
  have e : Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (rescale (x ((k ^ p ^ n) u) - x u) (exp ℂ_[p]) - 1)) atTop (𝓝 (lg k x u • X)) := powerSeries_tendsto_of_tendsto_coeff fun d => by
    rcases d with _ | d
    · simp [-coeff_zero_eq_constantCoeff]
    · convert (b.mul ((le_lim (p := p) (A := ℂ_[p]) b).pow d)).mul_const (coeff (d + 1) (exp ℂ_[p])) using 2
      · simp only [map_smul, map_sub, coeff_rescale, coeff_one, d.succ_ne_zero, if_false, smul_eq_mul]; ring
      · cases d <;> simp [coeff_X]
  have := ((a u).add ((a v).const_mul (Ψ u))).add ((e.mul_const (Ψ u)).mul ((le_lim (a v)).add_const (c v)))
  rw [zero_add, smul_mul_assoc, smul_mul_assoc] at this
  refine tendsto_nhds_unique (a _) (this.congr' ?_)
  filter_upwards [le_nr (g k t) n u, le_nr (g k t) n v] with i e1 e2
  obtain ⟨w, w1, w2⟩ : ∃ w : U, ψ w = 1 ∧ (k ^ p ^ i) u = ↑(w * u) := ⟨_, (q _ e1).2, by simp⟩
  obtain ⟨w', w3⟩ : ∃ w : U, (k ^ p ^ i) v = w := ⟨⟨_, (mul_mem_cancel_right (inv_mem v.2)).1 (q _ e2).1⟩, rfl⟩
  have := h w
  rw [w1, one_smul] at this
  rw [map_mul, w2, w3, ← Subgroup.coe_mul, ← Subgroup.coe_mul, show x ↑(w * u) - x u = x w from sub_eq_of_eq_add (hx.2.2 _ w.2 _ u.2), ← this]
  simp only [lex_in, (continuous_and_cocycle_of_mem_Zc₂ m).2, map_mul, smul_eq_C_mul]
  ring
theorem le_op (e : lw θ x = 0) : ∃ E : Module.End ℂ_[p]⟦X⟧ (ContinuousTwistedCocycles Ψ), ∀ c d, lec (E c).1 d = lw θ (lec c.1 d) := by
  have l := fun c c' : ContinuousTwistedCocycles Ψ => leafAction_smul_add o cr z g (le_c0 h) c.2 c'.2
  have l0 y : leL θ (0 : U → _) y = 0 := by simpa using l 0 0 1 y
  exact ⟨⟨⟨fun c => ⟨fun t => leL θ c.1 t, Submodule.subset_span ⟨(le_out o cr z g (le_c0 h) c.2).1.comp continuous_subtype_val, fun u v => by simpa [e] using le_lb o cr z g hx h c.2 u v⟩⟩,
    fun a b => Subtype.ext (funext fun y => by simpa using l a b 1 y)⟩, fun r a => Subtype.ext (funext fun y => by simpa [l0] using l a 0 r y)⟩, fun c => (le_out o cr z g (le_c0 h) c.2).2⟩
end ProPGrothendieck.VirtuallySolubleAction
