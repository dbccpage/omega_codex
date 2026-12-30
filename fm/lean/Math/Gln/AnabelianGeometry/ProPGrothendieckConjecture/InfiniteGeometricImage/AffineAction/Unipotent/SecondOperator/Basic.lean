import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
attribute [local instance 2000] tR
def Kf {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (K : Subgroup (MulAut Q)) (θ d : MulAut Q →₀ ℂ_[p]) (α β : ℂ_[p]) (U : Subgroup Q) (x : Q → ℂ_[p]) (a : Q → Polynomial ℂ_[p]) : Prop := (∀ k ∈ K, ∀ y, k y ∈ U ↔ y ∈ U) ∧
  (∀ k ∈ θ.support ∪ d.support, ∃ n > 0, k ^ n ∈ Subgroup.normalizer (K : Set (MulAut Q))) ∧ (∃ N, ∀ t ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → t y = 1) → PlaneCocycles (PlaneCharacter x a t) ≤ WordKilledCocycles K (PlaneCharacter x a t) N) ∧ ∀ n φ, IsPolynomialAlongLayer φ → φ ∈ Fn p K (n + 1) → ad θ d α β 1 φ ∈ Fn p K n
def ForallSecondOperatorData (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Subgroup (MulAut Q)) (_ _ : MulAut Q →₀ ℂ_[p]) (_ _ : ℂ_[p]) (_ : Subgroup Q), (Q → ℂ_[p]) → (Q → Polynomial ℂ_[p]) → Prop) : Prop :=
  P.ForallWeightPlanes fun p _ Q _ _ _ θ d α β U x a => ∀ K, Kf K θ d α β U x a → T p Q K θ d α β U x a
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {K G : Subgroup (MulAut Q)} (le : ∀ k ∈ K, ∀ y, k y ∈ U ↔ y ∈ U)
include le
theorem exists_relations_Fk (n : ℕ) : ∃ T : Set (U →₀ ℤ), ∀ (E c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧), c ∈ WordKilledCocycles K E n ↔ c ∈ PlaneCocycles E ∧ ∀ ν : T, Finsupp.linearCombination ℤ c ν = 0 := by
  choose ν hν using fun l : List (U → U) => show ∀ y, ∃ ν : U →₀ ℤ, ∀ c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧, l.foldr (fun k b => b ∘ k - b) c y = Finsupp.linearCombination ℤ c ν from l.rec (fun y => ⟨.single y 1, by simp⟩)
    fun k l ih y => (ih (k y)).elim fun a u => (ih y).elim fun b v => ⟨a - b, fun c => by rw [map_sub, ← u, ← v]; rfl⟩
  have h := le
  exact ⟨{w | ∃ l y, l.length = n ∧ (∀ k' ∈ l, ∃ k ∈ K, ∀ y : U, (k' y : Q) = k y) ∧ ν l y = w}, fun E c => (mem_Fk_iff h).trans (and_congr_right' ((words_kill_iff_extendByZero_mem h n).symm.trans
    ⟨fun o ⟨_, l, y, a, b, e⟩ => e ▸ (hν l y c).symm.trans (congrFun (o l a b) y), fun o l a b => funext fun y => (hν l y c).trans (o ⟨_, l, y, a, b, rfl⟩)⟩))⟩
theorem exists_basis_relations_Fk [IsTopologicalGroup Q] (H : AdK p G) (pw : ∀ k ∈ G, ∀ (φ : Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (k ^ m) φ = (m : ℂ_[p]) • lg k φ) (o : IsOpen (U : Set Q)) {θ d : MulAut Q →₀ ℂ_[p]} (m : ∀ k ∈ θ.support ∪ d.support, k ∈ G)
    (nm : ∀ k ∈ θ.support ∪ d.support, ∃ n > 0, k ^ n ∈ Subgroup.normalizer (K : Set (MulAut Q))) {α β E r μ B} {b : Fin r → U → PolynomialPowerSeries ℂ_[p]⟦X⟧} (q : ∀ c ∈ PlaneCocycles E, ∀ i n j, IsPolynomialAlongLayer (xt i n j c)) (s : Ba θ d α β E b μ B) {n} {T : Set (U →₀ ℤ)}
    (hT : ∀ E c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧, c ∈ WordKilledCocycles K E n ↔ c ∈ PlaneCocycles E ∧ ∀ ν : T, Finsupp.linearCombination ℤ c ν = 0) : IsSaturatedStable α β μ ((WordKilledCocycles K E n).comap (Fintype.linearCombination _ b)) ∧
      ∀ x, x ∈ (WordKilledCocycles K E n).comap (Fintype.linearCombination _ b) ↔ ∀ ν : T, (fun i => Finsupp.linearCombination ℤ (b i) ν) ⬝ᵥ x = 0 := by
  have z : ∀ x, Fintype.linearCombination _ b x ∈ PlaneCocycles E := fun x => ((Fintype.range_linearCombination _ b).trans s.2.1).le ⟨x, rfl⟩
  have e := fun x => (hT E _).trans ((and_iff_right (z x)).trans (forall_congr' fun ν => by rw [l2_l]))
  have h := le
  refine ⟨fun x => ⟨fun f f0 a => (e x).2 fun ν => by simpa [f0] using (e _).1 a ν, fun a => (mem_Fk_iff h).2 ⟨z _, fun i' n' j => ?_⟩⟩, e⟩
  replace a := ((mem_Fk_iff h).1 a).2
  obtain ⟨u, v⟩ := (ax_ad_eq_de H o m q s _ rfl).1 x i' n' j
  rw [map_sub, (xt_D0_and_xt_aw ..).1, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'] at v
  refine v ▸ sub_mem (add_mem (Submodule.smul_mem _ _ (a ..)) (Submodule.smul_mem _ _ (a ..))) (sum_mem fun k w => Submodule.smul_mem _ _ ?_)
  have g := m k (Finset.mem_union_left _ w)
  obtain ⟨l, l0, w⟩ := nm k (Finset.mem_union_left _ w)
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 l0.ne')).1 (pw k g _ l u ▸ log_mem_of_isClosed H (pow_mem g l) u (isClosed_differenceFiltration n) fun t => sub_mem (normality_property (pow_mem w t) (a ..)) (a ..))
end
theorem mem_iff_relations_mulVec_eq_zero {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {U : Subgroup Q} {K G : Subgroup (MulAut Q)} (le : ∀ k ∈ K, ∀ y, k y ∈ U ↔ y ∈ U) (H : AdK p G) (pw : ∀ k ∈ G, ∀ (φ : Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (k ^ m) φ = (m : ℂ_[p]) • lg k φ)
    (op : IsOpen (U : Set Q)) {θ d : MulAut Q →₀ ℂ_[p]} (hs : ∀ k ∈ θ.support ∪ d.support, k ∈ G) (nm : ∀ k ∈ θ.support ∪ d.support, ∃ n > 0, k ^ n ∈ Subgroup.normalizer (K : Set (MulAut Q))) {α β : ℂ_[p]} (n0 : α ≠ 0) {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]} (hx : IsZeroExtendedHom U x)
    (ha : ∀ n, IsZeroExtendedHom U fun y => (a y).coeff n) {D} (hD : ∀ y, (a y).natDegree ≤ D) {h} {z : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h} (u : IsUniversalCharacterBasis z χ) {i} (x0 : ∀ t : U →* ℂ_[p], t (z i) • rescale (x (z i)) (exp ℂ_[p]) - 1 ≠ 0) {c : Fin h ⊕ Fin h → U → SurfacePowerSeriesRing p h}
    (c2 : ∀ (ev : SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧) E, Continuous ev → (∀ y, ev (χ y) = E y) → (∀ e, ev ∘ c e ∈ PlaneCocycles E) ∧ ∀ b ∈ PlaneCocycles E, ∑ e, b (z e) • ev ∘ c e = (E (z i) - 1) • b) {T : ℕ → Set (U →₀ ℤ)}
    (hT : ∀ n (E c : U → PolynomialPowerSeries ℂ_[p]⟦X⟧), c ∈ WordKilledCocycles K E n ↔ c ∈ PlaneCocycles E ∧ ∀ ν : T n, Finsupp.linearCombination ℤ c ν = 0) {t} (ht : t ∈ FiniteOrderCharacters₂ p U) {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (j : ℂ_[p]⟦X⟧ →ₐ[ℂ_[p]] Ω) (ji : Function.Injective j) {r μ B} {b : Fin r → U → PolynomialPowerSeries ℂ_[p]⟦X⟧}
    (s : Ba θ d α β (PlaneCharacter x a t) b μ B) : ∃ (ev : SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧) (M : Matrix (Fin r) (Fin h ⊕ Fin h) (PolynomialPowerSeries Ω)) (N : Matrix (Fin h ⊕ Fin h) (Fin r) (PolynomialPowerSeries Ω)) (f f' : _ → U → PolynomialPowerSeries ℂ_[p]⟦X⟧),
      Continuous ev ∧ (∀ y, ev (χ y) = PlaneCharacter x a t y) ∧ M * N = 1 ∧ (∀ v : Matrix (Fin r) (Fin h ⊕ Fin h) (PolynomialPowerSeries Ω), (of fun y a => mp j.toRingHom (b a y)) * v = 0 → v = 0) ∧ (of fun y a => mp j.toRingHom (b a y)) * M = (of fun y e => mp j.toRingHom (ev (c e y))) ∧
      (∀ e, ActsOnCoefficients (lw θ) (ev ∘ c e) (f e) ∧ ActsOnCoefficients (lw d) (ev ∘ c e) (f' e)) ∧ (of fun y a => mp j.toRingHom (b a y)) * (of (fun a e => X * (WeightedDerivative (algebraMap _ Ω β) (M a e) + algebraMap _ Ω (μ a) • M a e)) - j (C α * X) • B.map (mp j.toRingHom) * M) =
        (of fun y e => X * (WeightedDerivative (algebraMap _ Ω β) (mp j.toRingHom (ev (c e y))) - mp j.toRingHom (f e y)) + j (C α * X) • mp j.toRingHom (f' e y)) ∧
      ∀ n v, v ∈ Submodule.span (PolynomialPowerSeries Ω) ((mp j.toRingHom ∘ ·) '' ((WordKilledCocycles K (PlaneCharacter x a t) n).comap (Fintype.linearCombination _ b) : Set _)) ↔ ∀ ν : T n, Finsupp.linearCombination ℤ ((of fun y a => mp j.toRingHom (b a y)) *ᵥ v) ν = 0 := by
  obtain ⟨ev, e1, e2, -⟩ := ev_ex hx ha ht hD u
  obtain ⟨M, m1, m2⟩ := l2_b s.1 s.2.1 (c2 ev _ e2 e1).1 (c2 ev _ e2 e1).2
  have pq := fun c => coeff_planeCocycle_polynomial (x := x) (a := a) (c := c) ht op fun O o => (H.2 O o).1
  obtain ⟨a1, a2⟩ := ax_ad_eq_de H op hs pq s _ rfl
  obtain ⟨δ, hδ⟩ : IsUnit (mp j.toRingHom (PlaneCharacter x a t (z i) - 1)) := isUnit_iff_constantCoeff.2 (by
    rw [← coeff_zero_eq_constantCoeff_apply, mp, coeff_map, coeff_zero_eq_constantCoeff_apply, l2_c, Polynomial.coe_mapRingHom, Polynomial.map_C]; exact ((map_ne_zero_iff j ji).2 (x0 t)).isUnit.map _)
  replace m2 : M.map (mp j.toRingHom) * (δ⁻¹.1 • of fun e a => mp j.toRingHom (b a (z e))) = 1 := by
    rw [Matrix.mul_smul, show (of fun e a => mp j.toRingHom (b a (z e))) = (of fun e a => b a (z e)).map (mp j.toRingHom) from rfl, ← Matrix.map_mul, m2, smul_one_eq_diagonal, diagonal_map (map_zero _), ← smul_one_eq_diagonal, ← hδ, smul_smul, Units.inv_mul, one_smul]
  have lm : ∀ v y, mp j.toRingHom (Fintype.linearCombination _ b v y) = ∑ a, mp j.toRingHom (b a y) * mp j.toRingHom (v a) := fun v y => by simp [Fintype.linearCombination_apply, mul_comm]
  refine ⟨ev, _, _, fun e => a0 α β ∘ Fintype.linearCombination _ b (Mᵀ e) - Fintype.linearCombination _ b fun a => D0 α β (Mᵀ e a) + μ a • Mᵀ e a, fun e => (if 0 = 0 then aw ∘ Fintype.linearCombination _ b (Mᵀ e) else 0) - (-1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) ^ 0 • Fintype.linearCombination _ b (de α β μ B 0 (Mᵀ e)), e2, e1, m2, fun v o => ?_, Matrix.ext fun y e => (lm _ y).symm.trans (congrArg (mp j.toRingHom <| · y) (m1 e)), fun e => ⟨(congrArg (ActsOnCoefficients _ · _) (m1 e)).mp (a1 (Mᵀ e)).ac, (congrArg (ActsOnCoefficients _ · _) (m1 e)).mp (a2 0 (Mᵀ e)).ac⟩, Matrix.ext fun y e => ?_, fun n v => ?_⟩
  · rw [← Matrix.one_mul v, ← m2, Matrix.mul_assoc, Matrix.smul_mul, show (of fun e a => mp j.toRingHom (b a (z e))) * v = 0 from Matrix.ext fun e => congrFun (congrFun o (z e)), smul_zero, Matrix.mul_zero]
  · simp only [mul_apply, of_apply, Matrix.sub_apply, Matrix.smul_apply, map_apply]
    refine (l2_r j α β μ B (b · y) (M · e) (ev (c e y))).trans ?_
    simp only [m1, Pi.sub_apply, Function.comp_apply, if_true, pow_zero, one_smul, a0_eq_D0, aw_eq_X_mul_dw]
    simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  obtain ⟨d1, d2⟩ := exists_basis_relations_Fk le H pw op hs nm pq s (hT n)
  refine (mem_span_image_iff_dotProduct_eq_zero n0 d1 _ d2 _ (l2_i ji) (by rw [mp_c]; exact (((map_ne_zero_iff j ji).2 X_ne_zero).isUnit.map Polynomial.C).map C) v).trans (forall_congr' fun ν => Eq.congr_left (.symm ((congrArg (Finsupp.linearCombination ℤ · _) (funext fun y => ?_)).trans ((l2_l (fun a y => mp j.toRingHom (b a y)) ν v).trans (congrArg (· ⬝ᵥ v) (funext fun a => ?_))))))
  · simp [Fintype.linearCombination_apply, mulVec, dotProduct, mul_comm]
  · exact (Finsupp.apply_linearCombination ℤ (mp j.toRingHom).toAddMonoidHom.toIntLinearMap _ _).symm
theorem map_mulVecLin_eq_span_Fk_mul : ForallSecondOperatorData fun p _ _ _ _ K θ d α β U x a => ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ s ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → s y = 1) → ∀ r (b b' : Fin r → _) μ μ' B B', Ba θ d α β (PlaneCharacter x a t) b μ B → Ba θ d α β (PlaneCharacter x a (t * s)) b' μ' B' →
  ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ_[p] Ω) (j j' : ℂ_[p]⟦X⟧ →ₐ[ℂ_[p]] Ω) (u : _), j X ≠ 0 ∧ j' X = j X ∧ IntertwinesResidues β μ μ' (j (C α * X) • B.map (mp j.toRingHom)) (j (C α * X) • B'.map (mp j'.toRingHom)) u ∧ ∀ n,
    (Submodule.span (PolynomialPowerSeries Ω) ((mp j.toRingHom ∘ ·) '' ((WordKilledCocycles K (PlaneCharacter x a t) n).comap (Fintype.linearCombination _ b) : Set _))).map u.mulVecLin = Submodule.span _ ((mp j'.toRingHom ∘ ·) '' ((WordKilledCocycles K (PlaneCharacter x a (t * s)) n).comap (Fintype.linearCombination _ b') : Set _)) := by
  have hl := nodalCurveReduction_holds₇
  rintro p _ Q _ _ _ _ _ _ g a' b' G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 θ d U hs op α β x a a0 ⟨hx, x0, -, -, ⟨D, hD⟩, ha⟩ K ⟨le, nm, -⟩ t ht s cs o r b₁ b₂ μ₁ μ₂ B₁ B₂ s₁ s₂
  replace ha := fun m => (ha m _ rfl).1
  have H := ad_k hl p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a' b' G₀ h1 h2 h3 h4 h5 U op
  obtain ⟨Ω, _, _, j₁, j₂, i₁, i₂, w, k⟩ := exists_common_field_on_leaf h2 h3 u hx ht cs o
  obtain ⟨k1, k2⟩ := k a D ha hD
  obtain ⟨i, x0⟩ := l2_x (ub_of_uv h2 u) hx x0
  obtain ⟨c, c1, c2⟩ := l2_u h1 h2 u i
  have x1 := (map_ne_zero_iff j₁ i₁).2 X_ne_zero
  choose T hT using exists_relations_Fk (p := p) le
  have pw := log_pow_eq_smul hl p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7
  obtain ⟨ev, M, N, f, f', e2, e1, m1, m2, m3, m4, m5, m6⟩ := mem_iff_relations_mulVec_eq_zero le H pw op hs nm a0 hx ha hD (ub_of_uv h2 u) x0 c2 hT ht j₁ i₁ s₁
  obtain ⟨ev', M', N', l, l', n2, n1, p1, p2, p3, p4, p5, p6⟩ := mem_iff_relations_mulVec_eq_zero le H pw op hs nm a0 hx ha hD (ub_of_uv h2 u) x0 c2 hT (t := t * s) (IsLocallyConstant.mul ht cs) j₂ i₂ s₂
  rw [show j₂ (C α * X) = j₁ (C α * X) by rw [map_mul, map_mul, w]; exact congrArg (· * _) ((j₂.commutes α).trans (j₁.commutes α).symm)] at p5
  replace k2 := fun e => k2 ev ev' e2 n2 e1 n1 _ (c1 e)
  have sm : ∀ k ∈ θ.support ∪ d.support, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k := fun k q => (hs k q).elim fun g e => e ▸ h7 g
  have q1 : ∀ e y, mp j₁.toRingHom (ev (c e y)) = mp j₂.toRingHom (ev' (c e y)) := fun e => congrFun (k2 e).1
  have q2 : ∀ e y, mp j₁.toRingHom (f e y) = mp j₂.toRingHom (l e y) := fun e => congrFun ((k2 e).2 θ (fun k q => sm k (Finset.mem_union_left _ q)) _ _ (m4 e).1 (p4 e).1)
  have q3 : ∀ e y, mp j₁.toRingHom (f' e y) = mp j₂.toRingHom (l' e y) := fun e => congrFun ((k2 e).2 d (fun k q => sm k (Finset.mem_union_right _ q)) _ _ (m4 e).2 (p4 e).2)
  simp only [q1, q2, q3] at m3 m5
  obtain ⟨v, e, iw⟩ := l2_e β m1 p1 p2 (m3.trans p3.symm) (m5.trans p5.symm)
  exact ⟨Ω, _, _, j₁, j₂, v, x1, w, iw, fun n => Submodule.ext ((mulVec_surjective_iff_isUnit.2 iw.1).forall.2 fun y => by
    rw [p6, mulVec_mulVec, ← e, ← m6]
    exact ⟨fun ⟨_, m, o⟩ => mulVec_injective_of_isUnit iw.1 o ▸ m, fun m => ⟨_, m, rfl⟩⟩)⟩
set_option maxHeartbeats 400000 in
theorem exists_character_Go : ForallSecondOperatorData fun p _ _ _ _ K _ _ _ _ U x a => ∀ h (z : _ → U) (χ : _ →* SurfacePowerSeriesRing p h), IsUniversalSurfaceCharacter z χ → ∃ ev : (U →* ℂ_[p]) → SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧, (∀ t ∈ FiniteOrderCharacters₂ p U, (∀ y, ev t (χ y) = PlaneCharacter x a t y) ∧ Continuous (ev t)) ∧ ∀ F, constantCoeff (ev 1 F) ≠ 0 →
    ∃ t ∈ FiniteOrderCharacters₂ p U, t ≠ 1 ∧ (∀ y : U, x y = 0 → t y = 1) ∧ gK (ev t F) ≠ 0 ∧ (∀ f m, coeff m (ev 1 f) = 0 → coeff m (ev t f) = 0) ∧ WordFlagComplemented K (PlaneCharacter x a t) := by
  have hl := nodalCurveReduction_holds₇
  have ba := ba_holds₂
  intro p _ Q _ _ _ _ _ _ g a' b' G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 θ d U hs op α β x a a0 pn K ⟨le, nm, ⟨N, kn⟩, _⟩ h z χ u
  obtain ⟨r, ba⟩ := ba p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7 θ d U hs op α β x a a0 pn
  obtain ⟨hx, x0, -, -, ⟨D, hD⟩, ha⟩ := pn
  replace ha := fun m => (ha m _ rfl).1
  have H := ad_k hl p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7
  obtain ⟨i, x0⟩ := l2_x (ub_of_uv h2 u) hx x0
  obtain ⟨c, c1, c2⟩ := l2_u h1 h2 u i
  choose T hT using exists_relations_Fk (p := p) le
  have o1 : (1 : U →* ℂ_[p]) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
  have : Nonempty (SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧) := (ev_ex hx ha o1 hD (ub_of_uv h2 u)).nonempty
  choose! ev e1 e2 e3 using fun t (ht : t ∈ FiniteOrderCharacters₂ p U) => ev_ex hx ha ht hD (ub_of_uv h2 u)
  refine ⟨ev, fun t m => ⟨e1 t m, e2 t m⟩, fun F₀ F0 => ?_⟩
  have d0 : ∀ t, constantCoeff (PlaneCharacter x a t (z i) - 1) ≠ 0 := fun t => l2_c t (z i) ▸ Polynomial.C_ne_zero.2 (x0 t)
  have ed : ∀ t ∈ FiniteOrderCharacters₂ p U, ev t (χ (z i) - 1) = PlaneCharacter x a t (z i) - 1 := fun t m => by rw [map_sub, map_one, e1 t m]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ∀ n ρ, (Fin ρ → T n) × (Fin ρ → Fin h ⊕ Fin h) → SurfacePowerSeriesRing p h, ∀ n ρ w, Δ n ρ w = (of fun a b => Finsupp.linearCombination ℤ (c (w.2 b)) (w.1 a)).det := ⟨_, fun _ _ _ => rfl⟩
  choose s F G f1 f2 f3 using fun n ρ => show ∃ s F G, ev 1 F = X ^ s * G ∧ constantCoeff G ≠ 0 ∧ ((∀ w, ev 1 (Δ n ρ w) = 0) ∨ (∃ w, Δ n ρ w = F) ∧ ∀ w, X ^ s ∣ ev 1 (Δ n ρ w)) by
    by_cases o : ∃ s w, coeff s (ev 1 (Δ n ρ w)) ≠ 0
    · obtain ⟨w, v⟩ := Nat.find_spec o
      have := fun w => X_pow_dvd_iff.2 fun m l => not_not.1 (not_exists.1 (Nat.find_min o l) w)
      exact (this w).elim fun G e => ⟨_, _, G, e, by rwa [e, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff] at v, .inr ⟨⟨w, rfl⟩, this⟩⟩
    exact ⟨0, 1, 1, by simp, by simp, .inl fun w => PowerSeries.ext fun m => not_not.1 fun v => o ⟨m, w, v⟩⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset (ℕ × ℕ), ∀ n ≤ N, ∀ ρ ≤ 2 * h, (n, ρ) ∈ A := ⟨Finset.Iic (N, 2 * h), fun n a ρ b => Finset.mem_Iic.2 ⟨a, b⟩⟩
  have pr : ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ G : ℕ → ℕ → _, (∀ n ρ, ev t (F n ρ) = X ^ s n ρ * G n ρ) → coeff (∑ y ∈ A, s y.1 y.2) (ev t ((∏ y ∈ A, F y.1 y.2) * ((χ (z i) - 1) * F₀))) = constantCoeff ((∏ y ∈ A, G y.1 y.2) * ((PlaneCharacter x a t (z i) - 1) * ev t F₀)) := fun t m G o => by
    simp only [map_mul (ev t), map_prod (ev t), o, ed t m, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc, coeff_X_pow_mul', le_refl, if_true, Nat.sub_self, coeff_zero_eq_constantCoeff]
  obtain ⟨t, ht, t1, n, t2⟩ : ∃ t ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → t y = 1) ∧ ∃ n, cf 0 n (∑ y ∈ A, s y.1 y.2) (ev t ((∏ y ∈ A, F y.1 y.2) * ((χ (z i) - 1) * F₀))) ≠ 0 := by
    by_contra! o
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun y (_ : y ∈ A) => f2 y.1 y.2) (mul_ne_zero (d0 1) F0) (Eq.trans (by rw [map_mul, map_mul, map_prod]) ((pr 1 o1 G f1).symm.trans (Polynomial.ext fun n => PowerSeries.ext fun l => ?_)))
    exact eval_eq_zero_of_torsion_points_dense (ub_of_uv h2 u) (hx.1.comp continuous_subtype_val) (fun a b => hx.2.2 _ a.2 _ b.2) (φ := fun y => cf 0 n _ (ev 1 (χ y))) ((continuous_cf₂ ..).comp ((e2 1 o1).comp u.2.2.1)) (fun t m v => ⟨(kc 0 n _).toAddMonoidHom.comp (ev t), (continuous_cf₂ ..).comp (e2 t m),
      fun y => show cf _ _ _ (ev t _) = _ by rw [e1 t m, e1 1 o1, cf_Ex_eq, cf_Ex_eq, MonoidHom.one_apply]; ring, o t m v n⟩) l (ev := (kc l n _).toAddMonoidHom.comp (ev 1)) ((continuous_cf₂ ..).comp (e2 1 o1))
      fun y => show cf _ _ _ (ev 1 _) = _ by rw [e1 1 o1, cf_Ex_eq, cf_Ex_eq]; simp; ring
  obtain ⟨Ω, _, _, j, j', -, i', -, k⟩ := exists_common_field_on_leaf h2 h3 u hx o1 ht t1
  obtain ⟨k1, k2⟩ := one_mul t ▸ k a D ha hD
  have tr : ∀ f m, coeff m (ev 1 f) = 0 → coeff m (ev t f) = 0 := fun f m o => by
    have := congrFun (k2 _ _ (e2 1 o1) (e2 t ht) (e1 1 o1) (e1 t ht) _ (Submodule.smul_mem _ f (Submodule.subset_span (show (fun y => χ y - 1) ∈ _ from ⟨u.2.2.1.sub continuous_const, fun y w => by simp only [map_mul]; ring⟩)))).1 (z i)
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, ed 1 o1, ed t ht] at this
    rw [map_sub, show mp j.toRingHom _ = mp j'.toRingHom _ from congrFun k1 _, map_one, ← map_one (mp j'.toRingHom), ← map_sub] at this
    refine (Polynomial.map_eq_zero_iff (f := j'.toRingHom) i').1 ?_
    simpa [mp, o] using congrArg (coeff m) (mul_right_cancel₀ ((map_ne_zero_iff _ (l2_i i')).2 fun e => d0 t (by rw [e, map_zero])) this).symm
  have td : ∀ f m, X ^ m ∣ ev 1 f → X ^ m ∣ ev t f := fun f m o => X_pow_dvd_iff.2 fun l v => tr f l (X_pow_dvd_iff.1 o l v)
  choose G' g1 using fun n ρ => td _ _ ⟨_, f1 n ρ⟩
  replace t2 : gK ((∏ y ∈ A, G' y.1 y.2) * ((PlaneCharacter x a t (z i) - 1) * ev t F₀)) ≠ 0 := fun o => t2 (by rw [cf, pr t ht G' g1, coeff_zero_eq_constantCoeff, ← Polynomial.coeff_map]; exact congrArg (·.coeff n) o)
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, map_mul, mul_ne_zero_iff] at t2
  refine ⟨t, ht, fun o => t2.2.1 ((congrArg _ (l2_c t _)).trans ((Polynomial.map_C _).trans (by rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_smul_rescale_exp]; simp [o]))), t1, t2.2.2, tr, fun n => ?_⟩
  have fz : WordKilledCocycles K (PlaneCharacter x a t) n ≤ PlaneCocycles (PlaneCharacter x a t) := fun c m => ((hT n _ c).1 m).1
  obtain l | l := le_total N n
  · exact ⟨⊥, inf_bot_eq _, (sup_bot_eq _).trans (fz.antisymm fun c m => (mem_Fk_iff le).2 ⟨m, fun _ _ _ => monotone_differenceFiltration l (((mem_Fk_iff le).1 (kn t ht t1 m)).2 ..)⟩)⟩
  obtain ⟨b, μ, B, -, -, sb, -⟩ := ba t ht
  obtain ⟨M, m1, m2⟩ := l2_b sb.1 sb.2.1 (c2 _ _ (e2 t ht) (e1 t ht)).1 (c2 _ _ (e2 t ht) (e1 t ht)).2
  obtain ⟨d1, d2⟩ := exists_basis_relations_Fk le H (log_pow_eq_smul hl p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7) op hs nm (fun c => coeff_planeCocycle_polynomial ht op fun O o => (H.2 O o).1) sb (hT n)
  obtain ⟨S, o⟩ := exists_isCompl_of_minor_order a0 d1 _ d2 Mᵀ (d0 t) (fun y => (range_mulVecLin M).le ⟨_, (mulVec_mulVec y M (of fun e a => b a (z e))).trans (by rw [m2, smul_mulVec, one_mulVec])⟩) (fun ρ w => ev t (Δ n ρ w)) (fun ρ w => by
    rw [hΔ, RingHom.map_det]
    exact congrArg det (Matrix.ext fun a b => (Finsupp.apply_linearCombination ℤ (ev t).toAddMonoidHom.toIntLinearMap _ _).trans ((congrArg (Finsupp.linearCombination ℤ · _) (m1 _).symm).trans (l2_l ..)))) fun ρ v => (f3 n ρ).imp
      (fun o w => PowerSeries.ext fun m => tr _ m (congrArg _ (o w))) fun ⟨⟨w, e⟩, o⟩ => ⟨_, w, _, e ▸ g1 n ρ, t2.1 _ (hA n l ρ (by simpa [two_mul] using v)), fun w => td _ _ (o w)⟩
  have rg := (Fintype.range_linearCombination _ b).trans sb.2.1
  rw [← Submodule.map_comap_eq_self (fz.trans rg.ge)]
  exact ⟨S.map _, by rw [← Submodule.map_inf _ sb.1.fintypeLinearCombination_injective, o.inf_eq_bot, Submodule.map_bot], by rw [← Submodule.map_sup, o.sup_eq_top, Submodule.map_top, rg]⟩
theorem Fg_comap_Fk : ForallSecondOperatorData fun p _ _ _ _ K θ d α β U x a => ∃ N, ∀ t ∈ FiniteOrderCharacters₂ p U, (∀ y : U, x y = 0 → t y = 1) → ∀ r (b : Fin r → _) μ B, Ba θ d α β (PlaneCharacter x a t) b μ B → IsErrorLoweredFlag α β μ B 0 N 0 fun n => (WordKilledCocycles K (PlaneCharacter x a t) n).comap (Fintype.linearCombination _ b) := by
  have hl := nodalCurveReduction_holds₇
  have ev := ev_of hl
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 pp sf i1 i2 E _ _ _ _ κ ct sm θ d U su op α β x A a0' pn K ⟨ku, nm, ⟨N, kn⟩, lo⟩
  have H := ad_k hl p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm
  have pw := log_pow_eq_smul hl p Q g a b G₀ p2 pp sf i1 i2 E κ ct sm
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 pp sf i1 i2 U op
  refine ⟨N, fun t ht t1 r b μ B ba => ?_⟩
  have ij := ba.1.fintypeLinearCombination_injective
  obtain ⟨-, -, e4, -⟩ := ev p Q g a _ G₀ p2 pp sf i1 i2 E κ ct sm θ d U su op α β x A a0' pn h z χ u t ht _ rfl
  obtain ⟨T, D⟩ := ax_ad_eq_de H op su (fun c o => (e4 c o).2) ba _ rfl
  have zq (x) := ((Fintype.range_linearCombination _ b).trans ba.2.1).le ⟨x, rfl⟩
  generalize Fintype.linearCombination (PolynomialPowerSeries ℂ_[p]⟦X⟧) b = l at *
  have mm {n v} : v ∈ (WordKilledCocycles K (PlaneCharacter x A t) n).comap l ↔ ∀ i m j, xt i m j (l v) ∈ Fn p K n := (mem_Fk_iff ku).trans (and_iff_right (zq v))
  have st {n φ} {f : _ →₀ ℂ_[p]} (s : ∀ k ∈ f.support, k ∈ θ.support ∪ d.support) (q : IsPolynomialAlongLayer φ) (o : φ ∈ Fn p K n) : lw f φ ∈ Fn p K n := sum_mem fun k v => Submodule.smul_mem _ _ (by
    obtain ⟨N, n0, w⟩ := nm k (s k v)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 n0.ne' : (N : ℂ_[p]) ≠ 0), ← pw k (su k (s k v)) φ N q]
    exact log_mem_of_isClosed H (pow_mem (su k (s k v)) N) q (isClosed_differenceFiltration n) fun j => sub_mem (normality_property (pow_mem w j) o) o)
  refine ⟨bot_unique fun v o => ij ((map_zero l).symm ▸ funext fun w => polynomialPowerSeries_coeff_ext fun i m j => (extendByZero_apply_coe₂ ..).symm.trans ((congrFun (mm.1 o i m j) w).trans polynomialPowerSeries_coeff_zero.symm)), top_unique fun v _ => kn t ht t1 (zq v),
    fun _ _ o v w => mm.2 fun i m j => monotone_differenceFiltration o (mm.1 w i m j), fun _ => .inl rfl, fun n => ⟨fun v => ⟨fun f f0 o => mm.2 ((words_kill_iff_extendByZero_mem ku n).1 fun w w1 w2 => ?_), fun o => mm.2 fun i m j => ?_⟩, fun v o => mm.2 fun i m j => ?_,
    fun _ _ _ _ => by simp, fun v o => mm.2 fun i m j => by simpa [← (D 1 v i m j).2] using lo n _ (D 1 v i m j).1 (mm.1 o i m j)⟩⟩
  · have := (words_kill_iff_extendByZero_mem ku n).2 (mm.1 o) w w1 w2
    rwa [map_smul, List.foldr_hom (f • ·) (g₁ := fun k b => b ∘ k - b) fun k b => (smul_sub f (b ∘ k) b).symm, smul_eq_zero_iff_right f0] at this
  · have := sub_mem ((xt_D0_and_xt_aw (α := α) (β := β) (c := l v) i m j).1.symm ▸ add_mem (Submodule.smul_mem _ _ (mm.1 o ..)) (Submodule.smul_mem _ _ (mm.1 o ..))) ((T v i m j).2 ▸ st (fun k s => Finset.mem_union_left _ s) (T v i m j).1 (mm.1 o i m j))
    rwa [map_sub, sub_sub_cancel] at this
  · have := sub_mem (xt_aw_comp_mem (S := fun _ => Fn p K n) (i := i) (m := m) (j := j) fun _ _ => mm.1 o ..) ((D 0 v i m j).2 ▸ show ad θ d α β 0 _ ∈ _ from st (fun k s => Finset.mem_union_right _ s) (T v i m j).1 (mm.1 o i m j))
    simpa using this
end ProPGrothendieck.SO.A.U
