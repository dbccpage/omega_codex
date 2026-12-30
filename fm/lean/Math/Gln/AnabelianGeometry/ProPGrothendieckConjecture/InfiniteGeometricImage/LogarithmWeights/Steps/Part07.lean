import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.IntegralCombinations

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
attribute [local instance 2000] tR
section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (j : k⟦X⟧ →ₐ[k] Ω) (α β : k)
theorem mp_c (f) : mp j.toRingHom (C (.C f)) = C (.C (j f)) := by simp [mp]
theorem mp_s (c : k) (f) : mp j.toRingHom (c • f) = algebraMap _ Ω c • mp j.toRingHom f := by simp [mp, Algebra.smul_def, PowerSeries.algebraMap_apply, ← j.commutes]
theorem mp_d (f) : mp j.toRingHom (D0 α β f) = WeightedDerivative (algebraMap _ Ω β) (mp j.toRingHom f) + j (C α * X) • mp j.toRingHom (dw f) := by
  rw [D0, map_add, map_mul, mp_c, Algebra.smul_def]
  exact congrArg₂ (· + ·) (PowerSeries.ext fun l => by simp [mp, WeightedDerivative, Polynomial.derivative_map, ← j.commutes]) (by rw [PowerSeries.algebraMap_apply]; rfl)
theorem l2_r {r : ℕ} (μ : Fin r → k) (B) (b x : Fin r → PolynomialPowerSeries k⟦X⟧) (f) : ∑ a, mp j.toRingHom (b a) * (X * (WeightedDerivative (algebraMap _ Ω β) (mp j.toRingHom (x a)) + algebraMap _ Ω (μ a) • mp j.toRingHom (x a)) - ∑ c, j (C α * X) • mp j.toRingHom (B a c) * mp j.toRingHom (x c)) =
    X * (WeightedDerivative (algebraMap _ Ω β) (mp j.toRingHom f) - mp j.toRingHom (D0 α β f - ∑ a, (D0 α β (x a) + μ a • x a) * b a)) + j (C α * X) • mp j.toRingHom (X * dw f - ∑ a, de α β μ B 0 x a * b a) := by
  simp only [map_sub, map_sum, map_mul (mp _), map_add (mp _), mp_d, mp_s, de, Function.iterate_zero, id, if_true, Pi.add_apply, mulVec, dotProduct, show mp j.toRingHom X = X from map_X _, smul_mul_assoc, ← Finset.smul_sum]
  generalize j (C α * X) = w
  rw [smul_sub, Finset.smul_sum, sub_sub_eq_add_sub, add_sub_add_left_eq_sub, mul_sub, mul_smul_comm, sub_add_sub_cancel, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by simp only [Algebra.smul_def]; ring
theorem l2_e {U I : Type} [Fintype I] {r : ℕ} {μ₁ μ₂ : Fin r → k} {A A' : Matrix U (Fin r) (PolynomialPowerSeries Ω)} {M M' : Matrix (Fin r) I (PolynomialPowerSeries Ω)} {N N' : Matrix I (Fin r) (PolynomialPowerSeries Ω)} {n₁ n₂ : Matrix (Fin r) (Fin r) (PolynomialPowerSeries Ω)} (m1 : M * N = 1) (p1 : M' * N' = 1) (p2 : ∀ v : Matrix (Fin r) I (PolynomialPowerSeries Ω), A' * v = 0 → v = 0)
    (m3 : A * M = A' * M') (m5 : A * (of (fun a e => X * (WeightedDerivative (algebraMap _ Ω β) (M a e) + algebraMap _ Ω (μ₁ a) • M a e)) - n₁ * M) = A' * (of (fun a e => X * (WeightedDerivative (algebraMap _ Ω β) (M' a e) + algebraMap _ Ω (μ₂ a) • M' a e)) - n₂ * M')) :
    ∃ v, A = A' * v ∧ IntertwinesResidues β μ₁ μ₂ n₁ n₂ v := by
  obtain ⟨v, rfl⟩ : ∃ v, A = A' * v := ⟨M' * N, by rw [← Matrix.mul_assoc, ← m3, Matrix.mul_assoc, m1, Matrix.mul_one]⟩
  obtain rfl : M' = v * M := sub_eq_zero.1 (p2 _ (by rw [Matrix.mul_sub, ← m3, Matrix.mul_assoc, sub_self]))
  refine ⟨v, rfl, .of_mul_eq_one _ ((Matrix.mul_assoc _ _ _).symm.trans p1), congrFun₂ (show (of fun a b => X * (WeightedDerivative (algebraMap _ Ω β) (v a b) + algebraMap _ Ω (μ₂ a - μ₁ b) • v a b)) = n₂ * v - v * n₁ from ?_)⟩
  rw [Matrix.mul_assoc, ← sub_eq_zero, ← Matrix.mul_sub] at m5
  rw [← sub_eq_zero, ← Matrix.mul_one (_ - _), ← m1, ← Matrix.mul_assoc]
  refine (congrArg (· * N) (Eq.trans ?_ (neg_eq_zero.2 (p2 _ m5)))).trans (Matrix.zero_mul N)
  have : (of fun a e => X * (WeightedDerivative (algebraMap _ Ω β) ((v * M) a e) + algebraMap _ Ω (μ₂ a) • (v * M) a e)) = (of fun a b => X * (WeightedDerivative (algebraMap _ Ω β) (v a b) + algebraMap _ Ω (μ₂ a - μ₁ b) • v a b)) * M +
      v * of fun a e => X * (WeightedDerivative (algebraMap _ Ω β) (M a e) + algebraMap _ Ω (μ₁ a) • M a e) := Matrix.ext fun a e => by
    simp only [of_apply, mul_apply, Matrix.add_apply, show ∀ f : Fin r → PolynomialPowerSeries Ω, WeightedDerivative (algebraMap _ Ω β) (∑ b, f b) = ∑ b, WeightedDerivative (algebraMap _ Ω β) (f b) from fun f => PowerSeries.ext fun l => by simp [WeightedDerivative, Finset.smul_sum, Finset.sum_add_distrib],
      weightedDerivative_mul, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, map_sub]
    exact Finset.sum_congr rfl fun b _ => by simp only [Algebra.smul_def, map_sub]; ring
  simp only [this, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel
end
theorem l2_p {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {U : Subgroup Q} {K G : Subgroup (MulAut Q)} (le : K ≤ HomologyTrivialStabilizer p G U) (H : AdK p G) (pw : ∀ k ∈ G, ∀ (φ : Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (k ^ m) φ = (m : ℂ_[p]) • lg k φ)
    (op : IsOpen (U : Set Q)) {θ d : MulAut Q →₀ ℂ_[p]} (hs : ∀ k ∈ θ.support ∪ d.support, k ∈ G) (nm : ∃ G' ≤ G, G'.relIndex G ≠ 0 ∧ G' ≤ Subgroup.normalizer (K : Set _)) {α β : ℂ_[p]} (n0 : α ≠ 0) {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]} (hx : IsZeroExtendedHom U x)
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
  obtain ⟨d1, d2⟩ := l2_sd le H pw op hs nm pq s (hT n)
  refine (mem_span_image_iff_dotProduct_eq_zero n0 d1 _ d2 _ (l2_i ji) (by rw [mp_c]; exact (((map_ne_zero_iff j ji).2 X_ne_zero).isUnit.map Polynomial.C).map C) v).trans (forall_congr' fun ν => Eq.congr_left (.symm ((congrArg (Finsupp.linearCombination ℤ · _) (funext fun y => ?_)).trans ((l2_l (fun a y => mp j.toRingHom (b a y)) ν v).trans (congrArg (· ⬝ᵥ v) (funext fun a => ?_))))))
  · simp [Fintype.linearCombination_apply, mulVec, dotProduct, mul_comm]
  · exact (Finsupp.apply_linearCombination ℤ (mp j.toRingHom).toAddMonoidHom.toIntLinearMap _ _).symm
theorem l2_of (hl : LogarithmsOnPolynomialFunctions) : L2 := by
  rintro p _ Q _ _ _ _ _ _ g a' b' G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 θ d U hs op α β x a a0 ⟨hx, x0, -, -, ⟨D, hD⟩, ha⟩ K le nm - t ht s cs o r b₁ b₂ μ₁ μ₂ B₁ B₂ s₁ s₂
  replace ha := fun m => (ha m _ rfl).1
  have H := ad_k hl p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a' b' G₀ h1 h2 h3 h4 h5 U op
  obtain ⟨Ω, _, _, j₁, j₂, i₁, i₂, w, k⟩ := exists_common_field_on_leaf h2 h3 u hx ht cs o
  obtain ⟨k1, k2⟩ := k a D ha hD
  obtain ⟨i, x0⟩ := l2_x (ub_of_uv h2 u) hx x0
  obtain ⟨c, c1, c2⟩ := l2_u h1 h2 u i
  have x1 := (map_ne_zero_iff j₁ i₁).2 X_ne_zero
  choose T hT using l2_w le
  have pw := log_pow_eq_smul hl p Q g a' b' G₀ h1 h2 h3 h4 h5 E κ h6 h7
  obtain ⟨ev, M, N, f, f', e2, e1, m1, m2, m3, m4, m5, m6⟩ := l2_p le H pw op hs nm a0 hx ha hD (ub_of_uv h2 u) x0 c2 hT ht j₁ i₁ s₁
  obtain ⟨ev', M', N', l, l', n2, n1, p1, p2, p3, p4, p5, p6⟩ := l2_p le H pw op hs nm a0 hx ha hD (ub_of_uv h2 u) x0 c2 hT (t := t * s) (IsLocallyConstant.mul ht cs) j₂ i₂ s₂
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
end ProPGrothendieck.SO.P
