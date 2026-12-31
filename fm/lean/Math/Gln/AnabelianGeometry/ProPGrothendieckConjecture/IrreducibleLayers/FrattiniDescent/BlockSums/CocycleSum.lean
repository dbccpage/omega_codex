import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime]
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem exists_linear_coordinates_cohomology {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (u : IsUniversalSurfaceCharacter x χ)
    (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1) {ev : SurfacePowerSeriesRing p h →+* R} (ce : Continuous ev) {ψ : O →* R} (eψ : ev.toMonoidHom.comp χ = ψ) (f2 : ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w) {y0 : O} (n : ψ y0 ≠ 1) :
    ∃ π : (O → R) →ₗ[R] Fin (2 * h - 2) → K, (∀ v, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, v = s • π c) ∧ (∀ c ∈ ContinuousTwistedCocycles ψ, π c = 0 ↔ ∀ y, (ψ y0 - 1) * c y = c y0 * (ψ y - 1)) ∧
      ∀ k J t δ, IsSurfaceCohomologyMatrix x χ k J t δ → (∀ y, ψ (k y) = ψ y) → ∃ M, (∀ c ∈ ContinuousTwistedCocycles ψ, π (c ∘ k) = π c ᵥ* M) ∧ M.trace = algebraMap R K (ev t) ∧ M.det = algebraMap R K (ev δ) := by
  classical
  subst eψ
  set ψ := ev.toMonoidHom.comp χ
  set ι := algebraMap R K
  have inj : Function.Injective ι := IsFractionRing.injective R K
  have ex : ∀ i, ψ (x i) - 1 = ev (X i) := fun i => by simp [ψ, u.2.2.2]
  have bz : (fun y => ψ y - 1) ∈ ContinuousTwistedCocycles ψ := mem_continuousTwistedCocycles_iff₂.2 ⟨(ce.comp u.2.2.1).sub continuous_const, fun a b => by rw [map_mul]; ring⟩
  obtain ⟨π, s, z, a, tt⟩ := middle_homology_trace_det (ι ∘ ev ∘ X) ((not_forall.1 fun o => n (kl_one f1 ev o y0)).imp fun i m => ((map_ne_zero_iff _ inj).2 m).isUnit)
  have zm : ∀ c ∈ ContinuousTwistedCocycles ψ, mu (ι ∘ ev ∘ X) (ι ∘ c ∘ x) = 0 := fun c m => by rw [tt_mu, (f2 _).2 ⟨c, m, rfl⟩, map_zero]
  have s' : ∀ w, mu (ι ∘ ev ∘ X) w = 0 → ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, w = s • ι ∘ c ∘ x := fun w m => by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) w
    choose y hy using hd
    have e : ι ∘ y = ι d • w := funext fun i => (hy i).trans (Algebra.smul_def _ _)
    obtain ⟨c, k, rfl⟩ := (f2 y).1 (inj (by rw [← tt_mu, e, ← koszulMap_eq_mu, map_smul, koszulMap_eq_mu, m, smul_zero, map_zero]))
    exact ⟨(ι d)⁻¹, c, k, by rw [e, inv_smul_smul₀ ((map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero d))]⟩
  refine ⟨π.restrictScalars R ∘ₗ (Algebra.linearMap R K).compLeft _ ∘ₗ LinearMap.funLeft R R x, fun v => ?_, fun c m => ⟨fun o : π (ι ∘ c ∘ x) = 0 => ?_, fun o => show π (ι ∘ c ∘ x) = 0 from ?_⟩,
    fun k J t δ ⟨j1, _, m, m1, m2, m3, m4⟩ e => ?_⟩
  · obtain ⟨w, m, rfl⟩ := s v
    obtain ⟨s, c, k, rfl⟩ := s' w m
    exact ⟨s, c, k, map_smul ..⟩
  · obtain ⟨b, hb⟩ : ∃ b : K, b • (ι ∘ ev ∘ X) = ι ∘ c ∘ x := Submodule.mem_span_singleton.1 (by_contra fun nm => by
      obtain ⟨f, g1, g2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem nm inferInstance
      have g3 : f (ι ∘ ev ∘ X) = 0 := g2.le ⟨_, Submodule.mem_span_singleton_self _, rfl⟩
      obtain ⟨w, -, hw⟩ := s 1
      obtain ⟨M, hM⟩ := a (.id K) (LinearMap.toMatrix' (LinearMap.id + f.smulRight w)) (by rw [LinearMap.toMatrix'_mulVec]; simp [g3])
      have := congrFun (hM _ (zm c m)) ⟨0, by have := u.2.1.1; omega⟩
      rw [LinearMap.toMatrix'_mulVec] at this
      simp [o, hw, g1] at this)
    have k : ∀ y, ι (c y) = b * ι (ψ y - 1) := fun y => by
      obtain ⟨α, a1, -⟩ := f1 y
      rw [a1 R ev ce c m, a1 R ev ce _ bz, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, ex, mul_left_comm]; exact congrArg _ (congrFun hb i).symm
    exact fun y => inj (by rw [map_mul, map_mul, k, k]; ring)
  · refine (smul_eq_zero.1 ?_).resolve_left ((map_ne_zero_iff _ inj).2 (sub_ne_zero.2 n))
    rw [← map_smul, show ι (ψ y0 - 1) • ι ∘ c ∘ x = ι (c y0) • ι ∘ ev ∘ X from funext fun i => by simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, ← map_mul, o, ex], map_smul, z, smul_zero]
  · let E := ι.comp ev
    have a1 : ∀ c ∈ ContinuousTwistedCocycles ψ, ι ∘ (c ∘ k) ∘ x = J.map E *ᵥ (ι ∘ c ∘ x) := fun c m => funext fun i => by
      simp only [Function.comp_apply, j1 i R ev ce c m, map_sum, map_mul]
      rfl
    have a2 : J.map E *ᵥ (ι ∘ ev ∘ X) = ι ∘ ev ∘ X := by
      rw [← show (fun y => ψ y - 1) ∘ x = ev ∘ X from funext ex, ← a1 _ bz]
      ext i
      simp only [Function.comp_apply, e]
    obtain ⟨M, hM⟩ := a (.id K) _ a2
    obtain ⟨t1, t2⟩ := tt (J.map E) (E m) M a2 (LinearMap.congr_fun (f := kaPhi (E ∘ X) ∘ₗ toLin' (J.map E)) (g := E m • kaPhi (E ∘ X)) ((Pi.basisFun K _).ext fun i => by
      have := congrArg E (m2 (Pi.single i 1))
      rw [map_mul, ← tt_mu, ← tt_mu, show E ∘ (J *ᵥ Pi.single i 1) = J.map E *ᵥ (E ∘ Pi.single i 1) from funext fun _ => RingHom.map_mulVec ..,
        show E ∘ Pi.single i 1 = Pi.single i 1 from funext fun j => by simp [Pi.single_apply]] at this
      simpa [koszulMap_eq_mu] using this)) hM
    refine ⟨M, fun c m => (congrArg π (a1 c m)).trans (hM _ (zm c m)), t1.trans ?_, mul_left_cancel₀ ((isUnit_iff_constantCoeff.2 (m1 ▸ isUnit_one)).map E).ne_zero (t2.trans ?_)⟩
    · rw [← AddMonoidHom.map_trace, m3]; simp [E]
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← m4, map_mul]; rfl
theorem exists_rep_trace_det_cohomology {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (u : IsUniversalSurfaceCharacter x χ)
    (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1) {ev : SurfacePowerSeriesRing p h →+* R} (ce : Continuous ev) {ψ : O →* R} (eψ : ev.toMonoidHom.comp χ = ψ) (f2 : ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w) {y0 : O} (n : ψ y0 ≠ 1)
    {N : Type} [Monoid N] (κ : N →* Function.End O) (k1 : ∀ v, Continuous (κ v) ∧ (∀ a b, κ v (a * b) = κ v a * κ v b) ∧ (∀ y, χ (κ v y) = χ y) ∧ ∃ J t δ, IsSurfaceCohomologyMatrix x χ (κ v) J t δ) :
    ∃ (π : (O → R) →ₗ[R] Fin (2 * h - 2) → K) (ρ : N →* Matrix _ _ K), (∀ v, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, v = s • π c) ∧ (∀ c ∈ ContinuousTwistedCocycles ψ, π c = 0 ↔ ∀ y, (ψ y0 - 1) * c y = c y0 * (ψ y - 1)) ∧
      ∀ v, (∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ κ v ∈ ContinuousTwistedCocycles ψ ∧ π (c ∘ κ v) = π c ᵥ* ρ v) ∧ ∀ J t δ, IsSurfaceCohomologyMatrix x χ (κ v) J t δ → (ρ v).trace = algebraMap R K (ev t) ∧ (ρ v).det = algebraMap R K (ev δ) := by
  obtain ⟨π, p1, p2, p3⟩ := exists_linear_coordinates_cohomology K u f1 ce eψ f2 n
  have e : ∀ v y, ψ (κ v y) = ψ y := fun v y => eψ ▸ congrArg ev ((k1 v).2.2.1 y)
  have z : ∀ v, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ κ v ∈ ContinuousTwistedCocycles ψ := fun v c m => tt_ac (σ := .id R) (k1 v).1 (k1 v).2.1 continuous_id (e v) m
  have uq : ∀ M M' : Matrix _ (Fin (2 * h - 2)) K, (∀ c ∈ ContinuousTwistedCocycles ψ, π c ᵥ* M = π c ᵥ* M') → M = M' := fun M M' H => vecMul_injective (funext fun w => by
    obtain ⟨s, c, m, rfl⟩ := p1 w
    simp only [smul_vecMul, H c m])
  choose J t δ j using fun v => (k1 v).2.2.2
  choose M hM using fun v => (p3 _ _ _ _ (j v) (e v)).imp fun _ => And.left
  refine ⟨π, ⟨⟨M, uq _ _ fun c m => by rw [← hM _ c m, map_one, vecMul_one]; rfl⟩, fun v w => uq _ _ fun c m => ?_⟩, p1, p2, fun v => ⟨fun c m => ⟨z v c m, hM v c m⟩, fun J t δ j => ?_⟩⟩
  · rw [← vecMul_vecMul, ← hM _ c m, ← hM _ c m, ← hM _ _ (z v c m), map_mul]; rfl
  · obtain ⟨M', a, b⟩ := p3 _ _ _ _ j (e v)
    obtain rfl := uq M' (M v) fun c m => (a c m).symm.trans (hM v c m)
    exact b
end
variable {I J : Type}
theorem continuous_mvPowerSeries_map₂ {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B] {f : A →+* B} (c : Continuous f) : Continuous (MvPowerSeries.map (σ := I) f) :=
  continuous_pi fun d => (c.comp (continuous_coeff _ d)).congr fun g => (coeff_map f d g).symm
theorem pderiv_chain_rule [Fintype I] {e : MvPowerSeries I ℤ_[p] →+* MvPowerSeries J ℤ_[p]} (c : Continuous e) (j : J) (f) : pderiv (R := ℤ_[p]) j (e f) = ∑ i, pderiv (R := ℤ_[p]) j (e (X i)) * e (pderiv (R := ℤ_[p]) i f) := by
  classical
  refine tt_ind (P := fun f => pderiv (R := ℤ_[p]) j (e f) = ∑ i, pderiv (R := ℤ_[p]) j (e (X i)) * e (pderiv (R := ℤ_[p]) i f)) (isClosed_eq ((continuous_mvPowerSeries_pderiv₂ _).comp c)
    (continuous_finsetSum _ fun i _ => continuous_const.mul (c.comp (continuous_mvPowerSeries_pderiv₂ i)))) (fun a => by simp [tt_C c, pderiv_C]) (fun f g a b => by simp [a, b, mul_add, Finset.sum_add_distrib]) (fun g k b => ?_) f
  simp only [map_mul, Derivation.leibniz, b, smul_eq_mul, map_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum, pderiv_X, Pi.single_apply]
  congr 1
  · simp [apply_ite, mul_comm]
  · exact Finset.sum_congr rfl fun i _ => by ring
theorem coboundary_of_sum_cocycles_distinct_characters {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [Fintype I] {U : Subgroup V} [n : U.Normal] {χ : V →* R} {ψ : I → V →* R}
    (i : ψ.Injective) (e : ∀ i, ∀ u ∈ U, ψ i u = χ u) {b : I → V → R} (m : ∀ i, b i ∈ ContinuousTwistedCocycles (ψ i)) {y0 : V} (y1 : y0 ∈ U) (y2 : χ y0 ≠ 1) (H : ∀ u ∈ U, (χ y0 - 1) * ∑ i, b i u = (∑ i, b i y0) * (χ u - 1)) (j y) :
    (ψ j y0 - 1) * b j y = b j y0 * (ψ j y - 1) := by
  have c : ∀ y u, χ (y * u * y⁻¹) = χ u := fun y u => by rw [map_mul, mul_comm, ← map_mul, inv_mul_cancel_left]
  have k : ∀ u ∈ U, (χ y0 - 1) * b j u - b j y0 * (χ u - 1) = 0 := fun u s => Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom V R).comp ψ i)
    (fun j => (χ y0 - 1) * b j u - b j y0 * (χ u - 1)) (funext fun y => mul_left_cancel₀ (sub_ne_zero.2 y2) (by
      have h1 := H _ (n.conj_mem u s y)
      have h2 := H _ (n.conj_mem y0 y1 y)
      simp only [twistedCocycle_conj₂ (m _), e _ _ s, e _ _ y1, c, Finset.sum_add_distrib, ← Finset.sum_mul] at h1 h2
      have : ∀ i, ((χ y0 - 1) * b i u - b i y0 * (χ u - 1)) * ψ i y = (χ y0 - 1) * (ψ i y * b i u) - (χ u - 1) * (ψ i y * b i y0) := fun i => by ring
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, this, Finset.sum_sub_distrib, ← Finset.mul_sum, Pi.zero_apply]
      linear_combination (χ y0 - 1) * h1 - (χ u - 1) * h2)) j
  have := k _ (n.conj_mem y0 y1 y)
  rw [twistedCocycle_conj₂ (m _), c, e _ _ y1] at this
  refine mul_left_cancel₀ (sub_ne_zero.2 y2) ?_
  rw [e _ _ y1]
  linear_combination -this
end ProPGrothendieck.IR
