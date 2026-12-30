import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.Coordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.SkolemNoether
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.CyclotomicIntegers

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
section
variable (R : Type) {K Q : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Group Q] {r : ℕ} (τ : Q → K →+* K)
theorem t2_den {m n : Type} [Finite m] [Finite n] (P : Matrix m n K) : ∃ (d : R) (P' : Matrix m n R), d ≠ 0 ∧ P'.map (algebraMap R K) = algebraMap R K d • P := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) P.uncurry
  choose y hy using hd
  exact ⟨d, of y.curry, nonZeroDivisors.coe_ne_zero d, Matrix.ext fun i j => (hy (i, j)).trans (Algebra.smul_def _ _)⟩
def isSemilinearLatticeAction (A : Q → Matrix (Fin r) (Fin r) K) : Prop := (∀ q q' v, ttT (τ (q * q')) (A (q * q')) v = ttT (τ q) (A q) (ttT (τ q') (A q') v)) ∧ (∀ v, ttT (τ 1) (A 1) v = v) ∧ ∃ (L : Set (Fin r → K)) (d d' : R),
  (∀ q, ∀ v ∈ L, ttT (τ q) (A q) v ∈ L) ∧ d ≠ 0 ∧ d' ≠ 0 ∧ (∀ v ∈ L, ∃ w, algebraMap R K ∘ w = algebraMap R K d • v) ∧ ∀ w, algebraMap R K d' • algebraMap R K ∘ w ∈ L
variable {R τ}
theorem t2_alg [UniqueFactorizationMonoid R] (r0 : r ≠ 0) {σ : Q → R →+* R} (e : ∀ q a, τ q (algebraMap R K a) = algebraMap R K (σ q a)) {N : Type} [Monoid N] (ρ ρ' : N →* Matrix (Fin r) (Fin r) K)
    (sp : Submodule.span K (Set.range ρ) = ⊤) (t : ∀ u, (ρ u).trace = (ρ' u).trace) {A A'} (D : isSemilinearLatticeAction R τ A) (D' : isSemilinearLatticeAction R τ A')
    (cj : ∀ q u', ∃ u, (ρ u).map (τ q) * A q = A q * ρ u' ∧ (ρ' u).map (τ q) * A' q = A' q * ρ' u') : ∃ c : Q → R, (∀ q q', c (q * q') = σ q (c q') * c q) ∧
      ∀ q (a a' : K), (∀ v, ttT (τ q) (A q) v = a • v) → (∀ v, ttT (τ q) (A' q) v = a' • v) → a = algebraMap R K (c q) * a' := by
  have inj := IsFractionRing.injective R K
  have nz := fun d => (map_ne_zero_iff (x := d) _ inj).2
  obtain ⟨a1, a2, L, d, d', a3, d0, d1, a4, a5⟩ := D
  obtain ⟨b1, b2, L', b, b', b3, c0, c1, b4, b5⟩ := D'
  have iv : ∀ q v, ttT (τ q) (A' q) (ttT (τ q⁻¹) (A' q⁻¹) v) = v := fun q v => by rw [← b1, mul_inv_cancel, b2]
  obtain ⟨f, hf⟩ := equalTracesIntertwiner_holds K N r ρ ρ' sp t
  have f1 := (hf f).2 ⟨1, (one_smul _ _).symm⟩
  have : ∀ q, ∃ s : K, ∀ v, ttT (τ q) (A q) (v ᵥ* f.1) = s • ttT (τ q) (A' q) v ᵥ* f.1 := fun q => by
    obtain ⟨B, h⟩ : IsUnit (A' q) := vecMul_surjective_iff_isUnit.1 fun v => ⟨_, iv q v⟩
    obtain ⟨s, hs⟩ := (hf (B⁻¹.1 * (f.1.map (τ q) * A q))).1 fun u' => by
      obtain ⟨u, c, c'⟩ := cj q u'
      rw [mul_assoc, mul_assoc, ← c, ← mul_assoc _ _ (A q), ← Matrix.map_mul, f1, Matrix.map_mul, Units.inv_mul_eq_iff_eq_mul, ← mul_assoc B.1, h, ← c', ← h]
      simp [mul_assoc]
    rw [Units.inv_mul_eq_iff_eq_mul] at hs
    exact ⟨s, fun v => by rw [ttT, comp_vecMul_eq_vecMul_map, vecMul_vecMul, hs, mul_smul_comm, vecMul_smul, ← vecMul_vecMul, h]; rfl⟩
  choose s hs using this
  obtain ⟨j, hj⟩ : ∃ j, (1 ᵥ* f.1) j ≠ 0 := Function.ne_iff.1 fun o : _ = 0 => by
    simpa using congrArg (fun v => (v ᵥ* f⁻¹.1) ⟨0, Nat.pos_of_ne_zero r0⟩) o
  obtain ⟨g, F, g0, hF⟩ := t2_den R f.1
  obtain ⟨w, w0, hw⟩ := t2_gcd (R := R) {a | ∀ v ∈ L', a • v ᵥ* f.1 ∈ L} (a := algebraMap R K d' * (algebraMap R K g * algebraMap R K b)) (fun v m => by
      obtain ⟨y, h⟩ := b4 v m
      convert a5 (y ᵥ* F) using 1
      rw [show _ ∘ (y ᵥ* F) = _ from funext fun _ => RingHom.map_vecMul .., hF, h, vecMul_smul]
      simp only [smul_vecMul, mul_smul]) (mul_ne_zero (nz _ d1) (mul_ne_zero (nz _ g0) (nz _ c0))) (mul_ne_zero (mul_ne_zero (nz _ d0) (nz _ c1)) hj) fun a m => by
      obtain ⟨y, h⟩ := a4 _ (m _ (b5 1))
      refine ⟨y j, (congrFun h j).trans ?_⟩
      rw [show algebraMap R K ∘ (1 : Fin r → R) = 1 from funext fun _ => map_one _]
      simp only [smul_vecMul, Pi.smul_apply, smul_eq_mul]
      ring
  have ti : ∀ q a, τ q (τ q⁻¹ a) = a := fun q a => by
    have := iv q (a • 1)
    rw [semilinearMap_smul, semilinearMap_smul, iv] at this
    simpa using congrFun this j
  have mr : ∀ q, ∀ a ∈ (algebraMap R K).range, τ q a ∈ (algebraMap R K).range := by
    rintro q _ ⟨a, rfl⟩
    exact ⟨_, (e q a).symm⟩
  have : ∀ q, s q / w * τ q w ∈ (algebraMap R K).range := fun q => by
    rw [← ti q (_ / _), ← map_mul]
    refine mr q _ ((hw _).1 fun a m => ?_)
    rw [← ti q⁻¹ a, ← map_mul, inv_inv, div_eq_inv_mul, mul_assoc]
    refine mr _ _ ((hw _).2 ⟨1, by simp [w0]⟩ _ fun v o => ?_)
    have := a3 q _ (m _ (b3 q⁻¹ v o))
    rwa [semilinearMap_smul, hs, iv, smul_smul, mul_comm] at this
  choose c hc using this
  have k : ∀ q v, ttT (τ q) (A q) (w • (v ᵥ* f.1)) = algebraMap R K (c q) • w • (ttT (τ q) (A' q) v ᵥ* f.1) := fun q v => by
    rw [semilinearMap_smul, hs, hc, smul_smul, smul_smul]
    congr 1
    field_simp
  refine ⟨c, fun q q' => inj ?_, fun q a a' h h' => ?_⟩
  · have := k (q * q') (ttT (τ (q * q')⁻¹) (A' (q * q')⁻¹) 1)
    rw [a1, k, semilinearMap_smul, k, ← b1, iv, smul_smul, e, ← map_mul] at this
    exact (mul_right_cancel₀ (mul_ne_zero w0 hj) (congrFun this j)).symm
  · have := k q 1
    rw [h, h', smul_vecMul, smul_comm w, smul_smul _ a'] at this
    exact mul_right_cancel₀ (mul_ne_zero w0 hj) (congrFun this j)
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem t2_pi {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (u : IsUniversalSurfaceCharacter x χ)
    (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α) {ev : SurfacePowerSeriesRing p h →+* R} (ce : Continuous ev) {ψ : O →* R} (eψ : ev.toMonoidHom.comp χ = ψ) (f2 : ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w) (n : ∃ i, ev (X i) ≠ 0) :
    ∃ π : (O → R) → Fin (2 * h - 2) → K, (∀ v, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, v = s • π c) ∧
      (∀ (g : O → O) (σ : R →+* R) (τ : K →+* K), (∀ a, τ (algebraMap R K a) = algebraMap R K (σ a)) → (∀ y, σ (ψ (g y)) = ψ y) → ∃ M, ∀ c ∈ ContinuousTwistedCocycles ψ, π (σ ∘ c ∘ g) = ttT τ M (π c)) ∧
      (∀ k J t δ M, IsSurfaceCohomologyMatrix x χ k J t δ → (∀ y, ψ (k y) = ψ y) → (∀ c ∈ ContinuousTwistedCocycles ψ, π (c ∘ k) = π c ᵥ* M) → M.trace = algebraMap R K (ev t) ∧ M.det = algebraMap R K (ev δ)) ∧
      (∀ c c' a b, (∀ y, c' y = a * c y + b * (ψ y - 1)) → π c' = algebraMap R K a • π c) ∧ ∃ P : Matrix _ _ K, ∀ c, π c = P *ᵥ (algebraMap R K ∘ c ∘ x) := by
  subst eψ
  set ψ := ev.toMonoidHom.comp χ
  set ι := algebraMap R K
  have inj : Function.Injective ι := IsFractionRing.injective R K
  have ex : ∀ i, ψ (x i) - 1 = ev (X i) := fun i => by simp [ψ, u.2.2.2]
  have bz : (fun y => ψ y - 1) ∈ ContinuousTwistedCocycles ψ := mem_continuousTwistedCocycles_iff₂.2 ⟨(ce.comp u.2.2.1).sub continuous_const, fun a b => by rw [map_mul]; ring⟩
  obtain ⟨π, s, z, a, tt⟩ := middle_homology_trace_det (ι ∘ ev ∘ X) (n.imp fun i m => ((map_ne_zero_iff _ inj).2 m).isUnit)
  have zm : ∀ c ∈ ContinuousTwistedCocycles ψ, mu (ι ∘ ev ∘ X) (ι ∘ c ∘ x) = 0 := fun c m => by rw [tt_mu, (f2 _).2 ⟨c, m, rfl⟩, map_zero]
  have s' : ∀ w, mu (ι ∘ ev ∘ X) w = 0 → ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, w = s • ι ∘ c ∘ x := fun w m => by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) w
    choose y hy using hd
    have e : ι ∘ y = ι d • w := funext fun i => (hy i).trans (Algebra.smul_def _ _)
    obtain ⟨c, k, rfl⟩ := (f2 y).1 (inj (by rw [← tt_mu, e, ← koszulMap_eq_mu, map_smul, koszulMap_eq_mu, m, smul_zero, map_zero]))
    exact ⟨(ι d)⁻¹, c, k, by rw [e, inv_smul_smul₀ ((map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero d))]⟩
  have fj : ∀ (g : O → O) (σ : R →+* R) (τ : K →+* K) (J : Matrix _ _ _), (∀ a, τ (ι a) = ι (σ a)) → (∀ y, σ (ψ (g y)) = ψ y) → (∀ i, IsSurfaceFoxVector x χ (g (x i)) (J i)) →
      (∀ c ∈ ContinuousTwistedCocycles ψ, ι ∘ (σ ∘ c ∘ g) ∘ x = J.map (τ ∘ ι ∘ ev) *ᵥ (τ ∘ ι ∘ c ∘ x)) ∧ J.map (τ ∘ ι ∘ ev) *ᵥ (τ ∘ ι ∘ ev ∘ X) = ι ∘ ev ∘ X := fun g σ τ J e k f => by
    have a : ∀ c ∈ ContinuousTwistedCocycles ψ, ι ∘ (σ ∘ c ∘ g) ∘ x = J.map (τ ∘ ι ∘ ev) *ᵥ (τ ∘ ι ∘ c ∘ x) := fun c m => funext fun i => by
      simp only [Function.comp_apply, f i R ev ce c m, ← e, map_sum, map_mul]
      rfl
    refine ⟨a, ?_⟩
    rw [← show (fun y => ψ y - 1) ∘ x = ev ∘ X from funext ex, ← a _ bz]
    ext i
    simp only [Function.comp_apply, map_sub, k, map_one]
  refine ⟨fun c => π (ι ∘ c ∘ x), fun v => ?_, fun g σ τ e k => ?_, fun k J t δ M ⟨j1, _, m, m1, m2, m3, m4⟩ e H => ?_, fun c c' a b e => ?_,
    LinearMap.toMatrix' π, fun c => (LinearMap.toMatrix'_mulVec _ _).symm⟩
  · obtain ⟨w, m, rfl⟩ := s v
    obtain ⟨s, c, k, rfl⟩ := s' w m
    exact ⟨s, c, k, map_smul ..⟩
  · choose J hJ using fun i => f1 (g (x i))
    obtain ⟨a1, a2⟩ := fj g σ τ (of J) e k hJ
    obtain ⟨M, hM⟩ := a τ _ a2
    exact ⟨M, fun c m => (congrArg π (a1 c m)).trans (hM _ (zm c m))⟩
  · obtain ⟨a1, a2⟩ := fj k (.id _) (.id _) J (fun _ => rfl) e j1
    let E := ι.comp ev
    obtain ⟨t1, t2⟩ := tt (J.map E) (E m) M a2 (LinearMap.congr_fun (f := kaPhi (E ∘ X) ∘ₗ toLin' (J.map E)) (g := E m • kaPhi (E ∘ X)) ((Pi.basisFun K _).ext fun i => by
      have := congrArg E (m2 (Pi.single i 1))
      rw [map_mul, ← tt_mu, ← tt_mu, show E ∘ (J *ᵥ Pi.single i 1) = J.map E *ᵥ (E ∘ Pi.single i 1) from funext fun _ => RingHom.map_mulVec ..,
        show E ∘ Pi.single i 1 = Pi.single i 1 from funext fun j => by simp [Pi.single_apply]] at this
      simpa [koszulMap_eq_mu] using this)) fun w m => by
      obtain ⟨s, c, k, rfl⟩ := s' w m
      rw [mulVec_smul, map_smul, map_smul, smul_vecMul, ← H c k]
      exact congrArg (s • π ·) (a1 c k).symm
    refine ⟨t1.trans ?_, mul_left_cancel₀ ((isUnit_iff_constantCoeff.2 (m1 ▸ isUnit_one)).map E).ne_zero (t2.trans ?_)⟩
    · rw [← AddMonoidHom.map_trace, m3]; simp [E]
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← m4, map_mul]; rfl
  · beta_reduce
    rw [show ι ∘ c' ∘ x = ι a • ι ∘ c ∘ x + ι b • ι ∘ ev ∘ X from funext fun i => by simp [e, ex], map_add, map_smul, map_smul, z, smul_zero, add_zero]
theorem t2_rep {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] (u : IsUniversalSurfaceCharacter x χ)
    (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α) {N : Type} [Monoid N] (κ : N →* MulAut O) (hN : ∀ k, Continuous (κ k) ∧ ∀ y, χ (κ k y) = χ y) {g : Q →* MulAut O} (cg : ∀ q, Continuous (g q))
    (gy : ∀ y v : O, g y v = y * v * y⁻¹) {σ : Q → R →+* R} (cs : ∀ q, Continuous (σ q)) {τ : Q → K →+* K} (e : ∀ q a, τ q (algebraMap R K a) = algebraMap R K (σ q a))
    (s1 : ∀ q q' a, σ (q * q') a = σ q (σ q' a)) (s2 : ∀ (y : O) a, σ y a = a) {ev : SurfacePowerSeriesRing p h →+* R} (ce : Continuous ev) {ψ : O →* R} (eψ : ev.toMonoidHom.comp χ = ψ)
    (f2 : ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w) (n0 : ∃ i, ev (X i) ≠ 0) (k : ∀ q y, σ q (ψ (g q⁻¹ y)) = ψ y) :
    ∃ (ρ : N →* Matrix (Fin (2 * h - 2)) (Fin (2 * h - 2)) K) (A : Q → Matrix _ _ K), (∀ k J t δ, IsSurfaceCohomologyMatrix x χ (κ k) J t δ → (ρ k).trace = algebraMap R K (ev t)) ∧
      (∀ q k k', (∀ v, κ k (g q⁻¹ v) = g q⁻¹ (κ k' v)) → (ρ k).map (τ q) * A q = A q * ρ k') ∧ (∀ (y : O) v, ttT (τ y) (A y) v = algebraMap R K (ψ y⁻¹) • v) ∧ isSemilinearLatticeAction R τ A := by
  obtain ⟨π, s, a, t, d, P, hP⟩ := t2_pi K u f1 ce eψ f2 n0
  have uq : ∀ (τ : K →+* K) M M', (∀ c ∈ ContinuousTwistedCocycles ψ, ttT τ M (π c) = ttT τ M' (π c)) → M = M' := fun τ M M' H => funext fun j => by
    obtain ⟨s, c, m, e⟩ := s (Pi.single j 1)
    have := congrArg (τ s • ·) (H c m)
    simp only [← semilinearMap_smul, ← e] at this
    change M.row j = M'.row j
    simpa [ttT, show τ ∘ Pi.single j 1 = Pi.single j 1 from funext fun j => by simp [Pi.single_apply]] using this
  have fx : ∀ k y, ψ (κ k y) = ψ y := fun k y => eψ ▸ congrArg ev ((hN k).2 y)
  have zk : ∀ k, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ κ k ∈ ContinuousTwistedCocycles ψ := fun k c => tt_ac (σ := .id _) (hN k).1 (map_mul _) continuous_id (fx k)
  have zg := fun q c => tt_ac (c := c) (cg q⁻¹) (map_mul _) (cs q) (k q)
  choose M hM using fun k => a (κ k) (.id _) (.id _) (fun _ => rfl) (fx k)
  replace hM : ∀ k, ∀ c ∈ ContinuousTwistedCocycles ψ, π (c ∘ κ k) = π c ᵥ* M k := hM
  choose A hA using fun q => a _ _ _ (e q) (k q)
  have ty : ∀ (y : O) v, ttT (τ y) (A y) v = algebraMap R K (ψ y⁻¹) • v := fun y v => by
    obtain ⟨s, c, m, rfl⟩ := s v
    rw [semilinearMap_smul, ← hA _ c m, show τ y = .id _ from IsFractionRing.ringHom_ext (A := R) fun a => by rw [e, s2]; rfl, d c (σ y ∘ c ∘ g (y : Q)⁻¹) (ψ y⁻¹) (-c y⁻¹) fun v => (s2 _ _).trans ((congrArg c (gy y⁻¹ v)).trans (twistedCocycle_conj₂ m _ _)), smul_comm]
    rfl
  choose b c m hc using fun j => s (Pi.single j 1)
  obtain ⟨d, P', d0, h1⟩ := t2_den R P
  obtain ⟨d', B, d1, h2⟩ := t2_den R (of fun _ : Unit => b)
  refine ⟨⟨⟨M, uq (.id _) _ _ fun c m => (hM 1 c m).symm.trans (by rw [map_one]; exact (vecMul_one _).symm)⟩, fun k k' => uq (.id _) _ _ fun c m => (hM _ c m).symm.trans ?_⟩, A,
    fun k J _ _ j => (t _ _ _ _ _ j (fx k) (hM k)).1, fun q k k' e => uq (τ q) _ _ fun c m => ?_, ty, fun q q' v => ?_, by simpa using ty 1, π '' ContinuousTwistedCocycles ψ, d, d', ?_, d0, d1, ?_,
    fun w => ⟨∑ j, (w j * B () j) • c j, sum_mem fun j _ => Submodule.smul_mem _ _ (m j), ?_⟩⟩
  · rw [map_mul]
    refine (hM k' _ (zk k c m)).trans ?_
    rw [hM k c m, vecMul_vecMul]
    rfl
  · have := hA q _ (zk k c m)
    rw [show σ q ∘ (c ∘ κ k) ∘ g q⁻¹ = (σ q ∘ c ∘ g q⁻¹) ∘ κ k' from funext fun v => congrArg (σ q ∘ c) (e v), hM _ _ (zg q c m), hA q c m, hM _ c m, ttT, ttT, comp_vecMul_eq_vecMul_map, vecMul_vecMul, vecMul_vecMul] at this
    exact this.symm
  · obtain ⟨s, c, m, rfl⟩ := s v
    rw [semilinearMap_smul, semilinearMap_smul, semilinearMap_smul, ← hA _ c m, ← hA _ c m, ← hA _ _ (zg _ c m), show τ (q * q') = (τ q).comp (τ q') from IsFractionRing.ringHom_ext (A := R) fun a => by simp [e, s1]]
    exact congrArg (_ • π ·) (funext fun v => by simp [s1])
  · rintro q _ ⟨c, m, rfl⟩
    exact ⟨_, zg q c m, hA q c m⟩
  · rintro _ ⟨c, -, rfl⟩
    exact ⟨P' *ᵥ (c ∘ x), by rw [hP, ← smul_mulVec, ← h1]; exact funext fun _ => RingHom.map_mulVec ..⟩
  · have h3 : ∀ j, algebraMap R K (B () j) = algebraMap R K d' * b j := congrFun₂ h2 ()
    rw [hP, show _ ∘ _ ∘ x = ∑ j, (algebraMap R K d' * algebraMap R K (w j)) • b j • algebraMap R K ∘ c j ∘ x from funext fun i => by simp [h3, mul_assoc, mul_left_comm], mulVec_sum]
    simp only [mulVec_smul, ← hP, ← hc]
    ext j
    simp [Pi.single_apply]
end ProPGrothendieck.IR
