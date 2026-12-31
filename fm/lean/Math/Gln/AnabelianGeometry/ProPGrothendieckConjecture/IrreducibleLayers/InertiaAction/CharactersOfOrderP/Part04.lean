import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.Part01

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {p : ℕ} [Fact p.Prime] {Q Γ : Type} [Group Q] [Group Γ] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : FreeGeneratorIndex h → O} {χ : O →* FreePowerSeriesRing p h} (ε : O →* Γ)
theorem t2_pi {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (u : IsUniversalFreeCharacter x χ)
    (f1 : ∀ y, ∃ α, IsFreeFoxVector x χ y α) {ev : FreePowerSeriesRing p h →+* R} (ce : Continuous ev) {ψ : O →* R} (eψ : ev.toMonoidHom.comp χ = ψ) (f2 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w) (n : ∃ i, ev (X i) ≠ 0) :
    ∃ π : (O → R) → Fin h → K, (∀ v, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, v = s • π c) ∧
      (∀ (g : O → O) (σ : R →+* R) (τ : K →+* K), (∀ a, τ (algebraMap R K a) = algebraMap R K (σ a)) → (∀ y, σ (ψ (g y)) = ψ y) → ∃ M, ∀ c ∈ ContinuousTwistedCocycles ψ, π (σ ∘ c ∘ g) = ttT τ M (π c)) ∧
      (∀ k J t δ M, IsFreeFoxMatrix x χ k J t δ → (∀ y, ψ (k y) = ψ y) → (∀ c ∈ ContinuousTwistedCocycles ψ, π (c ∘ k) = π c ᵥ* M) → M.trace = algebraMap R K (ev t) ∧ M.det = algebraMap R K (ev δ)) ∧
      (∀ c c' a b, (∀ y, c' y = a * c y + b * (ψ y - 1)) → π c' = algebraMap R K a • π c) ∧ ∃ P : Matrix _ _ K, ∀ c, π c = P *ᵥ (algebraMap R K ∘ c ∘ x) := by
  subst eψ
  set ψ := ev.toMonoidHom.comp χ
  set ι := algebraMap R K
  have inj : Function.Injective ι := IsFractionRing.injective R K
  have ex : ∀ i, ψ (x i) - 1 = ev (X i) := fun i => by simp [ψ, u.2.2.2]
  have bz : (fun y => ψ y - 1) ∈ ContinuousTwistedCocycles ψ := mem_continuousTwistedCocycles_iff₂.2 ⟨(ce.comp u.2.2.1).sub continuous_const, fun a b => by rw [map_mul]; ring⟩
  obtain ⟨π, s, z, a, tt⟩ := quotient_coordinates_trace_det (ι ∘ ev ∘ X) (n.imp fun i m => ((map_ne_zero_iff _ inj).2 m).isUnit)
  have s' : ∀ w, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, w = s • ι ∘ c ∘ x := fun w => by
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) w
    choose y hy using hd
    have e : ι ∘ y = ι d • w := funext fun i => (hy i).trans (Algebra.smul_def _ _)
    obtain ⟨c, k, rfl⟩ := f2 y
    exact ⟨(ι d)⁻¹, c, k, by rw [e, inv_smul_smul₀ ((map_ne_zero_iff _ inj).2 (nonZeroDivisors.coe_ne_zero d))]⟩
  have fj : ∀ (g : O → O) (σ : R →+* R) (τ : K →+* K) (J : Matrix _ _ _), (∀ a, τ (ι a) = ι (σ a)) → (∀ y, σ (ψ (g y)) = ψ y) → (∀ i, IsFreeFoxVector x χ (g (x i)) (J i)) →
      (∀ c ∈ ContinuousTwistedCocycles ψ, ι ∘ (σ ∘ c ∘ g) ∘ x = J.map (τ ∘ ι ∘ ev) *ᵥ (τ ∘ ι ∘ c ∘ x)) ∧ J.map (τ ∘ ι ∘ ev) *ᵥ (τ ∘ ι ∘ ev ∘ X) = ι ∘ ev ∘ X := fun g σ τ J e k f => by
    have a : ∀ c ∈ ContinuousTwistedCocycles ψ, ι ∘ (σ ∘ c ∘ g) ∘ x = J.map (τ ∘ ι ∘ ev) *ᵥ (τ ∘ ι ∘ c ∘ x) := fun c m => funext fun i => by
      simp only [Function.comp_apply, f i R ev ce c m, ← e, map_sum, map_mul]
      rfl
    refine ⟨a, ?_⟩
    rw [← show (fun y => ψ y - 1) ∘ x = ev ∘ X from funext ex, ← a _ bz]
    ext i
    simp only [Function.comp_apply, map_sub, k, map_one]
  refine ⟨fun c => π (ι ∘ c ∘ x), fun v => ?_, fun g σ τ e k => ?_, fun k J t δ M ⟨j1, _, m3, m4⟩ e H => ?_, fun c c' a b e => ?_,
    LinearMap.toMatrix' π, fun c => (LinearMap.toMatrix'_mulVec _ _).symm⟩
  · obtain ⟨w, rfl⟩ := s v
    obtain ⟨s, c, k, rfl⟩ := s' w
    exact ⟨s, c, k, map_smul ..⟩
  · choose J hJ using fun i => f1 (g (x i))
    obtain ⟨a1, a2⟩ := fj g σ τ (of J) e k hJ
    obtain ⟨M, hM⟩ := a τ _ a2
    exact ⟨M, fun c m => (congrArg π (a1 c m)).trans (hM _)⟩
  · obtain ⟨a1, a2⟩ := fj k (.id _) (.id _) J (fun _ => rfl) e j1
    let E := ι.comp ev
    obtain ⟨t1, t2⟩ := tt (J.map E) M a2 fun w => by
      obtain ⟨s, c, k, rfl⟩ := s' w
      rw [mulVec_smul, map_smul, map_smul, smul_vecMul, ← H c k]
      exact congrArg (s • π ·) (a1 c k).symm
    refine ⟨t1.trans ?_, t2.trans ?_⟩
    · rw [← AddMonoidHom.map_trace, m3]; simp [E]
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← m4]; rfl
  · beta_reduce
    rw [show ι ∘ c' ∘ x = ι a • ι ∘ c ∘ x + ι b • ι ∘ ev ∘ X from funext fun i => by simp [e, ex], map_add, map_smul, map_smul, z, smul_zero, add_zero]
theorem t2_rep {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] (u : IsUniversalFreeCharacter x χ)
    (f1 : ∀ y, ∃ α, IsFreeFoxVector x χ y α) {N : Type} [Monoid N] (κ : N →* MulAut O) (hN : ∀ k, Continuous (κ k) ∧ ∀ y, χ (κ k y) = χ y) {g : Γ →* MulAut O} (cg : ∀ q, Continuous (g q))
    (gy : ∀ y v : O, g (ε y) v = y * v * y⁻¹) {σ : Γ → R →+* R} (cs : ∀ q, Continuous (σ q)) {τ : Γ → K →+* K} (e : ∀ q a, τ q (algebraMap R K a) = algebraMap R K (σ q a))
    (s1 : ∀ q q' a, σ (q * q') a = σ q (σ q' a)) (s2 : ∀ (y : O) a, σ (ε y) a = a) {ev : FreePowerSeriesRing p h →+* R} (ce : Continuous ev) {ψ : O →* R} (eψ : ev.toMonoidHom.comp χ = ψ)
    (f2 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w) (n0 : ∃ i, ev (X i) ≠ 0) (k : ∀ q y, σ q (ψ (g q⁻¹ y)) = ψ y) :
    ∃ (ρ : N →* Matrix (Fin h) (Fin h) K) (A : Γ → Matrix _ _ K), (∀ k J t δ, IsFreeFoxMatrix x χ (κ k) J t δ → (ρ k).trace = algebraMap R K (ev t)) ∧
      (∀ q k k', (∀ v, κ k (g q⁻¹ v) = g q⁻¹ (κ k' v)) → (ρ k).map (τ q) * A q = A q * ρ k') ∧ (∀ (y : O) v, ttT (τ (ε y)) (A (ε y)) v = algebraMap R K (ψ y⁻¹) • v) ∧ isSemilinearLatticeAction R τ A := by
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
  have ty : ∀ (y : O) v, ttT (τ (ε y)) (A (ε y)) v = algebraMap R K (ψ y⁻¹) • v := fun y v => by
    obtain ⟨s, c, m, rfl⟩ := s v
    rw [semilinearMap_smul, ← hA _ c m, show τ (ε y) = .id _ from IsFractionRing.ringHom_ext (A := R) fun a => by rw [e, s2]; rfl, d c (σ (ε y) ∘ c ∘ g (ε y)⁻¹) (ψ y⁻¹) (-c y⁻¹) fun v => (s2 _ _).trans ((congrArg c (map_inv ε y ▸ gy y⁻¹ v)).trans (twistedCocycle_conj₂ m _ _)), smul_comm]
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
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem t2_ext (pp : ProP p Q) (u : IsUniversalFreeCharacter x χ) {R : Type} [Monoid R] [TopologicalSpace R] [T2Space R] {ψ ψ' : O →* R} (c : Continuous ψ) (c' : Continuous ψ') (e : ∀ i, ψ (x i) = ψ' (x i)) : ψ = ψ' :=
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen u.1).isCompact
  MonoidHom.ext (mk_dense (proP_of_isOpen_subgroup₅ pp u.1) u.2.1 (ψ.eqLocus ψ') (isClosed_eq c c') e)
theorem exists_zmod_hom_ne_one_of_not_pow {U : Type} [CommGroup U] {w : U} (n : ∀ b, b ^ p ≠ w) : ∃ f : U →* Multiplicative (ZMod p), f w ≠ 1 := by
  let V := Additive (U ⧸ (powMonoidHom p : U →* U).range)
  have : Module (ZMod p) V := AddCommGroup.zmodModule fun v => QuotientGroup.induction_on v fun b => (QuotientGroup.eq_one_iff (b ^ p)).2 ⟨b, rfl⟩
  have : Module.Free (ZMod p) V := .of_divisionRing _ _
  obtain ⟨f, o⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff (ZMod p) (show V from .ofMul (QuotientGroup.mk w))).1 fun o => ((QuotientGroup.eq_one_iff w).1 o).elim n)
  exact ⟨f.toAddMonoidHom.toMultiplicativeRight.comp (QuotientGroup.mk' _), o⟩
theorem t2_core (ud : CompleteDVRSeriesStatement) (g : Γ →* MulAut O) (cg : ∀ q, Continuous (g q)) (gy : ∀ y v : O, g (ε y) v = y * v * y⁻¹) [Fintype (rootsOfUnity p ℂ_[p])] (pp : ProP p Q) (u : IsUniversalFreeCharacter x χ) (f1 : ∀ y, ∃ α, IsFreeFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1)
    (f2 : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : FreePowerSeriesRing p h →+* R), Continuous ev → ∀ w, ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w)
    {N : Type} [Monoid N] (κ : N →* MulAut O) (hN : ∀ k, Continuous (κ k) ∧ ∀ y, χ (κ k y) = χ y) (nm : ∀ (q : Γ) k', ∃ k, κ k * g q = g q * κ k')
    (k : Fin (h ^ 2) → N) (t : Matrix _ _ (FreePowerSeriesRing p h)) (g1 : ∀ i j, ∃ J δ, IsFreeFoxMatrix x χ (κ (k i * k j)) J (t i j) δ) (g2 : t.det ≠ 0) (ζ : O →* rootsOfUnity p ℂ_[p]) (cζ : Continuous ((rootsOfUnityCoeHom p).comp ζ))
    (fζ : ∀ (q : Γ) y, ζ (g q y) = ζ y) (tr : ∀ k, ∃ J t δ, IsFreeFoxMatrix x χ (κ k) J t δ ∧ ∀ f : _ → FreePowerSeriesRing p h, (∀ e e' : FreePowerSeriesRing p h →+* ℂ_[p], Continuous e → Continuous e' →
      (∀ i, e' (1 + X i) = rootsOfUnityCoeHom p (ζ (x i)) * e (1 + X i)) → e' t = ∑ ω, rootsOfUnityCoeHom p ω * e (f ω)) → ∀ d, ∑ ω, rootsOfUnityCoeHom p ω * zC p (coeff d (f ω)) = zC p (coeff d t)) :
    ∀ w, w ≠ 1 → ∃ (c : Γ →* Multiplicative (ZMod p)) (F : _ → _), c ∘ ε = F ∘ ζ ∧ F w ≠ 1 := by
  obtain ⟨A, _, _, _, _, _, _, i, e, j, n, ei, ej, rt⟩ := t2_ring p
  replace ej : ∀ ω, e (j ω) = rootsOfUnityCoeHom p ω := ej
  have im := AddMonoidHomClass.isometry_of_norm e fun a => (n a).1
  have ci : Continuous i := im.isEmbedding.continuous_iff.2 (continuous_padicInt_to_padicComplex₂.congr fun a => (ei a).symm)
  have h2 := u.2.1.1
  have c1 := kl_one f1 constantCoeff constantCoeff_X
  have := ud A (FreeGeneratorIndex h)
  have : IsDomain (MvPowerSeries (FreeGeneratorIndex h) A) := NoZeroDivisors.to_isDomain _
  let K := FractionRing (MvPowerSeries (FreeGeneratorIndex h) A)
  have inj := IsFractionRing.injective (MvPowerSeries (FreeGeneratorIndex h) A) K
  let ι : FreePowerSeriesRing p h →+* (MvPowerSeries (FreeGeneratorIndex h) A) := MvPowerSeries.map i
  have cι : Continuous ι := continuous_pi fun d => ci.comp (continuous_apply d)
  let ψ := ι.toMonoidHom.comp χ
  have cψ : Continuous ψ := cι.comp u.2.2.1
  have kψ : ∀ v, constantCoeff (ψ v) = 1 := fun v => (congrArg i (c1 v)).trans (map_one i)
  have xψ : ∀ l, ψ (x l) = 1 + X l := fun l => by simp [ψ, ι, u.2.2.2]
  let J : _ →* (MvPowerSeries (FreeGeneratorIndex h) A) := (C : A →+* (MvPowerSeries (FreeGeneratorIndex h) A)).toMonoidHom.comp j
  have cJ : Continuous (J.comp ζ) := continuous_C.comp (im.isEmbedding.continuous_iff.2 (cζ.congr fun y => (ej _).symm))
  obtain ⟨φ, cφ, -, xφ⟩ := t2_ev (fun a => (n a).2) i ci (fun l => J (ζ (x l)) * (1 + X l) - 1) fun l => by
    simp only [J, ← (n _).1]
    simpa [ej] using SurfaceActionWeightCriterion.norm_sub_one_lt_one_of_pow_prime_pow (m := 1) (z := rootsOfUnityCoeHom p (ζ (x l))) (by rw [pow_one]; exact (mem_rootsOfUnity' _ _).1 (ζ (x l)).2)
  have yφ : ∀ l, φ (1 + X l) = J (ζ (x l)) * ι (1 + X l) := fun l => by simp [xφ, ι]
  have eφ : φ.toMonoidHom.comp χ = J.comp ζ * ψ := t2_ext pp u (cφ.comp u.2.2.1) (cJ.mul cψ) fun l => (congrArg φ (u.2.2.2 l)).trans ((yφ l).trans (congrArg (_ * ι ·) (u.2.2.2 l).symm))
  choose σ cσ σC σX using fun q : Γ => t2_ev (fun a => (n a).2) (.id A) continuous_id (fun l => ψ (g q (x l)) - 1) fun l => by simp [kψ]
  have sψ : ∀ q y, σ q (ψ y) = ψ (g q y) := fun q => DFunLike.congr_fun (t2_ext pp u (ψ := (σ q).toMonoidHom.comp ψ) (ψ' := ψ.comp (g q).toMonoidHom)
    ((cσ q).comp cψ) (cψ.comp (cg q)) fun l => by simp [xψ, σX])
  have s1 : ∀ q q' a, σ (q * q') a = σ q (σ q' a) := fun q q' => DFunLike.congr_fun (mvPowerSeries_continuous_ringHom_ext₂ (e' := (σ q).comp (σ q')) (cσ _) ((cσ q).comp (cσ q')) (by simp [σC]) fun l => by simp [σX, sψ])
  have s2 : ∀ (y : O) a, σ (ε y) a = a := fun y => DFunLike.congr_fun (mvPowerSeries_continuous_ringHom_ext₂ (e' := .id _) (cσ _) continuous_id (σC _) fun l => by
    rw [σX, gy, map_mul, map_mul, mul_right_comm, ← map_mul ψ y, mul_inv_cancel, map_one, one_mul, xψ, add_sub_cancel_left]; rfl)
  have s3 : ∀ q a, constantCoeff (σ q a) = constantCoeff a := fun q => DFunLike.congr_fun (mvPowerSeries_continuous_ringHom_ext₂ (e := constantCoeff.comp (σ q)) ((continuous_constantCoeff _).comp (cσ q)) (continuous_constantCoeff _)
    (by simp [σC]) fun l => by simp [σX, kψ])
  have si : ∀ q, Function.Injective ((algebraMap (MvPowerSeries (FreeGeneratorIndex h) A) K).comp (σ q)) := fun q => inj.comp (Function.LeftInverse.injective (g := σ q⁻¹) fun a => (s1 _ _ a).symm.trans (by rw [inv_mul_cancel, ← map_one ε]; exact s2 1 a))
  have eτ := fun q => IsFractionRing.lift_algebraMap (K := K) (si q)
  let o : FreeGeneratorIndex h := 0
  have rp := fun ev ce ψ e => t2_rep ε (K := K) u (fun y => (f1 y).imp fun _ k => k.1) κ hN cg gy cσ eτ s1 s2 (ev := ev) ce (ψ := ψ) e (e ▸ f2 (MvPowerSeries (FreeGeneratorIndex h) A) ev ce)
  obtain ⟨ρ, B, a1, a2, a3, a4⟩ := rp ι cι ψ rfl ⟨o, fun z => by simpa [ι] using congrArg (coeff (.single o 1)) z⟩ fun q y => by simp [sψ]
  obtain ⟨ρ', B', b1, b2, b3, b4⟩ := rp φ cφ _ eφ ⟨o, fun z => ((Group.isUnit (ζ (x o))).map j).ne_zero (by simpa [xφ, J, mul_add, coeff_C, coeff_one] using congrArg (coeff (.single o 1)) z)⟩ fun q y => by
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, map_mul, sψ, fζ]
    simp [J, σC]
  obtain ⟨c, c2, c3⟩ := t2_alg (by omega) eτ ρ ρ' (span_eq_top_of_trace_gram_det_ne_zero ρ k (by
      rw [show (of fun i j => _) = ((algebraMap (MvPowerSeries (FreeGeneratorIndex h) A) K).comp ι).mapMatrix t from Matrix.ext fun i i' => by
        obtain ⟨J, δ, e⟩ := g1 i i'
        exact (congrArg trace (map_mul ρ _ _).symm).trans (a1 _ _ _ _ e), ← RingHom.map_det]
      refine (map_ne_zero_iff _ inj).2 fun z => g2 (MvPowerSeries.ext fun d => norm_eq_zero.1 ?_)
      rw [← SenTheoryCharts.norm_zC₂, ← ei, show i _ = 0 from congrArg (coeff d) z, map_zero, norm_zero])) (fun k => by
      obtain ⟨_, t, _, m, H⟩ := tr k
      obtain ⟨f, hf⟩ := t2_dec (ζ ∘ x) t
      rw [a1 _ _ _ _ m, b1 _ _ _ _ m, hf (MvPowerSeries (FreeGeneratorIndex h) A) ι φ J cι cφ yφ]
      refine congrArg _ (MvPowerSeries.ext fun d => im.injective ?_)
      simpa [J, ι, ei, ej] using (H f (hf _ · · _) d).symm) a4 b4 fun q k' => (nm q⁻¹ k').imp fun k e => ⟨a2 _ _ _ (DFunLike.congr_fun e), b2 _ _ _ (DFunLike.congr_fun e)⟩
  have c4 : ∀ y : O, constantCoeff (c (ε y)) = j (ζ y) := fun y => by
    have := congrArg constantCoeff (inj ((c3 _ _ _ (a3 y) (b3 y)).trans (map_mul _ _ _).symm))
    simp only [MonoidHom.mul_apply, map_mul, kψ, mul_one] at this
    rw [← one_mul (j _), this, mul_assoc, show constantCoeff (J.comp ζ y⁻¹) = j (ζ y⁻¹) from constantCoeff_C _, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, mul_one]
  let d : Γ →* A := ⟨⟨fun q => constantCoeff (c q), by simpa using c4 1⟩, fun q q' => by simp only [c2, map_mul, s3, mul_comm]⟩
  intro w w1
  have jp : ∀ ω, j ω ^ p = 1 := fun ω => by rw [← map_pow, ← map_one j]; exact congrArg j (Subtype.ext ω.2)
  obtain ⟨f, hf⟩ := exists_zmod_hom_ne_one_of_not_pow (p := p) (w := j.toHomUnits w) fun b o => w1 (t2_inj (by
    replace o : b.1 ^ p = j w := (Units.val_pow_eq_pow_val b p).symm.trans (congrArg Units.val o)
    rw [← ej, ← o, rt b 2 (by rw [pow_two, pow_mul, o, jp]), map_one, map_one]))
  exact ⟨f.comp d.toHomUnits, f ∘ j.toHomUnits, funext fun y => congrArg f (Units.ext (c4 y)), hf⟩
end
variable {p : ℕ} [Fact p.Prime]
theorem t2_of (r1 : R1) : T2 := by
  rintro p _ Q _ _ _ _ _ _ g a G hp pp sf inn hG E _ _ _ _ κ - - - O - h x χ - cκ rfl cr - - u - ir Γ _ ρ ε le₀ hε hp' ph ζ₁ c₀ n₀ p₀
  by_contra nt
  obtain ⟨f1, f2, f3, -⟩ := foxVectorStatement_holds p Q g a _ hp pp sf inn hG O h x χ cr u
  obtain ⟨-, k1, -⟩ := freeFoxMatrixProducts_of foxVectorStatement_holds p Q g a _ hp pp sf inn hG O h x χ cr u
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a _ hp pp sf inn hG O h x χ cr u
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ := Fintype.ofFinite (rootsOfUnity p ℂ_[p])
  obtain ⟨ζ₀, rfl⟩ := t2_lift ζ₁ (DFunLike.congr_fun p₀)
  have ck : ∀ e, Continuous (κ e) := fun e => (hG _ ⟨e, rfl⟩)
  let r : E →* MulAut O := .mk' (fun e => ⟨⟨fun v => ⟨κ e v, cr.2 _ ⟨_, ⟨e, rfl⟩, rfl⟩ _ v.2⟩, fun v => ⟨κ e⁻¹ v, cr.2 _ ⟨_, ⟨_, rfl⟩, rfl⟩ _ v.2⟩, fun v => Subtype.ext (by simp), fun v => Subtype.ext (by simp)⟩,
    fun v w => Subtype.ext (by simp)⟩) fun e e' => MulEquiv.ext fun v => Subtype.ext (by simp)
  have er : ∀ e v, (r e v : Q) = κ e v := fun _ _ => rfl
  have cr' : ∀ e, Continuous (r e) := fun e => ((ck e).comp continuous_subtype_val).subtype_mk _
  clear_value r
  choose j hj' using fun q => le₀ ⟨q, rfl⟩
  obtain ⟨γ, hj⟩ : ∃ γ : Γ →* MulAut O, ∀ q, r (j q) = γ q := ⟨.mk' (fun q => r (j q)) fun _ _ => MulEquiv.ext fun v => Subtype.ext (by simp [er, hj']), fun _ => rfl⟩
  have lc : ∀ ζ : O →* rootsOfUnity p ℂ_[p], Continuous ((rootsOfUnityCoeHom p).comp ζ) → IsLocallyConstant ζ := fun ζ c s => by
    convert (Set.toFinite (rootsOfUnityCoeHom p '' sᶜ)).isClosed.isOpen_compl.preimage c using 1
    exact Set.ext fun y => (not_not.symm.trans (t2_inj.mem_set_image (s := sᶜ)).not.symm :)
  let M : Subgroup E :=
    { carrier := {e | ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (r e y) = l y}
      one_mem' := by simp
      mul_mem' := fun s t l c y => by rw [map_mul, MulAut.mul_apply, s l c, t l c]
      inv_mem' := fun {e} s l c y => by simpa using (s l c (r e⁻¹ y)).symm }
  have : M.Normal := ⟨fun e s f l c y => by simpa using s (l.comp (r f).toMonoidHom) (c.comp (cr' f)) (r f⁻¹ y)⟩
  have mM : ∀ e, e ∈ M ↔ ∀ y, χ (r e y * y⁻¹) = 1 := fun e => by
    simp only [(k1 _).2.1]
    simp only [map_mul, map_inv, mul_inv_eq_one]
    exact ⟨fun s y l c => s l c y, fun s l c y => s y l c⟩
  have mχ : ∀ e ∈ M, ∀ y, χ (r e y) = χ y := fun e s y => by rw [← inv_mul_cancel_right (r e y) y, map_mul, (mM e).1 s, one_mul]
  have mT : ∀ e ∈ M, ⇑(r e) ∈ HomologyTrivialStabilizer₂ p (cs κ.range) O := fun e s => ⟨⟨_, ⟨_, ⟨e, rfl⟩, rfl⟩, er e⟩, s⟩
  have ho : ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → ∀ e (y : O), l (κ e y) = l (r e y * y⁻¹ : O) + l y := fun l o e y => by rw [← o.2.2 _ (Subtype.property _) _ y.2]; simp [er]
  obtain ⟨-, k, t, g1, g2, g3⟩ := r1 p Q g a _ hp pp sf inn hG E κ 0 1 (M.map κ) O O h x χ continuous_const cκ rfl cr cr le_rfl u (fun k => ⟨by
    rintro ⟨e, s, rfl⟩
    refine ⟨⟨e, rfl, rfl⟩, fun l o => funext fun y => (em (y ∈ O)).elim (fun m => (ho l o e ⟨y, m⟩).trans (by rw [(k1 _).2.2.1 ((mM e).1 s _) l o, zero_add])) fun m => ?_⟩
    exact (o.2.1 _ fun n => m (by simpa using cr.2 _ ⟨_, ⟨e⁻¹, rfl⟩, rfl⟩ _ n)).trans (o.2.1 y m).symm, by
    rintro ⟨⟨e, -, rfl⟩, s⟩
    exact ⟨e, (mM e).2 fun y => (k1 _).2.2.2 fun l o => add_eq_right.1 ((ho l o e y).symm.trans (congrFun (s l o) y)), rfl⟩⟩) ir
  have : ∀ i, ∃ e : (⁅M, M⁆ : Subgroup E), ⇑(r e) = k i := fun i => by
    obtain ⟨⟨_, ⟨c, m, rfl⟩, e⟩, -⟩ := g1 i
    obtain ⟨f, n, rfl⟩ := (Subgroup.map_commutator M M κ).ge m
    exact ⟨⟨f, n⟩, funext fun y => Subtype.ext ((er _ _).trans (e y).symm)⟩
  choose k' hk using this
  have le := Subgroup.commutator_le_left M M
  have ev : ∀ ψ : O →* ℂ_[p], Continuous ψ → ∃ ev : FreePowerSeriesRing p h →+* ℂ_[p], Continuous ev ∧ ψ = ev.toMonoidHom.comp χ := fun ψ c => by
    obtain ⟨ev, c', e⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ) (TrivSqZeroExt.continuous_inl.comp c)
    exact ⟨klF ev, continuous_fst_eval c', MonoidHom.ext fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun e y).symm⟩
  have on : ∀ ψ : O →* ℂ_[p], Continuous ψ → ∀ e ∈ M, ∃ A, IsActionOnCohomology ψ (r e) A := fun ψ c e m => by
    obtain ⟨ev, -, rfl⟩ := ev ψ c
    exact kl_ex (r e).toMonoidHom (cr' e) fun v => congrArg ev (mχ e m v).symm
  have up : ∀ ω, rootsOfUnityCoeHom p ω ^ p = 1 := fun ω => (mem_rootsOfUnity' _ _).1 ω.2
  have pw : ∀ (ψ : O →* ℂ_[p]) ζ, (ψ * (rootsOfUnityCoeHom p).comp ζ) ^ p = ψ ^ p := fun ψ ζ => MonoidHom.ext fun y => by simp [mul_pow, up]
  have cj : ∀ (ψ : O →* ℂ_[p]) e f a, characterExtensionCondition ψ (r (f * e * f⁻¹)) a ↔ characterExtensionCondition (ψ.comp (r f).toMonoidHom) (r e) a := by
    have : ∀ (ψ ψ' : O →* ℂ_[p]) e f a, (∀ v, ψ' v = ψ (r f⁻¹ v)) → characterExtensionCondition ψ (r e) a → characterExtensionCondition ψ' (r (f * e * f⁻¹)) a := fun ψ ψ' e f a s ⟨A, o, t⟩ => by
      have c := cr' f⁻¹
      simp only [map_mul, map_inv] at s c ⊢
      obtain ⟨F, w⟩ := exists_cohomology_equiv_conj_transport (r f) (cr' f) c s o
      exact ⟨_, w, by rw [LinearMap.trace_conj', t]⟩
    exact fun ψ e f a => ⟨fun s => by simpa [mul_assoc] using this _ (ψ.comp (r f).toMonoidHom) _ f⁻¹ a (by simp) s, this _ _ e f a (by simp)⟩
  let T : Subgroup (O →* rootsOfUnity p ℂ_[p]) :=
    { carrier := {ζ | Continuous ((rootsOfUnityCoeHom p).comp ζ) ∧ ∀ ψ : O →* ℂ_[p], Continuous ψ → ψ ^ p ≠ 1 → ∀ e ∈ ⁅M, M⁆, ∀ a, characterExtensionCondition ψ (r e) a ↔ characterExtensionCondition (ψ * (rootsOfUnityCoeHom p).comp ζ) (r e) a}
      one_mem' := ⟨continuous_const, by simp⟩
      mul_mem' := fun {ζ ξ} s t => by
        rw [Set.mem_ofPred, MonoidHom.comp_mul]
        exact ⟨s.1.mul t.1, fun ψ c n e m a => mul_assoc ψ _ _ ▸ (s.2 ψ c n e m a).trans (t.2 _ (c.mul s.1) (by rwa [pw]) e m a)⟩
      inv_mem' := fun {ζ} s => by
        have c' : Continuous ((rootsOfUnityCoeHom p).comp ζ⁻¹) := (s.1.comp continuous_inv).congr fun y => congrArg (rootsOfUnityCoeHom p) (map_inv ζ y)
        refine ⟨c', fun ψ c n e m a => ?_⟩
        rw [s.2 (ψ * _) (c.mul c') (by rwa [pw]) e m a, mul_assoc, ← MonoidHom.comp_mul]
        simp }
  have : Finite T := .of_injective (fun ζ => ζ.1 ∘ x) fun ζ ξ e => Subtype.ext (MonoidHom.ext fun y => t2_inj (DFunLike.congr_fun (t2_ext pp u ζ.2.1 ξ.2.1 fun i => congrArg (rootsOfUnityCoeHom p) (congrFun e i)) y))
  have : Nontrivial T := by
    refine ⟨⟨ζ₀, c₀, fun ψ c n e m a => ?_⟩, 1, fun o => n₀ (by rw [show ζ₀ = 1 from congrArg Subtype.val o]; rfl)⟩
    obtain ⟨A, a1⟩ := on ψ c e (le m)
    obtain ⟨B, b1⟩ := on (ψ * (rootsOfUnityCoeHom p).comp ζ₀) (c.mul c₀) e (le m)
    have : _ = _ := by_contra fun o => nt ⟨ψ, M.map ((MulAut.toPerm O).comp r), A, B, c, fun z => n (by rw [z, one_pow]), fun z => n (by rw [← pw, z, one_pow]), by
      rintro _ ⟨e, s, rfl⟩; exact mT e s, _, (Subgroup.map_commutator M M _).le ⟨e, m, rfl⟩, a1, b1, o⟩
    exact ⟨fun ⟨_, s, t⟩ => ⟨B, b1, by rw [← this, gi_uniq a1 s, t]⟩, fun ⟨_, s, t⟩ => ⟨A, a1, by rw [this, gi_uniq b1 s, t]⟩⟩
  let _ : MulAction Γ T :=
    { smul := fun q ζ => ⟨ζ.1.comp (r (j q⁻¹)).toMonoidHom, ζ.2.1.comp (cr' _), fun ψ c n e m a => by
        have := ζ.2.2 (ψ.comp (r (j q⁻¹)⁻¹).toMonoidHom) (c.comp (cr' _)) (fun z => n (MonoidHom.ext fun y => by simpa using DFunLike.congr_fun z (r (j q⁻¹) y))) _ (Subgroup.Normal.conj_mem inferInstance e m (j q⁻¹)) a
        rw [cj, cj] at this
        convert this using 2 <;> ext y <;> simp⟩
      one_smul := fun ζ => Subtype.ext (MonoidHom.ext fun y => congrArg ζ.1 (show r _ _ = _ by simp [hj]))
      mul_smul := fun q q' ζ => Subtype.ext (MonoidHom.ext fun y => congrArg ζ.1 (show r _ _ = r _ (r _ _) by simp [hj])) }
  let F := mulEquivOfPrimeCardEq (G := rootsOfUnity p ℂ_[p]) (G' := Multiplicative (ZMod p)) (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ p) (by simp)
  obtain ⟨ζ, z1, z2⟩ := t2_fix (p := p) (Q := Γ) (H := T) (fun ζ => ⟨1, Subtype.ext (MonoidHom.ext fun y => t2_inj (by simpa using up _))⟩) (fun _ => rfl) fun q => (hp' q⁻¹).imp fun l o ζ => Subtype.ext (MonoidHom.ext fun y => by
    obtain ⟨f, f1, f2⟩ := exists_extension_of_continuous_additive₂ u.1 (f := fun y => (F (ζ.1 y)).toAdd) ((lc _ ζ.2.1).comp fun ω => (F ω).toAdd).continuous (by simp)
    refine F.injective ((f2 (r _ y)).symm.trans (.trans ?_ (f2 y)))
    rw [er, hj', ← inv_pow]
    exact congrFun (o f f1) y)
  have hc := t2_core ε completeDVRSeries_holds γ (fun q => hj q ▸ cr' _) (fun y v => Subtype.ext (by rw [← hj, er, hj', hε]; rfl)) pp u f1 f2 (r.comp (⁅M, M⁆ : Subgroup E).subtype) (fun e => ⟨cr' _, mχ _ (le e.2)⟩) (fun q e => ⟨⟨_, Subgroup.Normal.conj_mem inferInstance _ e.2 (j q)⟩, by simp [hj]⟩) k' t
    (fun i i' => by simpa [hk] using g2 i i') g3 ζ ζ.2.1 (fun q y => by rw [← hj, ← inv_inv q]; exact DFunLike.congr_fun (congrArg Subtype.val (z2 q⁻¹)) y) fun e => by
      obtain ⟨⟨J, t, δ, m⟩, jm⟩ := jm _ (mT _ (le e.2))
      let o : FreeGeneratorIndex h := 0
      refine ⟨J, t, δ, m, fun f hf d => ?_⟩
      have := kl_div ((1 + X o) ^ p - 1) (fun z => by simpa [pderiv_pow, NeZero.ne p] using congrArg (constantCoeff ∘ pderiv (R := ℤ_[p]) o) z) (Option.elim · t f) (Option.elim · (-1) (rootsOfUnityCoeHom p))
        (seriesVanishingAtTorsionPoints_holds p _ _ _ _ fun v c _ => ?_) d
      · exact Eq.symm (by simpa [neg_add_eq_zero] using this)
      simp only [map_mul, mul_left_comm _ (v (_ - _)), ← Finset.mul_sum]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => ?_)
      obtain ⟨v', c', e'⟩ := ev (v.toMonoidHom.comp χ * (rootsOfUnityCoeHom p).comp ζ.1) ((c.comp u.2.2.1).mul ζ.2.1)
      have w : ∀ i, v' (1 + X i) = rootsOfUnityCoeHom p (ζ.1 (x i)) * v (1 + X i) := fun i => by rw [← u.2.2.2, mul_comm]; exact (DFunLike.congr_fun e' _).symm
      obtain ⟨A, a1, a2, -⟩ := (jm J t δ m _ v _ c rfl ⟨o, Ne.isUnit fun z => n (by simp [z])⟩).2
      obtain ⟨B, b1, b2, -⟩ := (jm J t δ m _ v' _ c' e' ⟨o, Ne.isUnit fun z => n (by simpa [z, mul_pow, up, sub_eq_zero] using congrArg (· ^ p) (w o).symm)⟩).2
      obtain ⟨B', b3, b4⟩ := (ζ.2.2 _ (c.comp u.2.2.1) (fun z => n (by simpa [u.2.2.2, sub_eq_zero] using DFunLike.congr_fun z (x o))) _ e.2 _).1 ⟨A, a1, a2⟩
      simp [← hf v v' c c' w, ← b2, ← b4, gi_uniq b1 b3]
  refine z1 (Subtype.ext (MonoidHom.ext fun y => by_contra fun n => ?_))
  obtain ⟨c, f, e, o⟩ := hc _ n
  exact o ((congrFun e y).symm.trans (DFunLike.congr_fun (ph c (((lc _ ζ.2.1).comp f).continuous.congr fun v => (congrFun e v).symm)) y))
end ProPGrothendieck.IR.LogKillsPowerClasses
