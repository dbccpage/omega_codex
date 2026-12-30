import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.PowerSeriesRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.ScalarRatioNorm

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R}
theorem mem_continuousTwistedCocycles_iff₂ {c : V → R} : c ∈ ContinuousTwistedCocycles ψ ↔ Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  refine ⟨fun m => ?_, fun m => Submodule.subset_span m⟩
  induction m using Submodule.span_induction with
  | mem c m => exact m
  | zero => exact ⟨continuous_zero, by simp⟩
  | add a b _ _ s t => exact ⟨s.1.add t.1, fun u v => by simp only [Pi.add_apply, s.2, t.2]; ring⟩
  | smul a b _ s => exact ⟨s.1.const_smul a, fun u v => by simp only [Pi.smul_apply, s.2, smul_eq_mul]; ring⟩
theorem tt_ac {g : V → V} {σ : R →+* R} (cg : Continuous g) (mg : ∀ u v, g (u * v) = g u * g v) (cs : Continuous σ) (e : ∀ y, σ (ψ (g y)) = ψ y) {c : V → R} (m : c ∈ ContinuousTwistedCocycles ψ) : σ ∘ c ∘ g ∈ ContinuousTwistedCocycles ψ :=
  mem_continuousTwistedCocycles_iff₂.2 ⟨cs.comp ((mem_continuousTwistedCocycles_iff₂.1 m).1.comp cg), fun u v => by simp [mg, (mem_continuousTwistedCocycles_iff₂.1 m).2, e]⟩
theorem twistedCocycle_conj₂ {c : V → R} (m : c ∈ ContinuousTwistedCocycles ψ) (y u : V) : c (y * u * y⁻¹) = ψ y * c u + -c y * (ψ u - 1) := by
  have k := (mem_continuousTwistedCocycles_iff₂.1 m).2
  have a := k (y * u * y⁻¹) y
  have b : ψ y * ψ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [inv_mul_cancel_right, k, map_mul, map_mul] at a
  linear_combination -a - ψ u * c y * b
end
theorem tt_mu {A B : Type} [CommRing A] [CommRing B] (E : A →+* B) {h : ℕ} (v w : Fin h ⊕ Fin h → A) : mu (E ∘ v) (E ∘ w) = E (mu v w) := by simp [mu]
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem tt_pi {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (u : IsUniversalSurfaceCharacter x χ)
    (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α) {ev : SurfacePowerSeriesRing p h →+* R} (ce : Continuous ev) {ψ : O →* R} (eψ : ev.toMonoidHom.comp χ = ψ) (f2 : ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles ψ, c ∘ x = w) (n : ∃ i, ev (X i) ≠ 0) :
    ∃ π : (O → R) → Fin (2 * h - 2) → K, (∀ v, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles ψ, v = s • π c) ∧
      (∀ (g : O → O) (σ : R →+* R) (τ : K →+* K), (∀ a, τ (algebraMap R K a) = algebraMap R K (σ a)) → (∀ y, σ (ψ (g y)) = ψ y) → ∃ M, ∀ c ∈ ContinuousTwistedCocycles ψ, π (σ ∘ c ∘ g) = ttT τ M (π c)) ∧
      (∀ k J t δ M, IsSurfaceCohomologyMatrix x χ k J t δ → (∀ y, ψ (k y) = ψ y) → (∀ c ∈ ContinuousTwistedCocycles ψ, π (c ∘ k) = π c ᵥ* M) → M.trace = algebraMap R K (ev t) ∧ M.det = algebraMap R K (ev δ)) ∧
      ∀ c c' a b, (∀ y, c' y = a * c y + b * (ψ y - 1)) → π c' = algebraMap R K a • π c := by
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
  refine ⟨fun c => π (ι ∘ c ∘ x), fun v => ?_, fun g σ τ e k => ?_, fun k J t δ M ⟨j1, _, m, m1, m2, m3, m4⟩ e H => ?_, fun c c' a b e => ?_⟩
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
theorem toZMod_eq_zero_iff_norm_lt_one₃ (z : ℤ_[p]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
theorem tt_hp {U : Subgroup Q} {l : Q → ℂ_[p]} (ho : IsZeroExtendedHom U l) {u : Q} (m : u ∈ U) (n : ℕ) : l (u ^ n) = n • l u := by
  induction n with
  | zero => simpa using ho.2.2 1 U.one_mem 1 U.one_mem
  | succ n ih => rw [pow_succ, ho.2.2 _ (pow_mem m n) _ m, ih, succ_nsmul]
theorem exists_rational_part_on_layer [CompactSpace Q] [O.Normal] {U : Subgroup Q} (le : O ≤ U) {e : ℕ} (ix : O.index = p ^ e) (ph : ∀ f : Q → ZMod p, IsZeroExtendedHom U f → ∀ y ∈ O, f y = 0) {l : Q → ℂ_[p]} (ho : IsZeroExtendedHom U l) (l0 : l ≠ 0)
    (W : Submodule ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] W] (hW : ∀ y ∈ O, l y ∈ W) : ∃ (Λ : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (m : O →* Multiplicative ℤ_[p]) (q : Q) (b : ℕ) (y : O), Continuous m ∧
      (∀ y : O, Λ (l y) = (m y).toAdd) ∧ (∀ y z : O, z = q * y * q⁻¹ → m z = m y) ∧ y = q ^ p ^ (b + 1) ∧ m y = .ofAdd ((p ^ b : ℕ) : ℤ_[p]) := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have pw : ∀ u, u ^ p ^ e ∈ O := fun u => ix ▸ O.pow_index_mem u
  have hW' : ∀ u, l u ∈ W := fun u => by
    by_cases m : u ∈ U
    · have := hW _ (pw u)
      rwa [tt_hp ho m, ← Nat.cast_smul_eq_nsmul ℚ_[p], W.smul_mem_iff (by simp [p0])] at this
    · exact ho.2.1 u m ▸ W.zero_mem
  obtain ⟨u, n⟩ := Function.ne_iff.1 l0
  obtain ⟨Λ, n⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 n)
  have c : Continuous fun u => Λ (l u) := (Λ.domRestrict W).continuous_of_finiteDimensional.comp (ho.1.subtype_mk hW')
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  have q0 : Λ (l q) ≠ 0 := fun o => n (norm_le_zero_iff.1 (by simpa [o] using hq (Set.mem_univ u)))
  have qU : q ∈ U := by_contra fun m => q0 (by rw [ho.2.1 q m, map_zero])
  let g : Q → ℤ_[p] := fun u => ⟨Λ (l u) / Λ (l q), by rw [norm_div]; exact div_le_one_of_le₀ (hq (Set.mem_univ u)) (norm_nonneg _)⟩
  have lc : IsLocallyConstant (PadicInt.toZMod : ℤ_[p] → ZMod p) := (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
    Filter.mem_of_superset (Metric.ball_mem_nhds z one_pos) fun w m => sub_eq_zero.1 ((map_sub _ w z).symm.trans ((toZMod_eq_zero_iff_norm_lt_one₃ _).2 (mem_ball_iff_norm.1 m)))
  have k := ph (PadicInt.toZMod ∘ g) ⟨lc.continuous.comp ((c.div_const _).subtype_mk _), fun u m => by
    rw [Function.comp_apply, show g u = 0 from Subtype.ext (by simp [g, ho.2.1 u m]), map_zero], fun u m v n => by
    simp only [Function.comp_apply, ← map_add]
    exact congrArg _ (Subtype.ext (show _ / _ = _ / _ + _ / _ by rw [ho.2.2 u m v n, map_add, add_div]))⟩
  have nm : ∀ y : O, ‖(p * Λ (l q))⁻¹ * Λ (l y)‖ ≤ 1 := fun y => by
    obtain ⟨z, hz⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 ((toZMod_eq_zero_iff_norm_lt_one₃ _).1 (k y y.2))
    have := congrArg Subtype.val hz
    simp only [g, PadicInt.coe_mul, PadicInt.coe_natCast] at this
    convert z.2 using 2
    field_simp at this ⊢
    linear_combination this
  obtain _ | b := e
  · have := (toZMod_eq_zero_iff_norm_lt_one₃ _).1 (k q (by simpa using pw q))
    rw [show g q = 1 from Subtype.ext (div_self q0), norm_one] at this
    exact this.false.elim
  refine ⟨(p * Λ (l q))⁻¹ • Λ, .mk' (fun y => .ofAdd ⟨_, nm y⟩) fun y z => Subtype.ext ?_, q, b, ⟨_, pw q⟩, continuous_ofAdd.comp ((continuous_const.mul (c.comp continuous_subtype_val)).subtype_mk _),
    fun _ => rfl, fun y z e => Subtype.ext ?_, rfl, Subtype.ext ?_⟩
  · change _ * Λ (l (y * z)) = _ * _ + _ * _
    rw [ho.2.2 _ (le y.2) _ (le z.2), map_add, mul_add]
  · change _ * _ = _ * _
    have := ho.2.2 _ (le z.2) _ qU
    rw [e, inv_mul_cancel_right, ho.2.2 _ qU _ (le y.2), add_comm, add_left_inj] at this
    rw [e, this]
  · change _ * Λ (l (q ^ _)) = ((p ^ b : ℕ) : ℤ_[p]).1
    rw [tt_hp ho qU, map_nsmul, nsmul_eq_mul, PadicInt.coe_natCast]
    push_cast
    field_simp
    ring
end ProPGrothendieck.IR
