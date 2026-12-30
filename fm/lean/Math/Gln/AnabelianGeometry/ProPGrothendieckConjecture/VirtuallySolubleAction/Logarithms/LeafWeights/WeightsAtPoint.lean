import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafWeights.LowestCoefficient

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology PowerSeries Module Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
open TrivSqZeroExt in
theorem intersectionForm_cocycle_derivation_eq_zero {V R : Type} [Group V] [CommRing R] {g : ℕ} {y : Fin g ⊕ Fin g → V} (sf : rel (y ∘ .inl) (y ∘ .inr) = 1) (Φ : V →* R) (l c D : V → R) (hl : ∀ s t, l (s * t) = l s + l t) (hc : ∀ s t, c (s * t) = c s + Φ s * c t)
    (hD : ∀ s t, D (s * t) = D s + Φ s * D t + l s * Φ s * c t) : lfM (Φ ∘ y - 1) (D ∘ y) + lfM ((l * ⇑Φ) ∘ y) (c ∘ y) = 0 := by
  have l1 : l 1 = 0 := by simpa using hl 1 1
  let Θ : V →* DualNumber R := ⟨⟨fun t => inl (Φ t) + inr (l t * Φ t), by simp [l1]⟩, fun s t => TrivSqZeroExt.ext (by simp) (by simp [hl]; ring)⟩
  let d (t) : DualNumber R := inl (c t) + inr (D t)
  have z : ∀ s t, d (s * t) = d s + Θ s * d t := fun s t => TrivSqZeroExt.ext (by simp [Θ, d, hc]) (by simp [Θ, d, hD]; ring)
  have := congrArg snd (twistedCocycle_rel z (y ∘ .inl) (y ∘ .inr))
  rw [sf, twistedCocycle_one z, snd_sum] at this
  rw [intersectionForm_eq_mu, intersectionForm_eq_mu, SurfaceGroupOuterActions.mu, SurfaceGroupOuterActions.mu, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun a _ => by simp [Θ, d]; ring).trans this.symm
theorem intersectionForm_one_comp_sub_one {V R : Type} [Group V] [CommRing R] {g : ℕ} {y : Fin g ⊕ Fin g → V} (w) : lfM ((1 : V →* R) ∘ y - 1) w = 0 := by simp [intersectionForm_eq_mu, SurfaceGroupOuterActions.mu]
theorem weights_sum_and_exists_normalizingTriple (s2 : S2) {C V K : Type} [Field C] [CharZero C] [IsAlgClosed C] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [Group K] {h r : ℕ} {i : Fin h ⊕ Fin h} {ε : Fin r → Fin h ⊕ Fin h} (he : enumeratesComplementOfPair i ε) {u : C} {ξ}
    (hu : u * lfM ξ (Pi.single i 1) = 1) (ν : V →ₗ[C] Fin h ⊕ Fin h → C) (iv : Function.Injective ν) (s : ∀ w, lfM ξ w = 0 → ∃ c, ν c = w) {σ : K →* End C V} {A B : End C V} (ih : isNormalizingTriple C σ A B) {ρ : K →* Matrix (Fin r) (Fin r) C} {E H P}
    (hP : P = lfQ (LinearMap.ker (lfM ξ ∘ₗ ν)) (lfP i ε u ξ ∘ₗ ν)) (q1 : ∀ k, (σ k, ρ k) ∈ P) (q2 : (A, E) ∈ P) (q3 : (A * B - B * A, H) ∈ P) :
    (∀ μ : C, (∀ c, ν c = ξ → (A * B - B * A) c = μ • c) → (∀ c, lfM ξ (ν ((A * B - B * A) c)) = -μ * lfM ξ (ν c)) → ((μ = 0 ∧ ∀ c, lfM ξ (ν c) = 0) ∨ ∃ c, ν c = Pi.single i 1) →
      ∃ w : Fin r → ℤ, H.charpoly = ∏ i, (Polynomial.X - Polynomial.C (w i : C)) ∧ LinearMap.trace _ _ ((A * B - B * A) ^ 2) = (∑ i, (w i ^ 2 + w i) : ℤ) + 2 * μ ^ 2) ∧
    ((∀ c, lfM ξ (ν c) = 0) → (∀ c, ν c = ξ → B c = 0) → ∃ F, isNormalizingTriple C ρ E F ∧ H = E * F - F * E) := by
  subst hP
  choose v hv using fun l => s (u • lfK i ε ξ l) (by simp [intersectionForm_section_eq_zero])
  have v0 : ∀ w : Fin r → C, lfM ξ (ν (∑ l, w l • v l)) = 0 ∧ lfP i ε u ξ (ν (∑ l, w l • v l)) = w := fun w => ⟨by simp [hv, intersectionForm_section_eq_zero], by ext l; simp [hv, quotientCoordinates_section u ξ he, Pi.single_apply, hu]⟩
  have fn := eq_zero_of_zero_prod_mem_of_surjective (Z := LinearMap.ker (lfM ξ ∘ₗ ν)) (π := lfP i ε u ξ ∘ₗ ν) fun w => ⟨_, v0 w⟩
  refine ⟨fun μ m2 m3 m4 => ?_, fun z0 b0 => ?_⟩
  · obtain ⟨w, hw⟩ := exists_int_charpoly_eq_prod_of_int_eigenvalues fn q3 fun μ => eigenvalue_int_of_isNormalizingTriple s2 μ _ _ σ A B rfl ih
    obtain ⟨w1, w2⟩ := trace_and_trace_sq_of_charpoly_eq_prod _ _ hw
    have r1 := trace_eq_matrix_trace_add_add he hu _ iv s q3 m2 m3 (m4.imp_left fun n => ⟨by simp [n.1], n.2⟩)
    have r2 := trace_eq_matrix_trace_add_add he hu _ iv s (A := (A * B - B * A) ^ 2) (H := H ^ 2) (by rw [← Prod.pow_mk]; exact pow_mem q3 2) (a := μ ^ 2) (b := μ ^ 2) (fun c n => by rw [sq, End.mul_apply, m2 c n, map_smul, m2 c n, smul_smul, sq])
      (fun c => by rw [sq, End.mul_apply, m3, m3]; ring) (m4.imp_left fun n => ⟨by simp [n.1], n.2⟩)
    refine ⟨w, hw, ?_⟩
    rw [map_sub, LinearMap.trace_mul_comm, sub_self, w1] at r1
    push_cast
    rw [r2, w2, Finset.sum_add_distrib]
    linear_combination r1
  obtain ⟨F, q4⟩ : ∃ F, (B, F) ∈ lfQ (LinearMap.ker (lfM ξ ∘ₗ ν)) (lfP i ε u ξ ∘ₗ ν) := ⟨of fun l m => lfP i ε u ξ (ν (B (v m))) l, fun c _ => ⟨z0 _, by
    obtain ⟨β, hβ⟩ := s ξ (intersectionForm_self ξ)
    obtain ⟨t, e⟩ : ∃ t : C, c - ∑ l, lfP i ε u ξ (ν c) l • v l = t • β := ⟨_, iv ((eq_smul_of_quotientCoordinates_eq_zero he hu (z0 _) (by rw [map_sub, map_sub, (v0 _).2, sub_self])).trans (by rw [map_smul, hβ]))⟩
    have := congrArg B e
    rw [map_smul, b0 β hβ, smul_zero, map_sub, sub_eq_zero] at this
    ext l; simp [this, mulVec, dotProduct, mul_comm]⟩⟩
  exact ⟨F, normalizingTriple_transfer_of_pairs_mem fn q1 ih q2 q4, snd_eq_of_pairs_mem fn q3 (by rw [← Prod.mk_sub_mk, ← Prod.mk_mul_mk, ← Prod.mk_mul_mk]; exact sub_mem (mul_mem q2 q4) (mul_mem q4 q2))⟩
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {ψ : U →* ℂ_[p]} {Ψ : U →* ℂ_[p]⟦X⟧} {x : Q → ℂ_[p]} (h : ∀ t, Ψ t = ψ t • rescale (x t) (exp ℂ_[p])) {g : ℕ} {y : Fin g ⊕ Fin g → U}
section
include h
omit [TopologicalSpace Q] in
theorem exists_comp_sub_one_eq_smul_unimodular {i} (c : ψ (y (Sum.swap i)) ≠ 1 ∨ ψ = 1 ∧ x (y i.swap) ≠ 0) : ∃ (κ u : ℂ_[p]⟦X⟧) (ξ : _), κ ≠ 0 ∧ Ψ ∘ y - 1 = κ • ξ ∧ u * lfM ξ (Pi.single i 1) = 1 ∧ constantCoeff ∘ ξ = if ψ = 1 then fun a => x (y a) else ψ ∘ y - 1 := by
  obtain ⟨s, s1, q⟩ := exists_sign_intersectionForm_single i
  have : ∀ ξ : _ → ℂ_[p]⟦X⟧, constantCoeff (ξ i.swap) ≠ 0 → ∃ u, u * lfM ξ (Pi.single i 1) = 1 := fun ξ n => (isUnit_iff_constantCoeff.2 (Ne.isUnit (by
    rw [q, map_mul, map_intCast]; exact mul_ne_zero (Int.cast_ne_zero.2 (left_ne_zero_of_mul_eq_one s1)) n))).exists_left_inv
  rcases c with c | ⟨rfl, c⟩
  · obtain ⟨u, e⟩ := this (Ψ ∘ y - 1) (by simpa [le_c0 h, sub_eq_zero])
    exact ⟨1, u, _, one_ne_zero, (one_smul _ _).symm, e, by rw [if_neg (by rintro rfl; simp at c)]; ext; simp [le_c0 h]⟩
  · choose ξ e using fun a => X_dvd_iff.2 (show constantCoeff (Ψ (y a) - 1) = 0 by simp [le_c0 h])
    have k : ∀ a, constantCoeff (ξ a) = x (y a) := fun a => by
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_succ_X_mul, ← e, h]; simp [coeff_one]
    obtain ⟨u, v⟩ := this ξ (by rwa [k])
    exact ⟨X, u, ξ, X_ne_zero, funext e, v, by rw [if_pos rfl]; exact funext k⟩
theorem constantCoeff_comp_mem_cocycles (c : ContinuousTwistedCocycles Ψ) : constantCoeff ∘ c.1 ∈ ContinuousTwistedCocycles ψ :=
  Submodule.subset_span ⟨(MvPowerSeries.WithPiTopology.continuous_constantCoeff _).comp (continuous_and_cocycle_of_mem_Zc₂ c.2).1, fun u v => by simp [(continuous_and_cocycle_of_mem_Zc₂ c.2).2, le_c0 h]⟩
end
theorem cocycle_coeff_zero_eq_zeroExtension (c : ContinuousTwistedCocycles Ψ) : lec c.1 0 = zeroExtensionFromSubgroup (constantCoeff ∘ c.1) := congrArg lex (funext fun _ => coeff_zero_eq_constantCoeff_apply _)
omit [TopologicalSpace Q] in
theorem zeroExtension_injective {c d : U → ℂ_[p]} (h : zeroExtensionFromSubgroup c = zeroExtensionFromSubgroup d) : c = d := funext fun y => (zeroExtensionFromSubgroup_coe _ y).symm.trans ((congrFun h y).trans (zeroExtensionFromSubgroup_coe _ y))
section
variable (F : lfF y Ψ) {r : ℕ} {i} {ε : Fin r → Fin g ⊕ Fin g} {κ u : ℂ_[p]⟦X⟧} {ξ} (κ0 : κ ≠ 0) (hξ : Ψ ∘ y - 1 = κ • ξ) (hu : u * lfM ξ (Pi.single i 1) = 1) (F₀ : lfF y ψ)
include F κ0 hξ hu F₀ h
theorem exists_cocycle_lift_of_intersectionForm_zero (v : ContinuousTwistedCocycles ψ) (m : lfM (constantCoeff ∘ ξ) (cocycleValuesOnGenerators y ψ v) = 0) : ∃ c : ContinuousTwistedCocycles Ψ, constantCoeff ∘ c.1 = v.1 := by
  obtain ⟨c, e⟩ := (intersectionForm_eq_zero_iff_cocycleValues F κ0 hξ (C ∘ cocycleValuesOnGenerators y ψ v - (lfM ξ (C ∘ cocycleValuesOnGenerators y ψ v) * u) • Pi.single i 1)).1 (by simp [mul_assoc, hu])
  refine ⟨c, congrArg Subtype.val (F₀.1 (a₁ := ⟨_, constantCoeff_comp_mem_cocycles h c⟩) (funext fun a => (congrArg constantCoeff (congrFun e a)).trans ?_))⟩
  have : constantCoeff (lfM ξ (C ∘ cocycleValuesOnGenerators y ψ v)) = 0 := by rw [← intersectionForm_comp_ringHom, ← m]; rfl
  simp [this]
theorem leafWeight_q {T M} (t : lfT (lfP i ε u ξ ∘ₗ cocycleValuesOnGenerators y Ψ) T M) {A : End ℂ_[p] (ContinuousTwistedCocycles ψ)} (a : ∀ c, zeroExtensionFromSubgroup (A c).1 = T (zeroExtensionFromSubgroup c.1)) :
    (A, M.map constantCoeff) ∈ lfQ (LinearMap.ker (lfM (constantCoeff ∘ ξ) ∘ₗ cocycleValuesOnGenerators y ψ)) (lfP i ε (constantCoeff u) (constantCoeff ∘ ξ) ∘ₗ cocycleValuesOnGenerators y ψ) := fun v m => by
  obtain ⟨c, e⟩ := exists_cocycle_lift_of_intersectionForm_zero h F κ0 hξ hu F₀ v m
  obtain ⟨c', e', q⟩ := t c
  rw [cocycle_coeff_zero_eq_zeroExtension, cocycle_coeff_zero_eq_zeroExtension, e, ← a] at e'
  have k : cocycleValuesOnGenerators y ψ (A v) = constantCoeff ∘ cocycleValuesOnGenerators y Ψ c' := congrArg (· ∘ y) (zeroExtension_injective e').symm
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, ringHom_comp_lfP] at q ⊢
  rw [k, q, intersectionForm_comp_ringHom, (intersectionForm_eq_zero_iff_cocycleValues F κ0 hξ _).2 ⟨c', rfl⟩, map_zero]
  exact ⟨rfl, congrArg _ (congrArg _ (congrArg (· ∘ y) e))⟩
end
variable [IsTopologicalGroup Q] (o : IsOpen (U : Set Q)) (cr : ∀ O : Subgroup Q, IsOpen (O : Set Q) → ∃ N ≤ O, IsOpenCharacteristicSubgroup N) (sf : rel (y ∘ .inl) (y ∘ .inr) = 1) {e f : MulAut Q →₀ ℂ_[p]} (b : lfB e f)
  (fa : ∀ l : Q → ℂ_[p], IsZeroExtendedHom U l → ∃ Φ : U →* ℂ_[p]⟦X⟧, (∀ t, Φ t = (1 : U →* ℂ_[p]) t • rescale (l t) (exp ℂ_[p])) ∧ lfF y Φ)
include o
theorem zeroExtension_trivial_cocycle_isHom (c : ContinuousTwistedCocycles (1 : U →* ℂ_[p])) : IsZeroExtendedHom U (zeroExtensionFromSubgroup c.1) := ⟨continuous_extension_by_zero o (continuous_and_cocycle_of_mem_Zc₂ c.2).1, fun _ => zeroExtensionFromSubgroup_of_not_mem _, fun a m b n => by
  simpa [← zeroExtensionFromSubgroup_coe c.1] using (continuous_and_cocycle_of_mem_Zc₂ c.2).2 ⟨a, m⟩ ⟨b, n⟩⟩
include cr sf b fa
theorem bracket_preserves_intersectionForm (F₀ : lfF y (1 : U →* ℂ_[p])) {A : End ℂ_[p] (ContinuousTwistedCocycles (1 : U →* ℂ_[p]))} (a : ∀ c, zeroExtensionFromSubgroup (A c).1 = br (lw e) (lw f) (zeroExtensionFromSubgroup c.1)) (t : LinearMap.trace _ _ A = 0) (l m) :
    lfM (cocycleValuesOnGenerators y 1 (A l)) (cocycleValuesOnGenerators y 1 m) + lfM (cocycleValuesOnGenerators y 1 l) (cocycleValuesOnGenerators y 1 (A m)) = 0 := by
  let v := LinearEquiv.ofBijective (cocycleValuesOnGenerators y (1 : U →* ℂ_[p])) ⟨F₀.1, fun w => (F₀.2 w).1 (intersectionForm_one_comp_sub_one _)⟩
  suffices s : ∀ l m, lfM (v l) (v m) = 0 → lfM (v (A l)) (v m) + lfM (v l) (v (A m)) = 0 by
    change lfM (v _) (v _) + lfM (v _) (v _) = 0
    simpa using intersectionForm_skew_of_trace_zero (v.conj A) (fun l m q => by simpa using s (v.symm l) (v.symm m) (by simpa)) (by rwa [LinearMap.trace_conj']) (v l) (v m)
  intro l m q
  by_cases l0 : l = 0
  · simp [l0]
  obtain ⟨i, n⟩ := Function.ne_iff.1 (v.map_ne_zero_iff.2 l0)
  obtain ⟨Φ, h, F⟩ := fa _ (zeroExtension_trivial_cocycle_isHom o l)
  obtain ⟨κ, u, ξ, κ0, hξ, hu, k⟩ := exists_comp_sub_one_eq_smul_unimodular h (y := y) (i := i.swap) (.inr ⟨rfl, by rwa [Sum.swap_swap, zeroExtensionFromSubgroup_coe]⟩)
  obtain ⟨c, hc⟩ := exists_cocycle_lift_of_intersectionForm_zero h F κ0 hξ hu F₀ m (by rw [k, if_pos rfl]; simp only [zeroExtensionFromSubgroup_coe]; exact q)
  obtain ⟨θ, G, w⟩ := b {zeroExtensionFromSubgroup l.1, zeroExtensionFromSubgroup m.1} (by simp [le_ho o cr (zeroExtension_trivial_cocycle_isHom o _)])
  have lb := le_lb o cr (IsLocallyConstant.const 1) G (zeroExtension_trivial_cocycle_isHom o l) h c.2
  rw [← w _ (by simp), ← a] at lb
  have al := (continuous_and_cocycle_of_mem_Zc₂ (A l).2).2
  have := congrArg (coeff 1) (intersectionForm_cocycle_derivation_eq_zero sf Φ (fun t => C ((A l).1 t) * X) c.1 (fun t => leL θ c.1 t) (fun s t => by simp [al, add_mul]) (continuous_and_cocycle_of_mem_Zc₂ c.2).2 fun s t => by simp [lb, zeroExtensionFromSubgroup_coe, smul_eq_C_mul, mul_assoc])
  have c0 : ∀ t, constantCoeff (c.1 t) = m.1 t := congrFun hc
  have d0 : ∀ t : U, constantCoeff (leL θ c.1 t) = (A m).1 t := fun t => by rw [← coeff_zero_eq_constantCoeff_apply, leL, coeff_mk, cocycle_coeff_zero_eq_zeroExtension, hc, ← w _ (by simp), ← a, zeroExtensionFromSubgroup_coe]
  have h1 : ∀ t, coeff 1 (Φ t) = l.1 t := fun t => by simp [h, zeroExtensionFromSubgroup_coe]
  rw [add_comm]
  simp [intersectionForm_eq_mu, SurfaceGroupOuterActions.mu, coeff_one_mul, c0, d0, h1, le_c0 h, coeff_one, v, cocycleValuesOnGenerators, mul_comm, Finset.sum_add_distrib] at this ⊢
  linear_combination this
include h
set_option maxHeartbeats 500000 in
theorem exists_weights_at_point (s2 : S2) (z : ψ ∈ FiniteOrderCharacters₂ p U) (hx : IsZeroExtendedHom U x) (gf : ∀ k ∈ e.support ∪ f.support, leG p k) {j : ℕ} (hj : br (lw e) (lw f) x = j • x) (F : lfF y Ψ) {r : ℕ} {i} {ε : Fin r → Fin g ⊕ Fin g} (he : enumeratesComplementOfPair i ε) {κ u : ℂ_[p]⟦X⟧} {ξ} (κ0 : κ ≠ 0)
    (hξ : Ψ ∘ y - 1 = κ • ξ) (hu : u * lfM ξ (Pi.single i 1) = 1) (k : constantCoeff ∘ ξ = if ψ = 1 then fun a => x (y a) else ψ ∘ y - 1) (F₀ : lfF y ψ) {K : Subgroup (MulAut Q)} {σ : K →* End ℂ_[p] (ContinuousTwistedCocycles ψ)} {A B : End ℂ_[p] (ContinuousTwistedCocycles ψ)}
    (ih : isNormalizingTriple ℂ_[p] σ A B) (s1 : ∀ k c, zeroExtensionFromSubgroup (σ k c).1 = zeroExtensionFromSubgroup c.1 ∘ ⇑k.1⁻¹) (s3 : ∀ c, zeroExtensionFromSubgroup (A c).1 = lw e (zeroExtensionFromSubgroup c.1) ∧ zeroExtensionFromSubgroup (B c).1 = lw f (zeroExtensionFromSubgroup c.1)) {ρ : K →* Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧} {E H : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧}
    (t1 : ∀ k : K, lfT (lfP i ε u ξ ∘ₗ cocycleValuesOnGenerators y Ψ) (· ∘ ⇑k.1⁻¹) (ρ k)) (t2 : lfT (lfP i ε u ξ ∘ₗ cocycleValuesOnGenerators y Ψ) (lw e) E) (t3 : lfT (lfP i ε u ξ ∘ₗ cocycleValuesOnGenerators y Ψ) (br (lw e) (lw f)) H) :
    (∃ w : Fin r → ℤ, (H.map constantCoeff).charpoly = ∏ i, (Polynomial.X - Polynomial.C (w i : ℂ_[p])) ∧ ix e f ψ = (∑ i, (w i ^ 2 + w i) + if ψ = 1 then 2 * (j : ℤ) ^ 2 else 0 : ℤ)) ∧
      (ψ ≠ 1 → ∃ f₀, isNormalizingTriple ℂ_[p] (constantCoeff.mapMatrix.toMonoidHom.comp ρ) (E.map constantCoeff) f₀ ∧ H.map constantCoeff = E.map constantCoeff * f₀ - f₀ * E.map constantCoeff) := by
  have := Module.Finite.of_injective _ F₀.1
  have a : ∀ c, zeroExtensionFromSubgroup ((A * B - B * A) c).1 = br (lw e) (lw f) (zeroExtensionFromSubgroup c.1) := fun c => by
    rw [br, ← (s3 c).1, ← (s3 c).2, ← (s3 _).1, ← (s3 _).2]; exact map_sub (Function.ExtendByZero.linearMap ℂ_[p] _) _ _
  have q1 := fun k => leafWeight_q h F κ0 hξ hu F₀ (t1 k) (s1 k)
  have q2 := leafWeight_q h F κ0 hξ hu F₀ t2 (s3 · |>.1)
  have q3 := leafWeight_q h F κ0 hξ hu F₀ t3 a
  replace hu := congrArg constantCoeff hu
  rw [map_mul, ← intersectionForm_comp_single, map_one] at hu
  generalize constantCoeff ∘ ξ = ξ, constantCoeff u = u at *
  have s : ∀ w, lfM ξ w = 0 → ∃ c, cocycleValuesOnGenerators y ψ c = w := fun w m => (F₀.2 w).1 (by
    split_ifs at k with n
    · rw [n, intersectionForm_one_comp_sub_one]
    · rwa [← k])
  obtain ⟨g1, g2⟩ := weights_sum_and_exists_normalizingTriple s2 he hu _ F₀.1 s ih (ρ := constantCoeff.mapMatrix.toMonoidHom.comp ρ) rfl q1 q2 q3
  have t0 : LinearMap.trace _ _ (A * B - B * A) = 0 := by rw [map_sub, LinearMap.trace_mul_comm, sub_self]
  have b0 : ∀ c, cocycleValuesOnGenerators y ψ c = ψ ∘ y - 1 → A c = 0 ∧ B c = 0 := fun c n => by
    obtain rfl : c = ⟨ψ - 1, Submodule.subset_span ⟨(IsLocallyConstant.continuous z).sub continuous_const, fun u v => by simp; ring⟩⟩ := F₀.1 n
    obtain ⟨N, nl, n⟩ := cr (ψ.ker.map U.subtype) (o.isOpenMap_subtype_val _ (z {1}))
    have z0 : zeroExtensionFromSubgroup (0 : U → ℂ_[p]) = 0 := lex_ext _ (fun _ => rfl) fun _ _ => rfl
    exact ⟨Subtype.ext (zeroExtension_injective ((s3 _).1.trans (((logAction_classFunction_and_coboundary_eq_zero o cr z (fun k m => gf k (by simp [m])) (Pq_zeroExtension_cocycle n nl o _)).2 rfl).trans z0.symm))), Subtype.ext (zeroExtension_injective ((s3 _).2.trans (((logAction_classFunction_and_coboundary_eq_zero o cr z (fun k m => gf k (by simp [m])) (Pq_zeroExtension_cocycle n nl o _)).2 rfl).trans z0.symm)))⟩
  refine ⟨?_, fun n => ?_⟩
  · have ie : ix e f ψ = LinearMap.trace _ _ ((A * B - B * A) ^ 2) := by
      have k := fun c (t : U) => (zeroExtensionFromSubgroup_coe _ t).symm.trans (congrFun (a c) t)
      exact congrArg (fun A => LinearMap.trace _ _ (A ^ 2)) (LinearMap.ext fun c => Subtype.ext (funext fun t =>
        (Classical.epsilon_spec (p := fun A : End ℂ_[p] (ContinuousTwistedCocycles ψ) => ∀ c y, (A c).1 y = br (lw e) (lw f) (zeroExtensionFromSubgroup c.1) y.1) ⟨_, k⟩ c t).trans (k c t).symm))
    obtain ⟨μ, m1, m2, m3, m4⟩ : ∃ μ : ℂ_[p], 2 * μ ^ 2 = (if ψ = 1 then 2 * (j : ℤ) ^ 2 else 0 : ℤ) ∧ (∀ c, cocycleValuesOnGenerators y ψ c = ξ → (A * B - B * A) c = μ • c) ∧ (∀ c, lfM ξ (cocycleValuesOnGenerators y ψ ((A * B - B * A) c)) = -μ * lfM ξ (cocycleValuesOnGenerators y ψ c)) ∧
        ((μ = 0 ∧ ∀ c, lfM ξ (cocycleValuesOnGenerators y ψ c) = 0) ∨ ∃ c, cocycleValuesOnGenerators y ψ c = Pi.single i 1) := by
      split_ifs at k ⊢ with n
      · subst n
        let x' : ContinuousTwistedCocycles (1 : U →* ℂ_[p]) := ⟨fun t => x t, Submodule.subset_span ⟨hx.1.comp continuous_subtype_val, fun u v => by simp [hx.2.2]⟩⟩
        have x1 : zeroExtensionFromSubgroup x'.1 = x := lex_ext _ (fun _ => rfl) hx.2.1
        have x2 : (A * B - B * A) x' = (j : ℂ_[p]) • x' := Subtype.ext (funext fun t => (zeroExtensionFromSubgroup_coe _ t).symm.trans (by rw [a, x1, hj]; simp [x']))
        refine ⟨j, by simp, fun c m => by rw [F₀.1 (a₂ := x') (m.trans k), x2], fun c => ?_, .inr ((F₀.2 _).1 (intersectionForm_one_comp_sub_one _))⟩
        have := bracket_preserves_intersectionForm o cr sf b fa F₀ a t0 x' c
        rw [x2, map_smul, map_smul, show cocycleValuesOnGenerators y 1 x' = ξ from k.symm] at this
        exact (eq_neg_of_add_eq_zero_right this).trans (neg_mul _ _).symm
      · have : ∀ c, lfM ξ (cocycleValuesOnGenerators y ψ c) = 0 := fun c => by rw [k]; exact (F₀.2 _).2 ⟨c, rfl⟩
        exact ⟨0, by simp, fun c m => by simp [b0 c (m.trans k)], fun c => by rw [this, this, mul_zero], .inl ⟨rfl, this⟩⟩
    exact (g1 μ m2 m3 m4).imp fun w o => ⟨o.1, by rw [ie, Int.cast_add, ← m1, o.2]⟩
  rw [if_neg n] at k
  exact g2 (fun c => by rw [k]; exact (F₀.2 _).2 ⟨c, rfl⟩) fun c m => (b0 c (m.trans k)).2
end ProPGrothendieck.VirtuallySolubleAction
