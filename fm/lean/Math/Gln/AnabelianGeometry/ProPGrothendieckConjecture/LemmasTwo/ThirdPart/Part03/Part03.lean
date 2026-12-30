import Mathlib

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
open Module Function Submodule
open scoped Classical
section
variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem t_det [Infinite k] {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I K) (h : M.det ≠ 0) : ∃ f : K →ₗ[k] k, (M.map f).det ≠ 0 := by
  let c := Basis.ofVectorSpace k K
  let L := c.constr k (MvPolynomial.X (R := k))
  by_contra! n
  have e : ∀ x, MvPolynomial.aeval c (L x) = x := LinearMap.congr_fun (c.ext (f₁ := (MvPolynomial.aeval c).toLinearMap ∘ₗ L) (f₂ := .id) fun i => by simp [L])
  have := congrArg (MvPolynomial.aeval c) (MvPolynomial.funext (p := (M.map L).det) (q := 0) fun z => (RingHom.map_det _ _).trans ((n ((MvPolynomial.aeval z).toLinearMap ∘ₗ L)).trans (map_zero _).symm))
  rw [AlgHom.map_det, map_zero] at this
  exact h (.trans (congrArg _ (Matrix.ext fun i j => (e _).symm)) this)
variable {V U W : Type} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W] [Module K W]
theorem linearIndependent_of_dual_contraction {I M : Type} [AddCommGroup M] [Module k M] {b : I → M} (h : LinearIndependent k b) {w : I → W} (G : (K →ₗ[k] k) → W →ₗ[k] M) (e : ∀ f c i, G f (c • w i) = f c • b i) : LinearIndependent K w :=
  linearIndependent_iff'.2 fun s c o i m => (forall_dual_apply_eq_zero_iff k _).1 fun f => linearIndependent_iff'.1 h s (f <| c ·) (by simpa only [map_sum, e, map_zero] using congrArg (G f) o) i m
theorem t_dn [Infinite k] [IsScalarTower k K W] [FiniteDimensional k U] (τ : V →ₗ[k] W) (u : U →ₗ[k] W) (h : LinearIndependent K (τ ∘ Basis.ofVectorSpace k V)) (s : span K (Set.range τ) = span K (Set.range u)) {M : Type} [AddCommGroup M] [Module k M]
    (ι : U →ₗ[k] M) (i : Injective ι) (G : (K →ₗ[k] k) → W →ₗ[k] M) (e : ∀ f c x, G f (c • u x) = f c • ι x) : ∃ (f : _) (ψ : V ≃ₗ[k] U), ∀ v, ι (ψ v) = G f (τ v) := by
  have sp : ∀ {V I : Type} [AddCommGroup V] [Module k V] (τ : V →ₗ[k] W) (b : Basis I k V), span K (Set.range (τ ∘ b)) = span K (Set.range τ) := fun τ b => by
    rw [← span_span_of_tower k, Set.range_comp, ← map_span, b.span_eq, Submodule.map_top, LinearMap.coe_range]
  let b' := finBasis k U
  obtain ⟨B', h'⟩ : ∃ B : Basis _ K (span K (Set.range (u ∘ b'))), ∀ i, (B i).1 = u (b' i) := ⟨_, Basis.coe_span_apply (linearIndependent_of_dual_contraction (b'.linearIndependent.map' ι (LinearMap.ker_eq_bot.2 i)) G fun f c i => e f c _)⟩
  obtain ⟨B, h⟩ : ∃ B : Basis _ K (span K (Set.range (u ∘ b'))), ∀ i, (B i).1 = τ (Basis.ofVectorSpace k V i) := ⟨(Basis.span h).map (LinearEquiv.ofEq _ _ ((sp τ _).trans (s.trans (sp u b').symm))), Basis.coe_span_apply h⟩
  have q := B.indexEquiv B'
  obtain ⟨f, n⟩ := t_det (k := k) (B'.toMatrix (B.reindex q)) (B'.isUnit_det (B.reindex q)).ne_zero
  have z := fun j => congrArg (G f ·.1) (B'.sum_toMatrix_smul_self (B.reindex q) j)
  generalize B'.toMatrix _ = A at n z
  let b := (Basis.ofVectorSpace k V).reindex q
  refine ⟨f, .ofIsUnitDet (f := Matrix.toLin b b' (A.map f)) (v := b) (v' := b') (by simpa using n), LinearMap.congr_fun (b.ext (f₁ := ι ∘ₗ Matrix.toLin b b' (A.map f)) (f₂ := G f ∘ₗ τ) fun j => ?_)⟩
  rw [LinearMap.comp_apply, Matrix.toLin_self]
  simpa [b, e, h, h'] using z j
theorem t_ps [Infinite k] [IsScalarTower k K W] {W₁ M M₁ : Type} [AddCommGroup W₁] [Module k W₁] [Module K W₁] [IsScalarTower k K W₁] [AddCommGroup M] [Module k M] [AddCommGroup M₁] [Module k M₁] (up : V →ₗ[k] W₁) (ι : V →ₗ[k] M₁) (i : Injective ι)
    (G₁ : (K →ₗ[k] k) → W₁ →ₗ[k] M₁) (e₁ : ∀ f c v, G₁ f (c • up v) = f c • ι v) (s₁ : span K (Set.range up) = ⊤) {Y : Submodule k M} (G : (K →ₗ[k] k) → W →ₗ[k] M) (m : ∀ f w, G f w ∈ Y) (h : ∃ u : Y →ₗ[k] W, (∀ f c y, G f (c • u y) = f c • y.1) ∧
      span K (Set.range u) = ⊤ ∧ (∀ w w', (∀ f, G f w = G f w') → w = w') ∧ FiniteDimensional k Y) {ε : End K W} {T : W₁ →ₗ[K] W} (a : ε * ε = ε) (b : ε.range = T.range) (c : Injective T) {E : End k M} (d : ∀ f w, G f (ε w) = E (G f w)) :
    ∃ f, ∀ Ψ, Ψ = G f ∘ₗ T.restrictScalars k ∘ₗ up → Injective Ψ ∧ (∀ y ∈ Y, E y ∈ Ψ.range) ∧ (∀ v, E (Ψ v) = Ψ v) ∧ ∀ (ρ : End K W) v, Commute ε ρ → G f (ρ (T (up v))) ∈ Ψ.range := by
  obtain ⟨u, e, s, i0, _⟩ := h
  obtain ⟨f₀, o⟩ := Projective.exists_dual_eq_one k (one_ne_zero (α := K))
  have e' : ∀ f y, G f (u y) = f 1 • y.1 := fun f y => one_smul K (u y) ▸ e f 1 y
  let U := ((E - 1) ∘ₗ Y.subtype).ker
  have z : ∀ f w, ∃ x : U, x.1.1 = G f (ε w) := fun f w => ⟨⟨⟨_, m f (ε w)⟩, sub_eq_zero.2 ((d f _).symm.trans (congrArg _ (LinearMap.congr_fun a w)))⟩, rfl⟩
  have t : ∀ w, ε (T w) = T w := fun w => by obtain ⟨x, o⟩ := b.ge ⟨w, rfl⟩; rw [← o]; exact LinearMap.congr_fun a x
  obtain ⟨f, ψ, g⟩ := t_dn (T.restrictScalars k ∘ₗ up) (u ∘ₗ U.subtype) ((linearIndependent_of_dual_contraction ((Basis.ofVectorSpace k V).linearIndependent.map' ι (LinearMap.ker_eq_bot.2 i)) G₁ fun f c _ => e₁ f c _).map' T (LinearMap.ker_eq_bot.2 c)) (by
    rw [LinearMap.coe_comp, Set.range_comp, LinearMap.coe_restrictScalars, ← map_span, s₁, Submodule.map_top, ← b, ← Submodule.map_top, ← s, map_span]
    refine congrArg _ (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact (z f₀ (u y)).imp fun x q => i0 _ _ fun f => (e' f _).trans (by simp [q, d, e', o])
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x.1, rfl⟩, i0 _ _ fun f => by rw [d, e', map_smul, show E x.1.1 = x.1.1 from sub_eq_zero.1 x.2]; exact (e' f _).symm⟩) (Y.subtype ∘ₗ U.subtype) (Subtype.val_injective.comp Subtype.val_injective) G fun f c x => e f c x.1
  have r : ∀ f' w, ∃ v, G f (T (up v)) = G f' (ε w) := fun f' w => let ⟨x, q⟩ := z f' w; ⟨ψ.symm x, (g _).symm.trans (by rw [ψ.apply_symm_apply]; exact q)⟩
  refine ⟨f, ?_⟩
  rintro _ rfl
  exact ⟨fun v v' q => ψ.injective (Subtype.ext (Subtype.ext ((g v).trans (q.trans (g v').symm)))), fun y q => (r f₀ (u ⟨y, q⟩)).imp fun v x => x.trans (by rw [d, e', o, one_smul]), fun v => (d f _).symm.trans (congrArg _ (t _)),
    fun ρ v q => (r f (ρ (T (up v)))).imp fun _ x => x.trans (congrArg _ ((LinearMap.congr_fun q _).trans (congrArg ρ (t _))))⟩
end
theorem t_lt {l : ℕ} [Fact l.Prime] {V T I : Type} [AddCommGroup V] [Module ℚ_[l] V] [Module ℤ_[l] V] [IsScalarTower ℤ_[l] ℚ_[l] V] [Finite I] (φ : V →ₗ[ℚ_[l]] T → ℚ_[l]) (x : I → T) (i : ∀ v, (∀ i, φ v (x i) = 0) → v = 0)
    (b : ∀ v, ∃ c, ∀ t, ‖φ v t‖ ≤ c) : ∃ Λ : Submodule ℤ_[l] V, Λ.FG ∧ span ℚ_[l] (Λ : Set V) = ⊤ ∧ ∀ v, v ∈ Λ ↔ ∀ t, ‖φ v t‖ ≤ 1 := by
  let Λ := (Submodule.pi .univ fun _ => (1 : Submodule ℤ_[l] ℚ_[l])).comap (φ.restrictScalars ℤ_[l])
  have m : ∀ v, v ∈ Λ ↔ ∀ t, ‖φ v t‖ ≤ 1 := fun v => forall_congr' fun t => ⟨fun h => by obtain ⟨z, e⟩ := mem_one.1 (h trivial); exact (congrArg norm e).ge.trans z.2, fun h _ => mem_one.2 ⟨⟨_, h⟩, rfl⟩⟩
  refine ⟨Λ, fg_of_fg_map_injective (LinearMap.funLeft _ _ x ∘ₗ φ.restrictScalars ℤ_[l]) ((injective_iff_map_eq_zero _).2 fun v o => i v (congrFun o)) ((fg_pi fun _ => fg_span_singleton (1 : ℚ_[l])).of_le ?_), top_unique fun v _ => ?_, m⟩
  · rintro _ ⟨v, h, rfl⟩ t _
    exact one_eq_span_one_set (R := ℤ_[l]) (A := ℚ_[l]) ▸ h (x t) trivial
  obtain ⟨c, h⟩ := b v
  obtain ⟨z, o⟩ := NormedField.exists_lt_norm ℚ_[l] (max c 0)
  have z0 := (le_max_right _ _).trans_lt o
  rw [← smul_inv_smul₀ (norm_pos_iff.1 z0) v]
  exact smul_mem _ _ (subset_span ((m _).2 fun t => by rw [map_smul, Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ z0]; exact (h t).trans ((le_max_left _ _).trans o.le)))
theorem averaging_projector_onto_range_sub_one₂ {k H : Type} [Field k] [CharZero k] [AddCommGroup H] [Module k H] (d : End k H) {p : ℕ} (p0 : p ≠ 0) (h : d ^ p = 1) : (∀ (m : ℕ) v, (d ^ m) v - v ∈ (d - 1).range) ∧ ∀ P, P = ∑ t ∈ .range p, (((if t = 0 then 1 else 0) - (p : ℚ)⁻¹ : ℚ) : k) • d ^ t →
    (∀ v, P v ∈ (d - 1).range) ∧ ∀ v ∈ (d - 1).range, P v = v := by
  have a : ∀ (m : ℕ) v, (d ^ m) v - v ∈ (d - 1).range := fun m v => ⟨_, LinearMap.congr_fun (mul_geom_sum d m) v⟩
  refine ⟨a, fun P e => ?_⟩
  replace e : P = 1 - (p : k)⁻¹ • ∑ t ∈ .range p, d ^ t := by simp [e, sub_smul, apply_ite (Rat.cast (K := k)), Finset.smul_sum, Nat.pos_of_ne_zero p0]
  refine ⟨fun v => ?_, ?_⟩
  · convert neg_mem (smul_mem _ (p : k)⁻¹ (sum_mem fun t (_ : t ∈ Finset.range p) => a t v))
    simp [e, smul_sub, ← Nat.cast_smul_eq_nsmul k, p0]
  · rintro _ ⟨v, rfl⟩
    rw [e, LinearMap.sub_apply, LinearMap.smul_apply, ← End.mul_apply (∑ t ∈ _, _), geom_sum_mul, h]; simp
theorem t_fin {k H M Δ : Type} [Field k] [CharZero k] [AddCommGroup H] [Module k H] [AddCommGroup M] [Module k M] [Group Δ] {d : End k H} {p : ℕ} (p0 : p ≠ 0) (h : d ^ p = 1) {Ψ : H →ₗ[k] M} (R : Δ → End k M) (δ : Δ) {E : End k M} (r : ∀ γ v, R γ (Ψ v) ∈ Ψ.range)
    (r1 : ∀ v, R 1 (Ψ v) = Ψ v) (m : ∀ γ γ' v, R (γ' * γ) (Ψ v) = R γ' (R γ (Ψ v))) (a : ∀ v, R δ (Ψ v) = Ψ (d v)) (b : ∀ v, E (Ψ v) = Ψ v) {γ} (c : ∃ n, ∃ e : ℕ, (∀ v, R n (Ψ v) = Ψ v) ∧ γ * δ = n * (δ ^ e * γ)) :
    (∀ v : (d - 1).range, ∃ v' : (d - 1).range, Ψ v' = R γ (Ψ v) ∧ R γ⁻¹ (Ψ v') = Ψ v) ∧ ∀ P, P = (∑ t ∈ .range p, (((if t = 0 then 1 else 0) - (p : ℚ)⁻¹ : ℚ) : k) • R δ ^ t) * E →
      (∀ y, E y ∈ Ψ.range → ∃ v : (d - 1).range, Ψ v = P y) ∧ ∀ v : (d - 1).range, P (Ψ v) = Ψ v := by
  obtain ⟨f, g⟩ := averaging_projector_onto_range_sub_one₂ d p0 h
  obtain ⟨g1, g2⟩ := g _ rfl
  have w : ∀ (t : ℕ) v, (R δ ^ t) (Ψ v) = Ψ ((d ^ t) v) ∧ R (δ ^ t) (Ψ v) = Ψ ((d ^ t) v) := fun t => t.rec (by simp [r1]) fun t i v => by simp only [pow_succ, End.mul_apply, m, a, i, and_self]
  refine ⟨?_, fun P e => ⟨fun y ⟨v, o⟩ => ⟨⟨_, g1 v⟩, by simp [e, ← o, w]⟩, fun v => .trans (by simp [e, b, w]) (congrArg Ψ (g2 _ v.2))⟩⟩
  rintro ⟨_, v, rfl⟩
  obtain ⟨n, e, c1, c2⟩ := c
  obtain ⟨u, o⟩ := r γ v
  have q : Ψ ((d ^ e) u - u) = R γ (Ψ ((d - 1) v)) := by rw [LinearMap.sub_apply, map_sub, map_sub, map_sub, ← a, ← m, c2, m, m, End.one_apply, ← o, (w e u).2, c1]
  exact ⟨⟨_, f e u⟩, q, by rw [q, ← m, inv_mul_cancel, r1]⟩
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
