import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Roots.FlagStep

noncomputable section
namespace ProPGrothendieck.SO.F
open Module MulAction Matrix
open scoped Pointwise
variable {Λ F V Γ J : Type} [CommRing Λ] [IsDomain Λ]
theorem tr_gcd [WfDvdMonoid Λ] (f : J → Λ) {y₀} (n : f y₀ ≠ 0) : ∃ (γ : Λ) (w : J → Λ), (∀ y, f y = w y * γ) ∧ ∀ q, (∀ y, q ∣ w y) → IsUnit q := by
  obtain ⟨a, ⟨γ, e, d⟩, mi⟩ := wellFounded_dvdNotUnit.has_min {a | ∃ γ, f y₀ = γ * a ∧ ∀ y, γ ∣ f y} ⟨f y₀, 1, by simp⟩
  choose w hw using d
  refine ⟨γ, w, fun y => (hw y).trans (mul_comm _ _), fun q o => by_contra fun u => ?_⟩
  obtain ⟨b, hb⟩ := o y₀
  have g0 : γ ≠ 0 := left_ne_zero_of_mul (e ▸ n)
  exact mi b ⟨γ * q, by rw [hw, hb, mul_assoc], fun y => hw y ▸ mul_dvd_mul_left γ (o y)⟩ ⟨fun z => n (by simp [hw, hb, z]), q, u, by rw [mul_left_cancel₀ g0 (e.symm.trans (hw _)), hb, mul_comm]⟩
theorem tr_rep {ι : Type} [Fintype ι] [Field F] [AddCommGroup V] [Module F V] {W : Submodule F V} (m : Basis ι F W) (φ : Dual F V) (x : W) : φ x = ∑ i, φ (m i) * m.repr x i :=
  (congrArg (fun v : W => φ v) (m.sum_repr x).symm).trans (by simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, mul_comm])
variable [TopologicalSpace Λ] [IsTopologicalRing Λ] [CompactSpace Λ] [T2Space Λ]
theorem tr_div {X : Type} [TopologicalSpace X] {f : X → Λ} {a : Λ} (n : a ≠ 0) (h : Continuous fun x => f x * a) : Continuous f :=
  ((continuous_mul_const a).isClosedEmbedding (mul_left_injective₀ n)).isInducing.continuous_iff.2 h
variable [Field F] [Algebra Λ F] [IsFractionRing Λ F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MulSemiringAction Γ Λ] [ContinuousSMul Γ Λ]
  [MulSemiringAction Γ F] [DistribMulAction Γ V] [SMulDistribClass Γ F V] [TopologicalSpace J] [MulAction Γ J] [ContinuousSMul Γ J] (ev : J → Dual F V)
variable (Λ Γ) in
structure trC : Prop where
  al : ∀ (g : Γ) (a : Λ), algebraMap Λ F (g • a) = g • algebraMap Λ F a
  inj : ∀ v ≠ 0, ∃ y, ev y v ≠ 0
  eq : ∀ (g : Γ) v y, ev y (g • v) = g • ev (g⁻¹ • y) v
  int : ∀ v, ∃ b ≠ 0, ∃ c : J → Λ, Continuous c ∧ ∀ y, algebraMap Λ F (c y) = ev y (algebraMap Λ F b • v)
variable {ev} (H : trC Λ Γ ev)
include H
omit [CompactSpace Λ] in
theorem tr_cl (W : Submodule F V) : IsClosed (trS Γ W : Set Γ) := by
  have ij := IsFractionRing.injective Λ F
  have k v : IsClosed {g : Γ | g • v ∈ W} := by
    obtain ⟨b, b0, c, cc, e⟩ := H.int v
    have : ∀ φ ∈ Submodule.span F (Set.range ev), ∃ a ≠ 0, ∃ C : Γ → Λ, Continuous C ∧ ∀ g, algebraMap Λ F (C g) = algebraMap Λ F a * φ (g • algebraMap Λ F b • v) := fun φ m => by
      induction m using Submodule.span_induction with
      | mem φ m => obtain ⟨y, rfl⟩ := m; exact ⟨1, one_ne_zero, fun g => g • c (g⁻¹ • y), by fun_prop, fun g => by rw [H.al, e, H.eq, map_one, one_mul]⟩
      | zero => exact ⟨1, one_ne_zero, 0, continuous_const, by simp⟩
      | add φ ψ _ _ i j =>
        obtain ⟨a, a0, C, c1, e1⟩ := i
        obtain ⟨a', a1, C', c2, e2⟩ := j
        exact ⟨_, mul_ne_zero a0 a1, fun g => a' * C g + a * C' g, by fun_prop, fun g => by simp only [map_add, map_mul, e1, e2, LinearMap.add_apply]; ring⟩
      | smul f φ _ i =>
        obtain ⟨a, a0, C, c1, e1⟩ := i
        obtain ⟨x, y, y0, rfl⟩ := IsFractionRing.div_surjective Λ f
        have := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := F) y0
        exact ⟨_, mul_ne_zero a0 (nonZeroDivisors.ne_zero y0), fun g => x * C g, by fun_prop, fun g => by simp only [map_mul, e1, LinearMap.smul_apply, smul_eq_mul]; field_simp⟩
    rw [show {g : Γ | g • v ∈ W} = ⋂ φ ∈ W.dualAnnihilator, {g | φ (g • v) = 0} from Set.ext fun g => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).symm.trans (by simp only [Set.mem_iInter, Set.mem_ofPred_eq])]
    refine isClosed_iInter fun φ => isClosed_iInter fun _ => ?_
    obtain ⟨a, a0, C, c1, e1⟩ := this φ ((Submodule.span_eq_top_of_ne_zero (s := Set.range ev) fun z o => (H.inj z o).elim fun y n => ⟨_, ⟨y, rfl⟩, n⟩).ge trivial)
    convert isClosed_eq c1 (continuous_const (y := 0)) using 3 with g
    rw [← ij.eq_iff, e1, smul_distrib_smul]
    simp [map_eq_zero_iff _ ij, a0, b0, smul_eq_zero_iff_eq]
  convert isClosed_biInter (s := W) fun v _ => (k v).inter ((k v).preimage continuous_inv) using 1
  exact Set.ext fun g => tr_s.trans ⟨fun h => Set.mem_biInter fun v m => ⟨(h v).2 m, (h _).1 (by simpa)⟩, fun h v => ⟨fun m => by simpa using (Set.mem_iInter₂.1 h _ m).2, fun m => (Set.mem_iInter₂.1 h _ m).1⟩⟩
omit [SMulDistribClass Γ F V] in
theorem tr_unit [UniqueFactorizationMonoid Λ] (W : Submodule F V) : ∃ u : Γ → Λ, ContinuousOn u (trS Γ W) ∧ u 1 = 1 ∧ ∀ g ∈ trS Γ W, (∀ g' ∈ trS Γ W, u (g * g') = u g * g • u g') ∧
    ∀ (f : End F V) h, (∀ v, f v = g • v) → (∀ a : Λ, g • a = a) → algebraMap Λ F (u g) = (f.restrict (p := W) (q := W) h).det := by
  classical
  have ij := IsFractionRing.injective Λ F
  choose b b0 c cc e using fun i => H.int (finBasis F W i).1
  let m := (finBasis F W).isUnitSMul fun i => IsUnit.mk0 _ ((map_ne_zero_iff _ ij).2 (b0 i))
  replace e : ∀ i y, algebraMap Λ F (c i y) = ev y (m i) := fun i y => by rw [e, Basis.isUnitSMul_apply]; rfl
  let P := fun y : _ → J => (of fun a i => c i (y a)).det
  have eP y : algebraMap Λ F (P y) = (of fun a i => ev (y a) (m i)).det := (RingHom.map_det _ _).trans (congrArg _ (Matrix.ext fun a i => e i _))
  obtain ⟨y₀, n⟩ : ∃ y, P y ≠ 0 := by
    by_contra! o
    have := MultilinearMap.ext_of_span_eq_top (g := fun _ y => (ev y).domRestrict W) (fun _ => Submodule.span_eq_top_of_ne_zero fun z o => (H.inj z fun q => o (Subtype.ext q)).elim fun y n => ⟨_, ⟨y, rfl⟩, n⟩)
      (φ := (detRowAlternating.compLinearMap (m.constr F).symm.toLinearMap).toMultilinearMap) (φ' := 0) fun y => (eP y).symm.trans (by rw [o, map_zero]; rfl)
    have := DFunLike.congr_fun this m.coord
    exact one_ne_zero ((det_one.symm.trans (congrArg det (Matrix.ext fun a i => by simp [one_apply, Finsupp.single_apply, eq_comm]))).trans this)
  obtain ⟨γ, w, hw, pr⟩ := tr_gcd P n
  have g0 : γ ≠ 0 := right_ne_zero_of_mul (hw _ ▸ n)
  have w0 : w y₀ ≠ 0 := left_ne_zero_of_mul (hw _ ▸ n)
  have cw : Continuous w := tr_div g0 (by simp only [← hw]; exact Continuous.matrix_det (continuous_matrix fun a i => (cc i).comp (continuous_apply a)))
  have : ∀ g ∈ trS Γ W, ∃ u, (∀ y, u * w y = g • w (g⁻¹ • y)) ∧ ∀ (f : End F V) h, (∀ v, f v = g • v) → (∀ a : Λ, g • a = a) → algebraMap Λ F u = (f.restrict (p := W) (q := W) h).det := fun g o => by
    let A := of fun i j => m.repr ⟨g • (m j).1, (tr_s.1 o _).2 (m j).2⟩ i
    have q y : algebraMap Λ F (g • w (g⁻¹ • y)) * algebraMap Λ F (g • γ) = algebraMap Λ F (w y) * algebraMap Λ F γ * A.det := by
      rw [← map_mul, ← map_mul, ← smul_mul', ← hw, ← hw, H.al, eP, eP, ← det_mul]
      refine (RingHom.map_det (MulSemiringAction.toRingHom Γ F g) _).trans (congrArg _ (Matrix.ext fun a j => (H.eq g _ (y a)).symm.trans ?_))
      exact (tr_rep m (ev (y a)) ⟨_, (tr_s.1 o _).2 (m j).2⟩).trans (by rw [mul_apply]; rfl)
    have g1 : algebraMap Λ F (g • γ) ≠ 0 := (map_ne_zero_iff _ ij).2 ((smul_ne_zero_iff_ne g).2 g0)
    obtain ⟨x, z, rp, ex⟩ := IsFractionRing.exists_reduced_fraction Λ (algebraMap Λ F γ * A.det / algebraMap Λ F (g • γ))
    rw [IsFractionRing.mk'_eq_div, div_eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors z.2) g1] at ex
    have r y : x * w y = z * g • w (g⁻¹ • y) := ij (mul_right_cancel₀ g1 (by rw [map_mul, map_mul]; linear_combination algebraMap Λ F (w y) * ex - algebraMap Λ F z * q y))
    obtain ⟨z', hz⟩ := (pr z fun y => rp.symm.dvd_of_dvd_mul_left ⟨_, r y⟩).exists_left_inv
    have s y : z' * x * w y = g • w (g⁻¹ • y) := by rw [mul_assoc, r, ← mul_assoc, hz, one_mul]
    refine ⟨_, s, fun f h k t => ?_⟩
    have := q y₀
    rw [← s, t, map_mul, mul_right_comm _ _ A.det, mul_comm _ (algebraMap Λ F (w y₀))] at this
    rw [mul_left_cancel₀ ((map_ne_zero_iff _ ij).2 w0) (mul_right_cancel₀ ((map_ne_zero_iff _ ij).2 g0) this), ← LinearMap.det_toMatrix m]
    exact congrArg _ (Matrix.ext fun i j => by rw [LinearMap.toMatrix_apply]; exact congrArg (m.repr · i) (Subtype.ext (k _).symm))
  choose! u hu hv using this
  refine ⟨u, continuousOn_iff_continuous_domRestrict.2 (tr_div w0 ?_), mul_right_cancel₀ w0 (by simpa using hu 1 (one_mem _) y₀), fun g o => ⟨fun g' o' => mul_right_cancel₀ w0 ?_, hv g o⟩⟩
  · exact Continuous.congr (f := fun g : trS Γ W => g.1 • w (g.1⁻¹ • y₀)) (by fun_prop) fun g => (hu g g.2 y₀).symm
  · rw [hu _ (mul_mem o o'), mul_right_comm, hu g o, ← smul_mul', mul_comm, hu g' o', mul_smul, _root_.mul_inv_rev, mul_smul]
theorem tr_main [UniqueFactorizationMonoid Λ] [CharZero F] {D : Subgroup Γ} [D.Normal] (tv : ∀ d ∈ D, ∀ a : Λ, d • a = a) {S : Set Γ} (sD : S ⊆ D) (cl : ∀ K : Subgroup Γ, IsClosed (K : Set Γ) → S ⊆ K → D ≤ K)
    (nl : ∀ c ∈ ⁅D, D⁆, ∃ n, ∀ v : V, trF (c • ·) (List.replicate n (1 : F)) v = 0) (sp : ∀ e ∈ S, ∃ l : List F, ∀ v : V, trF (e • ·) l v = 0) {k} (m : k ∈ D) (τ : Λ) {b : V} (hb : ∀ g : Γ, g • b = b)
    (n : ∃ v : V, ∀ w, v - (k • w - algebraMap Λ F τ • w) ∉ F ∙ b) : ∃ (K : Subgroup Γ) (u : Γ → Λ) (d : ℕ), IsOpen (K : Set Γ) ∧ d ≠ 0 ∧ k ∈ K ∧ ContinuousOn u K ∧ u k = τ ^ d ∧ ∀ g ∈ K, IsUnit (u g) ∧
      (∀ g' ∈ K, u (g * g') = u g * g • u g') ∧ ∀ a : Λ, (∀ a : Λ, g • a = a) → (∀ v : V, g • v - algebraMap Λ F a • v ∈ F ∙ b) → a ≠ 0 → u g = a ^ d := by
  have ij := IsFractionRing.injective Λ F
  have tF (g : Γ) (t : ∀ a : Λ, g • a = a) (f : F) : g • f = f := by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective Λ f
    rw [smul_div₀', ← H.al, ← H.al, t, t]
  have b1 (g : Γ) v (o : v ∈ F ∙ b) : g • v ∈ F ∙ b := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 o
    rw [smul_distrib_smul, hb]; exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  have b2 : trS Γ (F ∙ b) = ⊤ := eq_top_iff.2 fun g _ => tr_s.2 fun v => ⟨fun o => by simpa using b1 g⁻¹ _ o, b1 g v⟩
  obtain ⟨W₁, l₁, W₂, l₂, g₁, g₂, e⟩ := tr_pair (fun d o => tF d (tv d o)) sD (fun W => cl _ (tr_cl H W)) nl sp m _ _ ⟨b2.ge.trans' le_top, b2 ▸ inferInstance⟩ n
  obtain ⟨u₁, c₁, o₁, h₁⟩ := tr_unit H W₁
  obtain ⟨u₂, c₂, o₂, h₂⟩ := tr_unit H W₂
  have := g₁.2
  have := g₂.2
  have iv g (o : g ∈ trS Γ W₁) : u₁ g * g • u₁ g⁻¹ = 1 := by rw [← (h₁ g o).1 _ (inv_mem o), mul_inv_cancel, o₁]
  have key g (o : g ∈ trS Γ W₁ ⊓ trS Γ W₂) (a : Λ) (t : ∀ a : Λ, g • a = a) (e : ∀ v ∈ W₂, g • v - algebraMap Λ F a • v ∈ W₁) : u₂ g * g • u₁ g⁻¹ = a ^ (finrank F W₂ - finrank F W₁) := by
    let f := trR V (D := .zpowers g) (fun d o => tF d (by obtain ⟨n, rfl⟩ := o; exact fun a => zpow_mem (show g ∈ stabilizer Γ a from t a) n)) ⟨g, Subgroup.mem_zpowers g⟩
    have := ((h₂ g o.2).2 f _ (fun _ => rfl) t).trans ((tr_det f l₂.le (fun v => (tr_s.1 o.1 v).2) (fun v => (tr_s.1 o.2 v).2) e).trans (congrArg (· * _) ((h₁ g o.1).2 f _ (fun _ => rfl) t).symm))
    rw [← map_pow, ← map_mul] at this
    rw [ij this, mul_right_comm, iv g o.1, one_mul]
  refine ⟨trS Γ W₁ ⊓ trS Γ W₂, fun g => u₂ g * g • u₁ g⁻¹, _, Subgroup.isOpen_of_isClosed_of_finiteIndex _ ((tr_cl H W₁).inter (tr_cl H W₂)), Nat.sub_ne_zero_of_lt (Submodule.finrank_lt_finrank_of_lt l₂), ⟨g₁.1 m, g₂.1 m⟩,
    (c₂.mono fun _ o => o.2).mul (continuousOn_id.smul (c₁.comp continuous_inv.continuousOn fun _ o => inv_mem o.1)), key k ⟨g₁.1 m, g₂.1 m⟩ τ (tv k m) e, fun g o => ⟨?_, fun g' o' => ?_, fun a t e _ => key g o a t fun v _ => l₁ (e v)⟩⟩
  · exact (IsUnit.of_mul_eq_one _ (by rw [← (h₂ g o.2).1 _ (inv_mem o.2), mul_inv_cancel, o₂])).mul (.of_mul_eq_one_right _ (iv g o.1))
  · simp only [(h₂ g o.2).1 _ o'.2, _root_.mul_inv_rev, (h₁ _ (inv_mem o'.1)).1 _ (inv_mem o.1), smul_mul', mul_smul, smul_inv_smul]; ring
end ProPGrothendieck.SO.F
