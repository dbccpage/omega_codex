import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.EigensectionSubspace.Minor

namespace AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
noncomputable section

theorem exists_echelon_basis₂ {K V I : Type} [Field K] [AddCommGroup V] [Module K V] (W : Submodule K V) [FiniteDimensional K W]
    (φ : I → V →ₗ[K] K) (hφ : ∀ w ∈ W, (∀ i, φ i w = 0) → w = 0) (n : ℕ) (hn : Module.finrank K W = n) :
    ∃ (ι : Fin n → I) (b : Fin n → V), (∀ k, b k ∈ W) ∧ (∀ l k, φ (ι l) (b k) = if l = k then 1 else 0) ∧
      ∀ w ∈ W, w = ∑ k, φ (ι k) w • b k := by
  classical
  let ψ : I → Module.Dual K W := fun i => (φ i).comp W.subtype
  have hsp : Submodule.span K (Set.range ψ) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra hc
    push Not at hc
    exact hz (Subtype.ext (hφ z z.2 fun i => hc _ ⟨i, rfl⟩))
  obtain ⟨κ, a, -, h1, h2⟩ := exists_linearIndependent' K ψ
  let B0 : Module.Basis κ K (Module.Dual K W) := Module.Basis.mk h2 (by rw [h1, hsp])
  haveI : Finite κ := Module.Finite.finite_basis B0
  haveI : Fintype κ := Fintype.ofFinite κ
  have hc : Fintype.card κ = n := by rw [← Module.finrank_eq_card_basis B0, Subspace.dual_finrank_eq, hn]
  let e : κ ≃ Fin n := Fintype.equivFinOfCardEq hc
  let B := B0.reindex e
  have hB : ∀ l, B l = ψ (a (e.symm l)) := fun l => by simp [B, B0]
  let b : Fin n → W := fun k => (Module.evalEquiv K W).symm (B.coord k)
  have hb : ∀ l k, φ (a (e.symm l)) (b k) = if l = k then 1 else 0 := by
    intro l k
    have : B l (b k) = B.coord k (B l) := Module.apply_evalEquiv_symm_apply K W _ _
    rw [hB] at this
    show ψ (a (e.symm l)) (b k) = _
    rw [this, ← hB, Module.Basis.coord_apply, B.repr_self, Finsupp.single_apply]
  refine ⟨fun l => a (e.symm l), fun k => b k, fun k => (b k).2, hb, fun w hw => ?_⟩
  have h3 : ∀ f : Module.Dual K W, f (⟨w, hw⟩ - ∑ k, φ (a (e.symm k)) w • b k) = 0 := by
    intro f
    rw [← B.sum_repr f, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [LinearMap.smul_apply, hB]
    have : ψ (a (e.symm l)) (⟨w, hw⟩ - ∑ k, φ (a (e.symm k)) w • b k) = 0 := by
      have h4 : ∀ k, ψ (a (e.symm l)) (b k) = if l = k then 1 else 0 := hb l
      simp only [map_sub, map_sum, map_smul, h4, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      exact sub_self _
    rw [this, smul_zero]
  have h5 := congrArg Subtype.val (sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff K _).1 h3))
  simpa using h5

theorem derivation_prod_eq_sum_update {A ι : Type} [CommRing A] [DecidableEq ι] (S : Subring A) (d : A → A) (d1 : d 1 = 0)
    (hm : ∀ a ∈ S, ∀ b ∈ S, d (a * b) = a * d b + b * d a) (f : ι → A) (hf : ∀ i, f i ∈ S) (t : Finset ι) :
    d (∏ i ∈ t, f i) = ∑ i ∈ t, ∏ j ∈ t, Function.update f i (d (f i)) j := by
  induction t using Finset.induction_on with
  | empty => simpa using d1
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, hm _ (hf i) _ (prod_mem fun j _ => hf j), ih, Finset.sum_insert hi,
      Finset.prod_insert hi, Function.update_self, add_comm, Finset.mul_sum]
    congr 1
    · rw [mul_comm, Finset.prod_update_of_notMem hi]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hi, Function.update_of_ne (show i ≠ j by rintro rfl; exact hi hj)]

theorem derivation_finset_sum₂ {A ι : Type} [CommRing A] (S : Subring A) (d : A → A) (d0 : d 0 = 0)
    (ha : ∀ a ∈ S, ∀ b ∈ S, d (a + b) = d a + d b) (f : ι → A) (hf : ∀ i, f i ∈ S) (t : Finset ι) :
    d (∑ i ∈ t, f i) = ∑ i ∈ t, d (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using d0
  | insert i t hi ih => rw [Finset.sum_insert hi, ha _ (hf i) _ (sum_mem fun j _ => hf j), ih, Finset.sum_insert hi]

theorem derivation_det_eq_sum_updateCol₂ {A : Type} [CommRing A] {n : ℕ} (S : Subring A) (d : A → A) (d0 : d 0 = 0) (d1 : d 1 = 0)
    (dn : d (-1) = 0) (ha : ∀ a ∈ S, ∀ b ∈ S, d (a + b) = d a + d b)
    (hm : ∀ a ∈ S, ∀ b ∈ S, d (a * b) = a * d b + b * d a) (F : Matrix (Fin n) (Fin n) A) (hF : ∀ i j, F i j ∈ S) :
    d F.det = ∑ k, (F.updateCol k fun r => d (F r k)).det := by
  simp only [Matrix.det_apply']
  have hs : ∀ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : A) ∈ S ∧ d ((Equiv.Perm.sign σ : ℤ) : A) = 0 :=
    fun σ => ⟨intCast_mem _ _, by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, d1, dn]⟩
  rw [derivation_finset_sum₂ S d d0 ha _ fun σ => mul_mem (hs σ).1 (prod_mem fun i _ => hF _ _), Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hm _ (hs σ).1 _ (prod_mem fun i _ => hF _ _), (hs σ).2, mul_zero, add_zero,
    derivation_prod_eq_sum_update S d d1 hm _ (fun i => hF _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = k
  · subst h; simp
  · simp [Matrix.updateCol_apply, h]

theorem sum_det_updateCol_eq_trace_mul_det {K : Type} [CommRing K] {n : ℕ} (A Γ : Matrix (Fin n) (Fin n) K) :
    ∑ k, (A.updateCol k fun r => ∑ l, Γ l k * A r l).det = Γ.trace * A.det := by
  rw [Matrix.trace, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Matrix.det_updateCol_sum A k (fun l => Γ l k)

theorem derivedSection_connection_equation {A : Type} [CommRing A] {m : ℕ} (s g g1 dg dg1 : A) (f f1 df df1 : Fin m → A)
    (Γ dΓ C C1 : Matrix (Fin m) (Fin m) A)
    (e1 : (g * s) • f1 + s • Γ.mulVec f = (s * g1) • f + g • f)
    (e2 : (dg * s) • f1 + (g * s) • df1 + s • dΓ.mulVec f + s • Γ.mulVec df =
      (s * dg1) • f + (s * g1) • df + dg • f + g • df)
    (e3 : g • dΓ - dg • Γ + s • (C * Γ - Γ * C) - (g • C1 - (g1 * s) • C) = 0) :
    (g * s) • (g1 • df + g • df1 - dg1 • f - dg • f1 + C1.mulVec f + s • C.mulVec f1) +
      s • Γ.mulVec (g • df - dg • f + s • C.mulVec f) =
      (2 * s * g1 + g) • (g • df - dg • f + s • C.mulVec f) := by
  have h1 := congrArg C.mulVec e1
  have h3 := congrArg (fun M : Matrix (Fin m) (Fin m) A => M.mulVec f) e3
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec] at h1 h3 ⊢
  funext i
  have a1 := congrFun e1 i
  have a2 := congrFun e2 i
  have a3 := congrFun h3 i
  have a4 := congrFun h1 i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at a1 a2 a3 a4 ⊢
  linear_combination g * a2 - s * a3 - 2 * dg * a1 + s * a4

end
end AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace
