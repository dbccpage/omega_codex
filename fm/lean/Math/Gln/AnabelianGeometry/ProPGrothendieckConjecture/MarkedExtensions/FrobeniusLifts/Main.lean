import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.EigenvalueStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
section
variable {p : ℕ} [Fact p.Prime] {U U' V V' : Type} [Group U] [Group U'] [AddCommGroup V] [Module (PadicAlgCl p) V] [AddCommGroup V'] [Module (PadicAlgCl p) V']
  {ρ : U →* Module.End (PadicAlgCl p) V} {ρ' : U' →* Module.End (PadicAlgCl p) V'} (f : U' →* U) (φ : V ≃ₗ[PadicAlgCl p] V') (h : ∀ y v, ρ' y (φ v) = φ (ρ (f y) v))
include h
theorem isIrreducibleWithFiniteDeterminant_of_surjective (s : Function.Surjective f) (i : IsIrreducibleWithFiniteDeterminant ρ) : IsIrreducibleWithFiniteDeterminant ρ' := by
  have e : ∀ y, ρ' y = φ.conj (ρ (f y)) := fun y => LinearMap.ext (φ.surjective.forall.2 fun v => by simp [h])
  obtain ⟨a, m, m0, b⟩ := i
  refine ⟨?_, m, m0, fun x => by rw [e, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, b]⟩
  have : Set.range ρ' = φ.conj.toLinearMap '' Set.range ρ := by
    rw [← s.range_comp, ← Set.range_comp]
    exact congrArg Set.range (funext e)
  rw [this, ← Submodule.map_span, a, Submodule.map_top, LinearEquiv.range]
theorem Eg_map_of_Eg [TopologicalSpace U] [TopologicalSpace U'] (c : Continuous f) {G : Subgroup U} {G' : Subgroup U'} (g : G = G'.map f) {J J'} (j : ∀ y ∈ J', f y ∈ J) {ι x q}
    (e : HasEigenvalueAbsoluteValues G' ι ρ' J' x q) : HasEigenvalueAbsoluteValues G ι ρ J (f x) q := by
  subst g
  refine ⟨fun α a => ?_, fun z μ v z1 z2 z3 z4 => ?_⟩
  · obtain ⟨v, b⟩ := a.exists_hasEigenvector
    exact e.1 α (Module.End.hasEigenvalue_of_hasEigenvector (x := φ v) ⟨Module.End.mem_eigenspace_iff.2 (by rw [h, b.apply_eq_smul, map_smul]), by simpa using b.2⟩)
  rcases e.2 (fun y => φ (z (f y))) μ (φ v) (fun l => (z1 (l ∘ₗ φ.toLinearMap)).comp c.continuousOn fun y m => ⟨y, m, rfl⟩) (fun y m => by rw [z2 _ (j y m), map_zero])
    (fun y m y' m' => by rw [map_mul, z3 _ ⟨y, m, rfl⟩ _ ⟨y', m', rfl⟩, map_add, h])
    (fun y m => by rw [h, h, map_mul, map_mul, map_inv, z4 _ ⟨y, m, rfl⟩, map_add, map_smul, map_sub]) with ⟨u, a⟩ | a | ⟨u, a, b, d⟩
  · obtain ⟨u, rfl⟩ := φ.surjective u
    refine .inl ⟨u, ?_⟩
    rintro _ ⟨y, m, rfl⟩
    exact φ.injective (by rw [map_sub, ← h]; exact a y m)
  · exact .inr (.inl a)
  · obtain ⟨u, rfl⟩ := φ.surjective u
    refine .inr (.inr ⟨u, fun o => a (by rw [o, map_zero]), ?_, φ.injective (by rw [← h, d, map_smul])⟩)
    rintro _ ⟨y, m, rfl⟩
    exact φ.injective (by rw [← h, b y m])
end
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
theorem mem_fixingSubgroup_isOfFinOrder_iff (s : Ω ≃ₐ[K] Ω) : s ∈ fixingSubgroup _ {y : Ω | IsOfFinOrder y} ↔ ∀ y, IsOfFinOrder y → s y = y := mem_fixingSubgroup_iff _
theorem isOfFinOrder_algEquiv_apply (s : Ω ≃ₐ[K] Ω) {y : Ω} (h : IsOfFinOrder y) : IsOfFinOrder (s y) := MonoidHom.isOfFinOrder (s : Ω →* Ω) h
theorem exists_algEquiv_apply_eq_pow_of_isOfFinOrder (s : Ω ≃ₐ[K] Ω) {y : Ω} (h : IsOfFinOrder y) : ∃ a : ℕ, s y = y ^ a := by
  have : NeZero (orderOf y) := ⟨h.orderOf_pos.ne'⟩
  obtain ⟨a, -, e⟩ := (IsPrimitiveRoot.orderOf y).eq_pow_of_pow_eq_one (ξ := s y) (by rw [← map_pow, pow_orderOf_eq_one, map_one])
  exact ⟨a, e.symm⟩
theorem div_mem_fixingSubgroup_isOfFinOrder {s t : Ω ≃ₐ[K] Ω} (h : ∀ y, IsOfFinOrder y → s y = t y) : s / t ∈ fixingSubgroup _ {y : Ω | IsOfFinOrder y} := (mem_fixingSubgroup_isOfFinOrder_iff _).2 fun y a => by
  rw [div_eq_mul_inv, AlgEquiv.mul_apply, h _ (isOfFinOrder_algEquiv_apply _ a), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
theorem commutator_mem_fixingSubgroup_isOfFinOrder (s t : Ω ≃ₐ[K] Ω) : s * t * s⁻¹ * t⁻¹ ∈ fixingSubgroup _ {y : Ω | IsOfFinOrder y} := by
  rw [show s * t * s⁻¹ * t⁻¹ = s * t / (t * s) by rw [div_eq_mul_inv]; group]
  refine div_mem_fixingSubgroup_isOfFinOrder fun y h => ?_
  obtain ⟨a, e⟩ := exists_algEquiv_apply_eq_pow_of_isOfFinOrder s h
  obtain ⟨b, d⟩ := exists_algEquiv_apply_eq_pow_of_isOfFinOrder t h
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, d, map_pow, e, map_pow, d, pow_right_comm]
theorem isClosed_fixingSubgroup_isOfFinOrder [Algebra.IsAlgebraic K Ω] : IsClosed (fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y} : Set (Ω ≃ₐ[K] Ω)) := by
  convert isClosed_biInter (s := {y : Ω | IsOfFinOrder y}) fun y _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := K) y) using 1
  exact Set.ext fun s => (mem_fixingSubgroup_isOfFinOrder_iff s).trans (by simp [AlgEquiv.smul_def])
theorem cy_eq_of_map_isOfFinOrder_eq_pow (p : ℕ) [Fact p.Prime] [IsAlgClosed Ω] (hp : (p : Ω) ≠ 0) (s : Ω ≃ₐ[K] Ω) (q : ℕ) (h : ∀ y, IsOfFinOrder y → s y = y ^ q) : (cy p K Ω s : ℤ_[p]) = q := by
  have : NeZero (p : Ω) := ⟨hp⟩
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have n0 : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have : NeZero (p ^ n) := ⟨n0.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  refine ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (Ω ≃ₐ[K] Ω) Ω s) z hz.pow_eq_one).symm.trans ?_))
  rw [map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ hz.pow_eq_one]
  exact h z (isOfFinOrder_iff_pow_eq_one.2 ⟨_, n0, hz.pow_eq_one⟩)
end
theorem allWeightsForIrreducibleSheaves_of (ba : CompactMatrixGroupFiniteEntryField) (ku : OpenSubgroupsAreCurveGroups) (kf : FrobeniusElementsStatement) (kw : WeightsOnCurveExactConstants) : AllWeightsForIrreducibleSheaves := by
  intro p _ k K Ω _ _ _ _ _ _ _ S B _ _ _ r W pk fg td sf sj ur hG hZ hP hχ
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have pΩ : (p : Ω) ≠ 0 := by simpa using (map_ne_zero ((algebraMap K Ω).comp (algebraMap k K))).2 pk
  obtain ⟨_, ⟨s0, q0, a0, b0⟩, F⟩ := kf k K Ω S _ fg td sf rfl
  have ph : ∀ x q, (x, q) ∈ W.Ph ↔ ∃ s, ∃ n : ℕ, 1 < n ∧ IsFrobeniusOffSet S s n ∧ x = r s ∧ q = n := fun x q => by simp [hP]
  have cm : ∀ x y : B, x * y * x⁻¹ * y⁻¹ ∈ W.G := sj.forall.2 fun s => sj.forall.2 fun t => hG.ge ⟨_, commutator_mem_fixingSubgroup_isOfFinOrder s t, by simp⟩
  refine ⟨⟨fun y m x => by simpa using W.G.mul_mem (cm x y) m⟩, hG ▸ (isClosed_fixingSubgroup_isOfFinOrder.isCompact.image r.continuous).isClosed, hZ, ?_, cm, ⟨(r s0, q0), (ph _ _).2 ⟨s0, q0, a0, b0, rfl, rfl⟩⟩,
    fun x q m => ?_, fun U V _ _ ρ sh => ?_⟩
  · rw [hG]
    rintro _ ⟨s, m, rfl⟩
    exact (hχ s).trans (Units.ext ((cy_eq_of_map_isOfFinOrder_eq_pow p pΩ s 1 fun y a => ((mem_fixingSubgroup_isOfFinOrder_iff s).1 m y a).trans (pow_one y).symm).trans Nat.cast_one))
  · obtain ⟨s, n, a, b, rfl, rfl⟩ := (ph x q).1 m
    obtain ⟨⟨i, hi⟩, f2, f3, f4, f5⟩ := F s n a b
    refine ⟨by exact_mod_cast a, by rw [hχ, cy_eq_of_map_isOfFinOrder_eq_pow p pΩ s n f2]; simp, sj.forall.2 fun t => (ph _ _).2 ⟨_, n, a, f3 t, by simp, rfl⟩,
      fun l l0 => (ph _ _).2 ⟨_, _, one_lt_pow₀ a l0.ne', f4 l, by simp, by simp⟩, ?_, fun y q' m' => ?_⟩
    · refine Subgroup.isOpen_mono (H₁ := Subgroup.map r.toMonoidHom _) ?_ (r.toMonoidHom.isOpenMap_of_sigmaCompact sj r.continuous _ f5)
      refine Subgroup.map_le_iff_le_comap.2 (Subgroup.topologicalClosure_minimal _ (Subgroup.map_le_iff_le_comap.1 ?_) ((Subgroup.isClosed_topologicalClosure _).preimage r.continuous))
      rw [Subgroup.map_sup, MonoidHom.map_zpowers, ← hG]
      exact Subgroup.le_topologicalClosure _
    · obtain ⟨t, n', a', b', rfl, rfl⟩ := (ph y q').1 m'
      obtain ⟨⟨i', hi'⟩, -, -, g4, -⟩ := F t n' a' b'
      have i0 : i ≠ 0 := by rintro rfl; simp [hi] at a
      have i0' : i' ≠ 0 := by rintro rfl; simp [hi'] at a'
      have e : n ^ i' = n' ^ i := by rw [hi, hi', pow_right_comm]
      refine ⟨i', i0'.bot_lt, i, i0.bot_lt, by exact_mod_cast e, hG.ge ⟨s ^ i' / t ^ i, div_mem_fixingSubgroup_isOfFinOrder fun y c => ?_, by simp⟩⟩
      rw [(F _ _ (one_lt_pow₀ a i0') (f4 i')).2.1 y c, (F _ _ (one_lt_pow₀ a' i0) (g4 i)).2.1 y c, e]
  obtain ⟨o, _, cn⟩ := sh
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  have : Pf U := {}
  let b := Module.finBasis (PadicAlgCl p) V
  let σ : U →* Matrix _ _ (PadicAlgCl p) := (LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom.comp ρ
  have sc : Continuous σ := continuous_matrix fun i j => (((cn (b j)).1 (b.coord i)).add (continuous_const (y := b.coord i (b j)))).congr fun x => by
    simp [σ, LinearMap.toMatrixAlgEquiv_apply]
  obtain ⟨L, fl, hL⟩ := ba p U _ σ sc
  obtain ⟨k', K', _, _, _, _, κ, S', e, fg', td', ac', sf', e1, e2⟩ := ku k K Ω S (U.comap r.toMonoidHom) fg td sf (o.preimage r.continuous)
  let f : (AlgebraicClosure K' ≃ₐ[K'] AlgebraicClosure K') →* U := (r.toMonoidHom.subgroupComap U).comp e.toMulEquiv.toMonoidHom
  have hf : ∀ s, (f s : B) = r (e s) := fun _ => rfl
  have fc : Continuous f := (r.continuous.comp (continuous_subtype_val.comp e.continuous)).subtype_mk _
  have fl' : ∀ (x : U) s, r s = x → ∃ t, f t = x ∧ (e t).1 = s := fun x s a =>
    let ⟨t, u⟩ := e.surjective ⟨s, show r s ∈ U from a ▸ x.2⟩
    ⟨t, Subtype.ext (by rw [hf, u]; exact a), by rw [u]⟩
  have f1 : ∀ s, IsFrobeniusOffSet S' s 1 → f s = 1 := fun s a => Subtype.ext (ur _ ((e1 s 1).1 a))
  have g : W.G.subgroupOf U = (fixingSubgroup _ {y : AlgebraicClosure K' | IsOfFinOrder y}).map f := SetLike.ext fun x => ⟨fun m => by
    obtain ⟨s, m, a⟩ := hG.le m
    obtain ⟨t, u, rfl⟩ := fl' x s a
    exact ⟨t, (e2 t).2 m, u⟩, by
    rintro ⟨t, m, rfl⟩
    exact hG.ge ⟨_, (e2 t).1 m, rfl⟩⟩
  obtain ⟨w1, w2⟩ := kw p k' K' S' W.ι _ (σ.comp f) L _ (Matrix.toLinAlgEquiv'.toMulEquiv.toMonoidHom.comp (σ.comp f)) (by simpa using (map_ne_zero κ).2 pk) fg' td' ac' sf' (sc.comp fc) fl
    (fun x => hL _) (fun s a => by rw [MonoidHom.comp_apply, f1 s a, map_one]) rfl fun _ => rfl
  have h : ∀ y v, (Matrix.toLinAlgEquiv'.toMulEquiv.toMonoidHom.comp (σ.comp f)) y (b.equivFun v) = b.equivFun (ρ (f y) v) := fun y v => LinearMap.toMatrix_mulVec_repr b b _ v
  refine ⟨fun d x m => ?_, fun i x q m => ?_⟩
  · obtain ⟨t, n, rfl⟩ := g.le m
    exact (Function.Injective.isOfFinOrder_iff (f := (LinearMap.toMatrixAlgEquiv b).toMulEquiv.toMonoidHom) (LinearMap.toMatrixAlgEquiv b).injective).1 (w1 d t n)
  · obtain ⟨s, n, a, c, d, rfl⟩ := (ph _ q).1 m
    obtain ⟨t, rfl, rfl⟩ := fl' x s d.symm
    exact Eg_map_of_Eg f b.equivFun h fc g f1 (w2 (isIrreducibleWithFiniteDeterminant_of_surjective f b.equivFun h (fun x => let ⟨s, a⟩ := sj x; (fl' x s a).imp fun _ => And.left) i) t n a ((e1 t n).2 c))
end ProPGrothendieck.MarkedExtensions₂.B
