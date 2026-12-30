import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FixedFields.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FiniteStabilizer

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

omit [CharZero k] [IsAlgClosed k] in
theorem algEquiv_apply_const {M : CoordinatisedFunctionField k} (γ : M.F ≃ₐ[RatFunc k] M.F) (c : k) : γ (M.κ c) = M.κ c := by
  show γ (algebraMap k M.F c) = algebraMap k M.F c
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) M.F, γ.commutes]

omit [CharZero k] [IsAlgClosed k] in
theorem exists_eigenfunction_of_character {M : CoordinatisedFunctionField k} (D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)) (ψ : D →* k) :
    ∃ u : M.F, u ≠ 0 ∧ ∀ γ : D, γ.1 u = M.κ (ψ γ) * u := by
  haveI : Fintype D := Fintype.ofFinite D
  have hli := (linearIndependent_monoidHom M.F M.F).comp (fun γ : D => (γ.1 : M.F →* M.F))
    (fun a b h => Subtype.ext (AlgEquiv.ext fun z => DFunLike.congr_fun h z))
  have hex : ∃ f : M.F, ∑ γ : D, M.κ (ψ γ⁻¹) * γ.1 f ≠ 0 := by
    by_contra hn
    push Not at hn
    have := Fintype.linearIndependent_iff.mp hli (fun γ => M.κ (ψ γ⁻¹)) (by
      funext f
      simpa [Finset.sum_apply] using hn f) 1
    simp at this
  obtain ⟨f, hf⟩ := hex
  refine ⟨_, hf, fun δ => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft δ) _ _ fun γ => ?_
  rw [map_mul, algEquiv_apply_const, ← mul_assoc, ← map_mul, ← map_mul]
  have hc : ψ (δ * ((Equiv.mulLeft δ) γ)⁻¹) = ψ γ⁻¹ := by
    rw [map_mul, mul_comm, ← map_mul]; simp
  rw [hc]; rfl

omit [IsAlgClosed k] in
theorem isGalois_of_mem_range_iff_fixed {M L : CoordinatisedFunctionField k} {D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)} {i : L.F →ₐ[RatFunc k] M.F}
    (hi : ∀ f, f ∈ i.range ↔ ∀ γ ∈ D, γ f = f) :
    letI := i.toRingHom.toAlgebra
    IsScalarTower (RatFunc k) L.F M.F ∧ IsScalarTower k L.F M.F ∧ FiniteDimensional L.F M.F ∧ IsGalois L.F M.F ∧
      ∃ φ : D ≃* (M.F ≃ₐ[L.F] M.F), ∀ γ f, φ γ f = γ.1 f := by
  letI := i.toRingHom.toAlgebra
  haveI h1 : IsScalarTower (RatFunc k) L.F M.F := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  haveI h2 : IsScalarTower k L.F M.F := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) M.F, IsScalarTower.algebraMap_apply k (RatFunc k) L.F,
      ← IsScalarTower.algebraMap_apply (RatFunc k) L.F M.F]
  haveI h3 : FiniteDimensional L.F M.F := Module.Finite.of_restrictScalars_finite (RatFunc k) _ _
  let φ : D →* (M.F ≃ₐ[L.F] M.F) :=
    { toFun := fun γ => { γ.1.toRingEquiv with commutes' := fun a => (hi _).1 ⟨a, rfl⟩ γ.1 γ.2 }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨h1, h2, h3, ?_, MulEquiv.ofBijective φ ⟨fun a b h => Subtype.ext (AlgEquiv.ext fun z => DFunLike.congr_fun h z), fun σ => ?_⟩, fun _ _ => rfl⟩
  · apply IsGalois.of_fixedField_eq_bot
    rw [eq_bot_iff]
    intro f hf
    rw [IntermediateField.mem_fixedField_iff] at hf
    obtain ⟨a, ha⟩ := (hi f).2 fun γ hγ => hf (φ ⟨γ, hγ⟩) trivial
    exact ⟨a, ha⟩
  · refine ⟨⟨σ.restrictScalars (RatFunc k), ?_⟩, AlgEquiv.ext fun _ => rfl⟩
    rw [← IntermediateField.fixingSubgroup_fixedField D, IntermediateField.mem_fixingSubgroup_iff]
    intro f hf
    rw [IntermediateField.mem_fixedField_iff] at hf
    obtain ⟨a, rfl⟩ := (hi f).2 hf
    exact σ.commutes a

theorem ord_fixedField_eq_card_stabilizer_mul_ord {M L : CoordinatisedFunctionField k} {D : Subgroup (M.F ≃ₐ[RatFunc k] M.F)} {i : L.F →ₐ[RatFunc k] M.F}
    (hi : ∀ f, f ∈ i.range ↔ ∀ γ ∈ D, γ f = f) {P : M.FunctionFieldPlace} {R : L.FunctionFieldPlace} (h : ∀ f, f ∈ R.1 ↔ i f ∈ P.1) (f : L.F) :
    ord P (i f) = Nat.card {γ : D // ∀ f, γ.1 f ∈ P.1 ↔ f ∈ P.1} * ord R f := by
  letI := i.toRingHom.toAlgebra
  obtain ⟨h1, h2, h3, h4, φ, hφ⟩ := isGalois_of_mem_range_iff_fixed hi
  have hc : P.1.comap (algebraMap L.F M.F) = R.1 := ValuationSubring.ext _ _ fun z => (h z).symm
  obtain ⟨t, ht⟩ := exists_isUnif_thm R
  have e1 := ord_algebraMap_eq_ramification_mul hc ht f
  have e2 := (card_placeDecompositionGroup hc ht).1
  have e3 := one_le_ord_algebraMap_uniformizer hc ht
  have e4 : Nat.card {γ : D // ∀ f, γ.1 f ∈ P.1 ↔ f ∈ P.1} = Nat.card (placeDecompositionGroup₂ (F := L.F) P) :=
    Nat.card_congr (φ.toEquiv.subtypeEquiv fun γ => forall_congr' fun z => by
      show _ ↔ (z ∈ P.1 ↔ φ γ z ∈ P.1)
      rw [hφ]; exact Iff.comm)
  rw [e4, e2, Int.toNat_of_nonneg (by omega)]
  exact e1

section
variable {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] [Algebra (RatFunc k) E]
  [FiniteDimensional (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E] [IsScalarTower k F E]

theorem eigenvalue_eq_pow_ord {W : Place k E} {σ : E ≃ₐ[F] E} (hσ : stabilisesPlace W σ) {s : E} (hs : IsUnif W s) {ω : k}
    (hω : hasValueAt₄ W (σ s / s) ω) {u : E} (hu : u ≠ 0) {c : k} (hc : σ u = algebraMap k E c * u) : c = ω ^ ord W u := by
  have key : ∀ (u : E) (c : k) (m : ℕ), u ≠ 0 → σ u = algebraMap k E c * u → ord W u = m → c = ω ^ m := by
    intro u c m hu hc hm
    have hsm : s ^ m ≠ 0 := pow_ne_zero _ hs.1
    have hov : ord W (u / s ^ m) = 0 := by rw [ord_div W hu hsm, ord_pow, ord_unif W hs, hm]; ring
    obtain ⟨b, hb⟩ := exists_hasValueAt W (by rw [mem_iff_ord, hov])
    have hb0 := value_ne_zero_of_ord_eq_zero hb (div_ne_zero hu hsm) hov
    have hσs0 : σ s ≠ 0 := (_root_.map_ne_zero σ).mpr hs.1
    have heq : σ (u / s ^ m) * (σ s / s) ^ m = algebraMap k E c * (u / s ^ m) := by
      rw [map_div₀, hc, map_pow, div_pow]
      field_simp
    have h1 := hasValueAt_mul₂ (hasValueAt_map_of_stabilisesPlace hσ hb) (hasValueAt_pow₂ hω m)
    rw [heq] at h1
    have h2 := hasValueAt_unique h1 (hasValueAt_mul₂ (hasValueAt_const W c) hb)
    exact mul_right_cancel₀ hb0 (by rw [← h2, mul_comm])
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (ord W u)
  · rw [hm, zpow_natCast]; exact key u c m hu hc hm
  · have := key u⁻¹ c⁻¹ m (inv_ne_zero hu) (by rw [map_inv₀, map_inv₀, hc, mul_inv]) (by rw [ord_inv, hm, neg_neg])
    rw [hm, zpow_neg, zpow_natCast, ← this, inv_inv]

theorem value_pow_apply_div_eq_pow {W : Place k E} {σ : E ≃ₐ[F] E} (hσ : stabilisesPlace W σ) {s : E} (hs : s ≠ 0) {ω : k}
    (hω : hasValueAt₄ W (σ s / s) ω) (n : ℕ) : hasValueAt₄ W ((σ ^ n) s / s) (ω ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, AlgEquiv.one_apply, div_self hs]; exact hasValueAt_one W
  | succ i ih => rw [pow_succ' σ, pow_succ ω]; exact hasValueAt_ratio_mul hσ hs hω ih

theorem exists_stabilizer_generator_eigenvalue {p : ℕ} (hp : 0 < p) (hx : ∀ σ : E ≃ₐ[F] E, σ ^ p = 1) {ζ : k} (hζ : IsPrimitiveRoot ζ p)
    {W : Place k E} {V : Place k F} (h : W.1.comap (algebraMap F E) = V.1) :
    ∃ x : E ≃ₐ[F] E, (∀ σ, σ ∈ Subgroup.zpowers x ↔ stabilisesPlace W σ) ∧ ∀ (u : E) (g : F) (c : k), u ≠ 0 →
      algebraMap F E g = u ^ p → x u = algebraMap k E c * u → c = ζ ^ ord V g := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨s, hs⟩ := exists_isUnif_thm W
  have he := one_le_ord_algebraMap_uniformizer h ht
  have h2 := exists_hasValueAt_ratio_pow_eq_one h ht hs
  have h4 := exists_stabilisesPlace_of_pow_eq_one h ht hs
  have ho := ord_algebraMap_eq_ramification_mul h ht
  obtain ⟨e, hE⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans he)
  rw [hE] at he h2 h4 ho
  rw [Int.toNat_natCast] at h2 h4
  have he0 : 0 < e := by omega
  haveI : NeZero (e : k) := ⟨Nat.cast_ne_zero.mpr he0.ne'⟩
  haveI : NeZero e := ⟨he0.ne'⟩
  have hd : e ∣ p := by
    obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k e
    obtain ⟨σ, hσ, hv⟩ := h4 η hη.pow_eq_one
    have := value_pow_apply_div_eq_pow hσ hs.1 hv p
    rw [hx, AlgEquiv.one_apply, div_self hs.1] at this
    exact hη.dvd_of_pow_eq_one _ (hasValueAt_unique this (hasValueAt_one W))
  obtain ⟨d, rfl⟩ := hd
  have hω : IsPrimitiveRoot (ζ ^ d) e := hζ.pow hp (mul_comm _ _)
  obtain ⟨x, hxD, hv⟩ := h4 _ hω.pow_eq_one
  refine ⟨x, fun σ => ⟨fun hσ => (Subgroup.zpowers_le_of_mem (show x ∈ placeDecompositionGroup₂ (F := F) W from hxD)) hσ, fun hσ => ?_⟩,
    fun u g c hu hg hc => ?_⟩
  · obtain ⟨c, hc, hcv⟩ := h2 σ⁻¹ (stabilisesPlace_inv hσ)
    obtain ⟨j, -, hj⟩ := hω.eq_pow_of_pow_eq_one (ξ := c⁻¹) (by rw [inv_pow, hc, inv_one])
    have hc0 : c ≠ 0 := by rintro rfl; rw [zero_pow he0.ne'] at hc; exact zero_ne_one hc
    have e2 := hasValueAt_ratio_mul (stabilisesPlace_inv hσ) hs.1 hcv (value_pow_apply_div_eq_pow hxD hs.1 hv j)
    rw [hj, inv_mul_cancel₀ hc0] at e2
    have e3 := eq_one_of_hasValueAt_ratio_one hs _ (stabilisesPlace_mul (stabilisesPlace_inv hσ) ((placeDecompositionGroup₂ (F := F) W).pow_mem hxD j)) e2
    rw [inv_mul_eq_one.mp e3]
    exact Subgroup.npow_mem_zpowers x j
  · have e1 := ho g
    rw [hg, ord_pow] at e1
    push_cast at e1
    rw [mul_assoc] at e1
    rw [eigenvalue_eq_pow_ord hxD hs hv hu hc, ← mul_left_cancel₀ (by omega) e1, zpow_mul, zpow_natCast]
end
end ProPGrothendieck.NodalCurveReduction
