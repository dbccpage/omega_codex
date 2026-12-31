import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.ShortVectorsInLattices
section

open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Filter

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup

theorem den_cpt {A : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    (O : AddSubgroup A) (ho : IsOpen (O : Set A)) (h : ∀ x, ∃ M : ℕ, 0 < M ∧ M • x ∈ O) {s : Set A}
    (hs : IsCompact s) : ∃ M : ℕ, 0 < M ∧ ∀ x ∈ s, M • x ∈ O := by
  refine hs.induction_on ⟨1, one_pos, by simp⟩ (fun _ _ hh ⟨M, a, b⟩ => ⟨M, a, fun x hx => b x (hh hx)⟩)
    (fun _ _ ⟨M, a, b⟩ ⟨M', a', b'⟩ => ⟨M * M', mul_pos a a', fun x hx => ?_⟩) fun x _ => ?_
  · rcases hx with hx | hx
    · rw [mul_comm, mul_smul]; exact nsmul_mem (b x hx) _
    · rw [mul_smul]; exact nsmul_mem (b' x hx) _
  · obtain ⟨M, a, b⟩ := h x
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((ho.preimage (continuous_nsmul M)).mem_nhds b), M, a,
      fun _ hx => hx⟩

section
variable (E : Type) [Field E] [NumberField E]
def finiteIntegralAdeles : Subring (Ad E) where
  carrier := {x | ∀ w, Valued.v (x w) ≤ 1}
  one_mem' w := (map_one _).le
  zero_mem' w := (map_zero _).trans_le zero_le_one
  mul_mem' {x y} hx hy w := by rw [ad_mul, map_mul]; exact mul_le_one' (hx w) (hy w)
  add_mem' {x y} hx hy w := (Valuation.map_add _ _ _).trans (max_le (hx w) (hy w))
  neg_mem' {x} hx w := (Valuation.map_neg _ _).trans_le (hx w)
variable {E}

theorem isOpen_finiteIntegralAdeles : IsOpen (finiteIntegralAdeles E : Set (Ad E)) := hat_open

theorem algebraMap_mem_finiteIntegralAdeles_iff (a : E) : algebraMap E (Ad E) a ∈ finiteIntegralAdeles E ↔ IsIntegral ℤ a := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E a
      fun w => (v_alg w a).symm.trans_le (h w)
    exact y.2
  · intro h w
    exact (v_alg w a).trans_le (w.valuation_le_one (K := E) (⟨a, h⟩ : 𝓞 E))

theorem den_E (a : E) : ∃ M : ℕ, 0 < M ∧ IsIntegral ℤ (M • a) := by
  obtain ⟨y, y0, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
  refine ⟨y.natAbs * y.natAbs, by positivity, ?_⟩
  rw [← natCast_zsmul, Nat.cast_mul, Int.natAbs_mul_self', mul_smul]
  exact h.smul y

theorem den_ad (a : Ad E) : ∃ M : ℕ, 0 < M ∧ M • a ∈ finiteIntegralAdeles E := by
  obtain ⟨c, hc⟩ := (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := E)).exists_mem_open
    (isOpen_finiteIntegralAdeles.preimage (continuous_sub_left a)) ⟨a, by simp⟩
  obtain ⟨M, h, h'⟩ := den_E c
  have := add_mem (nsmul_mem (S := finiteIntegralAdeles E) hc M) ((algebraMap_mem_finiteIntegralAdeles_iff _).2 h')
  exact ⟨M, h, by rwa [map_nsmul, ← nsmul_add, sub_add_cancel] at this⟩

variable [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {ι : Type} [Fintype ι] (e : Module.Basis ι E B)

def Om : AddSubgroup (Ad E ⊗[E] B) where
  carrier := {x | ∀ i, (e.baseChange (Ad E)).repr x i ∈ finiteIntegralAdeles E}
  zero_mem' i := by simp
  add_mem' {x y} hx hy i := by simpa using add_mem (hx i) (hy i)
  neg_mem' {x} hx i := by simpa using hx i

theorem isOpen_adelicBasisLattice : IsOpen (Om e : Set (Ad E ⊗[E] B)) := box_open (e.baseChange (Ad E)).equivFun hat_open
theorem isCompact_adelicBasisLattice : IsCompact (Om e : Set (Ad E ⊗[E] B)) := box_cpt (e.baseChange (Ad E)).equivFun hat_cpt

theorem smul_mem_adelicBasisLattice {a : Ad E} (ha : a ∈ finiteIntegralAdeles E) {x} (hx : x ∈ Om e) : a • x ∈ Om e := fun i => by
  simpa using mul_mem ha (hx i)

theorem exists_nsmul_mem_adelicBasisLattice (x : Ad E ⊗[E] B) : ∃ M : ℕ, 0 < M ∧ M • x ∈ Om e := by
  classical
  choose M h h' using fun i => den_ad ((e.baseChange (Ad E)).repr x i)
  refine ⟨∏ i, M i, Finset.prod_pos fun i _ => h i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_nsmul, Finsupp.smul_apply, mul_smul]
  exact nsmul_mem (h' i) _

theorem exists_nsmul_mem_adelicBasisLattice_of_isCompact {s : Set (Ad E ⊗[E] B)} (hs : IsCompact s) : ∃ M : ℕ, 0 < M ∧ ∀ x ∈ s, M • x ∈ Om e :=
  den_cpt _ (isOpen_adelicBasisLattice e) (exists_nsmul_mem_adelicBasisLattice e) hs

theorem one_tmul_mem_adelicBasisLattice_iff (b : B) : (1 : Ad E) ⊗ₜ[E] b ∈ Om e ↔ ∀ i, IsIntegral ℤ (e.repr b i) :=
  forall_congr' fun i => by rw [← algebraMap_mem_finiteIntegralAdeles_iff]; simp [Algebra.smul_def]

theorem dense_B : DenseRange fun b : B => (1 : Ad E) ⊗ₜ[E] b := by
  let e := Module.finBasis E B
  let φ := linHomeo (e.baseChange (Ad E)).equivFun
  refine (φ.symm.surjective.denseRange.comp (DenseRange.piMap fun _ => AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := E))
    φ.symm.continuous).mono ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨e.equivFun.symm c, φ.injective ?_⟩
  rw [Function.comp, φ.apply_symm_apply]
  ext i : 1
  change (e.baseChange (Ad E)).repr _ i = _
  rw [Module.Basis.baseChange_repr_tmul, ← e.equivFun_apply, LinearEquiv.apply_symm_apply]
  simp [Algebra.smul_def]

theorem fin_bd (M : ℕ) (hM : 0 < M) (c : (E →+* ℂ) → ι → ℝ) :
    {b : B | M • (1 : Ad E) ⊗ₜ[E] b ∈ Om e ∧ ∀ φ : E →+* ℂ, ∀ i, ‖φ (e.repr b i)‖ ≤ c φ i}.Finite := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap E B).injective).1 inferInstance
  refine Set.Finite.of_finite_image (f := fun b => e.equivFun (M • b))
    ((Set.Finite.pi' fun i => Embeddings.finite_of_norm_le E ℂ (M * ∑ φ, |c φ i|)).subset ?_)
    (e.equivFun.injective.comp (nsmul_right_injective hM.ne')).injOn
  rintro _ ⟨b, ⟨h, h'⟩, rfl⟩ i
  rw [← TensorProduct.tmul_smul, one_tmul_mem_adelicBasisLattice_iff] at h
  refine ⟨h i, fun φ => ?_⟩
  beta_reduce
  rw [map_nsmul, Pi.smul_apply, map_nsmul]
  simp only [nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  gcongr
  exact ((h' φ i).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun φ => |c φ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ φ))

theorem fg_of_nsmul_mem_adelicBasisLattice (M : ℕ) (hM : 0 < M) (L : Submodule ℤ B) (h : ∀ b ∈ L, M • (1 : Ad E) ⊗ₜ[E] b ∈ Om e) :
    L.FG := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap E B).injective).1 inferInstance
  let f : L →ₗ[ℤ] (ι → 𝓞 E) := AddMonoidHom.toIntLinearMap
    { toFun := fun b i => ⟨e.repr (M • b.1) i, by
        have := h b b.2
        rw [← TensorProduct.tmul_smul, one_tmul_mem_adelicBasisLattice_iff] at this
        exact this i⟩
      map_zero' := funext fun i => Subtype.ext (by change e.repr (M • 0) i = 0; simp)
      map_add' := fun a b => funext fun i => Subtype.ext (by
        change e.repr (M • (a.1 + b.1)) i = e.repr (M • a.1) i + e.repr (M • b.1) i
        simp [mul_add]) }
  refine Module.Finite.iff_fg.1 (Module.Finite.of_injective f fun a b hab => Subtype.ext ?_)
  exact nsmul_right_injective hM.ne' (e.ext_elem fun i => congrArg Subtype.val (congrFun hab i))

end
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Topology Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement Filter

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup

theorem tr_dual (E : Type) [Field E] [NumberField E] : ∃ D : ℕ, 0 < D ∧ ∀ s : E,
    (∀ a : E, IsIntegral ℤ a → ∃ k : ℤ, Algebra.trace ℚ E (a * s) = k) → IsIntegral ℤ (D • s) := by
  classical
  let d := (Algebra.traceForm ℚ E).dualBasis (traceForm_nondegenerate ℚ E) (integralBasis E)
  choose M h h' using fun i => den_E (d i)
  refine ⟨∏ i, M i, Finset.prod_pos fun i _ => h i, fun s hs => ?_⟩
  rw [← d.sum_repr s, Finset.smul_sum]
  refine IsIntegral.sum _ fun i _ => ?_
  obtain ⟨k, hk⟩ := hs (integralBasis E i) (by rw [integralBasis_apply]; exact Subtype.prop _)
  rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, mul_comm, hk,
    Int.cast_smul_eq_zsmul, smul_comm, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
  exact ((h' i).nsmul _).smul k

section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {ι : Type} [Fintype ι] (e : Module.Basis ι E B) (i₀ : ι) (C : AdConj E)

theorem ex_dual : ∃ f : ι → B, ∀ (p : Ad E ⊗[E] B) i,
    (e.baseChange (Ad E)).repr (p * 1 ⊗ₜ f i) i₀ = (e.baseChange (Ad E)).repr p i := by
  let φ : B →ₗ[E] Module.Dual E B := (LinearMap.mul E B).flip.compr₂ (e.coord i₀)
  have hi : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun y hy => by
    by_contra h0
    have : e.coord i₀ (e i₀ * y⁻¹ * y) = 0 := congr($hy (e i₀ * y⁻¹))
    simp [inv_mul_cancel_right₀ h0] at this
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hi
  choose f hf using fun i => hs (e.coord i)
  refine ⟨f, fun p i => ?_⟩
  have : ∀ x, e.repr (x * f i) i₀ = e.repr x i := fun x => congr($(hf i) x)
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add x y h h' => simp [add_mul, h, h']
  | tmul a b => simp [this]

noncomputable def TranslatedBasisLattice (g : FiniteAdelicUnitaryGroup₄ B C) : Submodule ℤ B := AddSubgroup.toIntSubmodule
  { carrier := {x | (g⁻¹).1.1 * 1 ⊗ₜ x ∈ Om e}
    zero_mem' := by simp
    add_mem' := fun {x y} hx hy => by simpa [TensorProduct.tmul_add, mul_add] using add_mem hx hy
    neg_mem' := fun {x} hx => by simpa [TensorProduct.tmul_neg] using hx }

theorem mem_translatedLattice_iff {g : FiniteAdelicUnitaryGroup₄ B C} {x} : x ∈ TranslatedBasisLattice e C g ↔ (g⁻¹).1.1 * 1 ⊗ₜ x ∈ Om e := Iff.rfl

theorem dagger_one_tmul (x : B) : dag B (adc C) (1 ⊗ₜ x) = 1 ⊗ₜ star x := by simp [dagger_tmul₂]

theorem dual_s1 {D₀ : ℕ} (h₀ : ∀ s : E, (∀ a : E, IsIntegral ℤ a →
    ∃ k : ℤ, Algebra.trace ℚ E (a * s) = k) → IsIntegral ℤ (D₀ • s)) (g : FiniteAdelicUnitaryGroup₄ B C) (y : B)
    (h : ∀ x ∈ TranslatedBasisLattice e C g, ∃ k : ℤ, Algebra.trace ℚ E (e.repr (y * x) i₀) = k) (x) (hx : x ∈ TranslatedBasisLattice e C g) :
    D₀ • (e.baseChange (Ad E)).repr (1 ⊗ₜ y * 1 ⊗ₜ x) i₀ ∈ finiteIntegralAdeles E := by
  have := (algebraMap_mem_finiteIntegralAdeles_iff _).2 (h₀ (e.repr (y * x) i₀) fun a ha => by
    have := h (a • x) (by
      rw [mem_translatedLattice_iff, TensorProduct.tmul_smul, mul_smul_comm, ← algebraMap_smul (Ad E)]
      exact smul_mem_adelicBasisLattice e ((algebraMap_mem_finiteIntegralAdeles_iff a).2 ha) hx)
    simpa using this)
  simpa [Algebra.smul_def] using this

theorem dual_s2 {D₀ : ℕ} (p q : Ad E ⊗[E] B) (s1 : ∀ x : B, q * 1 ⊗ₜ x ∈ Om e →
    D₀ • (e.baseChange (Ad E)).repr (p * 1 ⊗ₜ x) i₀ ∈ finiteIntegralAdeles E) (z) (hz : q * z ∈ Om e) :
    D₀ • (e.baseChange (Ad E)).repr (p * z) i₀ ∈ finiteIntegralAdeles E := by
  have c : Continuous fun z => D₀ • (e.baseChange (Ad E)).repr (p * z) i₀ :=
    (continuous_nsmul D₀).comp ((cont_repr e i₀).comp (continuous_const_mul _))
  have := Dense.open_subset_closure_inter (dense_B (B := B))
    ((isOpen_adelicBasisLattice e).preimage (continuous_const_mul q)) hz
  refine closure_minimal ?_ (((finiteIntegralAdeles E).toAddSubgroup.isClosed_of_isOpen isOpen_finiteIntegralAdeles).preimage c) this
  rintro _ ⟨hx, x, rfl⟩
  exact s1 x hx

theorem exists_nsmul_dual_mem_translatedLattice : ∃ D : ℕ, 0 < D ∧ ∀ (g : FiniteAdelicUnitaryGroup₄ B C) (y : B),
    (∀ x ∈ TranslatedBasisLattice e C g, ∃ k : ℤ, Algebra.trace ℚ E (e.repr (star y * x) i₀) = k) → D • y ∈ TranslatedBasisLattice e C g := by
  obtain ⟨D₀, p₀, h₀⟩ := tr_dual E
  obtain ⟨f, hf⟩ := ex_dual e i₀
  obtain ⟨D₁, p₁, h₁⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e (Set.finite_range fun i => (1 : Ad E) ⊗ₜ[E] f i).isCompact
  obtain ⟨D₂, p₂, h₂⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e ((isCompact_adelicBasisLattice e).image (cont_groupAlgebraAdjoint C))
  refine ⟨D₂ * (D₀ * D₁), by positivity, fun g y h => ?_⟩
  have s2 := dual_s2 e i₀ _ _ (dual_s1 e i₀ C h₀ g (star y) h)
  have s3 : (D₀ * D₁) • (1 ⊗ₜ star y * g.1.1) ∈ Om e := fun i => by
    have := s2 (g.1.1 * D₁ • 1 ⊗ₜ f i) (by
      have := h₁ _ ⟨i, rfl⟩
      simpa [-nsmul_eq_mul] using this)
    rwa [← mul_assoc, mul_smul_comm, map_nsmul, Finsupp.smul_apply, hf, ← mul_smul,
      ← Finsupp.smul_apply, ← map_nsmul] at this
  have := h₂ _ ⟨_, s3, rfl⟩
  rw [mem_translatedLattice_iff]
  rwa [map_nsmul, adjointInvolution_mul, dagger_eq_inv_of_unitary, dagger_one_tmul, star_star, ← mul_smul, ← mul_smul_comm,
    ← TensorProduct.tmul_smul] at this

include i₀ in
theorem exists_short_nonzero_mem_lattice : ∃ c : (E →+* ℂ) → ι → ℝ, ∀ g : FiniteAdelicUnitaryGroup₄ B C, ∃ x ∈ TranslatedBasisLattice e C g, x ≠ 0 ∧
    ∀ (φ : E →+* ℂ) i, ‖φ (e.repr (star x * x) i)‖ ≤ c φ i := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap E B).injective).1 inferInstance
  have : Module.Finite ℚ B := Module.Finite.trans E B
  let b := Module.finBasis ℚ B
  have : Nonempty (Fin (Module.finrank ℚ B)) := b.index_nonempty
  let β : LinearMap.BilinForm ℚ B := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk'
    (fun y => AddMonoidHom.toRatLinearMap (AddMonoidHom.mk'
      (fun x => Algebra.trace ℚ E (e.repr (star y * x) i₀)) fun _ _ => by simp [mul_add]))
    fun _ _ => LinearMap.ext fun _ => by simp [add_mul])
  have hβ : β.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun y hy => by
    by_contra h0
    have : Algebra.trace ℚ E (e.repr (star y * ((star y)⁻¹ * e i₀)) i₀) = 0 := hy _
    rw [mul_inv_cancel_left₀ (star_ne_zero.2 h0), e.repr_self, Finsupp.single_eq_same,
      ← map_one (algebraMap ℚ E), Algebra.trace_algebraMap] at this
    simp [Module.finrank_pos.ne'] at this
  obtain ⟨D, hD, h⟩ := exists_nsmul_dual_mem_translatedLattice e i₀ C
  obtain ⟨r, hr⟩ := short b β hβ D
  refine ⟨fun φ i => ∑ j, ∑ k, r * (r * ‖φ (e.repr (star (b j) * b k) i)‖), fun g => ?_⟩
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e ((isCompact_adelicBasisLattice e).image (continuous_const_mul g.1.1))
  obtain ⟨x, hx, x0, hb⟩ := hr (TranslatedBasisLattice e C g) (fg_of_nsmul_mem_adelicBasisLattice e M hM _ fun x hx => hM' _ ⟨_, hx, by simp⟩)
    (fun y => by
      obtain ⟨N, a, a'⟩ := exists_nsmul_mem_adelicBasisLattice e ((g⁻¹).1.1 * 1 ⊗ₜ y)
      exact ⟨N, a, by rwa [mem_translatedLattice_iff, TensorProduct.tmul_smul, mul_smul_comm]⟩) (h g) hD
  refine ⟨x, hx, x0, fun φ i => ?_⟩
  have : φ (e.repr (star x * x) i) =
      ∑ j, ∑ k, b.repr x j • b.repr x k • φ (e.repr (star (b j) * b k) i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [star_sum, Finset.sum_mul_sum]
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, star_rat_smul, smul_mul_assoc,
      mul_smul_comm, map_rat_smul, Finsupp.smul_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [this]
  refine norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun k _ => ?_
  have r0 : 0 ≤ r := (abs_nonneg _).trans (hb j).le
  rw [norm_smul, norm_smul]
  gcongr
  exacts [(hb j).le, (hb k).le]

include e in
theorem cls_fin [Nonempty ι] (K : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (hK : IsOpen (K : Set (FiniteAdelicUnitaryGroup₄ B C))) :
    ∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x, ∃ γ ∈ RationalPoints B C, ∃ a ∈ X, ∃ k ∈ K, x = γ * a * k := by
  obtain ⟨c, hc⟩ := exists_short_nonzero_mem_lattice e (Classical.arbitrary ι) C
  choose x hx x0 hb using hc
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e ((isCompact_adelicBasisLattice e).image ((cont_groupAlgebraAdjoint C).mul continuous_id))
  have hT : (Set.range fun g => star (x g) * x g).Finite := (fin_bd e M hM c).subset (by
    rintro _ ⟨g, rfl⟩
    refine ⟨hM' _ ⟨_, hx g, ?_⟩, hb g⟩
    change dag B _ ((g⁻¹).1.1 * _) * ((g⁻¹).1.1 * _) = _
    rw [adjointInvolution_mul, mul_assoc, ← mul_assoc (dag B _ (g⁻¹).1.1), (mem_U C).1 (g⁻¹).2, one_mul, dagger_one_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one])
  have := hT.to_subtype
  choose s hs using fun t : Set.range fun g => star (x g) * x g => t.2
  have cp := (emb_G C).isCompact_preimage (isCompact_iUnion fun t =>
    (isCompact_adelicBasisLattice e).image ((continuous_const_mul (1 ⊗ₜ (star (x (s t)))⁻¹)).comp (cont_groupAlgebraAdjoint C)))
  obtain ⟨X, hX⟩ := cp.elim_finite_subcover (fun a => {h | a⁻¹ * h ∈ K})
    (fun a => hK.preimage (continuous_const_mul _)) fun h _ => Set.mem_iUnion.2 ⟨h, by simp⟩
  refine ⟨X, fun g => ?_⟩
  let t : Set.range fun g => star (x g) * x g := ⟨_, g, rfl⟩
  have ht : star (x (s t)) * x (s t) = star (x g) * x g := hs t
  have y0 := x0 (s t)
  set y := x (s t)
  have z0 : y * (x g)⁻¹ ≠ 0 := mul_ne_zero y0 (inv_ne_zero (x0 g))
  have ez : y * (x g)⁻¹ = (star y)⁻¹ * star (x g) := by
    rw [eq_inv_mul_iff_mul_eq₀ (star_ne_zero.2 y0), ← mul_assoc, ht, mul_inv_cancel_right₀ (x0 g)]
  let γ : FiniteAdelicUnitaryGroup₄ B C := ⟨Units.map (Algebra.TensorProduct.includeRight (R := E) (A := Ad E)
    (B := B)).toRingHom.toMonoidHom (Units.mk0 _ z0), by
      change dag B _ (1 ⊗ₜ (y * (x g)⁻¹)) * (1 ⊗ₜ (y * (x g)⁻¹)) = 1
      rw [dagger_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, star_mul, mul_assoc, ← mul_assoc (star y), ht,
        mul_inv_cancel_right₀ (x0 g), ← star_mul, mul_inv_cancel₀ (x0 g), star_one, mul_one]
      rfl⟩
  have : γ * g ∈ ⋃ a ∈ X, {h | a⁻¹ * h ∈ K} := hX (Set.mem_iUnion.2 ⟨t, _, hx g, by
    change _ = 1 ⊗ₜ (y * (x g)⁻¹) * g.1.1
    simp only [Function.comp, adjointInvolution_mul, dagger_eq_inv_of_unitary, dagger_one_tmul, inv_inv]
    rw [ez, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]⟩)
  obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.1 this
  exact ⟨γ⁻¹, inv_mem ⟨_, rfl⟩, a, ha, _, h, by group⟩

end

theorem tFin : ClassSetAndStabilisersFinite := fun n E _ _ _ B _ _ _ _ _ C S F hn D N H => by
  obtain ⟨e, -⟩ := F.cmp
  have : Nonempty (Fin (n ^ 2)) := ⟨⟨0, by positivity⟩⟩
  refine ⟨cls_fin e C _ H.K_open, fun x => ?_⟩
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e ((H.K_cpt.image (f := fun k => x * k * x⁻¹) (by fun_prop)).image
    (emb_G C).continuous)
  have hc : ∀ (φ : E →+* ℂ) i, ∃ c : ℝ, ∀ b : B, star b * b = 1 → ‖φ (e.repr b i)‖ ≤ c := fun φ i => by
    obtain ⟨ψ, h1, h2⟩ := D.definite φ
    let := φ.toAlgebra
    obtain ⟨Ψ, h⟩ := N.cx φ ψ h1
    let l := (e.baseChange ℂ).coord i ∘ₗ Ψ.symm.toLinearMap
    refine ⟨∑ j, ∑ k, ‖l (Matrix.single j k 1)‖, fun b hb => ?_⟩
    have hu : ψ b ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← h2, ← map_mul, hb, map_one]
    have e1 : φ (e.repr b i) = l (ψ b) := by
      have := h 1 b
      rw [one_smul] at this
      simp [l, ← this, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    rw [e1, Matrix.matrix_eq_sum_single (ψ b)]
    simp only [map_sum]
    refine norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun k _ => ?_
    rw [← mul_one (ψ b j k), ← smul_eq_mul, ← Matrix.smul_single, map_smul, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary hu j k)
  choose c hc using hc
  refine Set.Finite.of_finite_image (f := fun k => ((x * k * x⁻¹).1.1 : Ad E ⊗[E] B))
    (((fin_bd e M hM c).image fun b => 1 ⊗ₜ b).subset ?_) fun a _ b _ h => by
      simpa using (emb_G C).injective h
  rintro _ ⟨k, ⟨hk, b, hb⟩, rfl⟩
  have e' : (1 : Ad E) ⊗ₜ[E] (b : B) = (x * k * x⁻¹).1.1 := congrArg Units.val hb
  refine ⟨b, ⟨hM' _ ⟨_, ⟨k, hk, rfl⟩, e'.symm⟩, fun φ i => hc φ i _ ?_⟩, e'⟩
  have := (x * k * x⁻¹).2
  rw [mem_U, ← e', dagger_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at this
  obtain ⟨w, -⟩ := D.ne
  have _ : Nontrivial (Ad E) := (ev w).toRingHom.domain_nontrivial
  refine e.ext_elem fun i => (algebraMap E (Ad E)).injective ?_
  simpa [Algebra.smul_def, Algebra.TensorProduct.one_def] using
    congrArg (fun z => (e.baseChange (Ad E)).repr z i) this

end DefiniteUnitaryGroup
end
