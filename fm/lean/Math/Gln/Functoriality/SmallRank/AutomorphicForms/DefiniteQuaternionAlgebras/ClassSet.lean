import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.Lattices.FundamentalDomains.ShortVectorsLatticeDual
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
section
open scoped NumberField Topology Matrix Classical
open IsDedekindDomain NumberField Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.Cl
variable {F : Type} [Field F] [NumberField F]
abbrev FiniteAdeleMatrices (F : Type) [Field F] [NumberField F] : Type := Matrix (Fin 2) (Fin 2) (FiniteAdeles₄ F)

theorem cont_lin (f : FiniteAdeleMatrices F →ₗ[FiniteAdeles₄ F] FiniteAdeles₄ F) : Continuous f := by
  have : ⇑f = fun m : FiniteAdeleMatrices F => ∑ a, ∑ b, m a b * f (Matrix.single a b 1) := by
    funext m
    conv_lhs => rw [Matrix.matrix_eq_sum_single m]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have : Matrix.single a b (m a b) = m a b • Matrix.single a b (1 : FiniteAdeles₄ F) := by simp [Matrix.smul_single]
    rw [this, map_smul, smul_eq_mul]
  rw [this]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (continuous_id.matrix_elem a b).mul continuous_const

variable {D : Type} [DivisionRing D] [Algebra F D] (j : D →ₐ[F] FiniteAdeleMatrices F) (e : Module.Basis (Fin 4) F D)
  (e' : Module.Basis (Fin 4) (FiniteAdeles₄ F) (FiniteAdeleMatrices F)) (he : ∀ i, e' i = j (e i)) (i₀ : Fin 4)

def IntegralAdelicLattice : AddSubgroup (FiniteAdeleMatrices F) where
  carrier := {x | ∀ i, e'.repr x i ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F}
  zero_mem' i := by simp
  add_mem' {x y} hx hy i := by simpa using add_mem (hx i) (hy i)
  neg_mem' {x} hx i := by simpa using hx i

theorem mem_integralAdelicLattice_iff {x : FiniteAdeleMatrices F} : x ∈ IntegralAdelicLattice e' ↔ ∀ i, e'.repr x i ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := Iff.rfl

theorem cont_repr (i : Fin 4) : Continuous fun m : FiniteAdeleMatrices F => e'.repr m i := cont_lin (e'.coord i)

theorem isOpen_integralAdelicLattice : IsOpen (IntegralAdelicLattice e' : Set (FiniteAdeleMatrices F)) := by
  have : (IntegralAdelicLattice e' : Set (FiniteAdeleMatrices F)) = ⋂ i, (fun m : FiniteAdeleMatrices F => e'.repr m i) ⁻¹' (DefiniteUnitaryGroup.finiteIntegralAdeles F : Set (FiniteAdeles₄ F)) := by
    ext m; simp [mem_integralAdelicLattice_iff]
  rw [this]
  exact isOpen_iInter_of_finite fun i => DefiniteUnitaryGroup.isOpen_finiteIntegralAdeles.preimage (cont_repr e' i)

theorem isCompact_integralAdelicLattice : IsCompact (IntegralAdelicLattice e' : Set (FiniteAdeleMatrices F)) := by
  have : (IntegralAdelicLattice e' : Set (FiniteAdeleMatrices F)) = (fun c : Fin 4 → FiniteAdeles₄ F => ∑ i, c i • e' i) ''
      Set.univ.pi fun _ => (DefiniteUnitaryGroup.finiteIntegralAdeles F : Set (FiniteAdeles₄ F)) := by
    ext m
    constructor
    · intro h
      exact ⟨fun i => e'.repr m i, fun i _ => h i, e'.sum_repr m⟩
    · rintro ⟨c, hc, rfl⟩ i
      rw [e'.repr_sum_self]
      exact hc i trivial
  rw [this]
  refine (isCompact_univ_pi fun _ => DefiniteUnitaryGroup.hat_cpt).image ?_
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

theorem smul_mem_integralAdelicLattice {a : FiniteAdeles₄ F} (ha : a ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F) {x : FiniteAdeleMatrices F} (hx : x ∈ IntegralAdelicLattice e') : a • x ∈ IntegralAdelicLattice e' := fun i => by
  simpa using mul_mem ha (hx i)

theorem exists_nsmul_mem_integralAdelicLattice (x : FiniteAdeleMatrices F) : ∃ M : ℕ, 0 < M ∧ M • x ∈ IntegralAdelicLattice e' := by
  choose M h h' using fun i => DefiniteUnitaryGroup.den_ad (e'.repr x i)
  refine ⟨∏ i, M i, Finset.prod_pos fun i _ => h i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_nsmul, Finsupp.smul_apply, mul_smul]
  exact nsmul_mem (h' i) _

theorem exists_nsmul_mem_integralAdelicLattice_of_isCompact {s : Set (FiniteAdeleMatrices F)} (hs : IsCompact s) : ∃ M : ℕ, 0 < M ∧ ∀ x ∈ s, M • x ∈ IntegralAdelicLattice e' :=
  DefiniteUnitaryGroup.den_cpt _ (isOpen_integralAdelicLattice e') (exists_nsmul_mem_integralAdelicLattice e') hs

include he in
theorem repr_j (x : D) (i : Fin 4) : e'.repr (j x) i = algebraMap F (FiniteAdeles₄ F) (e.repr x i) := by
  have : j x = ∑ k, algebraMap F (FiniteAdeles₄ F) (e.repr x k) • e' k := by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, he, algebraMap_smul]
  rw [this, e'.repr_sum_self]

include he in
theorem rational_mem_integralAdelicLattice_iff (b : D) : j b ∈ IntegralAdelicLattice e' ↔ ∀ i, IsIntegral ℤ (e.repr b i) :=
  forall_congr' fun i => by rw [← DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff, repr_j j e e' he]

include he in
theorem dense_j : DenseRange j := by
  let S : (Fin 4 → FiniteAdeles₄ F) → FiniteAdeleMatrices F := fun c => ∑ i, c i • e' i
  have hS : Continuous S := continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have hs : Function.Surjective S := fun m => ⟨fun i => e'.repr m i, e'.sum_repr m⟩
  refine (hs.denseRange.comp (DenseRange.piMap fun _ => AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := F)) hS).mono ?_
  rintro _ ⟨c, rfl⟩
  refine ⟨∑ i, c i • e i, ?_⟩
  simp only [map_sum, map_smul, ← he, Function.comp, S, Pi.map_apply, algebraMap_smul]

include he in
theorem fin_bd (M : ℕ) (hM : 0 < M) (c : (F →+* ℂ) → Fin 4 → ℝ) :
    {b : D | M • j b ∈ IntegralAdelicLattice e' ∧ ∀ φ : F →+* ℂ, ∀ i, ‖φ (e.repr b i)‖ ≤ c φ i}.Finite := by
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).1 inferInstance
  refine Set.Finite.of_finite_image (f := fun b => e.equivFun (M • b))
    ((Set.Finite.pi' fun i => Embeddings.finite_of_norm_le F ℂ (M * ∑ φ, |c φ i|)).subset ?_)
    (e.equivFun.injective.comp (nsmul_right_injective hM.ne')).injOn
  rintro _ ⟨b, ⟨h, h'⟩, rfl⟩ i
  rw [← map_nsmul, rational_mem_integralAdelicLattice_iff j e e' he] at h
  refine ⟨h i, fun φ => ?_⟩
  beta_reduce
  rw [map_nsmul, Pi.smul_apply, map_nsmul]
  simp only [nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  gcongr
  exact ((h' φ i).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun φ => |c φ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ φ))

include he in
theorem fg_of_nsmul_mem_integralAdelicLattice (M : ℕ) (hM : 0 < M) (L : Submodule ℤ D) (h : ∀ b ∈ L, M • j b ∈ IntegralAdelicLattice e') : L.FG := by
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).1 inferInstance
  let f : L →ₗ[ℤ] (Fin 4 → 𝓞 F) := AddMonoidHom.toIntLinearMap
    { toFun := fun b i => ⟨e.repr (M • b.1) i, by
        have := h b b.2
        rw [← map_nsmul, rational_mem_integralAdelicLattice_iff j e e' he] at this
        exact this i⟩
      map_zero' := funext fun i => Subtype.ext (by change e.repr (M • 0) i = 0; simp)
      map_add' := fun a b => funext fun i => Subtype.ext (by
        change e.repr (M • (a.1 + b.1)) i = e.repr (M • a.1) i + e.repr (M • b.1) i
        simp) }
  refine Module.Finite.iff_fg.1 (Module.Finite.of_injective f fun a b hab => Subtype.ext ?_)
  exact nsmul_right_injective hM.ne' (e.ext_elem fun i => congrArg Subtype.val (congrFun hab i))

include he in
theorem ex_dual : ∃ f : Fin 4 → D, ∀ (p : FiniteAdeleMatrices F) i, e'.repr (p * j (f i)) i₀ = e'.repr p i := by
  have := Module.Finite.of_basis e
  let φ : D →ₗ[F] Module.Dual F D := (LinearMap.mul F D).flip.compr₂ (e.coord i₀)
  have hi : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun y hy => by
    by_contra h0
    have : e.coord i₀ (e i₀ * y⁻¹ * y) = 0 := congr($hy (e i₀ * y⁻¹))
    simp [inv_mul_cancel_right₀ h0] at this
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hi
  choose f hf using fun i => hs (e.coord i)
  refine ⟨f, fun p i => ?_⟩
  have h1 : ∀ x, e.repr (x * f i) i₀ = e.repr x i := fun x => congr($(hf i) x)
  have : e'.coord i₀ ∘ₗ LinearMap.mulRight (FiniteAdeles₄ F) (j (f i)) = e'.coord i := e'.ext fun k => by
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, Module.Basis.coord_apply, he]
    rw [← map_mul, repr_j j e e' he, repr_j j e e' he, h1]
  exact congr($this p)

theorem dual_s2 (he : ∀ i, e' i = j (e i)) {D₀ : ℕ} (p q : FiniteAdeleMatrices F) (s1 : ∀ x : D, q * j x ∈ IntegralAdelicLattice e' →
    D₀ • e'.repr (p * j x) i₀ ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F) (z : FiniteAdeleMatrices F) (hz : q * z ∈ IntegralAdelicLattice e') :
    D₀ • e'.repr (p * z) i₀ ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := by
  have c : Continuous fun z : FiniteAdeleMatrices F => D₀ • e'.repr (p * z) i₀ :=
    (continuous_nsmul D₀).comp ((cont_repr e' i₀).comp (continuous_const_mul _))
  have := Dense.open_subset_closure_inter (dense_j j e e' he)
    ((isOpen_integralAdelicLattice e').preimage (continuous_const_mul q)) hz
  refine closure_minimal ?_ (((DefiniteUnitaryGroup.finiteIntegralAdeles F).toAddSubgroup.isClosed_of_isOpen DefiniteUnitaryGroup.isOpen_finiteIntegralAdeles).preimage c) this
  rintro _ ⟨hx, x, rfl⟩
  exact s1 x hx
end QuaternionJacquetLanglands.Cl
end
end
section
open scoped NumberField Topology Matrix Classical Quaternion Pointwise
open IsDedekindDomain NumberField Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE)
open UnitaryTraceComparison.AdelicTopologyLemmas (minkowski_lattice_and_dual dualB)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.Cl
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem emb_bij : Function.Bijective fun w : RP F => (w.1.embedding : F →+* ℂ) := by
  constructor
  · intro w w' h
    refine Subtype.ext ?_
    have := congrArg InfinitePlace.mk h
    simpa using this
  · intro φ
    have hw : (InfinitePlace.mk φ).IsReal := IsTotallyReal.isReal _
    exact ⟨⟨_, hw⟩, InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 hw)⟩

theorem re_coe (w : RP F) (a : F) : ((reE w a : ℝ) : ℂ) = w.1.embedding a :=
  InfinitePlace.embedding_of_isReal_apply w.2 a

theorem tr_eq (a : F) : ((Algebra.trace ℚ F a : ℚ) : ℝ) = ∑ w : RP F, reE w a := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (x := a)
  rw [← (RingHom.equivRatAlgHom F ℂ).sum_comp, ← (Equiv.ofBijective _ (emb_bij (F := F))).sum_comp] at h
  have h2 : (((Algebra.trace ℚ F a : ℚ) : ℝ) : ℂ) = ((∑ w : RP F, reE w a : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [re_coe]
    simpa using h
  exact_mod_cast h2

theorem card_realPlaces_eq_finrank₄ : Fintype.card (RP F) = Module.finrank ℚ F := by
  rw [← Embeddings.card F ℂ, Fintype.card_of_bijective (emb_bij (F := F))]

variable {D : Type} [DivisionRing D] [Algebra F D] (j : D →ₐ[F] FiniteAdeleMatrices F) (e : Module.Basis (Fin 4) F D)
  (e' : Module.Basis (Fin 4) (FiniteAdeles₄ F) (FiniteAdeleMatrices F)) (he : ∀ i, e' i = j (e i)) (i₀ : Fin 4)
  (φ : RP F → (D →+* ℍ[ℝ])) (hφ : ∀ w a, φ w (algebraMap F D a) = (reE w a : ℝ))
  (hb : ∀ w, ∃ b' : Module.Basis (Fin 4) ℝ ℍ[ℝ], ∀ i, b' i = φ w (e i))

def quaternionArchimedeanEmbedding : D →+* (RP F → ℍ[ℝ]) := RingHom.pi φ
theorem archimedeanEmbedding_apply (x : D) (w : RP F) : quaternionArchimedeanEmbedding φ x w = φ w x := rfl

include hφ hb in
theorem ex_l (w : RP F) (k : Fin 4) : ∃ l : ℍ[ℝ] →ₗ[ℝ] ℝ, ∀ x, l (φ w x) = reE w (e.repr x k) := by
  obtain ⟨b', h⟩ := hb w
  refine ⟨b'.coord k, fun x => ?_⟩
  have : φ w x = ∑ i, reE w (e.repr x i) • b' i := by
    conv_lhs => rw [← e.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, hφ, h, Quaternion.coe_mul_eq_smul]
  rw [this, Module.Basis.coord_apply, b'.repr_sum_self]

include he hφ hb in
theorem fin0 {P : Set (RP F → ℍ[ℝ])} (hP : IsCompact P) {P' : Set (FiniteAdeleMatrices F)} (hP' : IsCompact P') (N : ℕ)
    (hN : 0 < N) : {t : D | quaternionArchimedeanEmbedding φ t ∈ P ∧ N • j t ∈ P'}.Finite := by
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_integralAdelicLattice_of_isCompact e' hP'
  choose l hl using ex_l e φ hφ hb
  choose σ hσ using (emb_bij (F := F)).2
  choose c hc using fun w k => hP.exists_bound_of_continuousOn (f := fun x => l w k (x w))
    ((l w k).continuous_of_finiteDimensional.comp (continuous_apply w)).continuousOn
  refine (fin_bd j e e' he (M * N) (by positivity) fun ψ k => c (σ ψ) k).subset fun b hb' =>
    ⟨by rw [mul_smul]; exact hM' _ hb'.2, fun ψ k => ?_⟩
  have h1 : ‖ψ (e.repr b k)‖ = ‖l (σ ψ) k (quaternionArchimedeanEmbedding φ b (σ ψ))‖ := by
    have h2 : ψ (e.repr b k) = ((reE (σ ψ) (e.repr b k) : ℝ) : ℂ) := by
      rw [re_coe]; exact congr($(hσ ψ) _).symm
    rw [archimedeanEmbedding_apply, hl, h2, Complex.norm_real]
  rw [h1]
  exact hc _ _ _ hb'.1

def TranslatedLatticeIntersection (g : (FiniteAdeleMatrices F)ˣ) : Submodule ℤ D := AddSubgroup.toIntSubmodule
  { carrier := {x | (g⁻¹).val * j x ∈ IntegralAdelicLattice e'}
    zero_mem' := by
      change (g⁻¹).val * j 0 ∈ IntegralAdelicLattice e'
      rw [map_zero, mul_zero]; exact zero_mem _
    add_mem' := fun {x y} hx hy => by
      change (g⁻¹).val * j (x + y) ∈ IntegralAdelicLattice e'
      rw [map_add, mul_add]; exact add_mem hx hy
    neg_mem' := fun {x} hx => by
      change (g⁻¹).val * j (-x) ∈ IntegralAdelicLattice e'
      rw [map_neg, mul_neg]; exact neg_mem hx }
theorem mem_ideleLattice_iff {g : (FiniteAdeleMatrices F)ˣ} {x} : x ∈ TranslatedLatticeIntersection j e' g ↔ (g⁻¹).val * j x ∈ IntegralAdelicLattice e' := Iff.rfl

include he in
theorem nsmul_mem_integralAdelicLattice_of_mem_dual : ∃ N : ℕ, 0 < N ∧ ∀ (g : (FiniteAdeleMatrices F)ˣ) (y : D),
    (∀ x ∈ TranslatedLatticeIntersection j e' g, ∃ k : ℤ, Algebra.trace ℚ F (e.repr (y * x) i₀) = k) → N • (j y * g.val) ∈ IntegralAdelicLattice e' := by
  obtain ⟨D₀, p₀, h₀⟩ := DefiniteUnitaryGroup.tr_dual F
  obtain ⟨f, hf⟩ := ex_dual j e e' he i₀
  obtain ⟨D₁, p₁, h₁⟩ := exists_nsmul_mem_integralAdelicLattice_of_isCompact e' (Set.finite_range fun i => j (f i)).isCompact
  refine ⟨D₀ * D₁, by positivity, fun g y h i => ?_⟩
  have s2 := dual_s2 j e e' i₀ he (D₀ := D₀) (j y) (g⁻¹).val fun x hx => by
    have := (DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff _).2 (h₀ (e.repr (y * x) i₀) fun a ha => by
      have := h (a • x) (by
        rw [mem_ideleLattice_iff, map_smul, mul_smul_comm, ← algebraMap_smul (FiniteAdeles₄ F)]
        exact smul_mem_integralAdelicLattice e' ((DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff a).2 ha) hx)
      simpa using this)
    rw [map_nsmul, ← repr_j j e e' he, map_mul] at this
    exact this
  have := s2 (g.val * D₁ • j (f i)) (by
    have := h₁ _ ⟨i, rfl⟩
    simpa [-nsmul_eq_mul] using this)
  rwa [← mul_assoc, mul_smul_comm, map_nsmul, Finsupp.smul_apply, hf, ← mul_smul,
    ← Finsupp.smul_apply, ← map_nsmul] at this

include he hφ hb in
theorem cocpt : ∃ K : Set (FiniteAdeleMatrices F)ˣ, IsCompact K ∧
    ∀ g, ∃ y : Dˣ, Units.map j.toRingHom.toMonoidHom y * g ∈ K := by
  have i₀ : Fin 4 := 0
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).1 inferInstance
  have : Module.Finite F D := Module.Finite.of_basis e
  have : Module.Finite ℚ D := Module.Finite.trans F D
  let b := Module.finBasis ℚ D
  have : Nonempty (Fin (Module.finrank ℚ D)) := b.index_nonempty
  let β : LinearMap.BilinForm ℚ D := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk'
    (fun y => AddMonoidHom.toRatLinearMap (AddMonoidHom.mk'
      (fun x => Algebra.trace ℚ F (e.repr (y * x) i₀)) fun _ _ => by simp [mul_add]))
    fun _ _ => LinearMap.ext fun _ => by simp [add_mul])
  have β1 : ∀ y x, β y x = Algebra.trace ℚ F (e.repr (y * x) i₀) := fun _ _ => rfl
  have hβ : β.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun y hy => by
    by_contra h0
    have : Algebra.trace ℚ F (e.repr (y * (y⁻¹ * e i₀)) i₀) = 0 := hy _
    rw [mul_inv_cancel_left₀ h0, e.repr_self, Finsupp.single_eq_same,
      ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap] at this
    simp [Module.finrank_pos.ne'] at this
  obtain ⟨N, hN, hd⟩ := nsmul_mem_integralAdelicLattice_of_mem_dual j e e' he i₀
  choose l hl using fun w => ex_l e φ hφ hb w i₀
  let Λ : (RP F → ℍ[ℝ]) →ₗ[ℝ] ℝ := ∑ w, (l w) ∘ₗ LinearMap.proj w
  have hΛ : ∀ y x, Λ (quaternionArchimedeanEmbedding φ y * quaternionArchimedeanEmbedding φ x) = β y x := fun y x => by
    rw [β1, tr_eq, ← map_mul]
    simp only [Λ, LinearMap.sum_apply, ← hl]
    rfl
  have rk : Module.finrank ℝ (RP F → ℍ[ℝ]) = Module.finrank ℚ D := by
    rw [← Module.finrank_mul_finrank ℚ F D, Module.finrank_eq_card_basis e, ← card_realPlaces_eq_finrank₄,
      Module.finrank_pi_fintype]
    simp [Quaternion.finrank_eq_four]
  obtain ⟨K, cK, hK⟩ := minkowski_lattice_and_dual (Module.finBasisOfFinrankEq ℝ _ rk) ((LinearMap.mul ℝ _).compr₂ Λ)
  have c2 : IsCompact (IntegralAdelicLattice e' : Set (FiniteAdeleMatrices F)) := isCompact_integralAdelicLattice e'
  have hT := fin0 j e e' he φ hφ hb (cK.mul cK) (c2.mul c2) N hN
  have c1 : IsCompact ((fun m => algebraMap F (FiniteAdeles₄ F) (N : F)⁻¹ • m) '' (IntegralAdelicLattice e' : Set (FiniteAdeleMatrices F))) :=
    c2.image (continuous_const_smul _)
  have c3 := hT.isCompact_biUnion fun t _ => c2.image (continuous_mul_const (j t⁻¹))
  refine ⟨_, AutomorphicRepresentationsGL.unit_cpt c1 c3, fun g => ?_⟩
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_integralAdelicLattice_of_isCompact e' (c2.image (continuous_const_mul g.val))
  obtain ⟨u', u, h1, h2, h3⟩ := dualB b β hβ (TranslatedLatticeIntersection j e' g)
    (fg_of_nsmul_mem_integralAdelicLattice j e e' he M hM _ fun x hx => hM' _ ⟨_, hx, by simp⟩) fun y => by
      obtain ⟨N', a, a'⟩ := exists_nsmul_mem_integralAdelicLattice e' ((g⁻¹).val * j y)
      exact ⟨N', a, by rwa [mem_ideleLattice_iff, map_nsmul, mul_smul_comm]⟩
  obtain ⟨m, z, z', z0, z0', k1, k2⟩ := hK (fun k => quaternionArchimedeanEmbedding φ (u' k)) (fun k => quaternionArchimedeanEmbedding φ (u k)) fun k l => by
      change Λ (quaternionArchimedeanEmbedding φ (u' k) * quaternionArchimedeanEmbedding φ (u l)) = _
      rw [hΛ, h2]
      split_ifs <;> simp
  set y := ∑ k, z k • u' k with hy
  set x := ∑ k, z' k • u k with hx
  have y0 : y ≠ 0 := fun h => z0 (funext fun k => by
    have : β y (u k) = 0 := by simp [h]
    simpa [hy, h2, -zsmul_eq_mul, map_zsmul] using this)
  have x0 : x ≠ 0 := fun h => z0' (funext fun k => by
    have : β (u' k) x = 0 := by simp [h]
    simpa [hx, h2, -zsmul_eq_mul, map_zsmul] using this)
  have xL : x ∈ TranslatedLatticeIntersection j e' g := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (h1 k)
  have yL := hd g y fun w hw => by
    choose a ha using fun k => h3 k w hw
    exact ⟨∑ k, z k * a k, by simp [← β1, hy, ha, -zsmul_eq_mul, map_zsmul]; simp⟩
  have jy : quaternionArchimedeanEmbedding φ y = ∑ k, z k • quaternionArchimedeanEmbedding φ (u' k) := by simp only [hy, map_sum, map_zsmul]
  have jx : quaternionArchimedeanEmbedding φ x = ∑ k, z' k • quaternionArchimedeanEmbedding φ (u k) := by simp only [hx, map_sum, map_zsmul]
  have ht : y * x ∈ {t : D | quaternionArchimedeanEmbedding φ t ∈ K * K ∧ N • j t ∈ (IntegralAdelicLattice e' : Set (FiniteAdeleMatrices F)) * (IntegralAdelicLattice e' : Set (FiniteAdeleMatrices F))} := by
    refine ⟨?_, ?_⟩
    · refine ⟨_, k1, _, k2, ?_⟩
      beta_reduce
      rw [smul_mul_smul_comm, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_smul, ← jy, ← jx, map_mul]
    · refine ⟨_, yL, _, xL, ?_⟩
      simp [mul_assoc]
  refine ⟨Units.mk0 y y0, ⟨_, yL, ?_⟩, ?_⟩
  · have nn : algebraMap F (FiniteAdeles₄ F) (N : F)⁻¹ * (N : FiniteAdeles₄ F) = 1 := by
      rw [← map_natCast (algebraMap F (FiniteAdeles₄ F)), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), map_one]
    beta_reduce
    rw [← Nat.cast_smul_eq_nsmul (FiniteAdeles₄ F), smul_smul, nn, one_smul]
    rfl
  · have e1 : ((Units.map j.toRingHom.toMonoidHom (Units.mk0 y y0) * g)⁻¹).val = (g⁻¹).val * j y⁻¹ := by
      rw [mul_inv_rev, Units.val_mul, ← map_inv]; rfl
    refine Set.mem_biUnion ht ⟨(g⁻¹).val * j x, xL, ?_⟩
    beta_reduce
    rw [e1, mul_assoc, ← map_mul, mul_inv_rev, mul_inv_cancel_left₀ x0]
end QuaternionJacquetLanglands.Cl
end
end
section
open scoped NumberField Topology Matrix Classical Quaternion Pointwise
open IsDedekindDomain NumberField Filter
open AutomorphicRepresentationsGL (FiniteAdeles₄ RP reE)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.Cl
variable {F : Type} [Field F] [NumberField F]

theorem sq_fin : ∃ R : Finset (𝓞 F)ˣ, ∀ η : (𝓞 F)ˣ, ∃ r ∈ R, ∃ a : (𝓞 F)ˣ, η = r * a ^ 2 := by
  let H : Subgroup (𝓞 F)ˣ := (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range
  have hG : Group.FG (𝓞 F)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  have : Finite ((𝓞 F)ˣ ⧸ H) := CommGroup.finite_of_fg_isMulTorsion _ fun x => by
    induction x using QuotientGroup.induction_on with
    | H z =>
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨z, rfl⟩
  have := Fintype.ofFinite ((𝓞 F)ˣ ⧸ H)
  refine ⟨Finset.univ.image (Quotient.out : (𝓞 F)ˣ ⧸ H → (𝓞 F)ˣ), fun η => ?_⟩
  refine ⟨Quotient.out (η : (𝓞 F)ˣ ⧸ H), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1 (QuotientGroup.out_eq' (η : (𝓞 F)ˣ ⧸ H))
  refine ⟨a, ?_⟩
  rw [show a ^ 2 = _ from ha, mul_inv_cancel_left]

theorem int_of_pow (a : F) (N : ℕ) (hN : 0 < N) (h : ∀ k : ℕ, N • algebraMap F (FiniteAdeles₄ F) (a ^ k) ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F) :
    IsIntegral ℤ a := by
  have key : ∀ w : AdelicSymplecticBasics.Pl F, w.valuation F a ≤ 1 := fun w => by
    by_contra hy
    have hy := not_le.1 hy
    have hk : ∀ k : ℕ, w.valuation F (N : F) * w.valuation F a ^ k ≤ 1 := fun k => by
      have hi := (DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff (N • a ^ k)).1 (by rw [map_nsmul]; exact h k)
      have h3 : w.valuation F (N • a ^ k) ≤ 1 := w.valuation_le_one (K := F) (⟨_, hi⟩ : 𝓞 F)
      rwa [nsmul_eq_mul, map_mul, map_pow] at h3
    have h0 : w.valuation F (N : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hN.ne')
    obtain ⟨n, hn⟩ := MulArchimedean.arch (w.valuation F (N : F))⁻¹ hy
    have h1 : 1 ≤ w.valuation F (N : F) * w.valuation F a ^ n :=
      (mul_inv_cancel₀ h0).symm.le.trans (mul_le_mul' le_rfl hn)
    have h2 := hk (n + 1)
    rw [pow_succ, ← mul_assoc] at h2
    exact absurd h2 (not_le.2 (hy.trans_le (by simpa using mul_le_mul' h1 (le_refl (w.valuation F a)))))
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F a key
  exact y.2

theorem nb {C : ℝ} {q : ℍ[ℝ]} (h : Quaternion.normSq q ≤ C) : ‖q‖ ≤ |C| + 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  by_contra hc
  have hc := not_le.1 hc
  nlinarith [abs_nonneg C, le_abs_self C, norm_nonneg q]

theorem isCompact_quaternionPolyball (R : ℝ) : IsCompact {x : RP F → ℍ[ℝ] | ∀ w, ‖x w‖ ≤ R} := by
  have : ProperSpace ℍ[ℝ] := FiniteDimensional.proper_real _
  have := isCompact_univ_pi (fun _ : RP F => isCompact_closedBall (0 : ℍ[ℝ]) R)
  convert this using 1
  ext x
  simp [Set.mem_pi]

variable [IsTotallyReal F] (hA : Alg) (Q : Quat F)
include hA

theorem data : ∃ (e : Module.Basis (Fin 4) F Q.D) (e' : Module.Basis (Fin 4) (FiniteAdeles₄ F) (FiniteAdeleMatrices F)),
    (∀ i, e' i = Q.ι (e i)) ∧ ∀ w, ∃ b' : Module.Basis (Fin 4) ℝ ℍ[ℝ], ∀ i, b' i = Q.φ w (e i) := by
  have := (hA F Q).1
  obtain ⟨⟨e', he⟩, hb⟩ := (hA F Q).2.2.2.2.1 (Module.finBasisOfFinrankEq F Q.D Q.dim)
  exact ⟨_, e', he, hb⟩

theorem cl1 (K : Subgroup (FiniteAdelicGL2 F)) (hK : IsOpen (K : Set (FiniteAdelicGL2 F))) :
    ∃ X : Finset (FiniteAdelicGL2 F), ∀ x, ∃ γ ∈ Q.Γ, ∃ y ∈ X, ∃ k ∈ K, x = γ * y * k := by
  obtain ⟨e, e', he, hb⟩ := data hA Q
  obtain ⟨P, cP, hP⟩ := cocpt Q.ι e e' he Q.φ Q.φ_alg hb
  obtain ⟨X, hX⟩ := cP.elim_finite_subcover (fun a : FiniteAdelicGL2 F => {h : FiniteAdelicGL2 F | a⁻¹ * h ∈ K})
    (fun a => hK.preimage (continuous_const_mul _)) fun h _ => Set.mem_iUnion.2 ⟨h, by simp⟩
  refine ⟨X, fun x => ?_⟩
  obtain ⟨y, hy⟩ := hP x
  obtain ⟨a, ha, h⟩ := Set.mem_iUnion₂.1 (hX hy)
  exact ⟨(Q.u y)⁻¹, inv_mem ⟨y, rfl⟩, a, ha, _, h, by
    change x = (Q.u y)⁻¹ * a * (a⁻¹ * (Q.u y * x))
    group⟩

theorem cl2 (A : Set (FiniteAdelicGL2 F)) (C : ℝ) (hc : IsCompact A) :
    {d : Q.Dˣ | Q.u d ∈ A ∧ ∀ w, reE w (Q.reducedNorm₂ d) ≤ C}.Finite := by
  obtain ⟨e, e', he, hb⟩ := data hA Q
  have h1 := (hA F Q).2.1
  have hf := fin0 Q.ι e e' he Q.φ Q.φ_alg hb (isCompact_quaternionPolyball (|C| + 1)) (hc.image Units.continuous_val) 1 one_pos
  refine (hf.preimage Units.val_injective.injOn).subset fun d hd => ⟨fun w => ?_, ?_⟩
  · rw [archimedeanEmbedding_apply]
    exact nb (by rw [← ((h1 d.val).2.2.2.2.1 w).1]; exact hd.2 w)
  · rw [one_smul]
    exact ⟨_, hd.1, rfl⟩

theorem cl3 (K : Subgroup (FiniteAdelicGL2 F)) (hK : IsCompact (K : Set (FiniteAdelicGL2 F))) :
    ∃ T : Finset Q.Dˣ, ∀ d, Q.u d ∈ K → ∃ t ∈ T, ∃ a : F, d.val = a • t.val := by
  obtain ⟨e, e', he, hb⟩ := data hA Q
  obtain ⟨-, h1, h2, h3, -⟩ := hA F Q
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_integralAdelicLattice_of_isCompact e' (hK.image Units.continuous_val)
  have cdet : IsCompact ((fun g : FiniteAdelicGL2 F => g.val.det) '' (K : Set (FiniteAdelicGL2 F))) :=
    hK.image (Continuous.matrix_det Units.continuous_val)
  obtain ⟨N, hN, hN'⟩ := DefiniteUnitaryGroup.den_cpt (DefiniteUnitaryGroup.finiteIntegralAdeles F).toAddSubgroup DefiniteUnitaryGroup.isOpen_finiteIntegralAdeles DefiniteUnitaryGroup.den_ad cdet
  obtain ⟨R, hR⟩ := sq_fin (F := F)
  let C : ℝ := ∑ r ∈ R, ∑ w : RP F, |reE w ((r : 𝓞 F) : F)|
  have hC : ∀ r ∈ R, ∀ w, reE w ((r : 𝓞 F) : F) ≤ C := fun r hr w => (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun w => |reE w ((r : 𝓞 F) : F)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ w)).trans
    (Finset.single_le_sum (f := fun r : (𝓞 F)ˣ => ∑ w : RP F, |reE w ((r : 𝓞 F) : F)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hr))
  have hT := fin0 Q.ι e e' he Q.φ Q.φ_alg hb (isCompact_quaternionPolyball (|C| + 1)) (isCompact_integralAdelicLattice e') M hM
  have hint : ∀ d : Q.Dˣ, Q.u d ∈ K → IsIntegral ℤ (Q.reducedNorm₂ d.val) := fun d hd =>
    int_of_pow _ N hN fun k => by
      have : N • (Q.u d ^ k).val.det ∈ DefiniteUnitaryGroup.finiteIntegralAdeles F := hN' _ ⟨_, pow_mem hd k, rfl⟩
      have e1 : (Q.u d).val.det = algebraMap F (FiniteAdeles₄ F) (Q.reducedNorm₂ d.val) := (h1 d.val).2.1
      rw [Units.val_pow_eq_pow_val, Matrix.det_pow, e1, ← map_pow] at this
      exact this
  refine ⟨(hT.preimage Units.val_injective.injOn).toFinset, fun d hd => ?_⟩
  have n1 : Q.reducedNorm₂ d.val * Q.reducedNorm₂ (d⁻¹).val = 1 := by
    rw [← (h2 _ _).1, Units.mul_inv]
    simpa using (h3 1).2
  have i1 := hint d hd
  have i2 := hint d⁻¹ (by rw [map_inv]; exact inv_mem hd)
  let η : (𝓞 F)ˣ := ⟨⟨_, i1⟩, ⟨_, i2⟩, Subtype.ext n1, Subtype.ext ((mul_comm _ _).trans n1)⟩
  obtain ⟨r, hr, a, ha⟩ := hR η
  let v := algebraMap (𝓞 F) F
  have ha' : Q.reducedNorm₂ d.val = v r * v a ^ 2 := by
    have h4 : v (η : 𝓞 F) = v ((r * a ^ 2 : (𝓞 F)ˣ) : 𝓞 F) := congrArg (fun x : (𝓞 F)ˣ => v x) ha
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow] at h4
    exact h4
  set c : F := v ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) with hc
  have ci : IsIntegral ℤ c := (((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F)).2
  have ac : v a * c = 1 := by rw [hc, ← map_mul, Units.mul_inv, map_one]
  have c0 : c ≠ 0 := right_ne_zero_of_mul_eq_one ac
  have x0 : c • d.val ≠ 0 := smul_ne_zero c0 d.ne_zero
  have nx : Q.reducedNorm₂ (c • d.val) = v r := by
    rw [Algebra.smul_def, (h2 _ _).1, (h3 c).2, ha']
    linear_combination (v r * (v a * c + 1)) * ac
  refine ⟨Units.mk0 _ x0, ?_, v a, ?_⟩
  · refine (Set.Finite.mem_toFinset _).2 ⟨fun w => nb ?_, ?_⟩
    · change Quaternion.normSq (Q.φ w (c • d.val)) ≤ _
      rw [← ((h1 _).2.2.2.2.1 w).1, nx]
      exact hC r hr w
    · change M • Q.ι (c • d.val) ∈ IntegralAdelicLattice e'
      have e2 : M • Q.ι (c • d.val) = algebraMap F (FiniteAdeles₄ F) c • (M • Q.ι d.val) := by
        rw [map_smul, ← algebraMap_smul (FiniteAdeles₄ F) c (Q.ι d.val), smul_comm]
      rw [e2]
      exact smul_mem_integralAdelicLattice e' ((DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff c).2 ci) (hM' _ ⟨_, hd, rfl⟩)
  · change d.val = _ • c • d.val
    rw [smul_smul, ac, one_smul]
end QuaternionJacquetLanglands.Cl
namespace QuaternionJacquetLanglands
theorem cls : Alg → Cls := fun hA _ _ _ _ Q => ⟨Cl.cl1 hA Q, Cl.cl2 hA Q, Cl.cl3 hA Q⟩
end QuaternionJacquetLanglands
end
end
