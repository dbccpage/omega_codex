import Gln.GaussianModel.ArthurParameters.Arithmetic.Descent
import Gln.GaussianModel.ArthurParameters.Arithmetic.CocompactLattice
import Gln.GaussianModel.Ramanujan.Lattice.ArithmeticGroup.Main
import Mathlib.RingTheory.Trace.Defs
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Topology Arithmetic RamanujanBound RamanujanBound.Arith
open scoped MatrixGroups Kronecker Pointwise
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable {p N : ℕ} (O O₀ : Type) {K K₀ : Type} [CommRing O] [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀]

section
variable [Field K] [Field K₀] [Algebra K₀ K] (e : (n → K) ≃ₗ[K₀] Fin N → K₀)

def res : GL n K →* GL (Fin N) K₀ := Units.map <| LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp <| (e.conjAlgEquiv K₀).toMonoidHom.comp
  ⟨⟨fun g => g.mulVecLin.restrictScalars K₀, LinearMap.ext one_mulVec⟩, fun g h => LinearMap.ext fun x => (mulVec_mulVec x g h).symm⟩

theorem res_mulVec (g : GL n K) (x) : (res e g).1 *ᵥ e x = e (g.1 *ᵥ x) := 
  (LinearMap.toMatrix'_mulVec (e.conjAlgEquiv K₀ (g.1.mulVecLin.restrictScalars K₀)) _).trans (by simp)

variable [Algebra O K] [Algebra O₀ K₀] [IsFractionRing O₀ K₀]

structure IsPair (D : ℕ) (Γ : Subgroup (GL n K)) (Γ' : Subgroup SL(N, K₀)) : Prop extends G.IsLattice O Γ where
  mem_iff (g) : g ∈ Γ ↔ g ∈ G.points K ∧ ∃ γ ∈ Γ', γ.toGL = res e g
  fg' : Γ'.FG
  cocompact' (l : ℤ) : ∃ S : Finset (Lat O₀ K₀ N), ∀ A : Lat O₀ K₀ N, A.level = l → ∃ γ ∈ Γ', γ • A ∈ S
  deep : IsDeep (unif O₀ ^ D) (Γ'.map Matrix.SpecialLinearGroup.toGL)
  far : ∀ γ ∈ Γ', ∀ A : Lat O₀ K₀ N, A.scale D ≤ γ • A → γ = 1
  near : ∀ γ ∈ Γ', ∀ g ∈ G.points K, ∀ h ∈ G.points K,
    (res e h • Lat.std O₀ K₀ N).scale D ≤ γ • res e g • Lat.std O₀ K₀ N → ∃ δ ∈ Γ, res e δ = γ.toGL

variable (K K₀) [IsDomain O] [IsFractionRing O K] [Algebra O₀ O] [Module.Finite O₀ O] [Algebra O₀ K] [IsScalarTower O₀ O K] [IsScalarTower O₀ K₀ K]

omit [IsDiscreteValuationRing O₀] in
theorem exists_spanning : ∃ (k : ℕ) (f : (Fin k → K₀) →ₗ[K₀] K), Function.Surjective f ∧
    f '' (Set.univ.pi fun _ => .range (algebraMap O₀ K₀)) = .range (algebraMap O K) := by
  have := FaithfulSMul.trans O₀ K₀ K
  have := FaithfulSMul.tower_bot O₀ O K
  obtain ⟨k, s, e⟩ := Module.Finite.exists_fin (R := O₀) (M := O)
  refine ⟨k, Fintype.linearCombination K₀ (algebraMap O K ∘ s), ?_, ?_⟩
  · rw [← span_range_eq_top_iff_surjective_fintypeLinearCombination, Set.range_comp]
    exact span_eq_top_localization_localization K₀ (nonZeroDivisors O₀) K e
  · rw [← Set.range_piMap, ← Set.range_comp, ← ((span_range_eq_top_iff_surjective_fintypeLinearCombination ..).1 e).range_comp (algebraMap O K)]
    congr 1; ext; simp [Fintype.linearCombination_apply, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

end

section
variable [NontriviallyNormedField K₀] [CompleteSpace K₀] [NormedField K] [NormedAlgebra K₀ K] [Algebra O₀ K₀] (e : (n → K) ≃ₗ[K₀] Fin N → K₀)

variable {O₀} in
omit [IsDomain O₀] [IsDiscreteValuationRing O₀] in
theorem exists_coordinates [CharZero K] {E : CMFieldOrder p O₀ K₀} (T : Arithmetic.Above K E) :
    ∃ Ψ : SL[n × Fin T.r, K₀] ≃ₜ* SL(N, K₀), (∀ γ, (Ψ γ).1.trace = γ.1.trace) ∧ ∀ g, (Ψ (T.embed G g)).toGL = res e g := by
  let b := T.b.smulTower' (Pi.basisFun K n)
  obtain ⟨ψ, h⟩ : ∃ ψ : _ ≃ₐ[K₀] _, ∀ g : GL n K, ψ (T.L g.1) = (res e g).1 := by
    refine ⟨(LinearMap.toMatrixAlgEquiv b).symm.trans ((e.conjAlgEquiv K₀).trans LinearMap.toMatrixAlgEquiv'), fun g => ?_⟩
    rw [AlgEquiv.trans_apply, (AlgEquiv.symm_apply_eq _ (y := g.1.mulVecLin.restrictScalars K₀)).2]; rfl
    ext; simp [LinearMap.toMatrixAlgEquiv_apply, b, blocks_apply, Module.Basis.smulTower'_repr, Module.Basis.smulTower'_apply,
      Algebra.leftMulMatrix_eq_repr_mul, mul_comm]
  have c := ψ.toLinearEquiv.toContinuousLinearEquiv.continuous
  have c' := ψ.symm.toLinearEquiv.toContinuousLinearEquiv.continuous
  exact ⟨⟨⟨ψ.toEquiv.subtypeEquiv fun X => by simp [det_map], fun _ _ => Subtype.ext (map_mul ψ _ _)⟩, (c.comp continuous_subtype_val).subtype_mk _,
    (c'.comp continuous_subtype_val).subtype_mk _⟩, fun γ => Matrix.trace_map ψ γ.1, fun g => Units.ext (h g)⟩

variable [IsUltrametricDist K₀] [CharZero K₀] [CharZero K] [FiniteDimensional K₀ K] [IsFractionRing O₀ K₀] [Finite (IsLocalRing.ResidueField O₀)]
variable [loc₀ : IsLocal p O₀ K₀]

variable {O₀} in
theorem exists_arithmetic (E : CMFieldOrder p O₀ K₀) : ∃ f : G.points K →* SL(N, K₀), (∀ g, (f g).toGL = res e g) ∧
    (∀ g, (f g).1.trace = Algebra.trace K₀ K g.1.1.trace) ∧ ∀ Z W, IsCompact Z → IsCompact W → ∃ Γ, Cocompact Γ ∧ Cocompact (Γ.comap f) ∧
      (∀ g, f g ∈ Γ → ∀ a b, IsAlgebraic ℤ (g.1 a b)) ∧ (∀ γ ∈ Γ, γ.1.trace ∈ W → γ⁻¹.1.trace ∈ W → γ = 1) ∧
      ∀ γ ∈ Γ, ∀ g h, (f h)⁻¹ * γ * f g ∈ Z → γ ∈ f.range := by
  obtain ⟨T⟩ : Nonempty (Arithmetic.Above K E) := inferInstance
  obtain ⟨Ψ, tr, h⟩ := G.exists_coordinates e T
  have pos := posDef_blocks G (Fin T.r)
  refine ⟨Ψ.toMonoidHom.comp (T.embed G), h, fun g => (tr _).trans ?_, fun Z W cZ cW => ?_⟩
  · rw [trace, trace, map_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => (Algebra.trace_eq_matrix_trace T.b (g.1 a a)).symm
  obtain ⟨M, ne, deep⟩ := exists_deep E pos cW
  obtain ⟨M', ne', sep⟩ := T.exists_separated G (Ψ.toHomeomorph.isCompact_preimage.2 cZ)
  let Γ := special E.Λ (G.posForm ⊗ₖ (1 : Matrix (Fin T.r) _ _)) ⊓ ((modulo (M * M')).toMonoidHom.comp SpecialLinearGroup.coeMonoidHom).ker
  refine ⟨Γ.map (Ψ.toMonoidHom.comp (Matrix.SpecialLinearGroup.map E.ι)), ?_, ?_, fun g ⟨γ, _, o⟩ a b => ?_, ?_, ?_⟩
  · obtain ⟨γ, u, b⟩ := cocompact_unitary E pos
    obtain ⟨γ, u, Y, c, m⟩ := b.deepen E (mul_ne_zero ne ne') (Γ := special _ _) u
    exact ⟨_, c.image (map_continuous Ψ), Ψ.surjective.forall.2 fun g => ⟨_, ⟨_, u g, rfl⟩, _, m g, map_mul ..⟩⟩
  · obtain ⟨γ, u, b⟩ := T.cocompact G
    obtain ⟨γ, u, Y, c, m⟩ := b.deepen E (mul_ne_zero ne ne') u
    refine ⟨_, (T.isClosedEmbedding_L.comp G.isClosedEmbedding_points).isCompact_preimage (c.image continuous_subtype_val), fun g => ?_⟩
    obtain ⟨δ, o⟩ := (u g).1.2
    exact ⟨δ, ⟨γ g, ⟨(u g).1.1, (u g).2⟩, congrArg Ψ o.symm⟩, T.embed G (g * δ), by rw [map_mul, o]; exact m g, rfl⟩
  · have o : γ.map E.ι = T.embed G g := Ψ.injective o
    have o : (γ.1.submatrix (a, ·) (b, ·)).map E.ι = Algebra.leftMulMatrix T.b (g.1 a b) := Matrix.ext fun i j => congr($o (a, i) (b, j))
    let := ((algebraMap K₀ K).comp E.ι).toAlgebra
    refine (IsIntegral.isAlgebraic (R := E.Λ) ⟨_, (γ.1.submatrix (a, ·) (b, ·)).charpoly_monic, Algebra.leftMulMatrix_injective T.b ?_⟩).restrictScalars ℤ
    rw [RingHom.algebraMap_toAlgebra, ← Polynomial.eval₂_map, ← charpoly_map, o, ← Polynomial.aeval_def, ← Polynomial.aeval_algHom_apply,
      aeval_self_charpoly, map_zero]
  · rintro _ ⟨γ, m, rfl⟩ u v
    have t (γ : SL[n × Fin T.r, E.Λ]) : E.ι γ.1.trace = (Ψ (γ.map E.ι)).1.trace := (AddMonoidHom.map_trace ..).trans (tr (γ.map E.ι)).symm
    rw [← map_inv] at v
    have := deep _ m.1 (modulo_mono (dvd_mul_right ..) m.2) (Set.mem_of_eq_of_mem (t γ) u) (Set.mem_of_eq_of_mem (t γ⁻¹) v)
    rw [(map_eq_one_iff _ SpecialLinearGroup.toGL_injective).1 this, map_one]
  · rintro _ ⟨γ, m, rfl⟩ g h z
    exact (sep γ m.1 (modulo_mono (dvd_mul_left ..) m.2) g h (show Ψ _ ∈ Z by rw [map_mul, map_mul, map_inv]; exact z)).imp fun _ => congrArg Ψ

omit [IsUltrametricDist K₀] [CharZero K] in
variable {O} (K) in
theorem isCompact_multiples [Algebra O K] [IsFractionRing O K] [loc : IsLocal p O K] {c : O} (ne : c ≠ 0) :
    IsCompact {x : K | c • x ∈ (algebraMap O K).range} := by
  simp only [Algebra.smul_def]
  exact (Homeomorph.mulLeft₀ (algebraMap O K c) (by simpa)).isCompact_preimage.2 loc.compact

variable {O₀} in
theorem exists_pair_of_norms [Algebra O K] [IsFractionRing O K] [IsLocalRing O] [IsLocal p O K] (E : CMFieldOrder p O₀ K₀) (D : ℕ) {c : O} (ne : c ≠ 0) :
    ∃ Γ Γ', G.IsPair O O₀ e D Γ Γ' ∧ IsDeep c Γ := by
  obtain ⟨f, res, tr, h⟩ := G.exists_arithmetic e E
  have k (D : ℕ) := isCompact_multiples K₀ (pow_ne_zero D (irreducible_unif O₀).ne_zero)
  obtain ⟨Γ, co, co', alg, deep, near⟩ := h _ _ (IsCompact.inv (G := SL(N, K₀)) (SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (k D).matrix))
    (((isCompact_multiples K ne).image (Algebra.trace K₀ K).continuous_of_finiteDimensional).union ((k D).union (k (N * D + D))))
  have d : IsDeep c ((Γ.comap f).map (Subgroup.subtype _)) := by
    rintro _ ⟨γ, m, rfl⟩ u v
    have := deep _ m (.inl ⟨_, u, (tr γ).symm⟩) (.inl ⟨_, v, map_inv f γ ▸ (tr γ⁻¹).symm⟩)
    exact Units.ext (ext_iff_mulVec.2 fun x => by simpa [← res, this] using (res_mulVec e γ x).symm)
  have far (γ) (m : γ ∈ Γ) (A : Lat O₀ K₀ N) (l : A.scale D ≤ γ • A) : γ = 1 := by
    refine deep γ m (.inr (.inr (trace_mem (A := A) ?_))) (.inr (.inr (trace_mem (A := A) ?_)))
    · exact Lat.smul_scale.trans_le ((Lat.scale_anti (by omega)).trans (scale_le_symm (Lat.level_sl_smul γ).symm l))
    · rw [← Lat.smul_le_smul (g := γ.toGL), ← Lat.sl_smul, smul_inv_smul]
      exact (Lat.scale_anti (by omega)).trans l
  have J : ∀ᶠ g : SL(N, K₀) in 𝓝 1, g.toGL • Lat.std O₀ K₀ N ≤ Lat.std O₀ K₀ N := Filter.mem_of_superset
    ((loc₀.isOpen.matrix.preimage SpecialLinearGroup.isClosedEmbedding_val.continuous).mem_nhds fun a b => ⟨if a = b then 1 else 0, by simp [one_apply]⟩)
    fun g => (Lat.smul_std_le (g := SpecialLinearGroup.toGL g)).2
  obtain ⟨S, fin, h⟩ := co.exists_finite (J := {g | g • Lat.std O₀ K₀ N = Lat.std O₀ K₀ N}) <| (J.and (inv_mem_nhds_one _ J)).mono fun g h =>
    h.1.antisymm (by simpa using (Lat.smul_le_smul (g := g.toGL)).2 h.2)
  have cover := cocompact_level (Γ := Γ) (fin.image (· • Lat.std O₀ K₀ N)) fun g => by
    obtain ⟨γ, u, s, v, k, w : _ = _, rfl⟩ := h g
    exact ⟨_, inv_mem u, s, v, by simp [mul_smul, w]⟩
  obtain ⟨S, h⟩ := cover 0
  refine ⟨_, Γ, ⟨G.isLattice_of_cocompact (fun o => E.isUnit.ne_zero (by simp [o])) co' d alg, fun g => ⟨?_, ?_⟩,
    fg_of_cocompact S.finite_toSet h fun γ m A e => far γ m A (by simpa [e] using Lat.scale_anti (A := A) D.cast_nonneg), cover, ?_, far,
    fun γ m g u h v l => ?_⟩, d⟩
  · rintro ⟨g, m, rfl⟩; exact ⟨g.2, _, m, res g⟩
  · exact fun ⟨m, γ, u, o⟩ => ⟨⟨g, m⟩, show f _ ∈ Γ from SpecialLinearGroup.toGL_injective (o.trans (res ⟨g, m⟩).symm) ▸ u, rfl⟩
  · rintro _ ⟨γ, m, rfl⟩ u v
    rw [deep γ m (.inr (.inl u)) (.inr (.inl v)), map_one]
  suffices γ ∈ f.range by obtain ⟨δ, rfl⟩ := this; exact ⟨δ, ⟨δ, m, rfl⟩, (res δ).symm⟩
  refine near γ m ⟨g, u⟩ ⟨h, v⟩ (Set.mem_inv.2 ?_)
  replace l : ((f ⟨h, v⟩)⁻¹ * γ * f ⟨g, u⟩)⁻¹.toGL • (Lat.std O₀ K₀ N).scale D ≤ Lat.std O₀ K₀ N := by
    rw [← Lat.smul_le_smul (g := γ.toGL * Chevalley.res e g)]
    simpa [res, mul_smul, Lat.smul_scale, Lat.sl_smul] using l
  generalize ((f ⟨h, v⟩)⁻¹ * γ * f ⟨g, u⟩)⁻¹ = x at l ⊢
  rw [Lat.scale, ← mul_smul, Lat.smul_std_le] at l
  exact fun a b => by simpa [diagonal_pow, unifUnit, Algebra.smul_def, mul_comm] using l a b

end

theorem isLocal_extend (K₀ K : Type) [NontriviallyNormedField K₀] [CompleteSpace K₀] [NormedField K] [NormedAlgebra K₀ K] [Algebra O₀ K₀] [Algebra O K]
    [IsFractionRing O₀ K₀] [IsDomain O] [IsFractionRing O K] [Algebra O₀ O] [Module.Finite O₀ O] [Algebra O₀ K] [IsScalarTower O₀ O K]
    [IsScalarTower O₀ K₀ K] (loc : IsLocal p O₀ K₀) : IsLocal p O K := by
  obtain ⟨k, f, s, e⟩ := exists_spanning O O₀ K K₀
  have := Module.Finite.of_surjective f s
  exact ⟨e ▸ (isCompact_univ_pi fun _ => loc.compact).image f.continuous_of_finiteDimensional,
    e ▸ f.isOpenMap_of_finiteDimensional s _ (isOpen_set_pi Set.finite_univ fun _ _ => loc.isOpen),
    by rw [← map_natCast (algebraMap K₀ K), norm_algebraMap']; exact loc.small⟩

variable [Field K] [Algebra O K]

theorem exists_pair [Field K₀] [Algebra K₀ K] (e : (n → K) ≃ₗ[K₀] Fin N → K₀) [Algebra O₀ K₀] [IsFractionRing O₀ K₀] (p : ℕ) [Fact p.Prime]
    [Finite (IsLocalRing.ResidueField O₀)] [CharZero O₀] [Algebra ℤ_[p] O₀] [Module.Finite ℤ_[p] O₀]
    [IsDomain O] [IsLocalRing O] [IsFractionRing O K] [Algebra O₀ O] [Module.Finite O₀ O] [Algebra O₀ K] [IsScalarTower O₀ O K]
    [IsScalarTower O₀ K₀ K] (D : ℕ) {c : O} (ne : c ≠ 0) : ∃ Γ Γ', G.IsPair O O₀ e D Γ Γ' ∧ IsDeep c Γ := by
  obtain ⟨E⟩ := nonempty_cm p O₀ K₀
  have := faithful p O₀
  have : CharZero K₀ := charZero_of_injective_algebraMap (IsFractionRing.injective O₀ K₀)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap K₀ K).injective
  let := ((algebraMap O₀ K₀).comp (algebraMap ℤ_[p] O₀)).toAlgebra
  have : IsScalarTower ℤ_[p] O₀ K₀ := .of_algebraMap_eq' rfl
  have := FaithfulSMul.trans ℤ_[p] O₀ K₀
  let : Algebra ℚ_[p] K₀ := (IsFractionRing.lift (FaithfulSMul.algebraMap_injective ℤ_[p] K₀)).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] K₀ := .of_algebraMap_eq fun _ => (IsFractionRing.lift_algebraMap ..).symm
  have : Module.Finite ℚ_[p] K₀ := let ⟨_, f, s, _⟩ := exists_spanning O₀ ℤ_[p] K₀ ℚ_[p]; .of_surjective f s
  have : Module.Finite K₀ K := let ⟨_, f, s, _⟩ := exists_spanning O O₀ K K₀; .of_surjective f s
  let := spectralNorm.nontriviallyNormedField ℚ_[p] K₀
  let : NormedAlgebra ℚ_[p] K₀ := spectralNorm.normedAlgebra ℚ_[p] K₀
  have := FiniteDimensional.complete ℚ_[p] K₀
  have : IsUltrametricDist K₀ := .of_normedAlgebra ℚ_[p]
  let := spectralNorm.normedField K₀ K
  let : NormedAlgebra K₀ K := spectralNorm.normedAlgebra K₀ K
  have := isLocal_extend O₀ ℤ_[p] ℚ_[p] K₀ ⟨isCompact_range PadicInt.isOpenEmbedding_coe.continuous, PadicInt.isOpenEmbedding_coe.isOpen_range, Padic.norm_p_lt_one⟩
  have _ := isLocal_extend O O₀ K₀ K this
  exact G.exists_pair_of_norms O e E D ne

variable (K) in
theorem exists_lattice (p : ℕ) [Fact p.Prime] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [CharZero O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] [IsFractionRing O K] {c : O} (ne : c ≠ 0) :
    ∃ Γ : Subgroup (GL n K), G.IsLattice O Γ ∧ IsDeep c Γ :=
  let ⟨Γ, _, h, d⟩ := G.exists_pair O O (.funCongrLeft K K (Fintype.equivFin n).symm) p 0 ne; ⟨Γ, h.toIsLattice, d⟩

end ArthurParameters.Chevalley
