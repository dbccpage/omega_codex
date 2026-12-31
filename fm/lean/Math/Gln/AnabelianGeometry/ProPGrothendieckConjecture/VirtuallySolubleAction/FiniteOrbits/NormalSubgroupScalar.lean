import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.SolubleDerivedLength
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.DualVector
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.InducedAction

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction.DualVector₂
open Module Filter Topology Matrix IsLocalRing
open ProPGrothendieck.PowerSeriesLayers (MatrixEntryCondition sp)
open scoped commutatorElement
theorem dr_acts_trivially_of_finite_index (r : ℕ) : ∃ d, ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (G K : Subgroup (MulAut Q)) (W : Submodule ℂ_[p] (Q → ℂ_[p])) [FiniteDimensional ℂ_[p] W] n, finrank ℂ_[p] W ≤ r →
    (∀ k ∈ G, ∀ y, Tendsto (fun n : ℕ => (k ^ p ^ n) y) atTop (𝓝 y)) → (∀ φ ∈ W, Continuous φ ∧ ∀ k ∈ G, φ ∘ k ∈ W) → K.relIndex G ≠ 0 → (∀ k ∈ dr K n, ∀ φ ∈ W, φ ∘ k = φ) → ∀ k ∈ dr G d, ∀ φ ∈ W, φ ∘ k = φ := by
  obtain ⟨d, hd⟩ := soluble_linear_derived_length_bounded r
  refine ⟨d, fun p hp Q _ _ G K W _ n fr li st ix hK => ?_⟩
  let ρ : Representation ℂ_[p] G W := ⟨⟨fun k => (LinearMap.funLeft _ _ k⁻¹.1).restrict fun φ m => (st φ m).2 _ k⁻¹.2, by ext; simp [LinearMap.funLeft]⟩, fun x y => by ext; simp [LinearMap.funLeft]⟩
  let β := finBasis ℂ_[p] W
  let F := (LinearMap.toMatrixAlgEquiv β).toMonoidHom.comp ρ
  have t : ∀ k : G, Tendsto (fun n => F (k ^ p ^ n)) atTop (𝓝 1) := fun k => tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
    have : Tendsto (fun n => ρ (k ^ p ^ n) (β j)) atTop (𝓝 (β j)) := tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun y =>
      (((st _ (β j).2).1.tendsto y).comp (li _ k⁻¹.2 y)).congr fun n => by rw [Function.comp_apply, ← Subgroup.coe_pow, inv_pow]; rfl)
    convert ((β.coord i).continuous_of_finiteDimensional.tendsto _).comp this using 1
    · exact funext fun n => LinearMap.toMatrix_apply β β _ i j
    · simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  obtain ⟨m, hm⟩ := exists_derivedSeries_le_ker_of_filtration p F.toHomUnits (fun j => (dr K j).subgroupOf G) (by rwa [dr, derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype])
    (fun j => Subgroup.commutator_le.2 fun x u y v => (Subgroup.map_commutator _ _ K.subtype).ge (Subgroup.commutator_mem_commutator u v))
    (fun k => Units.isEmbedding_embedProduct.tendsto_nhds_iff.2 ((t k).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp ((t k⁻¹).congr fun n => by rw [inv_pow]; rfl)))) (d := n)
    fun k u => Units.ext ((congrArg (LinearMap.toMatrixAlgEquiv β) (LinearMap.ext fun φ => Subtype.ext (hK _ (inv_mem u) _ φ.2))).trans (map_one _))
  have : Group.IsSolvable ρ.toHomUnits.range := ⟨m, by
    rw [← map_derivedSeries_eq ρ.toHomUnits.rangeRestrict_surjective, Subgroup.map_eq_bot_iff, MonoidHom.ker_rangeRestrict]
    exact fun k u => Units.ext ((LinearMap.toMatrixAlgEquiv β).injective ((congrArg Units.val (hm u)).trans (map_one _).symm))⟩
  rintro _ ⟨k, u, rfl⟩ φ o
  exact congrArg Subtype.val (DFunLike.congr_fun (hd _ W _ ((Units.coeHom _).comp ρ.toHomUnits.range.subtype) fr _ (map_derivedSeries_le_derivedSeries ρ.toHomUnits.rangeRestrict d ⟨_, inv_mem u, rfl⟩)) ⟨φ, o⟩)
variable {K : Type} [Field K] {R : ValuationSubring K} {r : ℕ} {Ω : Matrix (Fin r) (Fin r) K} (f : PowerSeriesLayers.IsUnimodularAlternatingForm R Ω)
include f
theorem mem_subalgebra_of_pow_mem_near_one {n : Matrix (Fin r) (Fin r) K} (s : MatrixEntryCondition R (n - 1)) {N : ℕ} (N0 : N ≠ 0) (S : Subalgebra K (Matrix (Fin r) (Fin r) K)) (h : n ^ N ∈ S) : n ∈ S := by
  have o : (1 : Matrix (Fin r) (Fin r) R).map R.subtype = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨c, rfl⟩ := exists_map_subtype_eq_of_integral (integral_of_small_sub_of_integral s (o ▸ integral_map_subtype 1))
  rw [← o, ← Matrix.map_sub _ (map_sub _), small_map_subtype_iff_map_residue_eq_zero, Matrix.map_sub _ (map_sub _), sub_eq_zero, Matrix.map_one _ (map_zero _) (map_one _)] at s
  obtain ⟨q, e⟩ := IR.exists_aeval_pow_eq_self (R := R) (n := Fintype.card (Fin r)) (residue R) (N := N) ((R.valuation_eq_one_iff _).2 (f.2.2.2.2 N N0)) (c.map R.subtype) _ c.charpoly_monic
    (by rw [← Polynomial.aeval_map_algebraMap K, ← charpoly_map]; exact aeval_self_charpoly _) (by rw [← charpoly_map, s, charpoly_one])
  rw [← e, ← Polynomial.aeval_map_algebraMap K]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.2 h) (Polynomial.aeval_mem_adjoin_singleton K _)
theorem scalar_of_normal_abelian_mod_scalars {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin r) K) (M A : Subgroup Γ) (sm : ∀ g, MatrixEntryCondition R ((ρ g).1 - 1)) (top : sp (M.map ρ) = ⊤) (nm : ∀ g ∈ M, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (h : ∀ a ∈ A, ∀ b ∈ A, PowerSeriesLayers.SquareMatrixCondition (ρ ⁅a, b⁆).1) : ∀ a ∈ A, PowerSeriesLayers.SquareMatrixCondition (ρ a).1 := by
  have := (charZero_of_fo f).1
  have r2 := f.1
  let o : Fin r := ⟨0, by omega⟩
  have cm : ∀ a ∈ A, ∀ b ∈ A, Commute (ρ a) (ρ b) := fun a u b v => by
    obtain ⟨s, e⟩ := h a u b v
    have d : GeneralLinearGroup.det (ρ ⁅a, b⁆) = 1 := by rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    have d1 : s ^ r = 1 := by simpa [e, -map_commutatorElement] using congrArg Units.val d
    have s1 : R.valuation (s - 1) < 1 := by simpa [e, -map_commutatorElement] using sm ⁅a, b⁆ o o
    lift s to R using by simpa using add_mem (R.mem_of_valuation_le_one _ s1.le) (one_mem R)
    have s2 : residue R s = 1 := by rw [← sub_eq_zero, ← map_one (residue R), ← map_sub, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]; exact s1
    have := geom_sum_mul s r
    rw [show s ^ r = 1 from Subtype.ext d1, sub_self, mul_eq_zero, sub_eq_zero] at this
    obtain rfl := this.resolve_left fun z => by
      have := congrArg (residue R) z
      simp [s2] at this
      omega
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact Units.ext (e.trans (one_smul _ _))
  intro a ha
  let C := AlgebraicClosure K
  let φ : Matrix (Fin r) (Fin r) K →ₐ[K] End C (Fin r → C) := ((toLinAlgEquiv' (R := C)).toAlgHom.restrictScalars K).comp (Algebra.ofId K C).mapMatrix
  let τ : Γ →* End C (Fin r → C) := (φ.toMonoidHom.comp (Units.coeHom _)).comp ρ
  have : Nonempty (Fin r) := ⟨o⟩
  obtain ⟨v, v0, χ, hχ⟩ := exists_common_eigenvector_of_commute₃ (fun b : A => τ b) fun x y => ((cm _ x.2 _ y.2).map (φ.toMonoidHom.comp (Units.coeHom _)) :)
  have i := iSupIndep.iInf (fun b : A => End.eigenspace (τ b)) fun _ => End.eigenspaces_iSupIndep _
  have fi : Set.Finite {χ : A → C | ⨅ b : A, End.eigenspace (τ b) (χ b) ≠ ⊥} := @Finite.of_fintype _ i.fintypeNeBotOfFiniteDimensional
  have k : ∀ (χ : A → C) u, u ∈ ⨅ b : A, End.eigenspace (τ b) (χ b) ↔ ∀ b : A, τ b u = χ b • u := fun χ u => by simp only [Submodule.mem_iInf, End.mem_eigenspace_iff]
  have mv : ∀ (g : M) u, (∀ b : A, τ b u = χ b • u) → ∀ b : A, τ b (τ g u) = χ ⟨_, nm _ g⁻¹.2 _ b.2⟩ • τ g u := fun g u w b => by
    rw [← map_smul, ← w, ← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul]
    simp [mul_assoc]
  let S : Subalgebra K (Matrix (Fin r) (Fin r) K) :=
    { carrier := {B | ∀ u, (∀ b : A, τ b u = χ b • u) → ∀ b : A, τ b (φ B u) = χ b • φ B u}
      mul_mem' := fun x y u w => by rw [map_mul]; exact x _ (y u w)
      add_mem' := fun x y u w b => by rw [map_add, LinearMap.add_apply, map_add, x u w, y u w, smul_add]
      algebraMap_mem' := fun c u w b => by rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K C, Module.algebraMap_end_apply, map_smul, w, smul_comm] }
  have all : ∀ B, B ∈ S := fun B => (Submodule.span_le (p := S.toSubmodule)).2 (by
    rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩
    lift g to M using m
    obtain ⟨x, y, l, e⟩ := fi.exists_lt_map_eq_of_forall_mem (f := fun (n : ℕ) (b : A) => χ ⟨_, nm _ (g ^ n)⁻¹.2 _ b.2⟩) fun n =>
      (Submodule.ne_bot_iff _).2 ⟨_, (k _ _).2 (mv (g ^ n) v hχ), fun z => v0 (by simpa [← End.mul_apply, ← map_mul, -map_pow] using congrArg (τ (g ^ n)⁻¹) z)⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt l
    refine mem_subalgebra_of_pow_mem_near_one f (sm g) c.succ_ne_zero S fun u w b => ?_
    rw [← Units.val_pow_eq_pow_val, ← map_pow]
    refine (mv (g ^ (c + 1)) u w b).trans (congrArg (· • _) (.trans (congrArg χ (Subtype.ext ?_)) ((congrFun e ⟨_, nm _ (g ^ x).2 _ b.2⟩).symm.trans (congrArg χ (Subtype.ext ?_)))))
    · simp only [Subgroup.coe_inv, Subgroup.coe_pow]; group
    · simp only [Subgroup.coe_inv, Subgroup.coe_pow]; group) (top.ge trivial)
  obtain ⟨j, v1⟩ := Function.ne_iff.1 v0
  have e : ∀ x y, algebraMap K C ((ρ a).1 x y) = χ ⟨a, ha⟩ * algebraMap K C ((1 : Matrix _ _ K) x y) := fun x y => by
    have := congrFun (all (single y j 1) v hχ ⟨a, ha⟩) x
    refine mul_right_cancel₀ v1 ?_
    simpa [τ, φ, mulVec, dotProduct, single_apply, ite_and, one_apply, apply_ite (algebraMap K C), Algebra.ofId_apply, eq_comm (a := y)] using this
  refine ⟨(ρ a).1 o o, Matrix.ext fun x y => (algebraMap K C).injective ?_⟩
  rw [e, Matrix.smul_apply, smul_eq_mul, map_mul, e o o]
  simp
end ProPGrothendieck.VirtuallySolubleAction.DualVector₂
