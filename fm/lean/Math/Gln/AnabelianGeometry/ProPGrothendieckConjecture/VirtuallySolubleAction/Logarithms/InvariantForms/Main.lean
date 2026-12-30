import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.DerivedSeries

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter Module LieAlgebra ProPGrothendieck.IR
open ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers (ContinuousMulAut CongruenceAutSubgroup exists_characteristicOpen_le normal_of_characteristicOpen hom_comp_conj_eq power_mem_aux)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {N : Subgroup Y.Q}
theorem index_eq_of_character_conj (h : hasLogarithms G) (sl : SL) {P : Subgroup (MulAut Y.Q)} (ip : MulAut.conj.range ≤ P) (pc : P ≤ ContinuousMulAut Y) (pn : P ≤ Subgroup.normalizer (G : Set _)) (r : IsOpenCharacteristicSubgroup N) (t : IsTriangularOnAllLayers p G N) :
    ∃ P' ≤ P, P'.relIndex P ≠ 0 ∧ MulAut.conj.range ≤ P' ∧ ∀ e f : MulAut Y.Q →₀ ℂ_[p], (∀ k ∈ e.support ∪ f.support, k ∈ G) → S3 (HomologyTrivialStabilizer p G N) e f → ∀ U ≤ N, IsOpen (U : Set Y.Q) →
    (∃ e' f' : MulAut Y.Q →₀ ℂ_[p], (∀ k ∈ e'.support ∪ f'.support, k ∈ G) ∧ S3 (HomologyTrivialStabilizer p G U) e' f' ∧ ∀ ψ ∈ FiniteOrderCharacters₂ p U, ix e' f' ψ = ix e f ψ) ∧
    ∀ k ∈ P', (∀ y, k y ∈ U ↔ y ∈ U) → ∀ ψ ∈ FiniteOrderCharacters₂ p U, ∀ ψ' : U →* ℂ_[p], (∀ y z : U, z = k y → ψ' z = ψ y) → ix e f ψ' = ix e f ψ := by
  let τ := (actionOnFunctions h).comp (Subgroup.inclusion pc)
  have τi : ∀ k φ, τ k⁻¹ (τ k φ) = φ := fun k φ => by rw [← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, End.one_apply]
  have cj := fun k : P => conj_mem_logarithmLieAlgebra (h := h) ⟨k, pc k.2⟩ fun g => (pn k.2 g).1
  have st : ∀ (k : P) (φ : ivP h), φ.1 ∈ zeroExtendedCocycles₂ (1 : N →* ℂ_[p]) → (τ k φ).1 ∈ zeroExtendedCocycles₂ (1 : N →* ℂ_[p]) := fun k φ m => (homomorphism_iff_mem_zeroExtendedCocycles_one.1 (PowerSeriesLayers.CharacteristicOpenLayers.hom_comp_continuousMulAut r _ (homomorphism_iff_mem_zeroExtendedCocycles_one.2 ⟨φ.2.1, m⟩))).2
  refine (traceForm_brackets_preserved (V := cocycleLieSubmodule h r.1 one_mem_finiteOrderCharacters₃) (W := ivP h) (fun k => conjLieHom (τi k) (cj k)) (fun _ => Subtype.ext rfl) (fun _ _ _ => Subtype.ext rfl) fun k A m =>
    (mem_ker_cocycleLieSubmodule_iff _ _).2 fun φ j => congrArg (· ∘ k⁻¹.1) ((mem_ker_cocycleLieSubmodule_iff _ _).1 m _ (st k⁻¹ φ j))).elim fun Δ d => ?_
  refine ⟨Δ.map P.subtype, Subgroup.map_subtype_le _, by rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]; exact d.1, ?_, fun e f g s U l o => ?_⟩
  · rintro _ ⟨q, rfl⟩
    refine ⟨⟨_, ip ⟨q, rfl⟩⟩, d.2.1 _ fun A => (mem_ker_cocycleLieSubmodule_iff _ _).2 fun φ j => sub_eq_zero.2 ?_, rfl⟩
    refine logarithmLieAlgebra_pair_mem_of_isClosed r (M := LinearMap.eqLocus (LinearMap.funLeft ℂ_[p] ℂ_[p] ⇑(MulAut.conj q)⁻¹ ∘ₗ LinearMap.fst _ _ _) (LinearMap.snd _ _ _)) (isClosed_eq ((continuous_pi fun _ => continuous_apply _).comp continuous_fst) continuous_snd)
      (φ := τ (⟨_, ip ⟨q, rfl⟩⟩ : P)⁻¹ φ) (φ' := φ) (fun k m => funext fun y => ?_) A
    refine Eq.trans (congrArg φ.1 ?_) (congrFun (hom_comp_conj_eq (homomorphism_iff_mem_zeroExtendedCocycles_one.2 ⟨φ.2.1, j⟩) ((normal_of_characteristicOpen r).conj_mem _ (m q) q)) (k y))
    show q * k (q⁻¹ * y * q) * q⁻¹ = _
    simp [mul_assoc]
  obtain ⟨A, a⟩ := exists_logarithmLieAlgebra_eq_logCombination (h := h) fun k m => g k (Finset.mem_union_left _ m)
  obtain ⟨B, b⟩ := exists_logarithmLieAlgebra_eq_logCombination (h := h) fun k m => g k (Finset.mem_union_right _ m)
  refine ⟨(exists_sl2_relations_mod_ker_congr_mod_ideal (exists_derivedSeries_annihilatorIdeal_le_ker_cocycle o one_mem_finiteOrderCharacters₃ r t l) sl (homomorphismAnnihilatorIdeal_le r.1 o l) (R := fun A => A.1 ∈ logarithmOperatorSpan h G) (fun X => (exists_mem_eq_on_fg_of_mem_ivC X.2 (cocycleLieSubmodule_fg o one_mem_finiteOrderCharacters₃)).elim fun B u => ⟨⟨B, invariantForm_cl u.1⟩, u.1, (mem_ker_cocycleLieSubmodule_iff _ _).2 fun φ j =>
    sub_eq_zero.2 (congrArg Subtype.val (u.2 φ j).symm)⟩) ((triple_iff_mem_homomorphismAnnihilatorIdeal r.1 a b).1 s)).elim fun A' q => q.elim fun B' q => (exists_logCombination_of_mem_logarithmOperatorSpan le_rfl q.1).elim fun e' a' => (exists_logCombination_of_mem_logarithmOperatorSpan le_rfl q.2.1).elim fun f' b' =>
      ⟨e', f', fun k w => (Finset.mem_union.1 w).elim (a'.1 k) (b'.1 k), (triple_iff_mem_homomorphismAnnihilatorIdeal o a'.2 b'.2).2 q.2.2.1, fun ψ c =>
        (ix_eq_traceForm_cocycleLieSubmodule o c (lie_val_eq_br a'.2 b'.2)).trans ((traceForm_lie_lie_eq_of_sub_mem (exists_derivedSeries_annihilatorIdeal_le_ker_cocycle o c r t l) q.2.2.2.1 q.2.2.2.2).trans (ix_eq_traceForm_cocycleLieSubmodule o c (lie_val_eq_br a b)).symm)⟩, ?_⟩
  rintro _ ⟨k, m, rfl⟩ s ψ c ψ' w
  have s' : ∀ y, k⁻¹.1 y ∈ U ↔ y ∈ U := fun y => (s _).symm.trans (by simp)
  have w' : ∀ y z : U, z = k⁻¹.1 y → ψ z = ψ' y := fun y z e => (w z y (by simp [e])).symm
  have c' : ψ' ∈ FiniteOrderCharacters₂ p U := by
    have := IsLocallyConstant.comp_continuous c (((pc k⁻¹.2).comp continuous_subtype_val).subtype_mk fun y : U => (s' y).2 y.2)
    exact (congrArg IsLocallyConstant (funext fun y => w' y _ rfl)).mp this
  exact (ix_eq_traceForm_cocycleLieSubmodule o c' (lie_val_eq_br a b)).trans ((d.2.2 k m _ (cocycleLieSubmoduleFiniteDimensional o c') (exists_derivedSeries_annihilatorIdeal_le_ker_cocycle o c' r t l) A B).symm.trans
    ((traceForm_conjLieHom (τi k) (cj k) (τi k⁻¹) (Z := cocycleLieSubmodule h o c) (fun φ => comp_mem_zeroExtendedCocycles s' w') (fun φ => comp_mem_zeroExtendedCocycles s w) _).trans (ix_eq_traceForm_cocycleLieSubmodule o c (lie_val_eq_br a b)).symm))
omit hp in
theorem indexInvariance_of_nodalCurveReduction (lg : LogarithmsOnPolynomialFunctions) (sl : SL) : IndexInvariance := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ hp pp sf i0 h0 E _ _ _ _ κ c sm P U gp ig pc pn r t
  exact index_eq_of_character_conj (Y := { Q := Q, g := g, a := a, b := b, odd := hp, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out pp, sf := sf }) ⟨fun k m => pc k (gp m), lg p Q g a b G₀ hp pp sf i0 h0 E κ c sm⟩ sl (ig.trans gp) pc pn r t
end ProPGrothendieck.VirtuallySolubleAction
