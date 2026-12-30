import Gln.AnabelianGeometry.Foundations.RepresentationTheory.NilpotentMonomial.CyclicBlockMatrices
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.NilpotentMonomial.Reindexing
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open BlockCyclicCharpoly Matrix
theorem toMatrix_eq_blockDiagonal_cyclic {R V ι : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι] [DecidableEq ι] {n : ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (p : ι → ℕ) [∀ i, NeZero (p i)] (M : ∀ i, Matrix (n i) (n i) R) (B : Module.Basis ((i : ι) × (ZMod (p i) × n i)) R V) (T : V →ₗ[R] V)
    (h1 : ∀ i k k' a, k'.val = k.val + 1 → T (B ⟨i, k, a⟩) = B ⟨i, k', a⟩)
    (h2 : ∀ i k a, k.val + 1 = p i → T (B ⟨i, k, a⟩) = ∑ c, M i c a • B ⟨i, 0, c⟩) :
    LinearMap.toMatrix B B T = blockDiagonal' fun i => cyc (p i) 1 (M i) := by
  ext ⟨j, k', c⟩ ⟨i, k, a⟩
  rw [LinearMap.toMatrix_apply]
  have hk := ZMod.val_lt k
  have hk' := ZMod.val_lt k'
  by_cases e : k.val + 1 = p i
  · rw [h2 i k a e]
    by_cases h : j = i
    · subst h
      have : k'.val ≠ p j := hk'.ne
      by_cases h0 : k' = 0
      · subst h0; simp [cyc, e, (NeZero.ne (p j)).symm, Finsupp.single_apply]
      · simp [cyc, e, this, h0, Ne.symm h0, Finsupp.single_apply]
    · simp [blockDiagonal'_apply_ne _ _ _ h, Finsupp.single_apply, Ne.symm h]
  · have h3 : ((k.val + 1 : ℕ) : ZMod (p i)).val = k.val + 1 := ZMod.val_cast_of_lt (by omega)
    rw [h1 i k _ a h3]
    generalize ((k.val + 1 : ℕ) : ZMod (p i)) = z at h3
    by_cases h : j = i
    · subst h
      rw [← h3] at e
      by_cases h0 : k' = z
      · subst h0; simp [cyc, ← h3, Finsupp.single_apply, one_apply, eq_comm]
      · have : k'.val ≠ z.val := fun h => h0 (ZMod.val_injective _ h)
        simp [cyc, ← h3, e, this, Ne.symm h0, Finsupp.single_apply]
    · simp [blockDiagonal'_apply_ne _ _ _ h, Finsupp.single_apply, Ne.symm h]
theorem inducedCharpoly_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.M5 := by
  intro R G _ _ H d f ρ n H' U e b M hf hi hI hM d' W hW g
  have : ∀ i, ((H' i).subgroupOf H).FiniteIndex := fun i => ⟨hi i⟩
  let O := fun i => MulAction.orbitRel.Quotient (Subgroup.zpowers g) (H ⧸ (H' i).subgroupOf H)
  have : ∀ i, Fintype (O i) := fun i => Fintype.ofFinite _
  let p : ((i : Fin n) × O i) → ℕ := fun t => Function.minimalPeriod (g • ·) t.2.out
  have : ∀ t, NeZero (p t) := fun t => MulAction.minimalPeriod_pos _ _
  let r : ((i : Fin n) × O i) → H := fun t => t.2.out.out
  obtain ⟨B0, hB0⟩ := Reindexing.bas ρ hI b (fun i x => Subgroup.transferFunction _ g x) fun i x => Subgroup.coe_transferFunction g x
  let E1 : ((t : (i : Fin n) × O i) × (ZMod (p t) × Fin (e t.1))) ≃ ((t : (i : Fin n) × (o : O i) × ZMod (p ⟨i, o⟩)) × Fin (e t.1)) :=
    ⟨fun t => ⟨⟨t.1.1, t.1.2, t.2.1⟩, t.2.2⟩, fun t => ⟨⟨t.1.1, t.1.2.1⟩, t.1.2.2, t.2⟩, fun _ => rfl, fun _ => rfl⟩
  let E2 : ((t : (i : Fin n) × (o : O i) × ZMod (p ⟨i, o⟩)) × Fin (e t.1)) ≃ ((x : (i : Fin n) × (H ⧸ (H' i).subgroupOf H)) × Fin (e x.1)) :=
    Equiv.sigmaCongrLeft (β := fun x : (i : Fin n) × (H ⧸ (H' i).subgroupOf H) => Fin (e x.1))
      (Equiv.sigmaCongrRight fun i => (Subgroup.quotientEquivSigmaZMod ((H' i).subgroupOf H) g).symm)
  obtain ⟨B, hB⟩ : ∃ B : Module.Basis ((t : (i : Fin n) × O i) × (ZMod (p t) × Fin (e t.1))) R (Fin d → R),
      ∀ t k a, B ⟨t, k, a⟩ = ρ (g ^ k.val * r t) (b t.1 a) := by
    refine ⟨B0.reindex (E1.trans E2).symm, fun t k a => ?_⟩
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, hB0]
    show ρ (Subgroup.transferFunction _ g ((Subgroup.quotientEquivSigmaZMod ((H' t.1).subgroupOf H) g).symm ⟨t.2, k⟩)) (b t.1 a) = _
    rw [Subgroup.transferFunction_apply, Equiv.apply_symm_apply, ← zpow_natCast, ZMod.natCast_val]
  have hm : ∀ t, ((r t)⁻¹ * g ^ p t * r t : H).1 ∈ H' t.1 := fun t =>
    QuotientGroup.out_conj_pow_minimalPeriod_mem ((H' t.1).subgroupOf H) g t.2.out
  have h1 := toMatrix_eq_blockDiagonal_cyclic p (fun t => M t.1 ((r t)⁻¹ * g ^ p t * r t : H).1) B (ρ g) (fun t k k' a h => by
      rw [hB, hB, h, ← Module.End.mul_apply, ← map_mul, pow_succ', mul_assoc]) fun t k a h => by
    simp only [hB, ZMod.val_zero, pow_zero, one_mul, ← map_smul, ← map_sum]
    rw [← hM t.1 _ (hm t), ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← mul_assoc, ← pow_succ', h, mul_assoc, mul_inv_cancel_left]
  have h2 : f g = LinearMap.toMatrix (Pi.basisFun R _) (Pi.basisFun R _) (ρ g) := by
    ext x y; simp [LinearMap.toMatrix_apply, hf]
  rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ B _ B, h1] at h2
  have h3 : ∀ j : ℕ, W (g ^ j : H) = W g ^ j := fun j => by
    induction j with
    | zero => simpa using hW.1
    | succ j ih => rw [pow_succ, Subgroup.coe_mul, hW.2 _ (g ^ j).2 _ g.2, ih, pow_succ]
  rw [k2, h2, ← Matrix.mul_one (W g), ← Matrix.one_mul (W g), mul_kronecker_mul, mul_kronecker_mul,
    sim _ _ _ (by rw [← mul_kronecker_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_mul, one_kronecker_one]), charpolyRev_blockDiagonal_cyclic_kronecker, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ik, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun o _ => congrArg _ ?_
  show _ = (M i ((r ⟨i, o⟩)⁻¹ * g ^ p ⟨i, o⟩ * r ⟨i, o⟩ : H).1 ⊗ₖ W ((r ⟨i, o⟩)⁻¹ * g ^ p ⟨i, o⟩ * r ⟨i, o⟩ : H).1).charpolyRev
  generalize M i _ = A
  have h4 : ∀ x y : H, W (x * y : H) = W x * W y := fun x y => hW.2 _ x.2 _ y.2
  conv_rhs => rw [h4, h4, h3, ← Matrix.mul_one A, ← Matrix.one_mul A, mul_kronecker_mul, mul_kronecker_mul]
  rw [sim _ _ _ (by rw [← mul_kronecker_mul, ← h4, mul_inv_cancel, Matrix.one_mul, Subgroup.coe_one, hW.1, one_kronecker_one])]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
