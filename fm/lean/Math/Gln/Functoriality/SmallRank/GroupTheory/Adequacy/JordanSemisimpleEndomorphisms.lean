import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Statement
import Gln.ForMathlib.Compatibility.MemLp
section

open scoped Matrix Pointwise

noncomputable section
namespace AutomorphyLifting.Q.JordanDecompositionMatrixGroup

open Polynomial in
section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

abbrev endOf (g : Matrix ι ι K) : Module.End K (ι → K) := Matrix.toLinAlgEquiv' g

theorem aeval_endOf (g : Matrix ι ι K) (p : K[X]) : aeval (endOf g) p = endOf (aeval g p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, endOf, map_mul, map_pow, AlgEquiv.commutes]

theorem aeval_diag (d : ι → K) (p : K[X]) :
    aeval (Matrix.diagonal d) p = Matrix.diagonal fun i => p.eval (d i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Matrix.diagonal_add]; simp
  | monomial n a =>
    rw [aeval_monomial, Matrix.diagonal_pow, Matrix.algebraMap_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp [eval_monomial]

theorem aeval_conj (X : GL ι K) (D : Matrix ι ι K) (p : K[X]) :
    aeval (X.val * D * X⁻¹.val) p = X.val * aeval D p * X⁻¹.val := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, map_add, Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Units.conj_pow, ← Algebra.smul_def, ← Algebra.smul_def,
      mul_smul_comm, smul_mul_assoc]

theorem semisimple_of_squarefree {g : Matrix ι ι K} {p : K[X]} (hp : Squarefree p)
    (h : aeval g p = 0) : (endOf g).IsSemisimple :=
  Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp (by rw [aeval_endOf, h]; simp [endOf])

theorem semisimple_of_semis {g : Matrix ι ι K} (h : IsDiagonalisableMatrix g) : (endOf g).IsSemisimple := by
  classical
  obtain ⟨X, d, rfl⟩ := h
  refine semisimple_of_squarefree (p := ∏ μ ∈ Finset.univ.image d, (Polynomial.X - C μ)) ?_ ?_
  · exact ((Polynomial.separable_prod_X_sub_C_iff' (f := id)).2 (fun _ _ _ _ h => h)).squarefree
  · rw [aeval_conj, aeval_diag]
    have : (Matrix.diagonal fun i => (∏ μ ∈ Finset.univ.image d, (Polynomial.X - C μ)).eval (d i))
        = 0 := by
      ext i j
      have : (∏ μ ∈ Finset.univ.image d, (Polynomial.X - C μ)).eval (d i) = 0 := by
        rw [eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
      simp [Matrix.diagonal_apply, this]
    rw [this]
    simp

theorem exists_eigenbasis [IsAlgClosed K] {g : Matrix ι ι K} (h : (endOf g).IsSemisimple) :
    ∃ (B : Module.Basis ι K (ι → K)) (d : ι → K), ∀ i, g *ᵥ B i = d i • B i := by
  classical
  have key : ∃ (σ : Type) (B : Module.Basis σ K (ι → K)) (d : σ → K),
      ∀ s, g *ᵥ B s = d s • B s := by
    have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (Module.End.eigenspaces_iSupIndep (endOf g)) h.iSup_eigenspace_eq_top
    refine ⟨_, hint.collectedBasis fun μ => Module.finBasis K ((endOf g).eigenspace μ),
      fun s => s.1, fun s => ?_⟩
    have := hint.collectedBasis_mem (fun μ => Module.finBasis K ((endOf g).eigenspace μ)) s
    rw [Module.End.mem_eigenspace_iff] at this
    simpa [Matrix.toLinAlgEquiv'_apply] using this
  obtain ⟨σ, B, d, hB⟩ := key
  let e := B.indexEquiv (Pi.basisFun K ι)
  exact ⟨B.reindex e, d ∘ e.symm, fun i => by simpa using hB (e.symm i)⟩

theorem semis_of_semisimple [IsAlgClosed K] {g : Matrix ι ι K} (h : (endOf g).IsSemisimple) :
    IsDiagonalisableMatrix g := by
  obtain ⟨B, d, hB⟩ := exists_eigenbasis h
  let X : GL ι K := ⟨(Pi.basisFun K ι).toMatrix B, B.toMatrix (Pi.basisFun K ι),
    (Pi.basisFun K ι).toMatrix_mul_toMatrix_flip B, B.toMatrix_mul_toMatrix_flip _⟩
  have hXe : ∀ i j, X.val i j = B j i := fun i j => by
    show (Pi.basisFun K ι).toMatrix B i j = _
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  have hX : g * X.val = X.val * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hXe]
    have := congrFun (hB j) i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
    rw [this, mul_comm]
  refine ⟨X, d, ?_⟩
  rw [← hX, mul_assoc, Units.mul_inv, mul_one]

theorem semis_iff [IsAlgClosed K] {g : Matrix ι ι K} : IsDiagonalisableMatrix g ↔ (endOf g).IsSemisimple :=
  ⟨semisimple_of_semis, semis_of_semisimple⟩

theorem eq_one_of_semis_unip [IsAlgClosed K] {g : Matrix ι ι K} (hs : IsDiagonalisableMatrix g) (hu : Unip g) :
    g = 1 := by
  have h1 : (endOf g - algebraMap K _ 1).IsSemisimple :=
    Module.End.isSemisimple_sub_algebraMap_iff.2 (semisimple_of_semis hs)
  have h2 : endOf g - algebraMap K _ 1 = endOf (g - 1) := by simp [endOf]
  rw [h2] at h1
  have h3 : IsNilpotent (endOf (g - 1)) := hu.map (Matrix.toLinAlgEquiv' (R := K) (n := ι))
  have h4 := Module.End.eq_zero_of_isNilpotent_isSemisimple h3 h1
  have h5 : g - 1 = 0 := (Matrix.toLinAlgEquiv' (R := K) (n := ι)).injective (by simpa using h4)
  exact sub_eq_zero.1 h5

theorem semis_mul [IsAlgClosed K] {a b : Matrix ι ι K} (hab : a * b = b * a) (ha : IsDiagonalisableMatrix a)
    (hb : IsDiagonalisableMatrix b) : IsDiagonalisableMatrix (a * b) := by
  rw [semis_iff] at ha hb ⊢
  have hc : Commute (endOf a) (endOf b) := by
    show endOf a * endOf b = endOf b * endOf a
    simp only [endOf, ← map_mul, hab]
  have := ha.mul_of_commute hc hb
  simpa [endOf] using this

theorem unip_mul {a b : Matrix ι ι K} (hab : a * b = b * a) (ha : Unip a) (hb : Unip b) :
    Unip (a * b) := by
  unfold Unip at *
  have hc : Commute (a - 1) (b - 1) := by
    show (a - 1) * (b - 1) = (b - 1) * (a - 1)
    simp only [mul_sub, sub_mul, hab, mul_one, one_mul]
    abel
  have h1 : a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) := by noncomm_ring
  rw [h1]
  have hcs : Commute ((a - 1) * (b - 1)) ((a - 1) + (b - 1)) :=
    ((Commute.refl _).mul_left hc.symm).add_right (hc.mul_left (Commute.refl _))
  exact hcs.isNilpotent_add (hc.isNilpotent_mul_left hb) (hc.isNilpotent_add ha hb)

end
end AutomorphyLifting.Q.JordanDecompositionMatrixGroup
end
end
section

open scoped Matrix Pointwise

noncomputable section
namespace AutomorphyLifting.Q.JordanDecompositionMatrixGroup

set_option linter.unusedSectionVars false
open Polynomial in
section
variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field K]

theorem block_mul_lower {a b : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (ha : a.toBlocks₂₁ = 0)
    (hb : b.toBlocks₂₁ = 0) : (a * b).toBlocks₂₁ = 0 := by
  have ha' : ∀ k j, a (Sum.inr k) (Sum.inl j) = 0 := fun k j => congrFun (congrFun ha k) j
  have hb' : ∀ k j, b (Sum.inr k) (Sum.inl j) = 0 := fun k j => congrFun (congrFun hb k) j
  ext i j
  simp [Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type, ha', hb']

theorem block_mul_first {a b : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (hb : b.toBlocks₂₁ = 0) :
    (a * b).toBlocks₁₁ = a.toBlocks₁₁ * b.toBlocks₁₁ := by
  have hb' : ∀ k j, b (Sum.inr k) (Sum.inl j) = 0 := fun k j => congrFun (congrFun hb k) j
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.mul_apply, Fintype.sum_sum_type, hb']

theorem block_one_first : (1 : Matrix (ι ⊕ τ) (ι ⊕ τ) K).toBlocks₁₁ = 1 := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

theorem block_one_lower : (1 : Matrix (ι ⊕ τ) (ι ⊕ τ) K).toBlocks₂₁ = 0 := by
  ext i j
  simp [Matrix.toBlocks₂₁, Matrix.one_apply]

theorem block_pow {a : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (ha : a.toBlocks₂₁ = 0) (n : ℕ) :
    (a ^ n).toBlocks₂₁ = 0 ∧ (a ^ n).toBlocks₁₁ = a.toBlocks₁₁ ^ n := by
  induction n with
  | zero => simp [block_one_first, block_one_lower]
  | succ n ih =>
    rw [pow_succ, pow_succ, block_mul_first ha, ih.2]
    exact ⟨block_mul_lower ih.1 ha, rfl⟩

theorem block_aeval {g : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (hg : g.toBlocks₂₁ = 0) (p : K[X]) :
    (aeval g p).toBlocks₁₁ = aeval g.toBlocks₁₁ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    rfl
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def,
      ← (block_pow hg n).2]
    rfl

theorem semis_block [IsAlgClosed K] {g : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (hg : g.toBlocks₂₁ = 0)
    (h : IsDiagonalisableMatrix g) : IsDiagonalisableMatrix g.toBlocks₁₁ := by
  have hs := semisimple_of_semis h
  have h0 : aeval g (minpoly K (endOf g)) = 0 := by
    have h1 := minpoly.aeval K (endOf g)
    rw [aeval_endOf] at h1
    exact (Matrix.toLinAlgEquiv' (R := K) (n := ι ⊕ τ)).injective (by simpa using h1)
  refine semis_of_semisimple (semisimple_of_squarefree hs.minpoly_squarefree ?_)
  rw [← block_aeval hg, h0]
  rfl

theorem sub_one_block {u : Matrix (ι ⊕ τ) (ι ⊕ τ) K} :
    (u - 1).toBlocks₁₁ = u.toBlocks₁₁ - 1 := by
  have : (u - 1).toBlocks₁₁ = u.toBlocks₁₁ - (1 : Matrix (ι ⊕ τ) (ι ⊕ τ) K).toBlocks₁₁ := rfl
  rw [this, block_one_first]

theorem sub_one_lower {u : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (hu : u.toBlocks₂₁ = 0) :
    (u - 1).toBlocks₂₁ = 0 := by
  have : (u - 1).toBlocks₂₁ = u.toBlocks₂₁ - (1 : Matrix (ι ⊕ τ) (ι ⊕ τ) K).toBlocks₂₁ := rfl
  rw [this, hu, block_one_lower, sub_zero]

theorem unip_block {u : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (hu : u.toBlocks₂₁ = 0) (h : Unip u) :
    Unip u.toBlocks₁₁ := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [← sub_one_block, ← (block_pow (sub_one_lower hu) n).2, hn]
  rfl

theorem pow_card_eq_zero {y : Matrix ι ι K} (h : IsNilpotent y) : y ^ Fintype.card ι = 0 := by
  have h1 := isNilpotent_iff_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h)
  have h2 := Matrix.aeval_self_charpoly y
  rw [sub_eq_zero.1 h1] at h2
  simpa using h2

theorem unipotentLog_toBlocks {u : Matrix (ι ⊕ τ) (ι ⊕ τ) K} (hu : u.toBlocks₂₁ = 0) (h : Unip u) :
    unipotentLog₃ u.toBlocks₁₁ = (unipotentLog₃ u).toBlocks₁₁ := by
  have hN : (u.toBlocks₁₁ - 1) ^ Fintype.card ι = 0 := pow_card_eq_zero (unip_block hu h)
  have hz : ∀ j, Fintype.card ι ≤ j → (u.toBlocks₁₁ - 1) ^ (j + 1) = 0 := fun j hj =>
    pow_eq_zero_of_le (by omega) hN
  have h1 : (unipotentLog₃ u).toBlocks₁₁ = ∑ j ∈ Finset.range (Fintype.card (ι ⊕ τ)),
      ((-1 : K) ^ j / ((j : K) + 1)) • (u.toBlocks₁₁ - 1) ^ (j + 1) := by
    have : (unipotentLog₃ u).toBlocks₁₁ = pLin (τ := τ) (unipotentLog₃ u) := rfl
    rw [this, unipotentLog₃, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    congr 1
    show ((u - 1) ^ (j + 1)).toBlocks₁₁ = _
    rw [(block_pow (sub_one_lower hu) _).2, sub_one_block]
  rw [h1, unipotentLog₃]
  refine Finset.sum_subset (Finset.range_subset_range.2 ?_) fun j _ hj => ?_
  · simp
  · rw [hz j (by simpa using hj), smul_zero]

end
end AutomorphyLifting.Q.JordanDecompositionMatrixGroup
end
end
section

open scoped Matrix Pointwise

noncomputable section
namespace AutomorphyLifting.Q.JordanDecompositionMatrixGroup

set_option linter.unusedSectionVars false
section
variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Field K]

theorem block_inv_mul {g : GL (ι ⊕ τ) K} (h1 : g.val.toBlocks₂₁ = 0) (h2 : g⁻¹.val.toBlocks₂₁ = 0) :
    g.val.toBlocks₁₁ * g⁻¹.val.toBlocks₁₁ = 1 := by
  rw [← block_mul_first h2, Units.mul_inv, block_one_first]

theorem block_inv_mul' {g : GL (ι ⊕ τ) K} (h1 : g.val.toBlocks₂₁ = 0) (h2 : g⁻¹.val.toBlocks₂₁ = 0) :
    g⁻¹.val.toBlocks₁₁ * g.val.toBlocks₁₁ = 1 := by
  rw [← block_mul_first h1, Units.inv_mul, block_one_first]

def pBlockUnit (g : GL (ι ⊕ τ) K) (h1 : g.val.toBlocks₂₁ = 0) (h2 : g⁻¹.val.toBlocks₂₁ = 0) :
    GL ι K := ⟨g.val.toBlocks₁₁, g⁻¹.val.toBlocks₁₁, block_inv_mul h1 h2, block_inv_mul' h1 h2⟩

theorem unip_inv {u : GL ι K} (h : Unip u.val) : Unip u⁻¹.val := by
  unfold Unip at *
  have h1 : u⁻¹.val - 1 = (-u⁻¹.val) * (u.val - 1) := by
    rw [neg_mul, mul_sub, Units.inv_mul, mul_one]
    abel
  have hc : Commute (-u⁻¹.val) (u.val - 1) := by
    show (-u⁻¹.val) * (u.val - 1) = (u.val - 1) * (-u⁻¹.val)
    simp only [neg_mul, mul_neg, mul_sub, sub_mul, Units.inv_mul, Units.mul_inv, mul_one, one_mul]
    abel
  rw [h1]
  exact hc.isNilpotent_mul_left h

variable [IsAlgClosed K] {G : Subgroup (GL (ι ⊕ τ) K)}

theorem unip_lift (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) (hJ : JordanC (G : Set (GL (ι ⊕ τ) K)))
    {h : GL ι K} (hh : h ∈ pSet (G : Set (GL (ι ⊕ τ) K))) (hu : Unip h.val) :
    ∃ u ∈ G, Unip u.val ∧ h.val = u.val.toBlocks₁₁ := by
  obtain ⟨g, hg, hgv⟩ := hh
  obtain ⟨s, hs, u, hu', rfl, hcomm, hss, huu⟩ := hJ g hg
  have hs0 := hT.1 s hs
  have hu0 := hT.1 u hu'
  have hui : u⁻¹ ∈ (G : Set (GL (ι ⊕ τ) K)) := G.inv_mem hu'
  have hui0 := hT.1 _ hui
  have hbc := block_inv_mul hu0 hui0
  have hcb := block_inv_mul' hu0 hui0
  have hab : s.val.toBlocks₁₁ * u.val.toBlocks₁₁ = u.val.toBlocks₁₁ * s.val.toBlocks₁₁ := by
    rw [← block_mul_first hu0, ← block_mul_first hs0, ← Units.val_mul, ← Units.val_mul, hcomm]
  have hv : h.val = s.val.toBlocks₁₁ * u.val.toBlocks₁₁ := by
    rw [hgv, Units.val_mul, block_mul_first hu0]
  set a := s.val.toBlocks₁₁
  set b := u.val.toBlocks₁₁
  set c := u⁻¹.val.toBlocks₁₁
  have hc : Unip c := unip_block hui0 (unip_inv huu)
  have e1 : a * b * c = a := by rw [mul_assoc, hbc, mul_one]
  have e2 : c * (a * b) = a := by rw [hab, ← mul_assoc, hcb, one_mul]
  have hau : Unip a := by
    have := unip_mul (a := a * b) (b := c) (by rw [e1, e2]) (hv ▸ hu) hc
    rwa [e1] at this
  have ha1 : a = 1 := eq_one_of_semis_unip (semis_block hs0 hss) hau
  exact ⟨u, hu', huu, by rw [hv, ha1, one_mul]⟩

theorem block_set_eq (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) (hJ : JordanC (G : Set (GL (ι ⊕ τ) K))) :
    {x | ∃ u ∈ pSet (G : Set (GL (ι ⊕ τ) K)), Unip u.val ∧ x = unipotentLog₃ u.val} =
      pLin '' {x | ∃ u ∈ (G : Set (GL (ι ⊕ τ) K)), Unip u.val ∧ x = unipotentLog₃ u.val} := by
  ext x
  constructor
  · rintro ⟨h, hh, hu, rfl⟩
    obtain ⟨u, huG, huU, hv⟩ := unip_lift hT hJ hh hu
    refine ⟨unipotentLog₃ u.val, ⟨u, huG, huU, rfl⟩, ?_⟩
    show (unipotentLog₃ u.val).toBlocks₁₁ = unipotentLog₃ h.val
    rw [hv, unipotentLog_toBlocks (hT.1 u huG) huU]
  · rintro ⟨_, ⟨u, huG, huU, rfl⟩, rfl⟩
    have h1 := hT.1 u huG
    have h2 := hT.1 _ (G.inv_mem huG)
    refine ⟨pBlockUnit u h1 h2, ⟨u, huG, rfl⟩, unip_block h1 huU, ?_⟩
    exact (unipotentLog_toBlocks h1 huU).symm

theorem noriLieAlgebra_block (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) (hJ : JordanC (G : Set (GL (ι ⊕ τ) K))) :
    noriLieAlgebra (pSet (G : Set (GL (ι ⊕ τ) K))) = (noriLieAlgebra (G : Set (GL (ι ⊕ τ) K))).map pLin := by
  unfold noriLieAlgebra
  rw [Submodule.map_span, block_set_eq hT hJ]

theorem unipotentGenerated_le : unipotentGenerated (G : Set (GL (ι ⊕ τ) K)) ≤ G :=
  (Subgroup.closure_le _).2 fun _ hx => hx.1

theorem unipotentGenerated_block_subset (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) (hJ : JordanC (G : Set (GL (ι ⊕ τ) K)))
    {h : GL ι K} (hh : h ∈ unipotentGenerated (pSet (G : Set (GL (ι ⊕ τ) K)))) :
    h ∈ pSet (unipotentGenerated (G : Set (GL (ι ⊕ τ) K)) : Set (GL (ι ⊕ τ) K)) := by
  refine Subgroup.closure_induction (p := fun x _ => x ∈ pSet (unipotentGenerated (G : Set (GL (ι ⊕ τ) K)) :
    Set (GL (ι ⊕ τ) K))) ?_ ?_ ?_ ?_ hh
  · rintro x ⟨hx, hu⟩
    obtain ⟨u, huG, huU, hv⟩ := unip_lift hT hJ hx hu
    exact ⟨u, Subgroup.subset_closure ⟨huG, huU⟩, hv⟩
  · exact ⟨1, Subgroup.one_mem _, block_one_first.symm⟩
  · rintro x y _ _ ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
    refine ⟨a * b, Subgroup.mul_mem _ ha hb, ?_⟩
    rw [Units.val_mul, Units.val_mul, hax, hby, block_mul_first (hT.1 b (unipotentGenerated_le hb))]
  · rintro x _ ⟨a, ha, hax⟩
    refine ⟨a⁻¹, Subgroup.inv_mem _ ha, ?_⟩
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hax]
    exact block_inv_mul (hT.1 a (unipotentGenerated_le ha)) (hT.1 _ (G.inv_mem (unipotentGenerated_le ha)))

theorem unipotentGenerated_block_superset (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) {g : GL (ι ⊕ τ) K}
    (hg : g ∈ unipotentGenerated (G : Set (GL (ι ⊕ τ) K))) :
    ∃ h ∈ unipotentGenerated (pSet (G : Set (GL (ι ⊕ τ) K))), h.val = g.val.toBlocks₁₁ := by
  refine Subgroup.closure_induction (p := fun x _ => ∃ h ∈ unipotentGenerated (pSet (G : Set (GL (ι ⊕ τ) K))),
    h.val = x.val.toBlocks₁₁) ?_ ?_ ?_ ?_ hg
  · rintro u ⟨huG, huU⟩
    have h1 := hT.1 u huG
    have h2 := hT.1 _ (G.inv_mem huG)
    exact ⟨pBlockUnit u h1 h2,
      Subgroup.subset_closure ⟨⟨u, huG, rfl⟩, unip_block h1 huU⟩, rfl⟩
  · exact ⟨1, Subgroup.one_mem _, block_one_first.symm⟩
  · rintro x y _ hy ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
    refine ⟨a * b, Subgroup.mul_mem _ ha hb, ?_⟩
    rw [Units.val_mul, Units.val_mul, hax, hby, block_mul_first (hT.1 y (unipotentGenerated_le hy))]
  · rintro x hx ⟨a, ha, hax⟩
    refine ⟨a⁻¹, Subgroup.inv_mem _ ha, ?_⟩
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hax]
    exact block_inv_mul (hT.1 x (unipotentGenerated_le hx)) (hT.1 _ (G.inv_mem (unipotentGenerated_le hx)))

theorem unipotentGenerated_block_eq (hT : IsBlockTriangularInjective (G : Set (GL (ι ⊕ τ) K))) (hJ : JordanC (G : Set (GL (ι ⊕ τ) K))) :
    (unipotentGenerated (pSet (G : Set (GL (ι ⊕ τ) K))) : Set (GL ι K)) =
      pSet (unipotentGenerated (G : Set (GL (ι ⊕ τ) K)) : Set (GL (ι ⊕ τ) K)) := by
  ext h
  constructor
  · exact fun hh => unipotentGenerated_block_subset hT hJ hh
  · rintro ⟨g, hg, hv⟩
    obtain ⟨h', hh', hv'⟩ := unipotentGenerated_block_superset hT hg
    have : h = h' := Units.ext (hv.trans hv'.symm)
    exact this ▸ hh'

end
end AutomorphyLifting.Q.JordanDecompositionMatrixGroup

namespace AutomorphyLifting.Q
open JordanDecompositionMatrixGroup in
theorem jordanDecompositionUnipotents_holds : JordanDecompositionUnipotents := by
  intro ι τ K _ _ _ _ _ _ _
  exact ⟨fun _ hs hu => eq_one_of_semis_unip hs hu, fun _ _ hab ha hb => semis_mul hab ha hb,
    fun _ _ hab ha hb => unip_mul hab ha hb, fun _ hg hs => semis_block hg hs,
    fun _ hT hJ => ⟨noriLieAlgebra_block hT hJ, unipotentGenerated_block_eq hT hJ⟩⟩
end AutomorphyLifting.Q
end
end
section

open scoped Matrix Pointwise

noncomputable section
namespace AutomorphyLifting.Q.JordanDecompositionMatrixGroup

set_option linter.unusedSectionVars false
section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

def rightMulDerivation (y : Matrix ι ι K) :
    Derivation K (MvPolynomial (ι × ι) K) (MvPolynomial (ι × ι) K) :=
  MvPolynomial.mkDerivation K fun ij => ∑ c, MvPolynomial.X (ij.1, c) * MvPolynomial.C (y c ij.2)

theorem rightMulDerivation_X (y : Matrix ι ι K) (i j : ι) :
    rightMulDerivation y (MvPolynomial.X (i, j)) = ∑ c, MvPolynomial.X (i, c) * MvPolynomial.C (y c j) := by
  rw [rightMulDerivation, MvPolynomial.mkDerivation_X]

theorem rightMulDerivation_add (y z : Matrix ι ι K) : rightMulDerivation (y + z) = rightMulDerivation y + rightMulDerivation z := by
  refine MvPolynomial.derivation_ext fun ij => ?_
  obtain ⟨i, j⟩ := ij
  rw [Derivation.add_apply, rightMulDerivation_X, rightMulDerivation_X, rightMulDerivation_X, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.add_apply, map_add, mul_add]

theorem rightMulDerivation_smul (a : K) (y : Matrix ι ι K) : rightMulDerivation (a • y) = a • rightMulDerivation y := by
  refine MvPolynomial.derivation_ext fun ij => ?_
  obtain ⟨i, j⟩ := ij
  rw [Derivation.smul_apply, rightMulDerivation_X, rightMulDerivation_X, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, MvPolynomial.smul_eq_C_mul]
  ring

theorem rightMulDerivation_zero : rightMulDerivation (0 : Matrix ι ι K) = 0 := by
  have := rightMulDerivation_smul (0 : K) (0 : Matrix ι ι K)
  simpa using this

theorem chain_rule {σ R : Type} [CommRing R] [Algebra K R]
    (D : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) (d : Derivation K R R) (φ : σ → R)
    (h : ∀ i, d (φ i) = MvPolynomial.aeval φ (D (MvPolynomial.X i)))
    (P : MvPolynomial σ K) : d (MvPolynomial.aeval φ P) = MvPolynomial.aeval φ (D P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : D (MvPolynomial.C a) = 0 := D.map_algebraMap a
    rw [h1, map_zero, MvPolynomial.aeval_C, d.map_algebraMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, MvPolynomial.aeval_X, h, hp]
    simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.aeval_X]

theorem algebraMap_series : algebraMap K (PowerSeries K) = PowerSeries.C := by
  first
  | rfl
  | (ext a; simp [PowerSeries.algebraMap_apply])

theorem derivative_expSeriesMatrix [CharZero K] (y : Matrix ι ι K) (a b : ι) :
    CompatibilityTheory.PowerSeries.derivative K (expSeriesMatrix y a b) = ∑ c, expSeriesMatrix y a c * PowerSeries.C (y c b) := by
  ext m
  rw [PowerSeries.coeff_derivative, map_sum]
  simp only [PowerSeries.coeff_mul_C, expSeriesMatrix, Matrix.of_apply, PowerSeries.coeff_mk]
  rw [pow_succ, Matrix.mul_apply]
  have h1 : ((m : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have h2 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [Nat.factorial_succ]
  push_cast
  field_simp

def pointT (g y : Matrix ι ι K) : ι × ι → PowerSeries K :=
  fun ij => (g.map PowerSeries.C * expSeriesMatrix y) ij.1 ij.2

theorem evalExpSeries_eq_aeval (g y : Matrix ι ι K) (P : MvPolynomial (ι × ι) K) :
    evalExpSeries g y P = MvPolynomial.aeval (pointT g y) P := by
  rw [MvPolynomial.aeval_def, algebraMap_series]
  rfl

theorem pointT_deriv [CharZero K] (g y : Matrix ι ι K) (ij : ι × ι) :
    CompatibilityTheory.PowerSeries.derivative K (pointT g y ij) =
      MvPolynomial.aeval (pointT g y) (rightMulDerivation y (MvPolynomial.X ij)) := by
  obtain ⟨i, j⟩ := ij
  have hL : CompatibilityTheory.PowerSeries.derivative K (pointT g y (i, j)) =
      ∑ k, PowerSeries.C (g i k) * ∑ c, expSeriesMatrix y k c * PowerSeries.C (y c j) := by
    simp only [pointT, Matrix.mul_apply, Matrix.map_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, derivative_expSeriesMatrix, PowerSeries.derivative_C]
    simp
  have hR : MvPolynomial.aeval (pointT g y) (rightMulDerivation y (MvPolynomial.X (i, j))) =
      ∑ c, (∑ k, PowerSeries.C (g i k) * expSeriesMatrix y k c) * PowerSeries.C (y c j) := by
    rw [rightMulDerivation_X]
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, algebraMap_series]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [pointT, Matrix.mul_apply]
  rw [hL, hR]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem derivative_evalExpSeries [CharZero K] (g y : Matrix ι ι K) (P : MvPolynomial (ι × ι) K) :
    CompatibilityTheory.PowerSeries.derivative K (evalExpSeries g y P) = evalExpSeries g y (rightMulDerivation y P) := by
  rw [evalExpSeries_eq_aeval, evalExpSeries_eq_aeval]
  exact chain_rule _ _ _ (pointT_deriv g y) P

theorem constantCoeff_expSeriesMatrix (y : Matrix ι ι K) (a b : ι) :
    PowerSeries.constantCoeff (R := K) (expSeriesMatrix y a b) = (1 : Matrix ι ι K) a b := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [expSeriesMatrix, PowerSeries.coeff_mk]

theorem constantCoeff_evalExpSeries (g y : Matrix ι ι K) (P : MvPolynomial (ι × ι) K) :
    PowerSeries.constantCoeff (R := K) (evalExpSeries g y P) = evalAt g P := by
  have h0 := MvPolynomial.eval₂_comp_left (PowerSeries.constantCoeff (R := K)) PowerSeries.C
    (pointT g y) P
  have h1 : (PowerSeries.constantCoeff (R := K)).comp PowerSeries.C = RingHom.id K := by
    ext a
    simp
  have h2 : (PowerSeries.constantCoeff (R := K)) ∘ pointT g y = fun ij => g ij.1 ij.2 := by
    funext ij
    simp [pointT, Matrix.mul_apply, map_sum, constantCoeff_expSeriesMatrix, Matrix.one_apply]
  rw [h1, h2, MvPolynomial.eval₂_id] at h0
  exact h0

theorem evalExpSeries_eq_zero_of_stable [CharZero K] {I : MvPolynomial (ι × ι) K → Prop} {g y : Matrix ι ι K}
    (hs : ∀ P, I P → I (rightMulDerivation y P)) (hg : ∀ P, I P → evalAt g P = 0) :
    ∀ P, I P → evalExpSeries g y P = 0 := by
  have key : ∀ (m : ℕ) (P : MvPolynomial (ι × ι) K), I P →
      PowerSeries.coeff m (evalExpSeries g y P) = 0 := by
    intro m
    induction m with
    | zero =>
      intro P hP
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_evalExpSeries, hg P hP]
    | succ m ih =>
      intro P hP
      have h1 := PowerSeries.coeff_derivative (evalExpSeries g y P) m
      rw [derivative_evalExpSeries, ih _ (hs P hP)] at h1
      have h2 : ((m : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
      exact (mul_eq_zero.1 h1.symm).resolve_right h2
  intro P hP
  ext m
  simpa using key m P hP

end
end AutomorphyLifting.Q.JordanDecompositionMatrixGroup
end
end
section

open scoped Matrix Pointwise

noncomputable section
namespace AutomorphyLifting.Q.JordanDecompositionMatrixGroup

set_option linter.unusedSectionVars false
section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]

def truncExpPolyMatrix (N : ℕ) (y : Matrix ι ι K) : Matrix ι ι (Polynomial K) :=
  Matrix.of fun a b =>
    ∑ j ∈ Finset.range N, Polynomial.monomial j ((j.factorial : K)⁻¹ * (y ^ j) a b)

theorem coe_truncExpPolyMatrix {N : ℕ} {y : Matrix ι ι K} (h : y ^ N = 0) (a b : ι) :
    ((truncExpPolyMatrix N y a b : Polynomial K) : PowerSeries K) = expSeriesMatrix y a b := by
  ext m
  rw [Polynomial.coeff_coe]
  simp only [truncExpPolyMatrix, expSeriesMatrix, Matrix.of_apply, PowerSeries.coeff_mk, Polynomial.finset_sum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · have : y ^ m = 0 := pow_eq_zero_of_le (by simpa using hm) h
    simp [this]

def pointQ (N : ℕ) (g y : Matrix ι ι K) : ι × ι → Polynomial K :=
  fun ij => (g.map Polynomial.C * truncExpPolyMatrix N y) ij.1 ij.2

def evalTruncExpPoly (N : ℕ) (g y : Matrix ι ι K) (P : MvPolynomial (ι × ι) K) : Polynomial K :=
  MvPolynomial.eval₂ Polynomial.C (pointQ N g y) P

theorem coe_evalTruncExpPoly {N : ℕ} {y : Matrix ι ι K} (h : y ^ N = 0) (g : Matrix ι ι K)
    (P : MvPolynomial (ι × ι) K) :
    ((evalTruncExpPoly N g y P : Polynomial K) : PowerSeries K) = evalExpSeries g y P := by
  have h0 := MvPolynomial.eval₂_comp_left (Polynomial.coeToPowerSeries.ringHom (R := K))
    Polynomial.C (pointQ N g y) P
  have h1 : (Polynomial.coeToPowerSeries.ringHom (R := K)).comp Polynomial.C = PowerSeries.C := by
    ext a
    simp
  have h2 : (Polynomial.coeToPowerSeries.ringHom (R := K)) ∘ pointQ N g y = pointT g y := by
    funext ij
    simp only [Function.comp, pointQ, pointT, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [coe_truncExpPolyMatrix h]
  rw [h1, h2] at h0
  exact h0

def truncExpMatrix (N : ℕ) (y : Matrix ι ι K) (t : K) : Matrix ι ι K :=
  ∑ j ∈ Finset.range N, (t ^ j * (j.factorial : K)⁻¹) • y ^ j

theorem eval_evalTruncExpPoly (N : ℕ) (g y : Matrix ι ι K) (P : MvPolynomial (ι × ι) K) (t : K) :
    (evalTruncExpPoly N g y P).eval t = evalAt (g * truncExpMatrix N y t) P := by
  have h0 := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C (pointQ N g y) P
  have h1 : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
    ext a
    simp
  have h2 : (Polynomial.evalRingHom t) ∘ pointQ N g y = fun ij => (g * truncExpMatrix N y t) ij.1 ij.2 := by
    funext ij
    simp only [Function.comp, pointQ, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have : Polynomial.evalRingHom t (truncExpPolyMatrix N y c ij.2) = truncExpMatrix N y t c ij.2 := by
      simp only [truncExpPolyMatrix, truncExpMatrix, Matrix.of_apply, map_sum, Matrix.sum_apply, Matrix.smul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, smul_eq_mul]
      ring
    rw [this]
    simp
  rw [h1, h2, MvPolynomial.eval₂_id] at h0
  exact h0

theorem truncExpMatrix_two (y : Matrix ι ι K) : truncExpMatrix 2 y 1 = 1 + y := by
  simp [truncExpMatrix, Finset.sum_range_succ]

theorem truncExpMatrix_card (y : Matrix ι ι K) (t : K) : truncExpMatrix (Fintype.card ι) y t = expN (t • y) := by
  rw [truncExpMatrix, expN]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_pow, smul_smul, mul_comm]

theorem evalExpSeries_eq_zero_of_unipotent [CharZero K] {x u : Matrix ι ι K} (hn : IsNilpotent x)
    (hE : ∀ t : ℕ, expN ((t : K) • x) = u ^ t) {g : Matrix ι ι K} {P : MvPolynomial (ι × ι) K}
    (hv : ∀ t : ℕ, evalAt (g * u ^ t) P = 0) : evalExpSeries g x P = 0 := by
  have pw := pow_card_eq_zero hn
  rw [← coe_evalTruncExpPoly pw]
  have : evalTruncExpPoly (Fintype.card ι) g x P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      (Set.infinite_of_injective_forall_mem (f := fun t : ℕ => (t : K)) Nat.cast_injective
        fun t => ?_)
    show Polynomial.IsRoot _ _
    rw [Polynomial.IsRoot.def, eval_evalTruncExpPoly, truncExpMatrix_card, hE, hv]
  rw [this]
  simp

end
end AutomorphyLifting.Q.JordanDecompositionMatrixGroup
end
end
section

open scoped Matrix Pointwise

noncomputable section
namespace AutomorphyLifting.Q.JordanDecompositionMatrixGroup

set_option linter.unusedSectionVars false
section
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

theorem coset_mul_unip {G : Subgroup (GL ι K)} {g0 h u : GL ι K}
    (hh : h ∈ cosetP g0 (G : Set (GL ι K))) (hu : u ∈ G) (huU : Unip u.val) (t : ℕ) :
    h * u ^ t ∈ cosetP g0 (G : Set (GL ι K)) := by
  obtain ⟨w, hw, rfl⟩ := hh
  have hup : u ∈ unipotentGenerated (G : Set (GL ι K)) := Subgroup.subset_closure ⟨hu, huU⟩
  exact ⟨w * u ^ t, Subgroup.mul_mem _ hw (Subgroup.pow_mem _ hup t), (mul_assoc _ _ _).symm⟩

theorem rightMulDerivation_vanishes_on_coset
    (hE : ∀ u : Matrix ι ι K, Unip u → IsNilpotent (unipotentLog₃ u) ∧ expN (unipotentLog₃ u) = u ∧
      ∀ t : ℕ, expN ((t : K) • unipotentLog₃ u) = u ^ t)
    (G : Subgroup (GL ι K)) (g0 : GL ι K) {z : Matrix ι ι K}
    (hz : z ∈ noriLieAlgebra (G : Set (GL ι K))) :
    ∀ Q : MvPolynomial (ι × ι) K, (∀ h ∈ cosetP g0 (G : Set (GL ι K)), evalAt h.val Q = 0) →
      ∀ h ∈ cosetP g0 (G : Set (GL ι K)), evalAt h.val (rightMulDerivation z Q) = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, huU, rfl⟩ := hx
    intro Q hQ h hh
    obtain ⟨hn, -, hexp⟩ := hE u.val huU
    have hT : evalExpSeries h.val (unipotentLog₃ u.val) Q = 0 := evalExpSeries_eq_zero_of_unipotent hn hexp fun t => by
      have := hQ _ (coset_mul_unip hh hu huU t)
      simpa [Units.val_mul, Units.val_pow_eq_pow_val] using this
    have h2 := congrArg (CompatibilityTheory.PowerSeries.derivative K) hT
    rw [derivative_evalExpSeries, map_zero] at h2
    rw [← constantCoeff_evalExpSeries h.val (unipotentLog₃ u.val), h2, map_zero]
  | zero =>
    intro Q _ h _
    rw [rightMulDerivation_zero]
    simp [evalAt]
  | add x y _ _ hx hy =>
    intro Q hQ h hh
    have h1 := hx Q hQ h hh
    have h2 := hy Q hQ h hh
    unfold evalAt at *
    rw [rightMulDerivation_add, Derivation.add_apply, map_add, h1, h2, add_zero]
  | smul a x _ hx =>
    intro Q hQ h hh
    have h1 := hx Q hQ h hh
    unfold evalAt at *
    rw [rightMulDerivation_smul, Derivation.smul_apply, MvPolynomial.smul_eval, h1, mul_zero]

def unitOne (y : Matrix ι ι K) (hy : y * y = 0) : GL ι K :=
  ⟨1 + y, 1 - y, by noncomm_ring; simp [hy], by noncomm_ring; simp [hy]⟩

end
end AutomorphyLifting.Q.JordanDecompositionMatrixGroup

namespace AutomorphyLifting.Q
open JordanDecompositionMatrixGroup in
theorem propE3_of (h1 : PropE1) : PropE3 := by
  intro ι K _ _ _ _ G g0 P hP g hg y hy
  have hE := (h1 ι ι K).1
  have hstab := fun Q hQ => rightMulDerivation_vanishes_on_coset hE G g0 hy Q hQ
  have hmain : ∀ Q : MvPolynomial (ι × ι) K,
      (∀ h ∈ cosetP g0 (G : Set (GL ι K)), evalAt h.val Q = 0) → evalExpSeries g.val y Q = 0 :=
    evalExpSeries_eq_zero_of_stable (I := fun Q => ∀ h ∈ cosetP g0 (G : Set (GL ι K)), evalAt h.val Q = 0)
      hstab fun Q hQ => hg Q hQ
  refine ⟨hmain P hP, fun hyy => ⟨g * unitOne y hyy, ?_, rfl⟩⟩
  intro Q hQ
  have hz := hmain Q hQ
  have hp2 : y ^ 2 = 0 := by rw [pow_two]; exact hyy
  have hq : evalTruncExpPoly 2 g.val y Q = 0 := by
    have := coe_evalTruncExpPoly hp2 g.val Q
    rw [hz] at this
    exact Polynomial.coe_eq_zero_iff.1 this
  have e := eval_evalTruncExpPoly 2 g.val y Q 1
  rw [hq, Polynomial.eval_zero, truncExpMatrix_two] at e
  exact e.symm
end AutomorphyLifting.Q
end
end
section

end
