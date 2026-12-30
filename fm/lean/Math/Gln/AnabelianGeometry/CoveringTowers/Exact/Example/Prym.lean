import Gln.AnabelianGeometry.CoveringTowers.Surface.Automorphisms
import Gln.AnabelianGeometry.CoveringTowers.Surface.Demushkin

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Example

open Matrix Function FreeProP
open scoped commutatorElement

variable {p g : ℕ} [Fact p.Prime]

variable (p g) in
abbrev relatorStabilizer : Subgroup (ContinuousAut (FreeProP p (Fin g ⊕ Fin g))) :=
  MulAction.stabilizer _ (relator p g)

def toHom (φ : relatorStabilizer p g) : FreeProP p (Fin g ⊕ Fin g) →ₜ* FreeProP p (Fin g ⊕ Fin g) :=
  φ.1.equiv

omit [Fact p.Prime] in
@[simp]
theorem toHom_apply (φ : relatorStabilizer p g) (u : FreeProP p (Fin g ⊕ Fin g)) : toHom φ u = φ.1 u := rfl

variable (p g) in
def torelli : Subgroup (relatorStabilizer p g) where
  carrier := {φ | ∀ u, exponents (φ.1 u) = exponents u}
  one_mem' _ := rfl
  mul_mem' h h' u := (h _).trans (h' u)
  inv_mem' {φ} h u := by simpa using (h (φ.1⁻¹ u)).symm

instance instNormalSubtypeContinuousAutCarrierToTopTotallyDisconnectedSpaceToProfiniteFreeProPSumFinMemSubgroupRelatorStabilizerTorelli : (torelli p g).Normal where
  conj_mem φ h ψ u := by
    change exponents (toHom ψ (φ.1 (ψ.1⁻¹ u))) = _
    rw [exponents_apply, h, ← exponents_apply, toHom_apply, ContinuousAut.apply_inv_apply]

theorem exists_apply_gen_eq {y : Fin g ⊕ Fin g → FreeProP p (Fin g ⊕ Fin g)}
    (hy : surfaceRelator y = relator p g) : ∃ φ : relatorStabilizer p g, ∀ i, φ.1 (gen p i) = y i := by
  have hr : lift p y (relator p g) = relator p g := by simpa [map_surfaceRelator] using hy
  have hA : exponentMatrix (lift p y) ∈ symplecticGroup (Fin g) ℤ_[p] := by
    simpa [hr, quadraticPart_relator, SymplecticGroup.mem_iff] using
      (quadraticPart_apply (lift p y) (exponents_relator g)).symm
  have hs := Surface.lift_surjective_of_exponents
    (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (SymplecticGroup.symplectic_det hA))) rfl
  exact ⟨⟨.of (Tower.Profinite.equivOfBijective _ ⟨IsTopologicallyFG.injective_of_surjective _ hs, hs⟩), hr⟩,
    lift_gen p y⟩

variable (g) in
def handles : Fin 2 ⊕ Fin 2 → Fin (g + 3) ⊕ Fin (g + 3) :=
  Sum.map (fun k => ⟨k + 1, by omega⟩) fun k => ⟨k + 1, by omega⟩

theorem handles_injective : Injective (handles g) := by
  rintro (k | k) (l | l) <;> simp [handles, Fin.ext_iff]

@[simp]
theorem handles_ne_inl (k : Fin 2 ⊕ Fin 2) : handles g k ≠ .inl 0 := by cases k <;> simp [handles]

@[simp]
theorem handles_ne_inr (k : Fin 2 ⊕ Fin 2) : handles g k ≠ .inr 0 := by cases k <;> simp [handles]

theorem surfaceRelator_eq_mul {H : Type*} [Group H] (y : Fin (g + 3) ⊕ Fin (g + 3) → H) :
    surfaceRelator y = ⁅y (.inl 0), y (.inr 0)⁆ * (surfaceRelator fun k => y (handles g k)) *
      surfaceRelator fun i : Fin g ⊕ Fin g => y (i.map (·.addNat 3) (·.addNat 3)) := by
  simp only [surfaceRelator, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    commutatorElement_def, mul_assoc]
  rfl

theorem exists_apply_handles_eq (b : FreeProP p (Fin (g + 3) ⊕ Fin (g + 3)))
    (z : Fin 2 ⊕ Fin 2 → FreeProP p (Fin (g + 3) ⊕ Fin (g + 3)))
    (h : gen p (.inl 0) * b * (gen p (.inl 0))⁻¹ * b⁻¹ * surfaceRelator z =
      gen p (.inl 0) * gen p (.inr 0) * (gen p (.inl 0))⁻¹ * (gen p (.inr 0))⁻¹ *
        surfaceRelator fun k => gen p (handles g k)) :
    ∃ φ : relatorStabilizer p (g + 3), (∀ k, φ.1 (gen p (handles g k)) = z k) ∧
      ∀ i ∉ Set.range (handles g), φ.1 (gen p i) = update (gen p) (.inr 0) b i := by
  obtain ⟨φ, hφ⟩ := exists_apply_gen_eq (y := extend (handles g) z (update (gen p) (.inr 0) b)) <| by
    rw [relator, surfaceRelator_eq_mul, surfaceRelator_eq_mul (gen p)]
    congr 1
    · simpa [handles_injective.extend_apply, commutatorElement_def] using h
    · refine congrArg _ (funext fun i => ?_)
      rw [extend_apply', update_of_ne] <;> cases i <;> simp [handles, Fin.ext_iff]
  exact ⟨φ, fun k => by rw [hφ, handles_injective.extend_apply], fun i hi => by rw [hφ, extend_apply' _ _ _ hi]⟩

section Matrices

variable {R : Type*} [CommRing R]

variable (g R) in
def handleMatrix : Matrix (Fin (g + 3) ⊕ Fin (g + 3)) (Fin 2 ⊕ Fin 2) R := submatrix 1 id (handles g)

theorem transpose_mul_handleMatrix : (handleMatrix g R)ᵀ * handleMatrix g R = 1 := by
  rw [handleMatrix, transpose_submatrix, ← submatrix_mul _ _ _ _ _ bijective_id, transpose_one, one_mul,
    submatrix_one _ handles_injective]

variable (g) in
def extendByOne : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R →*
    Matrix (Fin (g + 3) ⊕ Fin (g + 3)) (Fin (g + 3) ⊕ Fin (g + 3)) R where
  toFun A := 1 + handleMatrix g R * (A - 1) * (handleMatrix g R)ᵀ
  map_one' := by simp
  map_mul' A B := by
    simp only [mul_add, add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, one_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (handleMatrix g R)ᵀ, transpose_mul_handleMatrix, Matrix.one_mul]
    abel

variable (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)

theorem extendByOne_apply : extendByOne g A = 1 + handleMatrix g R * (A - 1) * (handleMatrix g R)ᵀ := rfl

theorem trace_extendByOne : (extendByOne g A).trace = A.trace + (2 * g + 2) := by
  rw [extendByOne_apply, trace_add, trace_mul_cycle, transpose_mul_handleMatrix]
  simp
  ring

theorem extendByOne_handles (k : Fin 2 ⊕ Fin 2) :
    (extendByOne g A)ᵀ (handles g k) = ∑ l, A l k • Pi.single (handles g l) 1 := by
  have h : extendByOne g A * handleMatrix g R = handleMatrix g R * A := by
    rw [extendByOne_apply, Matrix.add_mul, Matrix.mul_assoc, transpose_mul_handleMatrix]
    simp [Matrix.mul_sub]
  ext i
  simpa [-Fintype.sum_sum_type, mul_apply, handleMatrix, one_apply, Pi.single_apply] using congr($h i k)

theorem extendByOne_of_notMem {i : Fin (g + 3) ⊕ Fin (g + 3)} (hi : i ∉ Set.range (handles g)) :
    (extendByOne g A)ᵀ i = Pi.single i 1 := by
  have h (k) : handleMatrix g R i k = 0 := one_apply_ne fun h => hi ⟨k, h.symm⟩
  ext j
  rw [transpose_apply, extendByOne_apply, Matrix.add_apply, mul_apply]
  simp [h, one_apply, Pi.single_apply]

def rootElement (u v : R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  fromBlocks !![1, 0; 0, 1] !![0, u; v, 0] !![0, 0; 0, 0] !![1, 0; 0, 1]

variable (R) in
def coxeter : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  fromBlocks !![0, 0; 1, 0] !![0, -1; 0, 0] !![0, 1; 0, 0] !![0, 0; 1, 0]

theorem rootElement_mem : rootElement 1 1 ∈ symplecticGroup (Fin 2) R := by
  simp [SymplecticGroup.mem_iff, ← Matrix.ext_iff, rootElement, J, mul_apply]

theorem coxeter_mem : coxeter R ∈ symplecticGroup (Fin 2) R := by
  simp [SymplecticGroup.mem_iff, ← Matrix.ext_iff, coxeter, J, mul_apply]

theorem coxeter_pow : coxeter R ^ 4 = -1 := by
  simp [pow_succ, coxeter, fromBlocks_multiply, ← Matrix.ext_iff]

theorem trace_pow_rootElement_mul (u v : R) :
    ((rootElement u v * coxeter R) ^ 4).trace = v ^ 4 + 4 * u * v - 4 := by
  simp [pow_succ, coxeter, rootElement, fromBlocks_multiply, trace]
  ring

theorem diagonal_mul_rootElement {s t : R} (h : s * t = 1) (u v : R) :
    diagonal (Sum.elim ![s, 1] ![s, 1]) * rootElement u v =
      rootElement ((s - 1) * u) ((t - 1) * v) * (rootElement u v * diagonal (Sum.elim ![s, 1] ![s, 1])) := by
  simp [← mul_assoc, rootElement, fromBlocks_multiply, ← Matrix.ext_iff]
  exact ⟨by ring, by linear_combination -v * h⟩

end Matrices

variable {D : Type} [CommGroup D] [TopologicalSpace D] {π : FreeProP p (Fin (g + 3) ⊕ Fin (g + 3)) →ₜ* D}
  {φ ψ : relatorStabilizer p (g + 3)} {A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (Iwasawa p D)}

variable (π φ A) in
def HasMagnusMatrix : Prop := ∀ u, fox π (φ.1 u) = extendByOne g A *ᵥ fox π u

namespace HasMagnusMatrix

theorem mul (h : HasMagnusMatrix π φ A) (h' : HasMagnusMatrix π ψ B) : HasMagnusMatrix π (φ * ψ) (A * B) :=
  fun u => (h _).trans (by rw [map_mul, ← mulVec_mulVec, ← h']; rfl)

theorem pow (h : HasMagnusMatrix π φ A) (n : ℕ) : HasMagnusMatrix π (φ ^ n) (A ^ n) := by
  induction n with
  | zero => simp [HasMagnusMatrix]
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem div (h : HasMagnusMatrix π φ (A * B)) (h' : HasMagnusMatrix π ψ B) :
    HasMagnusMatrix π (φ * ψ⁻¹) A := fun u =>
  (h (ψ.1⁻¹ u)).trans (by rw [map_mul, ← mulVec_mulVec, ← h', ContinuousAut.apply_inv_apply])

theorem trace_jacobian (h : HasMagnusMatrix π φ A) :
    (Fox.jacobian π (toHom φ)).trace = A.trace + (2 * g + 2) := by
  rw [← trace_extendByOne]
  exact Finset.sum_congr rfl fun i _ => by simp [Fox.jacobian, h _]

end HasMagnusMatrix

variable [T2Space D]

theorem hasMagnusMatrix_of_gen (h : ∀ i, π (φ.1 (gen p i)) = π (gen p i))
    (h₁ : ∀ k, fox π (φ.1 (gen p (handles g k))) = ∑ l, A l k • Pi.single (handles g l) 1)
    (h₂ : ∀ i ∉ Set.range (handles g), fox π (φ.1 (gen p i)) = Pi.single i 1) : HasMagnusMatrix π φ A := by
  intro u
  rw [← toHom_apply, fox_apply, show π.comp (toHom φ) = π from hom_ext h, ← vecMul_transpose]
  refine congrArg _ (funext fun i => ?_)
  obtain ⟨k, rfl⟩ | hi := em (i ∈ Set.range (handles g))
  · exact (h₁ k).trans (extendByOne_handles A k).symm
  · exact (h₂ i hi).trans (extendByOne_of_notMem A hi).symm

variable (hπ : ∀ i ≠ .inl 0, π (gen p i) = 1)
include hπ

theorem exists_hasMagnusMatrix_of_symplectic {S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ_[p]}
    (hS : S ∈ symplecticGroup (Fin 2) ℤ_[p]) (hA : ∀ l k, A l k = algebraMap _ _ (S l k)) :
    ∃ φ, HasMagnusMatrix π φ A := by
  obtain ⟨ψ, hr, hψ⟩ := exists_equiv_relator_of_matrix (exponents_relator 2)
    ((isUnit_iff_isUnit_det _).2 (SymplecticGroup.symplectic_det hS))
    (by rw [quadraticPart_relator, SymplecticGroup.mem_iff.1 hS])
  let j := lift p fun k => gen p (handles g k)
  have hj (u) : π (j u) = 1 :=
    DFunLike.congr_fun (hom_ext (f := π.comp j) (f' := 1) fun k => by simp [j, hπ]) u
  obtain ⟨φ, h₁, h₂⟩ := exists_apply_handles_eq (gen p (.inr 0)) (fun k => j (ψ (gen p k))) <| by
    simpa [map_surfaceRelator, j] using congrArg j hr
  rw [update_eq_self] at h₂
  refine ⟨φ, hasMagnusMatrix_of_gen (fun i => ?_) (fun k => ?_) fun i hi => by rw [h₂ i hi, fox_gen]⟩
  · obtain ⟨k, rfl⟩ | hi := em (i ∈ Set.range (handles g))
    · simp [h₁, hj, hπ]
    · rw [h₂ i hi]
  · rw [h₁, eq_sum_exponents_smul (fun u => fox π (j u)) ((continuous_fox π).comp j.continuous)
      fun u v => by rw [map_mul, fox_mul_of_eq_one π (hj u)], hψ, exponents_gen]
    simp [hA, j]

theorem exists_boundingPair : ∃ φ ∈ torelli p (g + 3), HasMagnusMatrix π φ (diagonal
    (Sum.elim ![Iwasawa.of p (π (gen p (.inl 0)))⁻¹, 1] ![Iwasawa.of p (π (gen p (.inl 0)))⁻¹, 1])) := by
  let z := gen p (.inr 0) * (gen p (.inl 0))⁻¹ * (gen p (.inr 0))⁻¹ * (gen p (handles g (.inl 0)) *
    gen p (handles g (.inr 0)) * (gen p (handles g (.inl 0)))⁻¹ * (gen p (handles g (.inr 0)))⁻¹)
  let w := Sum.elim ![z, 1] ![z, 1]
  obtain ⟨φ, h₁, h₂⟩ := exists_apply_handles_eq (z * gen p (.inr 0) * gen p (.inl 0))
    (fun k => w k * gen p (handles g k) * (w k)⁻¹) (by simp [surfaceRelator, w, z, mul_assoc])
  have h {C : Type} [CommGroup C] [TopologicalSpace C] (f : FreeProP p _ →ₜ* C) (i) :
      f (φ.1 (gen p i)) = f (gen p i) := by
    obtain ⟨k, rfl⟩ | hi := em (i ∈ Set.range (handles g))
    · simp [h₁]
    · rw [h₂ i hi, update_apply]
      split_ifs with h <;> simp [h, z]
  refine ⟨φ, DFunLike.congr_fun (hom_ext (f := (abelianize p _).comp (toHom φ)) (h (abelianize p _))),
    hasMagnusMatrix_of_gen (h π) (fun k => ?_) fun i hi => ?_⟩
  · rw [h₁, fox_conj π _ (hπ _ (handles_ne_inl k))]
    revert k
    simp [w, z, hπ]
  · rw [h₂ i hi, update_apply]
    split_ifs with h
    · simp [h, z, fox_mul, fox_inv, hπ]
    · exact fox_gen π i

theorem exists_trace_jacobian_eq : ∃ φ ∈ ⁅torelli p (g + 3), torelli p (g + 3)⁆,
    (Fox.jacobian π (toHom φ)).trace = 2 * g + 6 - (Iwasawa.of p (π (gen p (.inl 0))) - 1) ^ 8 -
      4 * (Iwasawa.of p (π (gen p (.inl 0)))⁻¹ - 1) ^ 2 * (Iwasawa.of p (π (gen p (.inl 0))) - 1) ^ 2 := by
  obtain ⟨d, hd, hD⟩ := exists_boundingPair hπ
  obtain ⟨x, hX⟩ := exists_hasMagnusMatrix_of_symplectic hπ (A := rootElement 1 1) rootElement_mem
    (by simp [rootElement])
  obtain ⟨w, hW⟩ := exists_hasMagnusMatrix_of_symplectic hπ (A := coxeter _) coxeter_mem (by simp [coxeter])
  generalize π (gen p (.inl 0)) = t at hD ⊢
  have step {y u v} (h : HasMagnusMatrix π y (rootElement u v)) : HasMagnusMatrix π ⁅d, y⁆
      (rootElement ((Iwasawa.of p t⁻¹ - 1) * u) ((Iwasawa.of p t - 1) * v)) := by
    have h' := hD.mul h
    rw [diagonal_mul_rootElement (t := Iwasawa.of p t) (by rw [← map_mul, inv_mul_cancel, map_one]),
      ← mul_assoc] at h'
    exact (h'.div hD).div h
  have hy : ⁅d, ⁅d, x⁆⁆ ∈ ⁅torelli p (g + 3), torelli p (g + 3)⁆ := Subgroup.commutator_mem_commutator hd
    (Subgroup.commutator_le_left _ ⊤ (Subgroup.commutator_mem_commutator hd trivial))
  have h := ((step (step hX)).mul hW).pow 4
  rw [← neg_neg ((_ * coxeter _) ^ 4), ← mul_neg_one, ← coxeter_pow] at h
  refine ⟨_, ?_, (h.div (hW.pow 4)).trace_jacobian.trans ?_⟩
  · rw [← QuotientGroup.eq_one_iff] at hy ⊢
    simp [hy]
  · rw [trace_neg, trace_pow_rootElement_mul]
    ring

end MainClauses.AnabelianReciprocity.Tower.Exact.Example
