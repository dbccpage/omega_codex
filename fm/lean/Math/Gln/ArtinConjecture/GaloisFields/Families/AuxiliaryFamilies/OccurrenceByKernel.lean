import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8F_rec
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)

section core
variable {k L : Type} [Field k] [Field L] (ι : k →+* L)

def OccursInMatrixComplex {K T : Type} [Field K] {r q s : ℕ} (d : Matrix (Fin q) (Fin r) K) (b : Matrix (Fin r) (Fin s) K)
    (M : T → Matrix (Fin r) (Fin r) K) : Prop :=
  ∃ x : Fin r → K, d *ᵥ x = 0 ∧ (∀ t, ∃ j : ℕ, M t ^ j *ᵥ x ∈ LinearMap.range b.mulVecLin) ∧
    x ∉ LinearMap.range b.mulVecLin

theorem map_mulVec' {a b : ℕ} (A : Matrix (Fin a) (Fin b) k) (x : Fin b → k) :
    A.map ι *ᵥ (ι ∘ x) = ι ∘ (A *ᵥ x) := by
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem proj_mulVec {a b : ℕ} (π : L →+ k) (hπ : ∀ c z, π (ι c * z) = c * π z)
    (A : Matrix (Fin a) (Fin b) k) (x : Fin b → L) : π ∘ (A.map ι *ᵥ x) = A *ᵥ (π ∘ x) := by
  funext i
  simp [Matrix.mulVec, dotProduct, map_sum, hπ]

theorem occursInMatrixComplex_map_iff {T : Type} {r q s : ℕ} (d : Matrix (Fin q) (Fin r) k) (b : Matrix (Fin r) (Fin s) k)
    (M : T → Matrix (Fin r) (Fin r) k) :
    OccursInMatrixComplex (d.map ι) (b.map ι) (fun t => (M t).map ι) ↔ OccursInMatrixComplex d b M := by
  letI : Algebra k L := ι.toAlgebra
  have hlin : ∀ (π : L →ₗ[k] k) (c : k) (z : L), π.toAddMonoidHom (ι c * z) = c * π.toAddMonoidHom z := by
    intro π c z
    show π (ι c * z) = c * π z
    rw [show ι c * z = c • z from (Algebra.smul_def c z).symm, map_smul, smul_eq_mul]
  have hpow : ∀ t (j : ℕ), (M t).map ι ^ j = (M t ^ j).map ι := fun t j =>
    (map_pow ι.mapMatrix (M t) j).symm
  constructor
  · rintro ⟨x, hd, hM, hx⟩
    let e := Module.Basis.ofVectorSpace k L
    have key : ∀ α, d *ᵥ ((e.coord α).toAddMonoidHom ∘ x) = 0 ∧
        ∀ t, ∃ j : ℕ, M t ^ j *ᵥ ((e.coord α).toAddMonoidHom ∘ x) ∈ LinearMap.range b.mulVecLin := by
      intro α
      refine ⟨?_, fun t => ?_⟩
      · rw [← proj_mulVec ι _ (hlin _) d x, hd]
        funext i
        simp
      · obtain ⟨j, z, hz⟩ := hM t
        refine ⟨j, (e.coord α).toAddMonoidHom ∘ z, ?_⟩
        rw [Matrix.mulVecLin_apply, ← proj_mulVec ι _ (hlin _) b z, ← proj_mulVec ι _ (hlin _) (M t ^ j) x,
          ← hpow]
        exact congrArg (fun v => (e.coord α).toAddMonoidHom ∘ v) hz
    by_contra hc
    have hall : ∀ α, (e.coord α).toAddMonoidHom ∘ x ∈ LinearMap.range b.mulVecLin := by
      intro α
      by_contra hn
      exact hc ⟨_, (key α).1, (key α).2, hn⟩
    apply hx
    let S := Finset.univ.biUnion fun i => (e.repr (x i)).support
    have hsum : x = ∑ α ∈ S, e α • (ι ∘ ((e.coord α).toAddMonoidHom ∘ x)) := by
      funext i
      rw [Finset.sum_apply]
      have h1 : (e.repr (x i)).support ⊆ S :=
        Finset.subset_biUnion_of_mem (fun i => (e.repr (x i)).support) (Finset.mem_univ i)
      conv_lhs => rw [← e.linearCombination_repr (x i)]
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h1 _ (by simp)]
      refine Finset.sum_congr rfl fun α _ => ?_
      show (e.repr (x i)) α • e α = e α * ι ((e.repr (x i)) α)
      rw [Algebra.smul_def, mul_comm]
      rfl
    rw [hsum]
    refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
    obtain ⟨z, hz⟩ := hall α
    refine ⟨ι ∘ z, ?_⟩
    rw [Matrix.mulVecLin_apply, map_mulVec']
    exact congrArg (fun v => ι ∘ v) hz
  · rintro ⟨x, hd, hM, hx⟩
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k L)
      (LinearMap.ker_eq_bot.2 ι.injective)
    refine ⟨ι ∘ x, ?_, fun t => ?_, ?_⟩
    · rw [map_mulVec', hd]
      funext i
      simp
    · obtain ⟨j, z, hz⟩ := hM t
      refine ⟨j, ι ∘ z, ?_⟩
      rw [Matrix.mulVecLin_apply, hpow, map_mulVec', map_mulVec']
      exact congrArg (fun v => ι ∘ v) hz
    · rintro ⟨z, hz⟩
      apply hx
      refine ⟨π.toAddMonoidHom ∘ z, ?_⟩
      rw [Matrix.mulVecLin_apply, ← proj_mulVec ι _ (hlin _) b z]
      funext i
      have := congrFun hz i
      rw [Matrix.mulVecLin_apply] at this
      show π ((b.map ι *ᵥ z) i) = x i
      rw [this]
      exact LinearMap.congr_fun hπ (x i)
end core

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def matrixAtPointOfRanks {L : Type} [Field L] (y : bT D c →+* L) {rk rk' : ℕ → ℕ} (r r' : ℕ)
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) : Matrix (Fin r') (Fin r) L := fun a b =>
  y (show ∀ n, AbstractLevelHeckeAlgebra D c n from fun n =>
    if h : a.val < rk' n ∧ b.val < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0)

theorem matrixAtPointOfRanks_comp {k L : Type} [Field k] [Field L] (ι : k →+* L) (y : bT D c →+* k) {rk rk' : ℕ → ℕ} (r r' : ℕ)
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixAtPointOfRanks (ι.comp y) r r' M = (matrixAtPointOfRanks y r r' M).map ι := rfl

theorem rankAtPoint_comp_fieldHom₂ {k L : Type} [Field k] [Field L] (ι : k →+* L) (y : bT D c →+* k) (rk : ℕ → ℕ) :
    rankAtPoint (ι.comp y) rk = rankAtPoint y rk := by
  have h : ∀ r, (ι.comp y) (ind {n | rk n = r}) = 1 ↔ y (ind {n | rk n = r}) = 1 := fun r =>
    map_eq_one_iff ι ι.injective
  simp only [rankAtPoint, h]

variable (C : Cx D c H)

def opR {L : Type} [Field L] (y : bT D c →+* L) (i r : ℕ) (t : bT D c) : Matrix (Fin r) (Fin r) L :=
  matrixAtPointOfRanks y r r (fun n => C.opT n (t.at n) i) - y t • 1

def OccursAtRanks {L : Type} [Field L] (y : bT D c →+* L) (j r q s : ℕ) : Prop :=
  OccursInMatrixComplex (matrixAtPointOfRanks y r q fun n => C.d n (j + 1)) (matrixAtPointOfRanks y s r fun n => C.d n j) (opR C y (j + 1) r)

def OccursInDegreeZero {L : Type} [Field L] (y : bT D c →+* L) (r q : ℕ) : Prop :=
  OccursInMatrixComplex (matrixAtPointOfRanks y r q fun n => C.d n 0) (0 : Matrix (Fin r) (Fin 0) L) (opR C y 0 r)

theorem occ_succ_iff_occursAtRanks {L : Type} [Field L] (y : bT D c →+* L) (j : ℕ) :
    C.OccursInDegree (j + 1) y ↔ OccursAtRanks C y j (rankAtPoint y fun n => C.rk n (j + 1)) (rankAtPoint y fun n => C.rk n (j + 2))
      (rankAtPoint y fun n => C.rk n j) := by
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, h3⟩
    exact ⟨x, h1, h2, h3⟩
  · rintro ⟨x, h1, h2, h3⟩
    exact ⟨x, ⟨h1, h2⟩, h3⟩

theorem occurs_zero_iff {L : Type} [Field L] (y : bT D c →+* L) :
    C.OccursInDegree 0 y ↔ OccursInDegreeZero C y (rankAtPoint y fun n => C.rk n 0) (rankAtPoint y fun n => C.rk n 1) := by
  have hb : ∀ r : ℕ, LinearMap.range (0 : Matrix (Fin r) (Fin 0) L).mulVecLin = ⊥ := fun r => by
    rw [Matrix.mulVecLin_zero, LinearMap.range_zero]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, h3⟩
    exact ⟨x, h1, fun t => (h2 t).imp fun j hj => by rw [hb]; exact hj, by rw [hb]; exact h3⟩
  · rintro ⟨x, h1, h2, h3⟩
    rw [hb] at h3
    exact ⟨x, ⟨h1, fun t => (h2 t).imp fun j hj => by rw [hb] at hj; exact hj⟩, h3⟩

theorem operatorAtPoint_comp {k L : Type} [Field k] [Field L] (ι : k →+* L) (y : bT D c →+* k) (i r : ℕ) :
    opR C (ι.comp y) i r = fun t => (opR C y i r t).map ι := by
  funext t a b
  simp [opR, matrixAtPointOfRanks_comp, Matrix.one_apply, apply_ite ι]

theorem occurs_comp_iff {k L : Type} [Field k] [Field L] (ι : k →+* L) (y : bT D c →+* k) (i : ℕ) :
    C.OccursInDegree i (ι.comp y) ↔ C.OccursInDegree i y := by
  cases i with
  | zero =>
    rw [occurs_zero_iff, occurs_zero_iff, rankAtPoint_comp_fieldHom₂, rankAtPoint_comp_fieldHom₂, OccursInDegreeZero, OccursInDegreeZero, operatorAtPoint_comp, matrixAtPointOfRanks_comp,
      ← Matrix.map_zero ι (map_zero ι), occursInMatrixComplex_map_iff]
  | succ j =>
    rw [occ_succ_iff_occursAtRanks, occ_succ_iff_occursAtRanks, rankAtPoint_comp_fieldHom₂, rankAtPoint_comp_fieldHom₂, rankAtPoint_comp_fieldHom₂, OccursAtRanks, OccursAtRanks, operatorAtPoint_comp, matrixAtPointOfRanks_comp, matrixAtPointOfRanks_comp, occursInMatrixComplex_map_iff]

theorem occurs_iff_occurs_residueField {L : Type} [Field L] (i : ℕ) (y : bT D c →+* L) (𝔯 : PrimeSpectrum (bT D c))
    (h : 𝔯.asIdeal = RingHom.ker y) :
    C.OccursInDegree i y ↔ C.OccursInDegree i (algebraMap (bT D c) 𝔯.asIdeal.ResidueField) := by
  let g : (bT D c ⧸ 𝔯.asIdeal) →+* L :=
    Ideal.Quotient.lift 𝔯.asIdeal y fun a ha => RingHom.mem_ker.1 (h ▸ ha)
  have hg : Function.Injective g :=
    RingHom.lift_injective_of_ker_le_ideal _ _ (le_of_eq h.symm)
  let ι : 𝔯.asIdeal.ResidueField →+* L := IsFractionRing.lift (g := g) hg
  have hι : ι.comp (algebraMap (bT D c) 𝔯.asIdeal.ResidueField) = y := by
    ext t
    show IsFractionRing.lift hg (algebraMap (bT D c) 𝔯.asIdeal.ResidueField t) = y t
    rw [IsScalarTower.algebraMap_apply (bT D c) (bT D c ⧸ 𝔯.asIdeal) 𝔯.asIdeal.ResidueField,
      IsFractionRing.lift_algebraMap]
    rfl
  conv_lhs => rw [← hι]
  exact occurs_comp_iff C ι _ i

theorem occ_of_mem_closure (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) {L : Type} [Field L] (i : ℕ) (y : bT D c →+* L)
    {κ : Type*} (K : κ → Type) [∀ a, Field (K a)] (z : ∀ a, bT D c →+* K a) (hz : ∀ a, C.OccursInDegree i (z a))
    (h : ∀ t, (∀ a, z a t = 0) → y t = 0) : C.OccursInDegree i y := by
  let P : PrimeSpectrum (bT D c) := ⟨RingHom.ker y, RingHom.ker_isPrime y⟩
  rw [occurs_iff_occurs_residueField C i y P rfl]
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).1 (h61 B D c H C hC i)
  show P ∈ {𝔯 : PrimeSpectrum (bT D c) | C.OccursInDegree i (algebraMap (bT D c) 𝔯.asIdeal.ResidueField)}
  rw [hs]
  intro t ht
  apply h
  intro a
  have : (⟨RingHom.ker (z a), RingHom.ker_isPrime (z a)⟩ : PrimeSpectrum (bT D c)) ∈
      PrimeSpectrum.zeroLocus s := by
    rw [← hs]
    exact (occurs_iff_occurs_residueField C i (z a) ⟨RingHom.ker (z a), RingHom.ker_isPrime (z a)⟩ rfl).1 (hz a)
  exact this ht

end ArtinGaloisProofs.F8F_rec
