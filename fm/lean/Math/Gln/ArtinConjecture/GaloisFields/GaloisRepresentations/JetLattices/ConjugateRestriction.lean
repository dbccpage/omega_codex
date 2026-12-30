import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.JetLattices.AbstractLattice
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.BoundedAbstractLattice

theorem bd_fg {O A : Type} [CommRing O] [CommRing A] [IsLocalRing A] [Algebra O A] (q : O) (M : Submodule O A)
    (hM : M.FG) (h : ∀ a : A, ∃ c : ℕ, q ^ c • a ∈ IntegralResidueSubalgebra O A) : ∃ c : ℕ, ∀ m ∈ M, q ^ c • m ∈ IntegralResidueSubalgebra O A := by
  obtain ⟨s, hs⟩ := hM
  choose cf hcf using h
  refine ⟨∑ a ∈ s, cf a, fun m hm => ?_⟩
  rw [← hs] at hm
  induction hm using Submodule.span_induction with
  | mem a ha =>
    have : ∑ a ∈ s, cf a = (∑ a ∈ s, cf a - cf a) + cf a :=
      (Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha)).symm
    rw [this, pow_add, mul_smul]
    exact Subalgebra.smul_mem _ (hcf a) _
  | zero => rw [smul_zero]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Subalgebra.add_mem _ hx hy
  | smul o x _ hx => rw [smul_comm]; exact Subalgebra.smul_mem _ hx _

variable {G ι : Type} [Group G] [Fintype ι] [DecidableEq ι]

def conjRep {R : Type} [CommRing R] (ρ : G →* Matrix ι ι R) (P Q : Matrix ι ι R) (hPQ : P * Q = 1)
    (hQP : Q * P = 1) : G →* Matrix ι ι R where
  toFun x := P * ρ x * Q
  map_one' := by rw [map_one, mul_one, hPQ]
  map_mul' x y := by
    rw [map_mul]
    calc P * (ρ x * ρ y) * Q = P * ρ x * (Q * P) * ρ y * Q := by rw [hQP]; simp [Matrix.mul_assoc]
      _ = P * ρ x * Q * (P * ρ y * Q) := by simp [Matrix.mul_assoc]

theorem conjRep_apply {R : Type} [CommRing R] (ρ : G →* Matrix ι ι R) (P Q : Matrix ι ι R) (hPQ : P * Q = 1)
    (hQP : Q * P = 1) (x : G) : conjRep ρ P Q hPQ hQP x = P * ρ x * Q := rfl

def restrictRep {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (B : Subalgebra O A)
    (ρ : G →* Matrix ι ι A) (h : ∀ x i j, ρ x i j ∈ B) : G →* Matrix ι ι B where
  toFun x := Matrix.of fun i j => ⟨ρ x i j, h x i j⟩
  map_one' := by
    ext i j
    show ρ 1 i j = ((1 : Matrix ι ι B) i j : A)
    rw [map_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> rfl
  map_mul' x y := by
    ext i j
    show ρ (x * y) i j = (((Matrix.of fun i j => (⟨ρ x i j, h x i j⟩ : B)) *
      (Matrix.of fun i j => (⟨ρ y i j, h y i j⟩ : B))) i j : A)
    rw [map_mul, Matrix.mul_apply, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
    rfl

theorem restrictRep_apply {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (B : Subalgebra O A)
    (ρ : G →* Matrix ι ι A) (h : ∀ x i j, ρ x i j ∈ B) (x : G) (i j : ι) :
    ((restrictRep B ρ h x i j : B) : A) = ρ x i j := rfl

end ArtinGaloisProofs.BoundedAbstractLattice
