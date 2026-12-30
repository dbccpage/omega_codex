import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.FiniteDomination.Statements

set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.LevelThreeOpen

open Matrix Topology ArtinSoluble.Z.K ArtinSoluble.Z.K.Ad

def near (N : ℕ) : Set (Matrix (Fin N) (Fin N) (Af ℚ)) :=
  {A | ∀ i j, (A i j - (1 : Matrix (Fin N) (Fin N) (Af ℚ)) i j) * algebraMap ℚ (Af ℚ) (3 : ℚ)⁻¹ ∈ integralFiniteAdeles₈ ℚ}

theorem three_mul_inv : (3 : Af ℚ) * algebraMap ℚ (Af ℚ) (3 : ℚ)⁻¹ = 1 := by
  rw [← map_ofNat (algebraMap ℚ (Af ℚ)) 3, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]

theorem isOpen_near (N : ℕ) : IsOpen (near N) := by
  have e : near N = ⋂ i, ⋂ j, (fun A : Matrix (Fin N) (Fin N) (Af ℚ) =>
      (A i j - (1 : Matrix (Fin N) (Fin N) (Af ℚ)) i j) * algebraMap ℚ (Af ℚ) (3 : ℚ)⁻¹) ⁻¹'
        (integralFiniteAdeles₈ ℚ : Set (Af ℚ)) := by
    ext A; simp [near]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_integral_finiteAdeles₂.preimage (((continuous_id.matrix_elem i j).sub continuous_const).mul continuous_const)

theorem one_mem_near (N : ℕ) : (1 : Matrix (Fin N) (Fin N) (Af ℚ)) ∈ near N := fun i j => by
  rw [sub_self, zero_mul]; exact zero_mem _

theorem exists_lift {N : ℕ} {A : Matrix (Fin N) (Fin N) (Af ℚ)} (h : A ∈ near N) :
    ∃ B : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ ℚ), (integralFiniteAdeles₈ ℚ).subtype.mapMatrix B = A ∧
      (Ideal.Quotient.mk (Ideal.span {(3 : integralFiniteAdeles₈ ℚ)})).mapMatrix B = 1 := by
  refine ⟨1 + Matrix.of (fun i j => (3 : integralFiniteAdeles₈ ℚ) * ⟨_, h i j⟩), ?_, ?_⟩
  · rw [map_add, map_one]
    ext i j
    simp only [Matrix.add_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      map_mul, map_ofNat, Subring.subtype_apply]
    rw [mul_left_comm, three_mul_inv, mul_one, add_sub_cancel]
  · rw [map_add, map_one, add_eq_left]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

theorem mem_levelThree_of_near {N : ℕ} {g : GL (Fin N) (Af ℚ)} (h : g.val ∈ near N) (h' : (g⁻¹).val ∈ near N) :
    g ∈ ArtinAllFieldsProofs.Dim.U3 N := by
  obtain ⟨B, hB, hB3⟩ := exists_lift h
  obtain ⟨B', hB', -⟩ := exists_lift h'
  have inj : Function.Injective ((integralFiniteAdeles₈ ℚ).subtype.mapMatrix (m := Fin N)) :=
    Matrix.map_injective Subtype.val_injective
  refine ⟨⟨B, B', inj ?_, inj ?_⟩, Units.ext hB3, Units.ext hB⟩
  · rw [map_mul, map_one, hB, hB']; exact g.mul_inv
  · rw [map_mul, map_one, hB, hB']; exact g.inv_mul

end ArtinAllFieldsLemmas.LevelThreeOpen

namespace ArtinAllFieldsProofs.Dim

open Topology ArtinAllFieldsLemmas.LevelThreeOpen

theorem u3Open_holds : ArtinAllFieldsProofs.Dim.U3Open := by
  unfold ArtinAllFieldsProofs.Dim.U3Open
  intro N
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    ((((isOpen_near N).preimage Units.continuous_val).inter
      ((isOpen_near N).preimage Units.continuous_coe_inv)).mem_nhds
        ⟨one_mem_near N, by simpa using one_mem_near N⟩) fun g hg => mem_levelThree_of_near hg.1 hg.2)

end ArtinAllFieldsProofs.Dim

end
