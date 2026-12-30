import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.RankOneIsomorphism
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.WeilDegreeZero
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.RankOneHeckeRestriction
open LocalCorrespondence (lf)

section pull
variable {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hπ : ∀ w' : y.W, ∃! w : x.W, e.Im w' w)

def pi (w' : y.W) : x.W := (hπ w').exists.choose

theorem pi_spec (w' : y.W) : e.Im w' (pi e hπ w') := (hπ w').exists.choose_spec

theorem pi_eq {w' : y.W} {w : x.W} (h : e.Im w' w) : pi e hπ w' = w :=
  (hπ w').unique (pi_spec e hπ w') h

theorem pi_mul (a b : y.W) : pi e hπ (a * b) = pi e hπ a * pi e hπ b := by
  apply pi_eq
  intro z
  show e.b ((pi e hπ a).1.1 ((pi e hπ b).1.1 z)) = a.1.1 (b.1.1 (e.b z))
  rw [pi_spec e hπ a, pi_spec e hπ b]

theorem pi_one : pi e hπ 1 = 1 := by
  apply pi_eq
  intro z
  rfl

def piHom : y.W →* x.W where
  toFun := pi e hπ
  map_one' := pi_one e hπ
  map_mul' := pi_mul e hπ

variable (hq : 2 ≤ x.q) (hcop : ∀ n, Nat.Coprime x.q n → Nat.Coprime y.q n)
include hq hcop

theorem smooth_pull (ρ : x.W →* LocalCorrespondence.Mat 1) (hρ : IsOpen {w | ρ w = 1}) :
    IsOpen {w' | ρ (pi e hπ w') = 1} := by
  let H : Subgroup y.W := (ρ.comp (piHom e hπ)).ker
  have hH : (H : Set y.W) = {w' | ρ (pi e hπ w') = 1} := rfl
  rw [← hH]
  apply Subgroup.isOpen_of_mem_nhds
  have hK : {w | ρ w = 1} ∈ nhds (1 : x.W) := hρ.mem_nhds (map_one ρ)
  obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).1 hK
  obtain ⟨A, hA, Bs, hB, hAB⟩ := mem_nhds_prod_iff.1 hu
  obtain ⟨E, hE, hEA⟩ := (krullTopology_mem_nhds_one_iff x.K x.Kb A).1 hA
  let S : Set y.Kb := e.b '' Set.range (fun i => ((Module.finBasis x.K E i : E) : x.Kb))
  have hSf : Finite S := (Set.finite_range _).image _ |>.to_subtype
  let E' : IntermediateField y.K y.Kb := IntermediateField.adjoin y.K S
  have hE' : FiniteDimensional y.K E' :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  have hmemE : ∀ z ∈ E, e.b z ∈ E' := by
    intro z hz
    have hsum := (Module.finBasis x.K E).sum_repr ⟨z, hz⟩
    have hz' : z = ∑ i, ((Module.finBasis x.K E).repr ⟨z, hz⟩ i) • ((Module.finBasis x.K E i : E) : x.Kb) := by
      have := congrArg (fun t : E => (t : x.Kb)) hsum
      simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
      exact this.symm
    rw [hz', map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, e.comm]
    exact mul_mem (IntermediateField.algebraMap_mem E' _)
      (IntermediateField.subset_adjoin y.K S ⟨_, ⟨i, rfl⟩, rfl⟩)
  have hopen : IsOpen ((E'.fixingSubgroup : Set (y.Kb ≃ₐ[y.K] y.Kb)) ×ˢ ({1} : Set (Multiplicative ℤ))) :=
    (IntermediateField.fixingSubgroup_isOpen E').prod (isOpen_discrete _)
  have hN : Subtype.val ⁻¹' ((E'.fixingSubgroup : Set (y.Kb ≃ₐ[y.K] y.Kb)) ×ˢ ({1} : Set (Multiplicative ℤ)))
      ∈ nhds (1 : y.W) :=
    (hopen.preimage continuous_subtype_val).mem_nhds ⟨one_mem _, rfl⟩
  refine Filter.mem_of_superset hN fun w' hw' => ?_
  obtain ⟨hw1, hw2⟩ := hw'
  have hd' : LocalCorrespondence.LF.deg w' = 0 := by
    show Multiplicative.toAdd w'.1.2 = 0
    rw [Set.mem_singleton_iff.1 hw2]; rfl
  have hd := deg_im e hq hcop (pi_spec e hπ w') hd'
  show ρ (pi e hπ w') = 1
  apply hus
  apply hAB
  refine ⟨hEA ?_, ?_⟩
  · show _ ∈ E.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    apply e.b.injective
    rw [pi_spec e hπ w' z]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hw1 _ (hmemE z hz)
  · have : (pi e hπ w').1.2 = 1 := by
      have h0 : Multiplicative.toAdd (pi e hπ w').1.2 = 0 := hd
      exact h0
    show (pi e hπ w').1.2 ∈ Bs
    rw [this]
    exact mem_of_mem_nhds hB

def restrictRankOneWD (V : LocalCorrespondence.WD x 1) : LocalCorrespondence.WD y 1 where
  ρ := V.ρ.comp (piHom e hπ)
  N := 0
  smooth := smooth_pull e hπ hq hcop V.ρ V.smooth
  nil := IsNilpotent.zero
  rel w := by simp
  ss w := V.ss (pi e hπ w)

theorem restrictRankOneWD_res (V : LocalCorrespondence.WD x 1) : LocalCorrespondence.WD.IsRes e V (restrictRankOneWD e hπ hq hcop V) := by
  refine ⟨1, ?_, ?_⟩
  · show (0 : LocalCorrespondence.Mat 1) * 1 = 1 * V.N
    rw [N1 V]; simp
  · intro w' w h
    show V.ρ (pi e hπ w') * 1 = 1 * V.ρ w
    rw [pi_eq e hπ h, mul_one, one_mul]

end pull
end ArtinGaloisProofs.RankOneHeckeRestriction
