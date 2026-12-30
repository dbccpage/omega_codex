import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CofinalLayers.GenusZeroCase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.GenusTorsionTransport

noncomputable section

namespace PadicSections.G

open B

theorem genRigCof : HigherGenusLayersExhaustTower := by
  intro k L A _ _ _ _ _ hk hA halg hF p l hp hc hl hlp hPic S hS σ _ _ _ _ a
  have hlk : (l : k) ≠ 0 := by
    intro h
    have hd : p ∣ l := (CharP.cast_eq_zero_iff k p l).1 h
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm
  have hT : genRigCofHyp k L A l S :=
    ⟨hk, genRigCofPic_of hk hp hc hPic, hF, hA, halg, hl, hlk, hS⟩
  have hGal : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  obtain ⟨H₀, -, hH₀o, hG⟩ := genRigCof_top towerKummerTheory_holds hT
  let K₀ : IntermediateField L (twT k L A l S) := IntermediateField.adjoin L {a}
  have hK₀ : FiniteDimensional L K₀ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have hK₀o : IsOpen (K₀.fixingSubgroup : Set (towerGaloisGroup₂ k L A l S)) :=
    (InfiniteGalois.isOpen_iff_finite K₀).2 hK₀
  obtain ⟨N, hNH₀, hNK, hNn, hNo⟩ := genRigCofA_core hT H₀ K₀.fixingSubgroup hH₀o hK₀o
  letI := layerConstantAlgebra N
  have norms_le_uniformBound : GenusGeTwo k (towerLayerField N) := genRigCof_genusUp k L A l S hT H₀ N hH₀o hNH₀ hNo hG
  obtain ⟨-, g, hg, -⟩ := genRigCof_fun k L A l S hT N hNo
  have hg2 : (2 : ℤ) ≤ (g : ℤ) := (genusGeTwo_iff k (towerLayerField N) hg).1 norms_le_uniformBound
  let E : IntermediateField L (twT k L A l S) := IntermediateField.fixedField N
  have hEfd : FiniteDimensional L E := towerLayerField_finiteDimensional N hNo
  refine ⟨E.map (twT k L A l S).val, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro x ⟨y, -, rfl⟩
    exact y.2
  · exact LinearEquiv.finiteDimensional (IntermediateField.equivMap E (twT k L A l S).val).toLinearEquiv
  · have hcl : IsClosed (N : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen N hNo
    have hfix : E.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField ⟨N, hcl⟩
    have : IsGalois L E := (InfiniteGalois.normal_iff_isGalois E).1 (by rw [hfix]; exact hNn)
    exact IsGalois.of_algEquiv (IntermediateField.equivMap E (twT k L A l S).val)
  · exact ⟨g, hg2, (isGenus_iff_of_algEquiv (IntermediateField.equivMap E (twT k L A l S).val) g).1 hg⟩
  · refine ⟨a, ?_, rfl⟩
    show a ∈ IntermediateField.fixedField N
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    have := (IntermediateField.mem_fixingSubgroup_iff K₀ τ).1 (hNK hτ) a
      (IntermediateField.mem_adjoin_simple_self L a)
    simpa [AlgEquiv.smul_def] using this

end PadicSections.G

end
