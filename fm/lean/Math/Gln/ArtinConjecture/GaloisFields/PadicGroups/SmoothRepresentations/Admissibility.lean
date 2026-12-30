import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntegralMatrixOpenSubgroups
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem entry_cont (a b : Fin n) : Continuous fun g : x.G n => g.val a b :=
  Units.continuous_val.matrix_elem a b

theorem inv_entry_cont (a b : Fin n) : Continuous fun g : x.G n => (g⁻¹).val a b :=
  Units.continuous_coe_inv.matrix_elem a b

theorem one_int (a b : Fin n) : (1 : Matrix (Fin n) (Fin n) x.K) a b ∈ x.v.adicCompletionIntegers x.F := by
  rw [Matrix.one_apply]; split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem mem_maximalCompact_of_integral₂ {g : x.G n} (h : ∀ a b, g.val a b ∈ x.v.adicCompletionIntegers x.F)
    (h' : ∀ a b, (g⁻¹).val a b ∈ x.v.adicCompletionIntegers x.F) : g ∈ RamanujanSelberg.KO x.v n := by
  let f := (x.v.adicCompletionIntegers x.F).subtype
  let M : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F) := Matrix.of fun a b => ⟨_, h a b⟩
  let M' : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F) := Matrix.of fun a b => ⟨_, h' a b⟩
  have e : f.mapMatrix M = g.val := by ext a b; rfl
  have e' : f.mapMatrix M' = (g⁻¹).val := by ext a b; rfl
  have hf : Function.Injective (f.mapMatrix (m := Fin n)) := Matrix.map_injective Subtype.val_injective
  exact ⟨⟨M, M', hf (by rw [map_mul, e, e', map_one]; exact g.mul_inv),
    hf (by rw [map_mul, e, e', map_one]; exact g.inv_mul)⟩, Units.ext e⟩

theorem isOpen_parahoricCongruenceSubgroup (i c : ℕ) (ϖ : x.Kˣ) : IsOpen (ArtinGalois.ParahoricJacquetModule.ParahoricCongruenceSubgroup (x := x) (n := n) i c ϖ : Set (x.G n)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    (x := {g | ∀ a b : Fin n, g.val a b ∈ x.v.adicCompletionIntegers x.F ∧
      (g⁻¹).val a b ∈ x.v.adicCompletionIntegers x.F ∧
      (i ≤ a.val → b.val < i → ((ϖ : x.K) ^ c)⁻¹ * g.val a b ∈ x.v.adicCompletionIntegers x.F)}) ?_ ?_)
  · have hO : IsOpen ((x.v.adicCompletionIntegers x.F : Set x.K)) := Valued.isOpen_valuationSubring _
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · exact ((entry_cont a b).tendsto 1).eventually_mem (hO.mem_nhds (by simpa using one_int a b))
    · exact ((inv_entry_cont a b).tendsto 1).eventually_mem (hO.mem_nhds (by simpa using one_int a b))
    · by_cases hab : a = b
      · exact .of_forall fun g h1 h2 => by subst hab; omega
      · refine ((((entry_cont a b).const_mul (((ϖ : x.K) ^ c)⁻¹)).tendsto 1).eventually_mem
          (hO.mem_nhds ?_)).mono fun g hg _ _ => hg
        simp [Matrix.one_apply_ne hab]
  · intro g hg
    refine Subgroup.subset_closure ⟨mem_maximalCompact_of_integral₂ (fun a b => (hg a b).1) (fun a b => (hg a b).2.1), fun a b ha hb => ?_⟩
    have h := (hg a b).2.2 ha hb
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀] at h
    have hp : 0 < Valued.v ((ϖ : x.K) ^ c) := (Valuation.pos_iff _).2 (pow_ne_zero _ ϖ.ne_zero)
    exact (inv_mul_le_one₀ hp).1 h

end ArtinGaloisProofs.IntegralMatrixOpenSubgroups

namespace ArtinGalois.ParahoricJacquetModule

theorem parahoricEigenspaceFinite_holds : ParahoricEigenspaceFinite := by
  intro x n i c σ ϖ χ
  by_cases h : ∀ v ∈ ParahoricEigenvectors σ i c ϖ χ, v = 0
  · have e : Submodule.span ℂ (ParahoricEigenvectors σ i c ϖ χ) = ⊥ := Submodule.span_eq_bot.2 h
    rw [e]; infer_instance
  obtain ⟨v₀, hv₀, hne⟩ : ∃ v, v ∈ ParahoricEigenvectors σ i c ϖ χ ∧ v ≠ 0 := by
    simpa [not_forall] using h
  have hi : SymplecticTransfer.Irred σ.π := by
    have := σ.irr
    refine ⟨⟨⟨v₀, 0, hne⟩⟩, fun W hW => ?_⟩
    rcases IsSimpleOrder.eq_bot_or_eq_top (⟨W, hW⟩ : Subrepresentation σ.π) with e | e
    · exact .inl (congrArg Subrepresentation.toSubmodule e)
    · exact .inr (congrArg Subrepresentation.toSubmodule e)
  let S : Subgroup (x.G n) :=
    { carrier := {g | σ.π g v₀ = v₀}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at *
        conv_lhs => rw [← ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have hS : IsOpen ((S ⊓ ParahoricCongruenceSubgroup (x := x) (n := n) i c ϖ : Subgroup (x.G n)) : Set (x.G n)) :=
    (σ.smooth v₀).inter (ArtinGaloisProofs.IntegralMatrixOpenSubgroups.isOpen_parahoricCongruenceSubgroup i c ϖ)
  obtain ⟨W, hW, hfix⟩ := (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL x.v σ.π σ.smooth hi).2 _ hS
  have := hW
  refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 fun v hv => hfix v fun g hg => ?_)
  have h1 : σ.π g v₀ = χ (ArtinGalois.CyclicBaseChangeInputs.secondBlockDet i g) • v₀ := hv₀ g hg.2
  rw [show σ.π g v₀ = v₀ from hg.1] at h1
  have h2 : χ (ArtinGalois.CyclicBaseChangeInputs.secondBlockDet i g) = 1 := smul_left_injective ℂ hne (by simpa using h1.symm)
  rw [hv g hg.2, h2, one_smul]

end ArtinGalois.ParahoricJacquetModule
