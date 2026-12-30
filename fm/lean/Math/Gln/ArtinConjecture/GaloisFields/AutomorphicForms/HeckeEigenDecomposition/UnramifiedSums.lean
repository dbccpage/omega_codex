import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.FinitenessOverCMFields
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.CuspidalSpan
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeFiniteDecomposition
open DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem inSpan_sum {ι : Type} (F : RamanujanSelberg.G k N → ℂ) (t : Finset ι) (φ : ι → RamanujanSelberg.G k N → ℂ)
    (h : ∀ j ∈ t, ArtinGalois.FieldTowers.InSpan F (φ j)) : ArtinGalois.FieldTowers.InSpan F (fun g => ∑ j ∈ t, φ j g) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨∅, 0, by funext g; simp⟩
  | insert j t hj ih =>
    obtain ⟨s1, c1, e1⟩ := h j (Finset.mem_insert_self j t)
    obtain ⟨s2, c2, e2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨s1 ∪ s2, fun x => (if x ∈ s1 then c1 x else 0) + (if x ∈ s2 then c2 x else 0), ?_⟩
    funext g
    have a1 := congrFun e1 g
    have a2 := congrFun e2 g
    simp only [Finset.sum_insert hj, a1, a2, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

theorem sat_sum {ι : Type} (t : Finset ι) (φ : ι → RamanujanSelberg.G k N → ℂ) (w : RamanujanSelberg.Pl k) (b : Multiset ℂ)
    (hb : b.card = N) (h : ∀ j ∈ t, φ j = 0 ∨ RamanujanSelberg.Sat w (φ j) b) :
    RamanujanSelberg.Sat w (fun g => ∑ j ∈ t, φ j g) b := by
  refine ⟨hb, fun x hx g => Finset.sum_congr rfl fun j hj => ?_, fun ϖ hϖ i hi g => ?_⟩
  · rcases h j hj with h0 | hs
    · simp [h0]
    · exact hs.2.1 x hx g
  · have hfin := ((RamanujanSelberg.HeckeCosetSatake.localHeckeOperators_holds k N w).2.2.2 ϖ hϖ i hi).1
    have e : ∀ ψ : RamanujanSelberg.G k N → ℂ, RamanujanSelberg.hecke w (RamanujanSelberg.blockScalarDiagonal i ϖ) ψ g =
        ∑ o ∈ hfin.toFinset, ψ (g * RamanujanSelberg.finitePlaceEmbedding w o.out) := fun ψ => by
      unfold RamanujanSelberg.hecke
      exact finsum_mem_eq_finite_toFinset_sum _ hfin
    rw [e, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases h j hj with h0 | hs
    · simp [h0]
    · rw [← e]; exact hs.2.2 ϖ hϖ i hi g

end ArtinGaloisProofs.HeckeFiniteDecomposition
