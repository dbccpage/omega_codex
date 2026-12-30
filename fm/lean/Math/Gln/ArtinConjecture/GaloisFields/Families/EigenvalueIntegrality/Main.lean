import Gln.ArtinConjecture.GaloisFields.Families.EigenvalueIntegrality.EigenvalueBound
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModule.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionLocalGlobal.InfinitelyManyPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
open DworkFamily.St (Ql)

namespace ArtinGaloisProofs.EigenvalueIntegrality
open ArtinGalois.Fam

lemma nonempty_basicWeightData {B : Base} (D : Datum B) : Nonempty (BasicWeightData D) :=
  ArtinGalois.Fam.weylDataExist_holds B.p D.N _ fun i j h => by
    show (B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val) ≤ (B.b : ℤ) - j.val - B.κ * ((B.b : ℤ) - j.val)
    have hk : (2 : ℤ) ≤ B.κ := by exact_mod_cast B.hκ
    have hij : (i.val : ℤ) ≤ j.val := by exact_mod_cast h
    nlinarith

end ArtinGaloisProofs.EigenvalueIntegrality

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.eigenvalueIntegralOfLattice_holds : ArtinGalois.Fam.EigenvalueIntegralOfLattice := by
  unfold ArtinGalois.Fam.EigenvalueIntegralOfLattice
  intro h2 hlat B D φ hcusp hsph hwt w hp σw hloc cc ϖ χw hcc hχ vpi s S vq i v e hi0 hi hv hvE he hG
  obtain ⟨W0⟩ := ArtinGaloisProofs.EigenvalueIntegrality.nonempty_basicWeightData D
  let f : RamanujanSelberg.Form D.K := ⟨D.N, by omega, φ, hcusp⟩
  obtain ⟨σs, hl, rfl⟩ : ∃ σs : ∀ w' : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w') D.N,
      (∀ w', ArtinGalois.Aut.Loc w' φ (σs w')) ∧ σs w = σw := by
    choose g hg using fun w' => ArtinGaloisProofs.LocalComponentExistence₂.loc_ex f hsph w'
    refine ⟨Function.update g w σw, fun w' => ?_, Function.update_self ..⟩
    by_cases h : w' = w
    · subst h; rw [Function.update_self]; exact hloc
    · rw [Function.update_of_ne h]; exact hg w'
  have : Infinite (RamanujanSelberg.Pl D.K) := ArtinGaloisProofs.e_e51.infinite_places₄ D.K
  obtain ⟨w0, hw0⟩ := exists_ne w
  obtain ⟨c, hc0, hc1, hcl⟩ := ArtinGaloisProofs.EigenvalueIntegrality.exists_bound D w0
  let A : RamanujanSelberg.Pl D.K → Multiset ℂ := fun w' => if h : ∃ a, RamanujanSelberg.Sat w' φ a then h.choose else 0
  let S₀ : Set (RamanujanSelberg.Pl D.K) := {w' | ¬ ∃ a, RamanujanSelberg.Sat w' φ a} ∪ {w, w0}
  have hS : S₀.Finite := (Filter.eventually_cofinite.1 hsph).union (Set.toFinite _)
  choose z hz using fun w' => ArtinGaloisProofs.EigenvalueIntegrality.nontriv (σs w').π (σs w').irr
  let K0 : ∀ w' : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w'.adicCompletion D.K)) :=
    Function.update (fun w' => RamanujanSelberg.KO w' D.N) w0 (ArtinGaloisProofs.EigenvalueIntegrality.cong D w0 c)
  let Uo : ∀ w' : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w'.adicCompletion D.K)) := fun w' =>
    if w' ∈ S₀ then K0 w' ⊓ ArtinGaloisProofs.EigenvalueIntegrality.stab (σs w').π (z w') else RamanujanSelberg.KO w' D.N
  let Uw : ∀ w' : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w'.adicCompletion D.K)) :=
    Function.update Uo w (ArtinGaloisProofs.EigenvalueIntegrality.VectorStabiliserInLevel (σs w) (D.N - 1) cc ϖ v)
  have hK0 : ∀ w', K0 w' ≤ RamanujanSelberg.KO w' D.N ∧ IsOpen (K0 w' : Set (GL (Fin D.N) (w'.adicCompletion D.K))) := by
    intro w'
    by_cases h : w' = w0
    · subst h
      simp only [K0, Function.update_self]
      exact ⟨fun g hg => hg.1, ArtinGaloisProofs.EigenvalueIntegrality.cong_open D _ c hc0⟩
    · simp only [K0, Function.update_of_ne h]
      exact ⟨le_refl _, (ArtinGaloisProofs.EigenvalueIntegrality.isOpen_isCompact_KO D w').1⟩
  have hUw : ∀ w', Uw w' ≤ RamanujanSelberg.KO w' D.N ∧ IsOpen (Uw w' : Set (GL (Fin D.N) (w'.adicCompletion D.K))) := by
    intro w'
    by_cases h : w' = w
    · subst h
      simp only [Uw, Function.update_self]
      exact ArtinGaloisProofs.EigenvalueIntegrality.Ufix_le_KO_and_isOpen _ _ _ _
    · simp only [Uw, Function.update_of_ne h, Uo]
      split_ifs
      · exact ⟨inf_le_left.trans (hK0 w').1, IsOpen.inter (hK0 w').2 ((σs w').smooth (z w'))⟩
      · exact ⟨le_refl _, (ArtinGaloisProofs.EigenvalueIntegrality.isOpen_isCompact_KO D w').1⟩
  have key := ArtinGaloisProofs.EigenvalueIntegrality.core (h2 D) hlat W0 f rfl hsph hwt w hp σs hl S₀ hS (Or.inr (Or.inl rfl)) A
    (fun w' hw' => by
      have h : ∃ a, RamanujanSelberg.Sat w' φ a := by by_contra hc; exact hw' (Or.inl hc)
      simp only [A, dif_pos h]
      exact h.choose_spec)
    Uw (fun w' hw' => by
      have h : w' ≠ w := fun h => hw' (Or.inr (Or.inl h))
      simp only [Uw, Function.update_of_ne h, Uo, if_neg hw'])
    (fun w' => (hUw w').1) (fun w' => (hUw w').2)
    ⟨w0, fun k hk => by
      have hmem : w0 ∈ S₀ := Or.inr (Or.inr rfl)
      simp only [Uw, Function.update_of_ne hw0, Uo, if_pos hmem, K0, Function.update_self] at hk
      exact ArtinGaloisProofs.EigenvalueIntegrality.cong_torsionFree D w0 hc1 hcl k hk.1⟩
    (fun w' hw' => by
      by_cases h : w' = w
      · subst h
        refine ⟨⟨v, ArtinGaloisProofs.EigenvalueIntegrality.mem_Fix.2 fun g hg => ?_⟩, fun h => hv (congrArg Subtype.val h)⟩
        simp only [Uw, Function.update_self] at hg
        exact hg.2
      · refine ⟨⟨z w', ArtinGaloisProofs.EigenvalueIntegrality.mem_Fix.2 fun g hg => ?_⟩, fun h => hz w' (congrArg Subtype.val h)⟩
        simp only [Uw, Function.update_of_ne h, Uo, if_pos hw'] at hg
        exact hg.2)
    cc ϖ χw hcc hχ i v e hi hv hvE (Function.update_self ..) he hG
  refine le_trans (le_of_eq ?_) key
  exact ArtinGaloisProofs.EigenvalueIntegrality.val_lowestWeightEigenvalueDiag ⟨w, ArtinGaloisProofs.EigenvalueIntegrality.above_p hp⟩ (ϖ : w.adicCompletion D.K) hχ.1 i hi.le
