import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.AnnihilationStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.WeakClosedness
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.CuspInductionMayerVietoris
open AutomorphicCohomology AutomorphicCohomology.HeckeCutoffForms AutomorphicCohomology.MayerVietorisForms AutomorphicCohomology.MayerVietorisBaseCases
open ArtinAllFieldsProofs.P3_11 (AnnihilatesInDegree MayerVietorisAnnihilation GradedMayerVietorisAnnihilation)
section main
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {Kf : Subgroup Gf}
variable {m : ℕ} (C : Cusps S Γ Kf m) {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)

theorem kill_fin (hMV : MayerVietorisAnnihilation) (CA : Calc) (CU : Cut) (hLG : HasCompactOpenSubgroupBasis Gf) (hKf : IsOpen (Kf : Set Gf)) (hK : L.K ≤ Kf)
    (t : T) (k : ℕ)
    (hk : ∀ σ : Finset (Fin m), σ.Nonempty → σ.card ≤ k + 1 →
      AnnihilatesInDegree w Γ L (k + 1 - σ.card) (fun T x => ∀ i ∈ σ, IsHighInCusp C i T x) (a.op t)) (s : Finset (Fin m)) :
    ∃ N : ℕ, ∀ (σ : Finset (Fin m)) (j : ℕ), Disjoint σ s → j + σ.card = k →
      AnnihilatesInDegree w Γ L j (fun T x => (∀ i ∈ σ, IsHighInCusp C i T x) ∧ ∃ i ∈ s, IsHighInCusp C i T x) (a.op (t ^ N)) := by
  have cu := CU G A ι κ Gf δ S w hLG Γ Kf
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun σ j _ _ => ?_⟩
    intro β T hβ _ _
    exact ⟨_, 0, (form_smul_add_and_dExt_linear CA hLG (-1 : ℂ) hβ hβ).1, fun x h => by simp at h⟩
  | insert i0 s hi0 ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨1 + N + N, fun σ j hd hj => ?_⟩
    obtain ⟨hσ, hds⟩ := Finset.disjoint_insert_right.1 hd
    have hc : (insert i0 σ).card = σ.card + 1 := Finset.card_insert_of_notMem hσ
    have k1 : AnnihilatesInDegree w Γ L j (fun T x => ∀ i ∈ insert i0 σ, IsHighInCusp C i T x) (a.op t) := by
      have h := hk (insert i0 σ) (Finset.insert_nonempty _ _) (by omega)
      rwa [show k + 1 - (insert i0 σ).card = j by omega] at h
    have r1 := reg_all (w := w) C CU hLG (insert i0 σ)
    have r2 := (cu.2.1 _ _ (reg_all (w := w) C CU hLG σ) (reg_ex (w := w) C CU hLG s)).1
    have k3 : 0 < j → AnnihilatesInDegree w Γ L (j - 1)
        (fun T x => (∀ i ∈ insert i0 σ, IsHighInCusp C i T x) ∧ ((∀ i ∈ σ, IsHighInCusp C i T x) ∧ ∃ i ∈ s, IsHighInCusp C i T x))
        (a.op (t ^ N)) := by
      intro hp
      have e : (fun T x => (∀ i ∈ insert i0 σ, IsHighInCusp C i T x) ∧ ((∀ i ∈ σ, IsHighInCusp C i T x) ∧ ∃ i ∈ s, IsHighInCusp C i T x)) =
          fun T x => (∀ i ∈ insert i0 σ, IsHighInCusp C i T x) ∧ ∃ i ∈ s, IsHighInCusp C i T x := by
        funext T x
        simp only [Finset.forall_mem_insert, eq_iff_iff]
        tauto
      rw [e]
      exact hN _ _ (Finset.disjoint_insert_left.2 ⟨hi0, hds⟩) (by omega)
    have := hMV CA CU G A ι κ Gf δ S w hLG Γ L Kf T a _ _ t (t ^ N) (t ^ N) j hKf hK r1 r2 k1 (hN σ j hds hj) k3
    have e : (fun T x => (∀ i ∈ σ, IsHighInCusp C i T x) ∧ ∃ i ∈ insert i0 s, IsHighInCusp C i T x) =
        fun T x => (∀ i ∈ insert i0 σ, IsHighInCusp C i T x) ∨ ((∀ i ∈ σ, IsHighInCusp C i T x) ∧ ∃ i ∈ s, IsHighInCusp C i T x) := by
      funext T x
      simp only [Finset.forall_mem_insert, Finset.exists_mem_insert, eq_iff_iff]
      tauto
    rw [e, show t ^ (1 + N + N) = t * t ^ N * t ^ N by ring]
    exact this

end main

theorem gradedMayerVietorisAnnihilation_of (hMV : MayerVietorisAnnihilation) : GradedMayerVietorisAnnihilation := by
  intro CA CU G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG Γ L Kf m C T _ _ a t k hK hL hk
  have hKf : IsOpen (Kf : Set Gf) := by
    obtain ⟨_, J, oJ, _, hJ, _⟩ := hL
    exact Subgroup.isOpen_mono (hJ.trans hK) oJ
  obtain ⟨N, hN⟩ := kill_fin C a hMV CA CU hLG hKf hK t k hk Finset.univ
  refine ⟨N, fun β hβ hd hc => ?_⟩
  have cu := (CU G A ι κ Gf δ S w hLG Γ Kf).2.2 m C
  have cd := (CA G A ι κ Gf δ S w hLG Γ L).2.1 β hβ
  obtain ⟨T0, hT0⟩ := (cu.2.2 _ (cd.1.1.inv)).1 hc
  obtain ⟨η, T', hη, e⟩ := hN ∅ k (Finset.disjoint_empty_left _) (by simp) β T0 hβ hd fun x h => by
    obtain ⟨j, _, hj⟩ := h.2
    exact hT0 j x hj
  have ht := form_hecke_and_dExt_comm (w := w) CA hLG hβ (a.mem (t ^ N))
  have e' : ∀ j x, IsHighInCusp C j T' x → heckeActionForm (a.op (t ^ N)) β x = dExt w η x := fun j x h =>
    e x ⟨by simp, j, Finset.mem_univ _, h⟩
  have hdg := degree_hecke hd (a.op (t ^ N))
  have fin : ∀ η' : Frm G Gf ι δ, Form w Γ L η' → (∀ j x, IsHighInCusp C j T' x → heckeActionForm (a.op (t ^ N)) β x = dExt w η' x) →
      HasCompactSupportModLattice Γ (heckeActionForm (a.op (t ^ N)) β - dExt w η') := fun η' h1 h2 => by
    have h3 := (form_dExt_and_dExt_dExt CA hLG h1).1
    refine (cu.2.2 _ fun γ hγ x => ?_).2 ⟨T', fun j x hx => ?_⟩
    · simp only [Pi.sub_apply, ht.1.1.inv γ hγ, h3.1.inv γ hγ]
    · simp only [Pi.sub_apply, h2 j x hx, sub_self]
  obtain ⟨z0, dz⟩ := form_smul_add_and_dExt_linear CA hLG (-1 : ℂ) hβ hβ
  have z1 : (-1 : ℂ) • β + β = 0 := by simp
  rw [z1] at z0 dz
  have dz0 : dExt w (0 : Frm G Gf ι δ) = 0 := by rw [dz]; simp
  rcases k with _ | k
  · refine ⟨0, z0, fun _ _ _ => rfl, fun _ => rfl, fin 0 z0 fun j x hx => ?_⟩
    rw [dz0]
    funext p
    by_cases hp : p.1.card = 0
    · rw [e' j x hx]; exact d_empty _ _ _ hp
    · exact hdg _ _ hp
  · have cη := ((CA G A ι κ Gf δ S w hLG Γ L).2.1 η hη).2.2.2.2.2.2.1 k
    refine ⟨degreePart₂ k η, cη.1, fun x p h => ?_, fun h => by simp at h, fin _ cη.1 fun j x hx => ?_⟩
    · have h' : p.1.card ≠ k := by simpa using h
      simp [degreePart₂, h']
    · rw [cη.2.1]
      funext p
      by_cases hp : p.1.card = k + 1
      · simp [degreePart₂, hp, e' j x hx]
      · simp only [degreePart₂, hp, if_false]; exact hdg _ _ hp

end ArtinAllFieldsLemmas.CuspInductionMayerVietoris

theorem ArtinAllFieldsProofs.P3_11.gradedMayerVietorisOfDegree_holds : ArtinAllFieldsProofs.P3_11.GradedMayerVietorisOfDegree := fun h => ArtinAllFieldsLemmas.CuspInductionMayerVietoris.gradedMayerVietorisAnnihilation_of h
