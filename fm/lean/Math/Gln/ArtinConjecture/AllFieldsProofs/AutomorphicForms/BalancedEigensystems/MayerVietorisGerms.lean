import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.AnnihilationStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.WeakClosedness
set_option autoImplicit false
open scoped Matrix Topology Classical ComplexConjugate Kronecker
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (complexify₂ contr ParabolicData Cusps latticeImage Repr OpenLev IsIsotypicVector)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.MayerVietorisGermsDegree
open AutomorphicCohomology AutomorphicCohomology.HeckeCutoffForms AutomorphicCohomology.MayerVietorisForms AutomorphicCohomology.MayerVietorisBaseCases ArtinAllFieldsProofs.P3_11
section mv
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] {S : Sym G A ι κ} {w : S.CoefficientSystem δ}
  {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {Kf : Subgroup Gf}
variable {T : Type} [CommRing T] [Algebra ℂ T] (a : L.Act T)

theorem prim_deg (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {k : ℕ} {c η : Frm G Gf ι δ} {R : ℝ → G × Gf → Prop} {T1 : ℝ}
    (f : Form w Γ L η) (hc : HasFormDegree (k + 1) c) (e : ∀ x, R T1 x → c x = dExt w η x) :
    Form w Γ L (degreePart₂ k η) ∧ HasFormDegree k (degreePart₂ k η) ∧ ∀ x, R T1 x → c x = dExt w (degreePart₂ k η) x := by
  have cη := ((CA G A ι κ Gf δ S w hLG Γ L).2.1 η f).2.2.2.2.2.2.1 k
  refine ⟨cη.1, fun x p h => by simp [degreePart₂, h], fun x hx => ?_⟩
  rw [cη.2.1]
  funext p
  by_cases hp : p.1.card = k + 1
  · simp [degreePart₂, hp, e x hx]
  · simp only [degreePart₂, hp, if_false]; exact hc _ _ hp

theorem annihilatesInDegree_union_zero (CA : Calc) (hLG : HasCompactOpenSubgroupBasis Gf) {R1 R2 : ℝ → G × Gf → Prop} (hR1 : InvariantRegionFamily Γ S.K Kf R1)
    (hR2 : InvariantRegionFamily Γ S.K Kf R2) (s1 s2 s3 : T) (K1 : AnnihilatesInDegree w Γ L 0 R1 (a.op s1)) (K2 : AnnihilatesInDegree w Γ L 0 R2 (a.op s2)) :
    AnnihilatesInDegree w Γ L 0 (fun T x => R1 T x ∨ R2 T x) (a.op (s1 * s2 * s3)) := by
  intro β T0 hβ hdg hd
  obtain ⟨z0, dz⟩ := form_smul_add_and_dExt_linear CA hLG (-1 : ℂ) hβ hβ
  have z1 : (-1 : ℂ) • β + β = 0 := by simp
  rw [z1] at z0 dz
  have dz0 : dExt w (0 : Frm G Gf ι δ) = 0 := by rw [dz]; simp
  have van : ∀ (R : ℝ → G × Gf → Prop), InvariantRegionFamily Γ S.K Kf R → ∀ s r : T, AnnihilatesInDegree w Γ L 0 R (a.op s) →
      (∀ x, R T0 x → dExt w β x = 0) → ∃ T', ∀ x, R T' x → heckeActionForm (a.op (r * s)) β x = 0 := fun R hR s r K h => by
    obtain ⟨η, T1, f, e⟩ := K β T0 hβ hdg h
    have v : ∀ x, R T1 x → heckeActionForm (a.op s) β x = (0 : Frm G Gf ι δ) x := fun x hx => by
      funext p
      by_cases hp : p.1.card = 0
      · rw [e x hx]; exact d_empty _ _ _ hp
      · exact degree_hecke hdg (a.op s) _ _ hp
    obtain ⟨b, b0, hb⟩ := hecke_congr_bounded_height (δ := δ) hR (a.op r)
    refine ⟨T1 + b, fun x hx => ?_⟩
    rw [heckeActionForm_op_mul a r s hβ, hb T1 _ _ v x hx]
    show ArithmeticGroupCohomology.transl _ (a.op r) (0 : Gf → Finset ι × δ → ℂ) x.2 = 0
    rw [map_zero]; rfl
  obtain ⟨T1, e1⟩ := van R1 hR1 s1 (s2 * s3) K1 fun x h => hd x (Or.inl h)
  obtain ⟨T2, e2⟩ := van R2 hR2 s2 (s1 * s3) K2 fun x h => hd x (Or.inr h)
  refine ⟨0, max T1 T2, z0, fun x hx => ?_⟩
  rw [dz0]
  rcases hx with hx | hx
  · rw [show s1 * s2 * s3 = s2 * s3 * s1 by ring, e1 x (hR1.anti _ _ x (le_max_left _ _) hx)]; rfl
  · rw [show s1 * s2 * s3 = s1 * s3 * s2 by ring, e2 x (hR2.anti _ _ x (le_max_right _ _) hx)]; rfl

theorem annihilatesInDegree_union_succ (CA : Calc) (CU : Cut) (hLG : HasCompactOpenSubgroupBasis Gf) (hKf : IsOpen (Kf : Set Gf)) (hK : L.K ≤ Kf)
    {R1 R2 : ℝ → G × Gf → Prop} (hR1 : InvariantRegionFamily Γ S.K Kf R1) (hR2 : InvariantRegionFamily Γ S.K Kf R2) (s1 s2 s3 : T) (k : ℕ)
    (K1 : AnnihilatesInDegree w Γ L (k + 1) R1 (a.op s1)) (K2 : AnnihilatesInDegree w Γ L (k + 1) R2 (a.op s2))
    (K3 : AnnihilatesInDegree w Γ L k (fun T x => R1 T x ∧ R2 T x) (a.op s3)) :
    AnnihilatesInDegree w Γ L (k + 1) (fun T x => R1 T x ∨ R2 T x) (a.op (s1 * s2 * s3)) := by
  intro β T0 hβ hdg hd
  obtain ⟨ξ1, T1, g1, u1⟩ := K1 β T0 hβ hdg fun x h => hd x (Or.inl h)
  obtain ⟨ξ2, T2, g2, u2⟩ := K2 β T0 hβ hdg fun x h => hd x (Or.inr h)
  obtain ⟨f1, q1, e1⟩ := prim_deg CA hLG g1 (degree_hecke hdg (a.op s1)) u1
  obtain ⟨f2, q2, e2⟩ := prim_deg CA hLG g2 (degree_hecke hdg (a.op s2)) u2
  obtain ⟨hA0, dA0⟩ := form_hecke_and_dExt_comm CA hLG f1 (a.mem s2)
  obtain ⟨hB0, dB0⟩ := form_hecke_and_dExt_comm CA hLG f2 (a.mem s1)
  obtain ⟨b2, b20, hb2⟩ := hecke_congr_bounded_height (δ := δ) hR1 (a.op s2)
  obtain ⟨b1, b10, hb1⟩ := hecke_congr_bounded_height (δ := δ) hR2 (a.op s1)
  have zA : ∀ x, R1 (T1 + b2) x → dExt w (heckeActionForm (a.op s2) (degreePart₂ k ξ1)) x = heckeActionForm (a.op s2) (heckeActionForm (a.op s1) β) x :=
    fun x h => by
    rw [dA0]; exact (hb2 T1 _ _ e1 x h).symm
  have zB : ∀ x, R2 (T2 + b1) x → dExt w (heckeActionForm (a.op s1) (degreePart₂ k ξ2)) x = heckeActionForm (a.op s2) (heckeActionForm (a.op s1) β) x :=
    fun x h => by
    rw [dB0, heckeActionForm_op_comm a s2 s1 hβ]; exact (hb1 T2 _ _ e2 x h).symm
  obtain ⟨hθ, dθ⟩ := form_smul_add_and_dExt_linear CA hLG (-1 : ℂ) hB0 hA0
  have qθ : HasFormDegree k ((-1 : ℂ) • heckeActionForm (a.op s1) (degreePart₂ k ξ2) + heckeActionForm (a.op s2) (degreePart₂ k ξ1)) := fun x p hp => by
    simp [degree_hecke q1 (a.op s2) x p hp, degree_hecke q2 (a.op s1) x p hp]
  obtain ⟨ε, T4, fε, e3⟩ := K3 _ (max (T1 + b2) (T2 + b1)) hθ qθ fun x h => by
    have u := zA x (hR1.anti _ _ x (le_max_left _ _) h.1)
    have v := zB x (hR2.anti _ _ x (le_max_right _ _) h.2)
    rw [dθ]
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [u, v]
    simp
  obtain ⟨hε, ddε⟩ := form_dExt_and_dExt_dExt CA hLG fε
  obtain ⟨hA, dA⟩ := form_hecke_and_dExt_comm CA hLG hA0 (a.mem s3)
  obtain ⟨hB, dB⟩ := form_hecke_and_dExt_comm CA hLG hB0 (a.mem s3)
  obtain ⟨hP, dP⟩ := form_smul_add_and_dExt_linear CA hLG (-1 : ℂ) hε hA
  obtain ⟨b3, b30, hb3⟩ := hecke_congr_bounded_height (δ := δ) hR1 (a.op s3)
  obtain ⟨b4, b40, hb4⟩ := hecke_congr_bounded_height (δ := δ) hR2 (a.op s3)
  have ζe : heckeActionForm (a.op (s1 * s2 * s3)) β = heckeActionForm (a.op s3) (heckeActionForm (a.op s2) (heckeActionForm (a.op s1) β)) := by
    rw [show s1 * s2 * s3 = s3 * (s2 * s1) by ring, heckeActionForm_op_mul a s3 (s2 * s1) hβ, heckeActionForm_op_mul a s2 s1 hβ]
  have l1 : T1 + b2 + b3 ≤ max (max (T1 + b2 + b3) (T2 + b1 + b4)) T4 := le_max_of_le_left (le_max_left _ _)
  have l2 : T2 + b1 + b4 ≤ max (max (T1 + b2 + b3) (T2 + b1 + b4)) T4 := le_max_of_le_left (le_max_right _ _)
  have l3 : T4 ≤ max (max (T1 + b2 + b3) (T2 + b1 + b4)) T4 := le_max_right _ _
  obtain ⟨η, T', hη, e⟩ := glue CA CU hLG hKf hK hR1 hR2 hP hB (ζ := heckeActionForm (a.op (s1 * s2 * s3)) β)
    (max (max (T1 + b2 + b3) (T2 + b1 + b4)) T4) (fun x h => by
      have := hb3 _ _ _ zA x (hR1.anti _ _ x l1 h)
      rw [dP, ddε, dA, ζe]
      simp [this]) (fun x h => by
      rw [dB, ζe]
      exact hb4 _ _ _ zB x (hR2.anti _ _ x l2 h)) (fun x h h' => by
      have := e3 x ⟨hR1.anti _ _ x l3 h, hR2.anti _ _ x l3 h'⟩
      rw [hecke_smul_add] at this
      simp only [Pi.add_apply, Pi.smul_apply] at this ⊢
      rw [← this]
      module)
  exact ⟨η, T', hη, e⟩

end mv
end ArtinAllFieldsLemmas.MayerVietorisGermsDegree

open AutomorphicCohomology ArtinAllFieldsLemmas.MayerVietorisGermsDegree in
theorem ArtinAllFieldsProofs.P3_11.mayerVietorisAnnihilation_holds : ArtinAllFieldsProofs.P3_11.MayerVietorisAnnihilation := by
  unfold ArtinAllFieldsProofs.P3_11.MayerVietorisAnnihilation
  intro CA CU G A ι κ Gf δ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S w hLG Γ L Kf T _ _ a R1 R2 s1 s2 s3 j hKf hK hR1 hR2 K1 K2 K3
  rcases j with _ | k
  · exact annihilatesInDegree_union_zero a CA hLG hR1 hR2 s1 s2 s3 K1 K2
  · exact annihilatesInDegree_union_succ a CA CU hLG hKf hK hR1 hR2 s1 s2 s3 k K1 K2 (by simpa using K3 k.succ_pos)
