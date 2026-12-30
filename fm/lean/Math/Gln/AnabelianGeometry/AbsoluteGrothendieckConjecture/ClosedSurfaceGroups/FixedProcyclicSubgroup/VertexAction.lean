import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FixedProcyclicSubgroup.VertexConjugates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Assembly.Tripod

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ : H0 →* MulAut F}

theorem ht_chi {z : F} (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hA : AtCusp p ρ z) : OpenActsByCyclotomicOnClass p ρ z := by
  obtain ⟨e, he, he1, h⟩ := hA
  exact ⟨e, he, he1, H0, hH0, le_rfl, fun σ _ => ⟨1, by simp [h σ]⟩⟩

theorem ht_rho_cyc {z : F} (hA : AtCusp p ρ z) (σ : H0) :
    Cyc (ρ σ z) = Cyc z := by
  obtain ⟨e, he, he1, h⟩ := hA
  rw [h σ, ht_cyc_chi p e he, he1]

theorem ht_sub_chi {D : Subgroup F} (e : Multiplicative ℤ_[p] →* D) (he : Continuous e) (σ : padicInertiaSubgroup p) :
    Cyc ((e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ)) : D) : F) = Cyc ((e (Multiplicative.ofAdd 1) : D) : F) :=
  ht_cyc_chi p (D.subtype.comp e) (continuous_subtype_val.comp he) σ

theorem ht_vert (hI : AbsoluteGrothendieck.TruncatedMagnusSeries.HypothesesPassToTwist p) (hGA : GaloisActionOnVertexGroup p) (hL : HomExtendsToOpenSubgroup p) (hSE : SectionKeepingCuspClasses p)
    {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hC : ClosedSurfaceGroupHypotheses p ρ a b) (hW : OnlyWeightsZeroOne p ρ) {z : F}
    (hz : MaxCyc z) (hA : AtCusp p ρ z) (D : Subgroup F) {g' n' : ℕ} (α β : Fin g' → D)
    (y : Fin n' → D) (hD : IsClosed (D : Set F)) (hM : MarkSys p α β y)
    (hcu : ∀ e, ∃ (s : Fin 1) (u : F), Cyc (y e : F) = Cyc (u * (fun _ : Fin 1 => z) s * u⁻¹))
    (hK : OpenKeepsSubgroupUpToConj p ρ D) (hPer : Per D y (Cusp fun _ : Fin 1 => z)) (e0 : Fin n')
    (h0 : Cyc z = Cyc (y e0 : F)) :
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (ρ1 : H1 →* MulAut D),
      (∀ σ (d : D), ((ρ1 σ d : D) : F) = ρ ⟨σ, h σ.2⟩ d) ∧ MarkedGaloisHypotheses p H1 D ρ1 α β y ∧ OnlyWeightsZeroOne p ρ1 ∧
        AtCusp p ρ1 (y e0) := by
  have hP : ProP p F := hC.1.2.2.1
  have hAct : isJointlyContinuousAction p H0 F ρ := hC.1.2.2.2.2.1
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  obtain ⟨H1, h, f, ρ1, hT, hM1, -, hW1⟩ := hGA hL hSE H0 F ρ g a b hC 1 (fun _ => z) D g' n' α β y
    hD hM (fun _ => ⟨hz, ht_chi p hC.1.2.1 hA⟩) hcu hK hPer
  have hfD : ∀ σ : H1, f σ ∈ D := by
    intro σ
    obtain ⟨e, he, he1, hσ⟩ := hM1.2.2 e0
    obtain ⟨t, ht⟩ := hσ σ
    have h1 : f σ * ρ ⟨σ, h σ.2⟩ (y e0) * (f σ)⁻¹ =
        t * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) : D) * (t : F)⁻¹ := by
      rw [← hT.2.2 σ (y e0), ht]
      rfl
    have h2 : Cyc (ρ ⟨σ, h σ.2⟩ (y e0 : F)) = Cyc z :=
      (cyc_map_eq_cyc_map ((ρ ⟨σ, h σ.2⟩ : MulAut F) : F →* F) (continuous_action_mulAut p hAct _) h0.symm).trans
        (ht_rho_cyc p hA _)
    have h3 : Cyc ((e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) : D) : F) = Cyc z := by
      rw [ht_sub_chi p e he, he1, h0]
    have h4 : Cyc (f σ * z * (f σ)⁻¹) = Cyc (t * z * (t : F)⁻¹) := by
      rw [← cyc_conj_eq_cyc_conj (f σ) h2, h1, cyc_conj_eq_cyc_conj (t : F) h3]
    have h5 := ht_norm p hP hC.2.1 hz h4
    rw [h0] at h5
    have h6 := D.mul_mem t.2 (ht_cyc_le hD (y e0).2 h5)
    rwa [mul_inv_cancel_left] at h6
  let c : H1 → D := fun σ => (⟨f σ, hfD σ⟩ : D)⁻¹
  have hcc : Continuous c := (hT.1.subtype_mk hfD).inv
  have hco : ∀ σ τ, c (σ * τ) = c σ * ρ1 σ (c τ) := by
    intro σ τ
    apply Subtype.ext
    have h7 := hT.2.2 σ ⟨f τ, hfD τ⟩
    simp only [c, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv, h7, hT.2.1 σ τ]
    group
  obtain ⟨ρ', hρ'⟩ := ht_tw p ρ1 c hco
  have hr : ∀ σ (d : D), ((ρ' σ d : D) : F) = ρ ⟨σ, h σ.2⟩ d := by
    intro σ d
    rw [hρ']
    simp only [c, Subgroup.coe_mul, InvMemClass.coe_inv, inv_inv, hT.2.2 σ d]
    group
  obtain ⟨hM2, -, hW2⟩ := hI H1 D ρ1 g' n' α β y hM1 c ρ' hcc hco hρ'
  refine ⟨H1, h, ρ', hr, hM2, hW2 (hW1 hW), atCusp_res p ρ hAct z hA D (y e0) ?_ h ρ' hr⟩
  rw [← h0]
  exact (inf_eq_left.2 (h0 ▸ ht_cyc_le hD (y e0).2)).symm

theorem ht_side (hI : AbsoluteGrothendieck.TruncatedMagnusSeries.HypothesesPassToTwist p) (hGA : GaloisActionOnVertexGroup p) (hL : HomExtendsToOpenSubgroup p) (hSE : SectionKeepingCuspClasses p)
    {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hC : ClosedSurfaceGroupHypotheses p ρ a b) (hW : OnlyWeightsZeroOne p ρ) {z : F}
    (hz : MaxCyc z) (hA : AtCusp p ρ z) (D : Subgroup F) {g' n' : ℕ} (α β : Fin g' → D)
    (y : Fin n' → D) (hD : IsClosed (D : Set F)) (hM : MarkSys p α β y)
    (hcu : ∀ e, ∃ (s : Fin 1) (u : F), Cyc (y e : F) = Cyc (u * (fun _ : Fin 1 => z) s * u⁻¹))
    (hK : OpenKeepsSubgroupUpToConj p ρ D) (hPer : Per D y (Cusp fun _ : Fin 1 => z)) (γ : F) (e0 : Fin n')
    (h0 : Cyc z = Cyc (γ * y e0 * γ⁻¹)) :
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (ρ1 : H1 →* MulAut (conjMapSubgroup γ D)),
      (∀ σ (d : conjMapSubgroup γ D), ((ρ1 σ d : conjMapSubgroup γ D) : F) = ρ ⟨σ, h σ.2⟩ d) ∧
      MarkedGaloisHypotheses p H1 (conjMapSubgroup γ D) ρ1 (fun j => ht_cm γ D (α j)) (fun j => ht_cm γ D (β j))
        (fun c => ht_cm γ D (y c)) ∧ OnlyWeightsZeroOne p ρ1 ∧ AtCusp p ρ1 (ht_cm γ D (y e0)) :=
  ht_vert p hI hGA hL hSE hC hW hz hA (conjMapSubgroup γ D) _ _ _ (markSys_conjMapSubgroup p γ D hD hM).1
    (markSys_conjMapSubgroup p γ D hD hM).2 (cyc_conj_eq_cyc_conj_cusp _ γ D y hcu) (stable_conjMapSubgroup p γ D hK)
    (peripheral_conjMapSubgroup _ γ D y hPer) e0 h0
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.FixedProcyclicSubgroup
