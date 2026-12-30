import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements


namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ActionExtendsWithConjugatorAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    (n = 1 → ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → (∀ z, l (i' z) = 0) →
        om p A B l l' = ∑ j, (l (i (α j)) * l' (i (β j)) - l (i (β j)) * l' (i (α j)))) →
    ∀ W : Subgroup D, W.Normal → IsOpen (W : Set D) → ∀ (g' : ℕ) (a' b' : Fin g' → W),
    SurfSys p W g' a' b' → ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∃ φ : D →* D, Continuous φ ∧ (∀ z, φ (i z) = i (ρ σ z)) ∧
        (∃ s ∈ W, ∀ z, φ (i' z) = s * i' (ρ σ z) * s⁻¹) ∧
        (∀ z, z⁻¹ * φ z ∈ W) ∧ ∀ l l', IsHom p W l → IsHom p W l' →
          om p a' b' (fun z => l (φ z)) (fun z => l' (φ z)) = cyclotomicCharPadicInt₃ p σ * om p a' b' l l'

theorem actionExtendsWithConjugator_of_localVanishing_atEveryPrime (hL : LocalPropertyAtEveryPrime p) : ActionExtendsWithConjugatorAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM D _ _ _ _ _ _ G A B i i' r t c0 hD h1 W hWn hWo g' a' b' hS'
  choose e he hex hρ using hM.2.2
  let N : Subgroup F := W.comap i ⊓ W.comap i'
  have hNn : N.Normal := by
    have : (W.comap i).Normal := Subgroup.Normal.comap hWn i
    have : (W.comap i').Normal := Subgroup.Normal.comap hWn i'
    exact Subgroup.normal_inf_normal _ _
  have hNo : IsOpen (N : Set F) := (hWo.preimage hD.2.2.1).inter (hWo.preimage hD.2.2.2.1)
  obtain ⟨H, hHo, hHH0, hH⟩ := hL H0 F ρ g n α β x hM e he hex N hNn hNo
  refine ⟨H, hHo, hHH0, fun σ hσ => ?_⟩
  obtain ⟨hTN, hTc⟩ := hH σ hσ
  have hc : Continuous (ρ σ) := hM.1.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  obtain ⟨φ, hφ, hφi, ⟨s, hsW, hφi'⟩, hφt, hφW⟩ := phi_ext p hD e he hex W hWn hWo
    (ρ σ).toMonoidHom hc (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) hTN hTc
  have hD' := double_form_comp_eq_mul p hD hM.2.1 h1 e he hex (ρ σ).toMonoidHom (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))
    (fun c => hρ c σ) φ hφ hφi ⟨s, hφi'⟩ hφt
  refine ⟨φ, hφ, hφi, ⟨s, hsW, hφi'⟩, hφW, ?_⟩
  exact phi_down p hD.1 hD.2.1 φ hφ _ hD' W hWo hφW hS'

theorem phi_main_of_atEveryPrime (hL : LocalPropertyAtEveryPrime p) : ActionExtendsToDoubleAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM D _ _ _ _ _ _ G A B i i' r t c0 hD h1 W hWn hWo g' a' b' hS'
  obtain ⟨H, hHo, hHH0, hH⟩ := actionExtendsWithConjugator_of_localVanishing_atEveryPrime p hL H0 F ρ g n α β x hM D G A B i i' r t c0 hD h1 W hWn
    hWo g' a' b' hS'
  refine ⟨H, hHo, hHH0, fun σ hσ => ?_⟩
  obtain ⟨φ, hφ, hφi, -, hφW, hom⟩ := hH σ hσ
  exact ⟨φ, hφ, hφi, hφW, hom⟩

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.ActionOnDouble
