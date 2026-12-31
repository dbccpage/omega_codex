import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ConverseDefs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open IntermediateField
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
section
variable (p : ℕ) [Fact p.Prime] {Q E K Ω : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [Field K] [Field Ω] [Algebra K Ω]
def MemCodimOneInertia (K : Type) [Field K] [Algebra K Ω] (A : Set Ω) (s : Ω → Ω) : Prop := ∃ (V : ValuationSubring Ω) (t : Finset Ω), A ⊆ V ∧ ↑t ⊆ (Algebra.adjoin K A : Set Ω) ∧ (adjoin K (t : Set Ω) : Set Ω) ⊆ V ∧
  Algebra.trdeg (adjoin K (t : Set Ω)) Ω ≤ 1 ∧ ∀ y ∈ V, V.valuation (s y - y) < 1
variable {F : IntermediateField K Ω} (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) (𝓘 : Set (Set Q))
def Mw : Prop := (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) ∧ ∃ (g : ℕ) (a b : Fin g → Q), IsProPSurfaceGroup p a b ∧ SurfaceActionLimitTower.ActsCyclotomicallyOnSecondHomology p j π a b ∧ SurfaceActionLimitTower.HasOpenSymplecticImage₃ p j π a b ∧ 𝓘 = {{1}} ∨ ∃ (n : ℕ) (x : Fin (n + 1) → Q), MarkSys p a b x ∧
  (∀ e c, ∃ q w, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (x c) (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) w ∧ e * j (x c) * e⁻¹ = j (q * w * q⁻¹)) ∧ MovesEnough p a b x {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} ∧ 𝓘 = In x
def IsCurveGroupUnramifiedInCodimOne [TopologicalSpace E] (N : Subgroup E) : Prop := ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra F Ω') (_ : Algebra K Ω') (_ : IsScalarTower K F Ω') (_ : IsAlgClosed Ω') (M : IntermediateField F Ω') (C : _) (θ : Ω →ₐ[F] Ω')
  (h : Ge M →* Q) (i : (Ω' ≃ₐ[M] Ω') →* E) (A : Finset Ω'), SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓘 M C h ∧ Continuous i ∧ Function.Surjective i ∧ (∀ s, j (h s) = i s.1) ∧ (∀ s y, θ (π (i s) y) = s (θ y)) ∧
    M.restrictScalars K = adjoin K A ∧ ∀ s : Ω' ≃ₐ[M] Ω', MemCodimOneInertia K A s → i s ∈ N
end
def AV (T : ℕ → Cardinal → (_ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω))
  (N : Subgroup E) 𝓘, p ≠ 2 → IsSubPadic p K → F = adjoin K A → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range → N.Normal → N ⊓ j.range = ⊥ →
    (∀ s : Ω ≃ₐ[F] Ω, MemCodimOneInertia K A s → s ∈ N.map π) → T p (Algebra.trdeg K F) (Mw p j π 𝓘) (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π) (IsCurveGroupUnramifiedInCodimOne p j π 𝓘 N)
def UnramifiedCodimOneSuffices : Prop := AV fun _ _ s c _ => s → c
def TotalSpaceUnramifiedInCodimOne : Prop := AV fun _ _ _ c t => c → t
def TowerSingleStep : Prop := AV fun _ _ s c t => s ∨ c → t
def ExistsInertiaMarkedExample : Prop := ∀ q d : ℕ, q.Prime → q ≠ 2 → 1 ≤ d → ¬ AV fun p t s _ _ => p = q → t = d → ¬ s
def TwoPencils : Prop := ∀ (k Ω I : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (t : Option (Option I) → Ω) (b : Ω) (σ : Ω ≃ₐ[k] Ω), IsTranscendenceBasis k (fun o : Option _ => o.elim b t) →
  (∀ z, IsAlgebraic k z → σ z = z) → (∀ i, σ (t i) = t i) → ∃ τ : Ω ≃ₐ[k] Ω, (∀ z, IsAlgebraic k⟮b, t none - b * t (some none)⟯ z → τ z = z) ∧ ∀ z, IsAlgebraic (adjoin k (Set.range t)) z → τ z = σ z
def GenericLineStatement : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (A : Finset Ω) [Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω], Algebra.Transcendental K Ω →
  ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : Algebra K Ω') (_ : IsScalarTower K Ω Ω') (_ : IsAlgClosed Ω') (b c : Finset Ω'), IsTranscendenceBasis Ω ((↑) : b → Ω') ∧ b ⊆ c ∧
    ↑c ⊆ (adjoin K (algebraMap Ω Ω' '' A ∪ b) : Set Ω') ∧ Algebra.trdeg (adjoin K (c : Set Ω')) Ω' = 1 ∧
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ z, z ∈ A ∨ IsAlgebraic K z → σ z = z) → ∃ τ : Ω' ≃ₐ[K] Ω', (∀ z, IsAlgebraic (adjoin K (c : Set Ω')) z → τ z = z) ∧ ∀ z, τ (algebraMap _ _ z) = algebraMap _ _ (σ z)) ∧
    ∀ (m : Ideal (integralClosure (Algebra.adjoin (adjoin K (c : Set Ω')) (algebraMap Ω Ω' '' A)) Ω')) (σ : Ω → Ω) (τ : Ω' ≃ₐ[adjoin (adjoin K (c : Set Ω')) (algebraMap Ω Ω' '' A)] Ω'), m.IsMaximal →
      (∀ y z : integralClosure (Algebra.adjoin (adjoin K (c : Set Ω')) (algebraMap Ω Ω' '' A)) Ω', z.1 = τ y.1 → z - y ∈ m) → (∀ z, τ (algebraMap _ _ z) = algebraMap _ _ (σ z)) → MemCodimOneInertia K A σ
def PurelyTranscendentalDescent : Prop := ∀ (p : ℕ) [Fact p.Prime] (F Ω F' Ω' Q E E' : Type) [Field F] [Field Ω] [Field F'] [Field Ω'] [Algebra F Ω] [Algebra F' Ω'] [IsAlgClosure F Ω] [IsAlgClosure F' Ω'] [Algebra Ω Ω'] (b : Finset Ω')
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [Group E'] [TopologicalSpace E']
  [IsTopologicalGroup E'] [CompactSpace E'] [T2Space E'] (j : Q →* E') (π : E →* (Ω ≃ₐ[F] Ω)) (π' : E' →* (Ω' ≃ₐ[F'] Ω')) (f : E' →* E) 𝓘, p ≠ 2 → IsSubPadic p F → IsTranscendenceBasis Ω ((↑) : b → Ω') →
  (algebraMap F' Ω').fieldRange = Subfield.closure (Set.range (algebraMap Ω Ω' ∘ algebraMap F Ω) ∪ b) → Continuous j → Function.Injective (f.comp j) → Continuous π → Continuous π' → Continuous f →
  Function.Surjective π' → π.ker = (f.comp j).range → π'.ker = j.range → (∀ e z, π' e (algebraMap _ _ z) = algebraMap _ _ (π (f e) z)) → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π' → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 (f.comp j) π
def OfV : Prop := (TwoPencils → GenericLineStatement) ∧ (ClosedFibresAreCurves → PurelyTranscendentalDescent) ∧ (GenericLineStatement → PurelyTranscendentalDescent → AllTypesOverSubPadicField → UnramifiedCodimOneSuffices) ∧ (GoodReductionMoreBranchPoints → TotalSpaceUnramifiedInCodimOne) ∧ (UnramifiedCodimOneSuffices → TotalSpaceUnramifiedInCodimOne → TowerSingleStep)
end ProPGrothendieck.MarkedSurfaceGroups
