import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LeadingTermStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData isFrameBelow)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
def Kx {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (x : Q) : Subgroup Q := (Subgroup.normalClosure {x}).topologicalClosure
def HasWeightsZeroOneAlong (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (κ : E → Q → Q) (r : E → padicAbsGaloisGroup p) (S : Set E) : Prop :=
  ∀ (O : OpenSubgroup Q) (f : O →* Multiplicative ℂ_[p]), Continuous f → (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p] {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m : ℕ, m ≤ 1 ∧
    ∀ᶠ e in nhds (1 : E), e ∈ S → ∀ u v : O, (v : Q) = κ e u → ψ v = zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ m * r e • ψ u}
def A2 (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (g : ℕ), (_ _ : Fin g → Q) → (Multiplicative ℤ_[p] →* Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (g : ℕ) (a b : Fin g → Q) (u : Multiplicative ℤ_[p] →* Q),
    p ≠ 2 → ProP p Q → SurfaceActionLimitTower.F1 p a b → Continuous u → u (.ofAdd 1) = rel a b → T p Q g a b u
def LoopAndCapProperties : Prop := A2 fun p _ Q _ _ _ _ a b u => CuspedSurfaceGroupWeights.MarkSys p a b (fun _ : Fin 1 => (rel a b)⁻¹) ∧ u.range = Cyc (rel a b) ∧ (∀ d, d * rel a b * d⁻¹ ∈ u.range → d ∈ u.range) ∧
  (∀ (κ : Q →* Q) q c, Continuous κ → κ (rel a b) = q * u (.ofAdd c) * q⁻¹ → (∀ s, κ (u (.ofAdd s)) = q * u (.ofAdd (c * s)) * q⁻¹) ∧
    ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (κ ∘ a) (κ ∘ b) l m = c * om p a b l m) ∧
  ∃ (R : Type) (_ : Group R) (_ : TopologicalSpace R) (_ : IsTopologicalGroup R) (_ : CompactSpace R) (_ : T2Space R) (_ : TotallyDisconnectedSpace R) (q : Q →* R),
    Continuous q ∧ Function.Surjective q ∧ q.ker = Kx (rel a b) ∧ (∀ U : OpenSubgroup R, ∃ e, U.toSubgroup.index = p ^ e) ∧ IsProPSurfaceGroup p (q ∘ a) (q ∘ b) ∧
    (∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∃ l' : R →* Multiplicative ℤ_[p], Continuous l' ∧ l'.comp q = l) ∧
    ∀ (E : Type) [Group E] [TopologicalSpace E] (κ : E →* MulAut Q), (Continuous fun z : E × Q => κ z.1 z.2) → (∀ e, κ e (rel a b) ∈ q.ker) →
      ∃ κ' : E →* MulAut R, (Continuous fun z : E × R => κ' z.1 z.2) ∧ ∀ e y, q (κ e y) = κ' e (q y)
def WeightsFromThreeFrames : Prop := ForAllOnePunctureFrames fun p _ X M => ∀ (Γ E E₁ : Type) [Group Γ] [TopologicalSpace Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group E₁] [TopologicalSpace E₁] [IsTopologicalGroup E₁]
  [CompactSpace E₁] r (B : Subgroup Γ) In (ι : E₁ →* E) (π : E →* Γ) (s₁ : E₁ →* X.E) (s₂ : E →* M.B.E) (s₃ : E →* M.C.E) r₁ r₂ r₃, IsLowerFrame r B In s₁ (π.comp ι) r₁ → IsLowerFrame r B In s₂ π r₂ → isFrameBelow r B In s₃ π r₃ →
  M.φ.comp s₁ = s₂.comp ι → M.ψ.comp s₁ = s₃.comp ι → HasWeightsZeroOneAlong p (fun e => M.B.κ (s₂ e)) (r ∘ π) (π ⁻¹' B)
def PuncturedWeightsAtPoint : Prop := A2 fun p _ Q _ _ _ g a b u => ∀ (Γ E : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  r (B : Subgroup Γ) In (j : Q →* E) (π : E →* Γ) (κ : E →* MulAut Q) (N : ℕ), isBasePointData r B In → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
  (∀ e q, j (κ e q) = e * j q * e⁻¹) → (∀ e, In (π e) → ∃ q, κ e = MulAut.conj q) → (∀ e, ∃ q, κ e (rel a b) = q * u (.ofAdd (padicCyclotomicChar (r (π e)) : ℤ_[p]ˣ)) * q⁻¹) →
  (∀ v w : Fin g → Q, (∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p v w l m = om p a b l m) →
    (∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (v i / a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (w i / b i)).toAdd) →
    ∃ e, r (π e) = 1 ∧ ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (κ e (a i)) = l (v i) ∧ l (κ e (b i)) = l (w i)) → HasWeightsZeroOneAlong p (fun e => κ e) (r ∘ π) (π ⁻¹' B)
def A3 (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E],
    (Q →* E) → (E →* (Ω ≃ₐ[F] Ω)) → ValuationSubring Ω → (Q → Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (F : IntermediateField K Ω) D
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) V, p ≠ 2 → ProPGrothendieck.Cv F D → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → Continuous π → Function.Surjective π → π.ker = j.range →
    (∀ U, SurfaceActionLimitTower.LiesOverPointOutsideDivisor D U → ∀ s : Ω ≃ₐ[F] Ω, (∀ y ∈ U, U.valuation (s y - y) < 1) → ∃ e, π e = s ∧ ∀ q, e * j q = j q * e) → SurfaceActionLimitTower.LiesOverPointOutsideDivisor D V →
    T p K Ω Q E F j π V fun x => ∀ U : OpenSubgroup E, ∃ e ∈ U, (∀ y, π e y ∈ V ↔ y ∈ V) ∧ ∀ q, e * j x * e⁻¹ ∉ (Cyc (q * x * q⁻¹)).map j
def CompleteFibreNoFiniteOrbit : Prop := A3 fun p _ _ _ Q _ _ _ _ _ _ _ _ _ _ j π V n => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b → SurfaceActionLimitTower.FibreIsCompleteCurve p j π V → ∀ x ≠ 1, n x
def CappedClassesNoFiniteOrbit : Prop := A3 fun p _ _ Ω Q _ _ _ _ _ _ _ _ _ _ j π _ n => ∀ g (a b : Fin g → Q) (u : Multiplicative ℤ_[p] →* Q), SurfaceActionLimitTower.F1 p a b → Continuous u → u (.ofAdd 1) = rel a b →
  (∀ e, ∃ q, e * j (rel a b) * e⁻¹ = j (q * u (.ofAdd (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹)) → SurfaceActionLimitTower.HasOpenSymplecticImage p j π a b → ∀ x ∉ Kx (rel a b), n x
def A4 (T : ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] (g n : ℕ), (_ _ : Fin g → Q) → (Fin n → Q) → (Q →* E) → (E →* padicAbsGaloisGroup p) → (E →* MulAut Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    (g n : ℕ) (α β : Fin g → Q) (x : Fin n → Q) (j : Q →* E) (r : E →* padicAbsGaloisGroup p) (κ : E →* MulAut Q), p ≠ 2 → ProP p Q → CuspedSurfaceGroupWeights.MarkSys p α β x → Continuous j → Function.Injective j → Continuous r →
    IsOpen (r.range : Set (padicAbsGaloisGroup p)) → (∀ e q, j (κ e q) = e * j q * e⁻¹ ∧ r (j q) = 1) → (∀ e, r e = 1 → ∃ q, κ e = MulAut.conj q) →
    (∀ c, ∃ u : Multiplicative ℤ_[p] →* Q, Continuous u ∧ u (.ofAdd 1) = x c ∧ ∀ e, ∃ q, κ e (x c) = q * u (.ofAdd (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) * q⁻¹) → HasWeightsZeroOneAlong p (fun e => κ e) r Set.univ → T p Q E g n α β x j r κ
def CentralInertiaQuotient : Prop := A4 fun p _ Q E _ _ _ _ _ _ _ α β x j r _ => ∃ (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E')
  (_ : TotallyDisconnectedSpace E') (π : E' →* k.fixingSubgroup) (φ : Q ≃* π.ker) (m : E →* E'), FiniteDimensional ℚ_[p] k ∧ Continuous φ ∧ Continuous φ.symm ∧ Continuous m ∧ Function.Surjective m ∧
    (∀ e, (π (m e)).1 = r e) ∧ (∀ q, (φ q : E') = m (j q)) ∧ MarkedGraphOfGroups.Hyp p π (φ ∘ α) (φ ∘ β) (φ ∘ x)
def FibreTransport₂ : Prop := ∀ (p : ℕ) (P : Set ℕ) (Q Q' k κ k' κ' : Type) [Group Q] [TopologicalSpace Q] [Group Q'] [TopologicalSpace Q'] [Field k] [Field κ] [Algebra k κ] [Field k'] [Field κ'] [Algebra k' κ']
  (φ : Q ≃* Q') (f : k ≃+* k') (ι : κ ≃+* κ') 𝓘 (R : (κ ≃ₐ[k] κ) → (Q → Q) → Prop) (R' : (κ' ≃ₐ[k'] κ') → (Q' → Q') → Prop), Continuous φ → (∀ a, ι (algebraMap k κ a) = algebraMap k' κ' (f a)) →
  (∀ σ σ' c, (∀ y, ι (σ y) = σ' (ι y)) → R' σ' c → R σ (φ.symm ∘ c ∘ φ)) → SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 R → SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P ((φ '' ·) '' 𝓘) R'
def OneLegFibreIsCurve : Prop := A4 fun p _ _ E _ _ _ _ _ g n _ _ x _ r κ => 2 ≤ g → n = 1 → (∀ c, ∀ y ∉ Kx (x c), ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, κ e y ∉ Cyc (q * y * q⁻¹)) →
  ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] k ∧ k.fixingSubgroup = r.range ∧
    SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (insert {1} {S | ∃ c q, S = Cyc (q * x c * q⁻¹)}) fun (σ : PadicAlgCl p ≃ₐ[k] PadicAlgCl p) c => ∃ e, ⇑σ = r e ∧ c = κ e
def OfF : Prop := (LayerCohomologyBasis → SectionOperators → WW → WeightsFromThreeFrames) ∧ (LoopAndCapProperties → WeightsFromThreeFrames → PuncturedWeightsAtPoint) ∧ (BasePointsGroupTheoretic → CompleteFibreNoFiniteOrbit) ∧ (LoopAndCapProperties → CompleteFibreNoFiniteOrbit → SurfaceActionLimitTower.OpenImageCriterion → CurveFamilyReduction.FamilyHasCurveFibres → CappedClassesNoFiniteOrbit) ∧ (CentralInertiaQuotient → FibreTransport₂ → EdgeSurvivesCapping → LocalCurveComparison → OneLegFibreIsCurve) ∧ (BasePointsGroupTheoretic → LoopAndCapProperties → PuncturedWeightsAtPoint → CappedClassesNoFiniteOrbit → FibreTransport₂ → OneLegFibreIsCurve → SurfaceActionLimitTower.HyperbolicOneFibreCriterion → SurfaceActionLimitTower.OnePunctureOpenImageCriterion)
end ProPGrothendieck.SurfaceGroupOuterActions.K
