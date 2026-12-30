import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom EventuallyMatrixRelation isBasePointData)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E]
def HasWeightsZeroOneOn₂ (S : Set E) (a : E → padicAbsGaloisGroup p) (κ : E → Q → Q) : Prop := ∀ (O : OpenSubgroup Q) (f : O →* Multiplicative ℂ_[p]), Continuous f → (fun u => (f u).toAdd) ∈ Submodule.span ℂ_[p]
  {ψ : O → ℂ_[p] | Continuous ψ ∧ (∀ u v, ψ (u * v) = ψ u + ψ v) ∧ ∃ m : ℕ, m ≤ 1 ∧ ∀ᶠ e in nhds (1 : E), e ∈ S → ∀ u v : O, (v : Q) = κ e u → ψ v = zC p (padicCyclotomicChar (a e)) ^ m * a e • ψ u}
structure FramedGroupData {n : ℕ} (u : Fin (n + 1) → Multiplicative ℤ_[p] →* Q) (κ : E →* MulAut Q) (χ : E →* ℤ_[p]ˣ) where
  (Q' E' : Type)
  [q1 : Group Q'] [q2 : TopologicalSpace Q'] [q3 : IsTopologicalGroup Q'] [q4 : CompactSpace Q'] [q5 : T2Space Q'] [q6 : TotallyDisconnectedSpace Q']
  [e1 : Group E'] [e2 : TopologicalSpace E'] [e3 : IsTopologicalGroup E'] [e4 : CompactSpace E']
  z : Fin n ⊕ Fin n → Q'
  f : Q →* Q'
  μ : E' →* E
  κ' : E' →* MulAut Q'
  τ : E' → Fin n → Q
  pro : ProP p Q'
  fr : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : Fin n ⊕ Fin n → P, ∃! t : Q' →* P, IsLocallyConstant t ∧ t ∘ z = α
  con : Continuous f ∧ Continuous μ ∧ Continuous fun x : E' × Q' => κ' x.1 x.2
  ret : ∃ g : Q' →* Q, Continuous g ∧ ∀ y, g (f y) = y
  gen : ∀ c, f (u c.succ (.ofAdd 1)) = z (.inl c)
  act : ∀ a, (∀ y, f (κ (μ a) y) = κ' a (f y)) ∧ (∀ s, κ (μ a) (u 0 (.ofAdd s)) = u 0 (.ofAdd (χ (μ a) * s))) ∧ ∀ c, κ' a (z (.inr c)) = f (τ a c) * z (.inr c) ∧
    ∀ s, κ (μ a) (u c.succ (.ofAdd s)) = τ a c * u c.succ (.ofAdd (χ (μ a) * s)) * (τ a c)⁻¹
  sur : ∀ e (t : Fin n → Q), κ e (u 0 (.ofAdd 1)) = u 0 (.ofAdd (χ e)) → (∀ c, κ e (u c.succ (.ofAdd 1)) = t c * u c.succ (.ofAdd (χ e)) * (t c)⁻¹) → ∃ a, μ a = e ∧ τ a = t
  ext : ∀ a b, κ (μ a) = κ (μ b) → τ a = τ b → κ' a = κ' b
  cen : ∀ a q, κ (μ a) = MulAut.conj q → χ (μ a) = 1 ∧ ∀ b, χ (μ b) = 1 → Commute (κ' a) (κ' b)
  opn : IsOpen (C.trivialModPSubgroup p κ' : Set E')
  pow : ∀ a, χ (μ a) = 1 → a ^ p ∈ C.trivialModPSubgroup p κ' ∧ ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ c, l (τ (a ^ p) c) = l (τ a c) ^ p
attribute [instance] FramedGroupData.q1 FramedGroupData.q2 FramedGroupData.q3 FramedGroupData.q4 FramedGroupData.q5 FramedGroupData.q6 FramedGroupData.e1 FramedGroupData.e2 FramedGroupData.e3 FramedGroupData.e4
end
def GenusZeroFramedGroupExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (Q E : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (n : ℕ) (u : Fin (n + 1) → Multiplicative ℤ_[p] →* Q) (κ : E →* MulAut Q) (χ : E →* ℤ_[p]ˣ),
  ProPGrothendieck.IsProPPuncturedSphereGroup p (u · (.ofAdd 1)) → ProP p Q → (∀ c, Continuous (u c)) → (Continuous fun x : E × Q => κ x.1 x.2) → Continuous χ → Nonempty (FramedGroupData u κ χ)
def WeightsFromOperators : Prop := ForAllFibreMaps fun p _ X _ => ∀ (E : Type) [Group E] [TopologicalSpace E] (pr : E →* X.E) (S : Set E) (a : E → padicAbsGaloisGroup p) (Θ : Fam p X.E), Continuous pr →
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] ρ φ O, TransformsBy₂ ρ φ → IsHomomorphismBasis O φ → Θ ι ρ * Θ ι ρ = -Θ ι ρ) →
  (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ : X.E →* Matrix n n ℚ_[p]), IsVirtuallyOuterRep ρ → ∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ n ρ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
    EventuallyMatrixRelation S a (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i) → HasWeightsZeroOneOn₂ S a fun e => X.κ (pr e)
def GenusZeroFibreAtPoint : Prop := ∀ (p : ℕ) [Fact p.Prime] (Γ Q E : Type) [Group Γ] [TopologicalSpace Γ] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] r (B : Subgroup Γ) In (g n : ℕ) (α β : Fin g → Q) (x : Fin n → Q) (j : Q →* E) (π : E →* Γ) (κ : E →* MulAut Q),
  p ≠ 2 → ProP p Q → CuspedSurfaceGroupWeights.MarkSys p α β x → (∀ z : Q, (∀ y, z * y = y * z) → z = 1) → isBasePointData r B In → Continuous j → Continuous π → Function.Surjective π → (Continuous fun x : E × Q => κ x.1 x.2) →
  (∀ q, π (j q) = 1 ∧ κ (j q) = MulAut.conj q) → (∀ e, In (π e) → ∃ q, κ e = MulAut.conj q) → (∀ e, MarkedLine.PreservesMarks p x (κ e) (padicCyclotomicChar (r (π e)) : ℤ_[p]ˣ)) → HasWeightsZeroOneOn₂ (π ⁻¹' B) (r ∘ π) (κ ·) →
  ∃ (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : IsTopologicalGroup E') (_ : CompactSpace E') (_ : T2Space E') (_ : TotallyDisconnectedSpace E')
    (π' : E' →* k.fixingSubgroup) (ε : Q ≃* π'.ker) (m : B.comap π →* E'), FiniteDimensional ℚ_[p] k ∧ Continuous ε ∧ Continuous ε.symm ∧ Continuous m ∧ Function.Surjective m ∧
    (∀ e, (π' (m e)).1 = r (π e) ∧ ∀ q, ε (κ e q) = MulAut.conjNormal (m e) (ε q)) ∧ MarkedGraphOfGroups.Hyp p π' (ε ∘ α) (ε ∘ β) (ε ∘ x) ∧
    (ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π' (ε ∘ x) → CrossedProductExtension.IsCurveE p (π'.ker.subtype.comp ε.toMonoidHom) π' x g)
end ProPGrothendieck.SurfaceGroupOuterActions.K
