import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
def IsFreeProPOn₃ {r : ℕ} (a : Fin r → Q) : Prop := 2 ≤ r ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α : Fin r → P,
  ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ a = α
def ActsOnExteriorPowerBy (O : Subgroup Q) (n : ℕ) (c : Q → Q) (u : ℤ_[p]) : Prop := ∃ h : ∀ x ∈ O, c x ∈ O,
  ∀ (l : Fin n → O →* Multiplicative ℤ_[p]) (x : Fin n → O), (∀ i, Continuous (l i)) →
    (Matrix.of fun i k => (l i ⟨c (x k), h _ (x k).2⟩).toAdd).det = u * (Matrix.of fun i k => (l i (x k)).toAdd).det
variable {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} [Group E] (r : ℕ) (j : Q →* E) (φ : (Ω ≃ₐ[L] Ω) →* E)
def HasTopPowerWeightAboveRank (I : (Ω ≃ₐ[L] Ω) → Prop) : Prop := ∀ N : OpenSubgroup Q, ∃ (O : Subgroup Q) (w : ℕ) (U : OpenSubgroup (Ω ≃ₐ[L] Ω)),
  O ≤ N ∧ IsOpen (O : Set Q) ∧ (O.map j).Normal ∧ O.index * (r - 1) + 1 < 2 * w ∧ ∀ s ∈ U, I s → ∀ c : Q → Q,
    (∀ x, j (c x) = φ s * j x * (φ s)⁻¹) → ActsOnExteriorPowerBy p O (O.index * (r - 1) + 1) c ((cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ) ^ w)
def Ce : Prop := ∃! M : IntermediateField K Ω, M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ (D : Set (ValuationSubring M)) (i : (Ω ≃ₐ[M] Ω) →* E),
  D.Finite ∧ Function.Surjective i ∧ j.range.comap i = Ge M ∧ i.ker = (MaxProPUnramifiedKernel M D p).map (Ge M).subtype ∧
    ∀ (s : Ω ≃ₐ[L] Ω) (t : Ω ≃ₐ[M] Ω), (∀ x, t x = s x) → i t = φ s
def IsInducedByPadicInertia₂ (ι : algebraicClosure K Ω →+* PadicAlgCl p) (s : Ω ≃ₐ[L] Ω) : Prop := ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
  (∀ z, ‖z‖ ≤ 1 → ‖σ z - z‖ < 1) ∧ ∀ x y : algebraicClosure K Ω, (y : Ω) = s x → ι y = σ (ι x)
end
def ForallFreeProPExtension (T : ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [Group Q] [TopologicalSpace Q]
    [Group E], ℕ → (Q →* E) → ((Ω ≃ₐ[L] Ω) →* E) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω Q E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (r : ℕ) (a : Fin r → Q) (j : Q →* E) (φ : (Ω ≃ₐ[L] Ω) →* E),
    p ≠ 2 → Cv L C → IsFreeProPOn₃ p a → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → Continuous j → Function.Injective j → j.range.Normal →
    Continuous φ → j.range ⊔ φ.range = ⊤ → j.range.comap φ = Ge L → IsOpen (φ.range : Set E) → (∀ s ∈ MaxProPUnramifiedKernel L C p, φ s.1 = 1) →
    T p K Ω Q E L r j φ
def PadicSubfieldFreeCriterion : Prop := ForallFreeProPExtension fun p _ _ _ _ _ _ _ _ _ _ _ _ r j φ => ∀ ι, Lc p ι → (Ce p j φ ↔ HasTopPowerWeightAboveRank p r j φ (IsInducedByPadicInertia₂ p ι))
def SubPadicFreeCriterion : Prop := ForallFreeProPExtension fun p _ K _ _ _ _ _ _ _ _ _ _ r j φ => IsSubPadic p K → HasTopPowerWeightAboveRank p r j φ (fun _ => True) → Ce p j φ
end ProPGrothendieck
