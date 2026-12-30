import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AdmissibleField.UnramifiedLineDominance
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open AutomorphicRepresentationsGL.Lc (Emb)
open SymplecticTransfer hiding IndS dualP
open LocalHarmonicAnalysis.SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open LocalHarmonicAnalysis.WhittakerTypeLFactors (IsRealExponent SatisfiesTemperedBound)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm ClassSubquotientOfProduct IsQuotientOfProduct₂ ClassEmbedsInProduct)
open LocalHarmonicAnalysis.GeometricLemma (nx IsSegmentClassOf dl)
open WeilDeligneTheory (Pt)
open BaseChangeAndInduction (ch nu cc)
section
variable {x : Pt}
def IsUnramifiedCharacterClass (a : Cl x) : Prop := ∃ z, a = ch (nu x z)
def unramifiedSegments (M : Multiset (Cl x × ℕ)) : Multiset (Cl x × ℕ) := M.filter fun q => IsUnramifiedCharacterClass q.1
def RamifiedProductsRamified (T₀ : Multiset (Cl x)) : Prop := ∀ T ≤ T₀.filter (¬ IsUnramifiedCharacterClass ·), T ≠ 0 →
  ∃ u : x.Kˣ, ‖(u : x.K)‖ = 1 ∧ (T.map fun a => cc a u).prod ≠ 1
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def dgU (μ : ι → ℤ) (u : x.Kˣ) : GLv ι x.v :=
  ⟨diagonal fun a => ((u ^ μ a : x.Kˣ) : x.K), diagonal fun a => ((u ^ (-μ a) : x.Kˣ) : x.K),
    by simp [mul_inv_cancel₀ (zpow_ne_zero _ u.ne_zero)], by simp [inv_mul_cancel₀ (zpow_ne_zero _ u.ne_zero)]⟩
def XEu (ρ : Rp (GLv ι x.v)) (μ : ι → ℤ) (y : ℝ) : Prop := ∃ (z : ℂ) (l : ρ.Y →ₗ[ℂ] ℂ), l ≠ 0 ∧
  (∀ n ∈ unipotentRadicalGL μ _, ∀ w, l (ρ.π n w) = l w) ∧ (∀ w, l (ρ.π (LocalHarmonicAnalysis.Jac.tG x.v μ) w) = z * l w) ∧
  (∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → ∀ w, l (ρ.π (dgU μ u) w) = l w) ∧ ‖z‖ = qv x.v ^ (-(S μ μ / 2 + y))
def Nil (ρ : Rp (GLv ι x.v)) (μ : ι → ℤ) (u : x.Kˣ) (ζ : ℂ) : Prop :=
  ∃ N : ℕ, ∀ w, ((ρ.π (dgU μ u) - ζ • 1) ^ N) w ∈ SymplecticTransfer.LB.cv ρ.π (unipotentRadicalGL μ _)
end
def DualOfSubquotient : Prop := ∀ (x : Pt) (φ : Cl x) (L : List (Cl x)), ClassSubquotientOfProduct φ L → ClassSubquotientOfProduct (dl φ) (L.map dl)
def UnramifiedSegmentsMoveToFront : Prop := ∀ (x : Pt) (l : List (Cl x × ℕ)) (J : Cl x) (θ : ℝ), (∀ q ∈ l, Cu q.1 ∧ dm q.1 = 1) →
  l.Pairwise (fun a b => nx b.1 ≤ nx a.1) → IsQuotientOfProduct₂ J (l.map AutomorphicTensorProduct.qs) →
  IsQuotientOfProduct₂ J ((l.filter (fun q => IsUnramifiedCharacterClass q.1 ∧ θ < nx q.1) ++ l.filter fun q => ¬ (IsUnramifiedCharacterClass q.1 ∧ θ < nx q.1)).map AutomorphicTensorProduct.qs)
def UpU : Prop := ∀ (x : Pt) (n c : ℕ) (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (ρ : Rp (GLv (Fin n) x.v)) (e : Fin β.r → ℝ)
  (P : Fin β.r → Prop), ρ.Good → (∀ i, (π i).Good) → Emb (ParabolicInducedSpace β π 0) ρ → (∀ i, LocalHarmonicAnalysis.SquareIntegrableExponents.HasCentralExponent (π i) (Fintype.card (β.B i) * e i)) →
  (∀ a : Fin n, P (β.blk a) ↔ a.val < c) → (∀ i j, P i → ¬ P j → i < j) →
  (∀ i, P i → ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → (π i).π (dgU (fun _ => 1) u) = 1) →
  XEu ρ (om n c) (∑ a, (om n c a : ℝ) * e (β.blk a))
def GeometricLemmaWithUnits : Prop := ∀ (x : Pt) (n : ℕ) (β : Blocks n) (σ : ∀ i, Rp (GLv (β.B i) x.v)) (ρ : Rp (GLv (Fin n) x.v)) (μ : Fin n → ℤ) (y : ℝ),
  (∀ i, (σ i).Good) → AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace β σ 0) ρ → XEu ρ μ y → ∃ (s : Equiv.Perm (Fin n)) (w : Fin β.r → ℝ),
    (∀ i, IsRealExponent (σ i) (fun a => μ (s a.1)) (w i)) ∧ y = ∑ i, w i ∧ ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → ∀ ζ : Fin β.r → ℂ,
      (∀ i, Nil (σ i) (fun a => μ (s a.1)) u (ζ i)) → ∏ i, ζ i = 1
def SegmentJacquetUnitAction : Prop := ∀ (x : Pt) (ι : Type) [Fintype ι] [DecidableEq ι] (σ : Rp (GLv ι x.v)) (c : Cl x) (k : ℕ) (μ : ι → ℤ) (u : x.Kˣ),
  σ.Good → IsSegmentClassOf (cl σ) c k → dm c = 1 → ‖(u : x.K)‖ = 1 → Nil σ μ u ((cc c u ^ (∑ a, μ a) : ℂˣ) : ℂ)
def LineDom : Prop := ∀ (x : Pt) (l : List (Cl x × ℕ)) (L : List (Cl x)) (Ms : Cl x → Multiset (Cl x × ℕ)) (J : Cl x),
  (∀ q ∈ l, Cu q.1 ∧ dm q.1 = 1) → l.Pairwise (fun a b => nx b.1 ≤ nx a.1) → (∀ a ∈ L, AutomorphicTensorProduct.IsUnlinkedSegmentProduct a (Ms a)) →
  IsQuotientOfProduct₂ J (l.map AutomorphicTensorProduct.qs) → ClassSubquotientOfProduct J L → RamifiedProductsRamified (supp J) → CyclicBaseChange.CentresDominated (unramifiedSegments l) (unramifiedSegments ((L : Multiset _).bind Ms))
end AdmissibleField.UnramifiedLineDominance
