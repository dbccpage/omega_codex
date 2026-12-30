import Gln.AnabelianGeometry.Foundations.Statements.OrbifoldLevels.Defs
import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.TowerAction
import Gln.AnabelianGeometry.Foundations.Statements.FreeGroups.InjectiveDerivation

namespace PadicSections
namespace G
namespace PuncturedLineSections

noncomputable section

section
variable (l : ℕ) {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (D : OrbifoldLevel H)
def PgF : Prop := (∀ i, l ∣ D.o i) ∧ ∃ (A : Type) (_ : Group A) (_ : TopologicalSpace A) (_ : IsTopologicalGroup A) (_ : CompactSpace A) (_ : T2Space A) (_ : TotallyDisconnectedSpace A)
  (a : Fin D.m → A) (q : A →* H), CgProL l A ∧ Continuous q ∧ q.range = D.U ∧ (∀ i, q (a i) = D.x i) ∧ (List.ofFn a).prod ∈ (commutator A).topologicalClosure ∧
    (∀ (m : ℕ) (σ : Fin m → Fin D.m), Function.Injective σ → m + 1 = D.m → CgFreeOn l (a ∘ σ)) ∧ q.ker = Ncl (Set.range fun i => a i ^ D.o i)
def PgS (s t : Fin D.m) (D' : OrbifoldLevel H) : Prop := D'.U ≤ D.U ∧ D.m < D'.m ∧ (∀ χ : D.U →* Multiplicative (ZMod l), IsOpen (χ.ker : Set D.U) → (∀ r, r ≠ s → r ≠ t → χ (D.x r) = 1) →
    ∀ u : D.U, (u : H) ∈ D'.U → χ u = 1) ∧ ∃ τ : Equiv.Perm (Fin D'.m), τ * τ = 1 ∧ ∀ r, (τ r = r → ∃ y ∈ D.U, (D'.x r : H) = y ^ l) ∧ D'.o (τ r) = D'.o r ∧
      ∃ u ∈ D.U, (D'.x (τ r) : H) = u * D'.x r * u⁻¹
def PgM (J : Finset H) (S : Set (OrbifoldLevel H)) : Prop := ∀ D ∈ S, PgF l D ∧ J.card + 2 ≤ D.m ∧ (∀ y ∈ J, ∃! i, (D.x i : H) = y) ∧
  ∀ s t, s ≠ t → (D.x s : H) ∉ J → (D.x t : H) ∉ J → ∃ D' ∈ S, PgS l D s t D'
def PgI (N : Subgroup H) (φ : H → ZMod l) : Prop := ∀ g ∈ D.U, ∀ v ∈ N, φ (v * g) = φ g
def PgN (N : Subgroup H) : Prop := N ≤ D.U ∧ IsOpen (N.subgroupOf D.U : Set D.U) ∧ ∀ u ∈ D.U, ∀ v ∈ N, u * v * u⁻¹ ∈ N
def PgD (i₀ : Fin D.m) (Δ : (Fin D.m → H → ZMod l) → H → ZMod l) : Prop := ∀ (N : Subgroup H) (α : Fin D.m → H → ZMod l), PgN D N → (∀ i, PgI l D N (α i)) → α i₀ = 0 →
  PgI l D N (Δ α) ∧ (∀ α', (∀ i, PgI l D N (α' i)) → α' i₀ = 0 → ∀ g ∈ D.U, Δ (α + α') g = Δ α g + Δ α' g) ∧
  (∀ k : ℕ, (∀ i, SCj l D.U 1 (k + 2) (α i)) → SCj l D.U 1 k (Δ α + ∑ i, SDf l (D.x i : H) (α i))) ∧
  ((∀ g ∈ D.U, Δ α g = 0) → ∃ φ : H → ZMod l, IsLocallyConstant φ ∧ ∀ i, ∀ g ∈ D.U, SDf l (D.x i : H) φ g = SDf l (D.x i : H) (α i) g)
end
def ExistsLetterDefect : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (D : OrbifoldLevel H) (i₀ : Fin D.m), PgF l D → ∃ Δ, PgD l D i₀ Δ
def ManyLettersCancelDefect : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (D : OrbifoldLevel H) (i₀ : Fin D.m) Δ (T : Finset (Fin D.m)), PgF l D → PgD l D i₀ Δ → i₀ ∉ T → ∀ (k : ℕ) (N : Subgroup H) (δ : H → ZMod l), PgN D N →
  l ^ k * N.relIndex D.U < T.card → PgI l D N δ → SCj l D.U 1 k δ → ∃ (N' : Subgroup H) (α : Fin D.m → H → ZMod l), N' ≤ N ∧ PgN D N' ∧
    (∀ i, PgI l D N' (α i) ∧ SCj l D.U 1 (k + 1) (α i) ∧ (i ∉ T → α i = 0)) ∧ ∀ g ∈ D.U, Δ α g + δ g = 0
def EqualSymbolLettersSplit : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (D : OrbifoldLevel H) (s t : Fin D.m) (E : Finset (Fin D.m)) (j : ℕ) (N : Subgroup H) (φ : H → ZMod l), PgF l D → s ≠ t → s ∉ E → t ∉ E → PgN D N →
  l ^ j * N.relIndex D.U + E.card + 3 < D.m → PgI l D N φ → SCj l D.U 1 (j + 2) φ → SCj l D.U 1 j (SDf l (D.x s : H) φ + SDf l (D.x t : H) φ) → ∃ φ' : H → ZMod l, IsLocallyConstant φ' ∧
    SCj l D.U 1 (j + 2) φ' ∧ (∀ i ∈ E, ∀ g ∈ D.U, φ' (D.x i * g) = φ' g) ∧ ∀ i, SCj l D.U 1 j (SDf l (D.x i : H) φ' - if i = s ∨ i = t then SDf l (D.x i : H) φ else 0)
def PgG : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => l = 2 → ∀ (J : Finset H) (S : Set (OrbifoldLevel H)), PgM l J S → S.Nonempty → ∀ g : H, (∀ D ∈ S, g ∈ D.U) → g ∈ (Subgroup.closure (J : Set H)).topologicalClosure
def PairedLettersFreeProduct : Prop := ForallPrimeTopologicalGroup fun l _ H _ _ _ => ∀ (D : OrbifoldLevel H) (k : ℕ) (e e' : Fin k → Fin D.m), PgF l D → Function.Injective (Sum.elim e e') → 2 * k < D.m → (∀ i, D.o (e i) ∣ D.o (e' i)) →
  ∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ g : Fin k → P, (∀ i, g i ^ D.o (e i) = 1) → ∃ φ : D.U →* P, IsOpen (φ.ker : Set D.U) ∧ ∀ i, φ (D.x (e i)) = g i
def ExistsLetterDefectReduction : Prop := SCa → ExistsLetterDefect
def LettersCancelDefectReduction : Prop := SCa → ManyLettersCancelDefect
def EqualSymbolSplitReduction : Prop := SCa → ExistsLetterDefect → ManyLettersCancelDefect → EqualSymbolLettersSplit
def MarkedLineGroupReduction : Prop := SCa → EqualSymbolLettersSplit → PgG

end

end PuncturedLineSections
end G
end PadicSections
