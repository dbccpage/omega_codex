import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part01
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.SmallSubspaces

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH MvPolynomial
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

def CoverFrameStatement : Prop := ∀ (m n k N b η : ℕ) (Δ : Fam m n k) (Λ : Δ.Short N b η), 3 ≤ η → Nonempty (Frm Λ)
namespace Kv
section
variable {m n k N b η : ℕ} {Δ : Fam m n k} {Λ : Δ.Short N b η}
def sr (Δ : Fam m n k) {S : Type} [CommRing S] (v : Fin m → S) (u : S) (t : ℕ → MvPolynomial (Fin m) ℤ) : PowerSeries S :=
  .mk fun r => aeval v (t r) * u ^ (Δ.c * (r + 1))
structure Trc [NeZero N] (f : Frm Λ) where
  th : MvPolynomial (Λ.G × Λ.G) ℤ → R m
  th_eq : ∀ P y, aeval y.1.1 (th P) = ∑ g ∈ Λ.fin.elems, f.val P g y
  th_le : ∀ e, (th (monomial e 1)).totalDegree ≤ b * e.degree ∧
    ∀ μ, |((th (monomial e 1)).coeff μ : ℝ)| ≤ @card _ Λ.fin * Real.exp (2 * b * e.degree)
  sum : ∀ (S : Type) [CommRing S] (v : Fin m → S) (u : S), Δ.M * aeval v Δ.De * u = 1 → ∀ P, ∑ a, sr Δ v u (f.t P a) = (line v (th P) : Polynomial S)
  pt : ∀ (S L : Type) [CommRing S] [Field L] (φ : PowerSeries S →+* L) (v : Fin m → S) (u : S), Δ.M * aeval v Δ.De * u = 1 →
    (∃ P a, φ (sr Δ v u (f.t P a)) ≠ 0) → ∃ (L' : Type) (_ : Field L') (_ : Algebra L L') (_ : Module.Finite L L') (a₀ : Fin n → ZMod N) (ξ : Λ.G × Λ.G → L'),
      ∀ P a, algebraMap L L' (φ (sr Δ v u (f.t P a))) = ∑ g ∈ Λ.fin.elems with g.1.1 *ᵥ a₀ = a, aeval (fun j => ξ (j.1, j.2 * g)) P
end
def FirstCoverSubstatement : Prop := ∀ (m n k : ℕ) (Δ : Fam m n k), ∃ C : ℝ, ∀ (N b η : ℕ) [NeZero N] (Λ : Δ.Short N b η) (f : Frm Λ), Nonempty (Trc f) ∧
  ∀ e a r μ, |((f.t (monomial e 1) a r).coeff μ : ℝ)| ≤ @card _ Λ.fin * Real.exp (C * (r + 1 + b * e.degree))

section
variable {b : Base} {V : Type} [Fintype V] {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {ι κ : ExponentialSizeIndexSets b}
def cmp {R ι κ : Type} [CommRing R] (s c : Option V → ℕ) (t : Matrix κ ι (MvPolynomial (Option V) R)) : Matrix (κ × Box s) (ι × Box s) R :=
  fun y x => (t y.1 x.1 * monomial (mon x.2) 1).coeff (mon y.2 + Finsupp.equivFunOnFinite.symm fun v => s v * c v)
abbrev CoverMatrixSets (V : Type) (k : ℕ → Type) [∀ j, CommRing (k j)] (κ ι : ExponentialSizeIndexSets b) := ∀ j, Set (Matrix (κ.ι j) (ι.ι j) (MvPolynomial (Option V) (k j)))
def Bl3 (a : MonomialBoxLevel b V) {k : ℕ → Type} [∀ j, CommRing (k j)] (𝒯 : CoverMatrixSets V k κ ι) (j : ℕ) : Set (Matrix ((amb κ a).ι j) ((amb ι a).ι j) (k j)) :=
  {θ | ∃ t ∈ 𝒯 j, ∃ (e : Box (a.s j)) (c : Option V → Fin 3), θ = cmp _ (c ·) (monomial (mon e) (1 : k j) • t)}
def cy (k : ℕ → Type) [∀ j, CommRing (k j)] (ι : ExponentialSizeIndexSets b) (a : MonomialBoxLevel b V) (v : Option V) (d : ℕ → ℕ) (ε : ℤˣ) : Mat k (amb ι a) (amb ι a) := fun j =>
  cmp _ 0 (diagonal fun _ => X v ^ d j) + ε.1 • cmp _ (Pi.single v 1) (diagonal fun _ => X v ^ d j)
def Shr (e a : MonomialBoxLevel b V) : Prop := ∀ v, Tendsto (fun j => (e.s j v - 1 : ℝ) / a.s j v) b.U (𝓝 0)
def Lw (a : MonomialBoxLevel b V) (𝒯 : CoverMatrixSets V k κ ι) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ t ∈ 𝒯 j, ∀ i' i v, ((t i' i).degreeOf v : ℝ) ≤ ε * a.s j v
def BlocksInSpanUpToSmallRank (𝒯 : CoverMatrixSets V k κ ι) {ν : ExponentialSizeIndexSets b} (φ : LaurentMatrixFamily V k (κ.mul ν) (ι.mul ν)) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ),
  ∃ (L' : Type) (_ : Field L') (_ : Algebra (LL V (k j)) L') (_ : Module.Finite (LL V (k j)) L') (φ₁ : Matrix (κ.ι j × ν.ι j) (ι.ι j × ν.ι j) L'),
    (∀ q q', (Matrix.of fun i i' => φ₁ (i, q) (i', q')) ∈ Submodule.span L' ((fun t => t.map (algebraMap _ L' ∘ pl V _)) '' 𝒯 j)) ∧
    ((φ j).map (algebraMap _ L') - φ₁).rank ≤ ε * card ((ι.mul ν).ι j)
def BlockSpanCondition (𝒯 : CoverMatrixSets V k κ ι) {ν : ExponentialSizeIndexSets b} (φ : LaurentMatrixFamily V k (κ.mul ν) (ι.mul ν)) : Prop := ∀ᶠ j in (b.U : Filter ℕ), ∀ q q',
  (Matrix.of fun i i' => φ j (i, q) (i', q')) ∈ Submodule.span (LL V (k j)) ((fun t => t.map (pl V _)) '' 𝒯 j)
def AllCarryAtHigherLevels (S : Sys W b k) (a : MonomialBoxLevel b V) (D : ∀ {ν : ExponentialSizeIndexSets b}, LaurentMatrixFamily V k (κ.mul ν) (ι.mul ν) → Prop) (x : S.X (amb ι a)) (y : S.X (amb κ a)) : Prop :=
  ∀ (a' : MonomialBoxLevel b V) (ν : ExponentialSizeIndexSets b) (φ : LaurentMatrixFamily V k (κ.mul ν) (ι.mul ν)), Fit a a' → LaurentMatrixAdmissible a' φ → D φ → mv S a' φ (wid S a' ν (up S a a' x)) = wid S a' ν (up S a a' y)
variable {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)} {L : StableSubobjectLattices W rp b} (m : LevelwiseModuleStructure L) (h : L.Laws)
def Sem (a : MonomialBoxLevel b V) (𝒯 : CoverMatrixSets V k κ ι) (x : L.X (amb ι a)) (y : L.X (amb κ a)) : Prop := m.ms.Into (RenamingMatrixPairSets.of (Bl3 a 𝒯)) x y
structure Eng (V : Type) [Fintype V] : Prop where
  all : ∀ (ι : ExponentialSizeIndexSets b) (𝒜 : ∀ j, Submodule (k j) (Matrix (ι.ι j) (ι.ι j) (k j))) (Γ : ∀ j, Subgroup (Matrix (ι.ι j) (ι.ι j) (k j))ˣ) (θ : Mat k ι ι) x, IsQuasiIsomorphism₂ θ →
    (∀ j, ∀ γ ∈ Γ j, Commute γ.1 (θ j) ∧ ∀ t ∈ 𝒜 j, Commute γ.1 t) → (∀ γ : ∀ j, Γ j, L.op (fun j => (γ j).1.1) x = x) →
    (∀ t : ∀ j, 𝒜 j, m.ms.Into (RenamingMatrixPairSets.of fun j => {(t j).1}) x (L.op θ x)) → m.ms.Into (RenamingMatrixPairSets.of fun j => {s | ∃ t ∈ 𝒜 j, ∃ γ ∈ Γ j, s = t * γ.1}) x (L.op θ x)
  grid : ∀ (ι : ExponentialSizeIndexSets b) (I : ℕ → Type) [∀ j, Fintype (I j)] (t : ∀ j, I j → Matrix (ι.ι j) (ι.ι j) (k j)) (θ : Mat k ι ι) (N : ℕ → ℕ) x, (∀ j, CharZero (k j)) → IsQuasiIsomorphism₂ θ →
    Tendsto (fun j => (card (I j) : ℝ) / N j) b.U (𝓝 0) → (∀ j, 0 < N j) →
    (∀ c : ∀ j, I j → Fin (N j), ∃ (c₀ : ℕ → ℕ) (s : Mat k ι ι), (∀ j, s j = c₀ j • θ j + ∑ i, (c j i : ℕ) • t j i) ∧ IsQuasiIsomorphism₂ s ∧ L.op s x = L.op θ x) →
    m.ms.Into (RenamingMatrixPairSets.of fun j => Set.range (t j)) x (L.op θ x)
  sem : ∀ (ι : ExponentialSizeIndexSets b) (a : MonomialBoxLevel b V) (𝒯 : CoverMatrixSets V k ι ι) (t : PM k (Option V) ι ι) x, Lw a 𝒯 → (∀ j, t j ∈ 𝒯 j) → LaurentMatrixAdmissible a (fun j => (t j).map (pl V _)) →
    (AllCarryAtHigherLevels (L.sys h) a (BlockSpanCondition 𝒯) x (mv (L.sys h) a (fun j => (t j).map (pl V _)) x) → Sem m a 𝒯 x (mv (L.sys h) a (fun j => (t j).map (pl V _)) x)) ∧
    (Sem m a 𝒯 x (mv (L.sys h) a (fun j => (t j).map (pl V _)) x) → AllCarryAtHigherLevels (L.sys h) a (BlocksInSpanUpToSmallRank 𝒯) x (mv (L.sys h) a (fun j => (t j).map (pl V _)) x))
  fro : ∀ (ι κ : ExponentialSizeIndexSets b) (a a' : MonomialBoxLevel b V) (q : ℕ → ℕ) (𝒯 : CoverMatrixSets V k κ ι) x y, Times q a a' → Sem m a 𝒯 x y →
    Sem m a' (fun j => (fun t => t.map (expand (q j))) '' 𝒯 j) (levelFrobenius (L.sys h) a a' x) (levelFrobenius (L.sys h) a a' y)
  md : ∀ (ι : ExponentialSizeIndexSets b) (a : MonomialBoxLevel b V) x, (∀ᶠ j in (b.U : Filter ℕ), (2 : k j) ≠ 0) →
    (IsModularAtLevel (L.sys h) a x ↔ ∀ v (d : ℕ → ℕ) (ε : ℤˣ), (∀ j, d j ≤ a.s j v) → L.op (cy k ι a v d ε) x = x)
  loc : ∀ (ι : ExponentialSizeIndexSets b) (a : MonomialBoxLevel b V) (𝒯 : CoverMatrixSets V k ι ι) (t : PM k (Option V) ι ι) x, Lw a 𝒯 → (∀ j, t j ∈ 𝒯 j) → LaurentMatrixAdmissible a (fun j => (t j).map (pl V _)) → IsModularAtLevel (L.sys h) a x →
    (∀ e : MonomialBoxLevel b V, Shr e a → m.ms.Into (ι := amb ι a) (κ := amb ι a) (RenamingMatrixPairSets.of fun j => {θ | ∃ t ∈ 𝒯 j, ∃ d : Box (e.s j), θ = truncatedMulMatrix _ _ (monomial (mon d) (1 : k j) • t)}) x
      (mv (L.sys h) a (fun j => (t j).map (pl V _)) x)) → Sem m a 𝒯 x (mv (L.sys h) a (fun j => (t j).map (pl V _)) x)
def Rot (S : Sys W b k) (V : Type) [Fintype V] : Prop := ∀ (ι : ExponentialSizeIndexSets b) (a : MonomialBoxLevel b V) v (d : ℕ → ℕ) (ε : ℤˣ), (∀ j, d j ≤ a.s j v) → IsQuasiIsomorphism₂ (cy k ι a v d ε) ∧
  (∀ κ (t : PM k (Option V) κ ι) x, Lw a (fun j => {t j}) → LaurentMatrixAdmissible a (fun j => (t j).map (pl V _)) →
    mv S a (fun j => (t j).map (pl V _)) (S.op (cy k ι a v d ε) x) = S.op (cy k κ a v d ε) (mv S a (fun j => (t j).map (pl V _)) x)) ∧
  ∀ a' q x, Times q a a' → levelFrobenius S a a' (S.op (cy k ι a v d ε) x) = S.op (cy k ι a' v (fun j => min (q j * d j) (a'.s j v)) ε) (levelFrobenius S a a' x)
end
def SecondCoverSubstatement : Prop := ∀ {b : Base} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)}
  {L : StableSubobjectLattices W rp b} (m : LevelwiseModuleStructure L) (h : L.Laws), Tendsto b.H₀ b.U atTop → ∀ (V : Type) [Fintype V], Eng m h V
def CoverRotationStatement : Prop := ∀ {b : Base} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k) (V : Type) [Fintype V], Rot S V
end Kv

end JetModuleSystems.S
