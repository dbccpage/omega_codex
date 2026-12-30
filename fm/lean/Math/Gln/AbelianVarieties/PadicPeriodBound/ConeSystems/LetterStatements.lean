import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystemStatements
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.Statement
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Parts.Rows

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N

structure Lt (b : Base) where
  N : ℕ → ℕ
  [nz : ∀ j, NeZero (N j)]
  J : ℕ → ℕ
  ν : ∀ j, UniformizingLabelling (Fin (J j) → ZMod (N j)) (N j ^ J j)
  N_top : Tendsto N b.U atTop
  J_top : Tendsto J b.U atTop
  J_le : ∀ᶠ j in (b.U : Filter ℕ), J j ^ 2 * Real.log (N j) ≤ b.H₀ j ∧ J j ≤ Real.log (N j)
attribute [instance] Lt.nz
variable {b : Base}
namespace Lt
variable (Λ : Lt b)
abbrev Ω (j : ℕ) := Fin (Λ.J j) → ZMod (Λ.N j)
def t (j : ℕ) : ℝ := Real.log (Λ.N j)
abbrev Var := ∀ j, Setoid (Λ.Ω j)
abbrev LetterPermutations := ∀ j, Equiv.Perm (Λ.Ω j)
def π (g : Λ.LetterPermutations) (j : ℕ) : GG Name := (Λ.ν j).π (g j)
def fil {F : Type} [Field F] (W : LeveledPartitionPartyModel F) (j : ℕ) (Y : Setoid (Λ.Ω j)) : W.M.F :=
  (NNReal.sqrt (Λ.t j).toNNReal)⁻¹ • W.F ((Λ.ν j).par Y)
abbrev LetterFamily (R : Type) := ∀ j, Λ.Ω j → R → ZMod (Λ.N j)
variable {Λ} {R : Type}
def Uni (Z : Λ.LetterFamily R) : Prop := ∀ᶠ j in (b.U : Filter ℕ), Unif (Z j)
def mv (g : Λ.LetterPermutations) (Z : Λ.LetterFamily R) : Λ.LetterFamily R := fun j ω => Z j ((g j).symm ω)
def lin {R' : Type} [Fintype R] (a : ∀ j, Matrix R' R (ZMod (Λ.N j))) (Z : Λ.LetterFamily R) : Λ.LetterFamily R' := fun j ω => a j *ᵥ Z j ω
def cell₃ (μ : ℕ → ℕ) (Z : Λ.LetterFamily R) : Λ.Var := fun j => Setoid.ker fun ω => cell (fun _ => μ j) (Z j ω)
def low (μ : ℕ → ℕ) (Z : Λ.LetterFamily R) : Λ.Var := fun j => Setoid.ker fun ω r => res (μ j) (Z j ω r)
end Lt
section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} (S : Sys W b k) {Λ : Lt b}
def Sys.pt (ι : ExponentialSizeIndexSets b) (Y : Λ.Var) : S.X ι := S.par fun j _ => Λ.fil (W j) j (Y j)
structure Sys.PointsFollowRenamings {ι : ExponentialSizeIndexSets b} {R : Type} (K : Set (S.X ι)) (y : Λ.LetterFamily R → S.X ι) : Prop where
  mem : ∀ Z, Lt.Uni Z → y Z ∈ K
  ren : ∀ g Z, Lt.Uni Z → S.ren (Λ.π g) (y Z) = y (Lt.mv g Z)
  congr : ∀ Z Z', (∀ᶠ j in (b.U : Filter ℕ), Z j = Z' j) → y Z = y Z'
end
def AllSys (p : ∀ {b : Base} {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)},
    Sys W b k → Lt b → ExponentialSizeIndexSets b → Prop) : Prop := ∀ (b : Base) (F k : ℕ → Type) [∀ j, Field (F j)] [∀ j, Field (k j)]
  (W : ∀ j, LeveledPartitionPartyModel (F j)) (S : Sys W b k) Λ ι, p S Λ ι
def LetterPointsStatement : Prop := AllSys fun {b _ _ _ _ _} S Λ ι => PtSys (b.U : Filter ℕ) Λ.t (S.pt (Λ := Λ) ι) ∧
  ∀ g Y, HasFewClasses (b.U : Filter ℕ) Λ.t Y → S.ren (Λ.π g) (S.pt ι Y) = S.pt ι fun j => Setoid.comap (g j).symm (Y j)
def BandProperty : Prop := ∀ (A : Arith) (b : Base) (Λ : Lt b) (Y : Λ.Var) (Wd : ∀ j, Set (Equiv.Perm (Λ.Ω j))) (m : ℕ → ℕ),
  HasFewClasses (b.U : Filter ℕ) Λ.t Y → Tendsto (fun j => Real.log (m j) ^ 2 / Λ.t j) b.U (𝓝 0) →
  (∀ᶠ j in (b.U : Filter ℕ), ((fun g : Equiv.Perm (Λ.Ω j) => Setoid.comap g.symm (Y j)) '' Wd j).ncard ≤ m j ∧ ∀ g ∈ Wd j,
    Det (m j) (Y j) (Setoid.comap g.symm (Y j)) ∧ Det (m j) (Setoid.comap g.symm (Y j)) (Y j)) →
  WordsMoveStepsByLittleO b (fun j => Λ.fil A.toLeveledPartitionPartyModel j (Y j)) fun j => (Λ.ν j).π '' Wd j

structure Cx (A : Arith) {n l d : ℕ} {Δ : Seeded n} (D : Datum Δ l d) : Type 2 where
  prime : l.Prime
  pos : 0 < d
  spread : D.Spread
  b : Base
  a : ℕ → ℕ
  [nz : ∀ j, NeZero (l ^ a j)]
  τ : ℕ → ℕ
  ν : ∀ j, UniformizingLabelling (Fin (τ j) → ZMod (l ^ a j)) ((l ^ a j) ^ τ j)
  N_top : Tendsto (fun j => l ^ a j) b.U atTop
  τ_top : Tendsto τ b.U atTop
  J_le : ∀ᶠ j in (b.U : Filter ℕ), τ j ^ 2 * Real.log (l ^ a j : ℕ) ≤ b.H₀ j ∧ τ j ≤ Real.log (l ^ a j : ℕ)
  τ_le : ∀ j, τ j ^ 12 ≤ a j ∧ a j < (τ j + 1) ^ 12 ∧ 1 ≤ τ j
  H₀_eq : ∀ j, b.H₀ j = (a j + 2) ^ (D.C + 2)
  X : ℕ → ℕ
  X_eq : ∃ q : ℕ, ∀ᶠ j in (b.U : Filter ℕ), X j ^ (D.C + 6) ≤ l ^ a j ∧ l ^ a j ≤ q * X j ^ (D.C + 6)
  m : ℕ → ℕ
  m_eq : ∀ᶠ j in (b.U : Filter ℕ), m j = X j / a j
  c₀ : ℝ
  c₀_pos : 0 < c₀
  kit : LevelFreeData Δ
  σ : ∀ j, Short Δ D.M D.e (l ^ a j) ((a j + 2) ^ D.C) (a j) (D.r (a j))
  ops : ∀ j, Ops kit (σ j)
  F : Fld
  ι : ∀ j, F.L j →+* ℂ
  gi : ∀ j, GaussianInt →+* 𝓞 (F.L j)
  gi_eq : ∀ j x, ι j (gi j x) = GaussianInt.toComplex x
  Hm : ∀ j, Matrix (σ j).G (σ j).G (𝓞 (F.L j))
  H_lift_eq : ∀ j g k, ι j (Hm j g k) = (σ j).H g k
  Height_le_const_mul : ∃ C : ℝ, ∀ j, HasEntriesOfHouseLe (C * b.H₀ j) (Hm j)
  φ : ∀ j, Plc (F.L j) → (ℂ ≃+* ℂ)
  φ_eq : ∀ j (v : Plc (F.L j)) g k, v.ρ (Hm j g k) ^ v.p.1 = v.ρ (Hm j (g * (⟨D.r _ (φ j v), (σ j).r_mem _⟩ : (σ j).G)⁻¹) k)
  S : Sight b F
  et_eq : ∀ j, S.et j = τ j * m j ∧ S.r j = τ j ^ 2 * m j ∧ b.H₀ j ^ 4 ≤ m j ∧ Real.log (S.r j) ≤ b.H₀ j ^ 2
  γ : ∀ j, S.P j → (ℂ ≃+* ℂ)
  γ_eq : ∀ j p, γ j p Complex.I = Complex.I ∧ ∀ x, S.σ j p x = γ j p (ι j x)
  W : GlobalLocalConeSystem A b F
  W₀ : GlobalLocalConeSystem A b Rat
  lk : ∀ S', Look W W₀ S'
  heavy : IsHeavyPlaceFamily b (F := F) S.et (fun j => {v | c₀ * X j ≤ v.p.1 ∧ v.p.1 ≤ X j}) ∧
    IsHeavyPlaceFamily b (F := Rat) S.et fun j => {v | c₀ * X j ≤ v.p.1 ∧ v.p.1 ≤ X j}
attribute [instance] Cx.nz

namespace Cx
variable {A : Arith} {n l d : ℕ} {Δ : Seeded n} {D : Datum Δ l d} (c : Cx A D)
abbrev Λ : Lt c.b := { N := fun j => l ^ c.a j, J := c.τ, ν := c.ν, N_top := c.N_top, J_top := c.τ_top, J_le := c.J_le }
abbrev Zn (j : ℕ) := ZMod (l ^ c.a j)
def IsAdmissibleWindow {F : Fld} (v : Win F) : Prop := ∀ᶠ j in (c.b.U : Filter ℕ), c.c₀ * c.X j ≤ (v j).p.1 ∧ (v j).p.1 ≤ c.X j
def most (F : Fld) : Filter (Win F) := Most c.b F c.S.et ⊓ 𝓟 {v | c.IsAdmissibleWindow v}
abbrev LocalConeData := c.lk c.S
def Side (μ : ℕ → ℕ) : Prop := ∀ j, μ j ∣ l ^ c.a j
def ForAllLargeIndexSets (p : ExponentialSizeIndexSets c.b → Prop) : Prop := ∃ ι₀ : ExponentialSizeIndexSets c.b, ∀ ι : ExponentialSizeIndexSets c.b, ι.Lil (fun j => card (ι₀.ι j)) → p ι
structure Kind where
  R : Type
  [fin : Fintype R]
  [dec : DecidableEq R]
  θ : ∀ j, (ℂ ≃+* ℂ) → (ℂ ≃+* ℂ) → Matrix R R (c.Zn j)
attribute [instance] Kind.fin Kind.dec
variable {c}
def Kind.gal (T : c.Kind) (p : ∀ j, c.S.P j) : c.Λ.LetterFamily T.R → c.Λ.LetterFamily T.R := Lt.lin fun j => T.θ j (c.γ j (p j))⁻¹ (c.γ j (p j))⁻¹
def Kind.fr (T : c.Kind) (v : Win c.F) : c.Λ.LetterFamily T.R → c.Λ.LetterFamily T.R := Lt.lin fun j => T.θ j (c.φ j (v j)) 1
structure Car (ι : ExponentialSizeIndexSets c.b) (T : c.Kind) (rd : c.Λ.LetterFamily T.R → c.W₀.S.X ι) where
  y₂ : c.Λ.LetterFamily T.R → c.W.S.X ι
  y : c.Λ.LetterFamily T.R → c.W.S.X ι
  on₂ : c.W.S.PointsFollowRenamings (c.W.K c.S.et ι) y₂
  on : c.W.S.PointsFollowRenamings (c.W.K c.S.et ι) y
  inf : ∀ Z, Lt.Uni Z → (c.LocalConeData.φ ι).In (fun p => rd (T.gal p Z)) ∧ c.LocalConeData.red (y₂ Z) = (c.LocalConeData.φ ι).fam fun p => rd (T.gal p Z)
  fin : ∀ᶠ v in c.most c.F, ∀ Z, Lt.Uni Z → c.W.red v (y Z) = c.W.red v (y₂ (T.fr v Z))
def Seed (ι : ExponentialSizeIndexSets c.b) (T : c.Kind) (rd : c.Λ.LetterFamily T.R → c.W₀.S.X ι) : Prop := ∃ Z, Lt.Uni Z ∧ ∃ y₂ ∈ c.W.K c.S.et ι, ∃ y ∈ c.W.K c.S.et ι,
  c.LocalConeData.red y₂ = (c.LocalConeData.φ ι).fam (fun p => rd (T.gal p Z)) ∧ ∀ᶠ v in c.most c.F, ∃ g : c.Λ.LetterPermutations,
    (∀ᶠ j in (c.b.U : Filter ℕ), Lt.mv g Z j = T.fr v Z j) ∧ c.W.red v y = c.W.red v (c.W.S.ren (c.Λ.π g) y₂)
abbrev cells (ι : ExponentialSizeIndexSets c.b) (T : c.Kind) (μ : ℕ → ℕ) (Z : c.Λ.LetterFamily T.R) : c.W₀.S.X ι := c.W₀.S.pt ι (Lt.cell₃ μ Z)
variable (c)
def four {S : Type} [CommRing S] (g g' : Matrix (Fin n) (Fin n) S) :
    Matrix ((Unit ⊕ Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n × Fin n) ((Unit ⊕ Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n × Fin n) S :=
  fromBlocks (fromBlocks 1 0 0 g) 0 0 (fromBlocks (g ⊗ₖ g) 0 0 (g ⊗ₖ g'))
abbrev K4 : c.Kind := { R := _, θ := fun _ s s' => four (D.r _ s⁻¹).1 (D.r _ s'⁻¹).1 }
abbrev FirstLevelKind : c.Kind := { R := Fin d × Fin d, θ := fun _ s s' => D.F _ s ⊗ₖ D.F _ s' }
abbrev SecondLevelKind : c.Kind := { R := Unit, θ := fun _ s _ _ _ => (D.form _ s).choose }
def Descent : Prop := ∀ μ, c.Side μ → c.ForAllLargeIndexSets fun ι => Seed ι c.K4 (cells ι _ μ)
def Seeds : Prop := ∀ ι (T : c.Kind) rd, (∀ j s s', IsUnit (T.θ j s s')) → c.W₀.S.PointsFollowRenamings (c.W₀.K c.S.et ι) rd → Seed ι T rd →
  Nonempty (Car ι T rd)
def Carried : Prop := ∀ μ, c.Side μ → c.ForAllLargeIndexSets fun ι => Nonempty (Car ι c.FirstLevelKind (cells ι _ μ)) ∧ Nonempty (Car ι c.SecondLevelKind (cells ι _ μ))
def Alpha (ι : ExponentialSizeIndexSets c.b) (α : c.Λ.LetterFamily Unit → c.W₀.S.X ι) : Prop := c.W₀.S.PointsFollowRenamings (c.W₀.K c.S.et ι) α ∧
  ∀ᶠ v in c.most Rat, ∀ G, Lt.Uni G → c.W₀.red v (α G) = (c.W₀.Z v).pt ι (Lt.low (fun j => (v j).p.1) G)
def RunOne : Prop := c.ForAllLargeIndexSets fun ι => ∃ α, c.Alpha ι α
def RunTwo : Prop := c.ForAllLargeIndexSets fun ι => ∀ α, c.Alpha ι α → Nonempty (Car ι c.SecondLevelKind α)
def Shear : Prop := ∀ ι α (V : Car ι c.SecondLevelKind α) μ (η : Car ι c.SecondLevelKind (cells ι _ μ)) (v : Win c.F) (G Y : c.Λ.LetterFamily Unit) (a : ℕ → ℤ),
  c.Alpha ι α → c.Side μ → c.IsAdmissibleWindow v → Lt.Uni (Λ := c.Λ) (fun j ω => Sum.elim (G j ω) (Y j ω)) →
  (∀ᶠ j in (c.b.U : Filter ℕ), c.X j ^ 2 ≤ μ j ∧ c.X j * μ j ≤ l ^ c.a j ∧ ((v j).p.1 : ℤ) ∣ a j ∧ |a j| * μ j ≤ l ^ c.a j) →
  c.W.red v (V.y₂ (fun j ω => G j ω + a j • Y j ω) ⊞₂ η.y₂ Y) = c.W.red v (V.y₂ G ⊞₂ η.y₂ Y)
def With (q : ∀ j, ℕ → ℤ → Matrix (Fin d) (Fin d) (c.Zn j) → Prop) : Prop := IsHeavyPlaceFamily c.b (F := c.F) c.S.et fun j => {v |
  c.c₀ * c.X j ≤ v.p.1 ∧ v.p.1 ≤ c.X j ∧ ∃ t : ℤ, |t| ≤ v.p.1 ^ D.C ∧ (D.F (c.a j) (c.φ j v)).trace = t ∧ q j v.p.1 t (D.F _ (c.φ j v))}
structure Both (c₁ c₂ : ℤ) (b₀ s e : ℕ) where
  cop : IsCoprime c₁ c₂
  dvd : ∀ j, e ∣ c.a j
  le : ∀ j, l ^ e ∣ l ^ c.a j
  g : Fin s → Matrix (Fin d) (Fin d) ℤ
  span : ∀ y : Matrix (Fin d) (Fin d) (ZMod (l ^ e)) × ZMod (l ^ e),
    l ^ b₀ • y ∈ Submodule.span (ZMod (l ^ e)) (Set.range fun k => (MumfordTateTateForms.Q.md _ (g k), (1 : ZMod (l ^ e))))
  bad : ∀ k, c.With fun j p t f => (p : ℤ) ∣ c₁ * t + c₂ ∧ f.map (ZMod.castHom (le j) (ZMod (l ^ e))) = MumfordTateTateForms.Q.md _ (g k)
  good : c₂ ≠ 0 ∨ c.With fun _ p t _ => ¬ (p : ℤ) ∣ t
end Cx

def AllCx (p : ∀ {A : Arith} {n l d : ℕ} {Δ : Seeded n} {D : Datum Δ l d}, Cx A D → Prop) : Prop :=
  ∀ (A : Arith) (n l d : ℕ) (Δ : Seeded n) (D : Datum Δ l d) (c : Cx A D), p c
def LetterConclusionStatement : Prop := ∀ (n l d : ℕ) (Δ : Seeded n) (D : Datum Δ l d) (b₀ s : ℕ), ∃ e, 0 < e ∧ ∀ (A : Arith) (c : Cx A D) c₁ c₂,
  c.Carried → c.RunOne → c.RunTwo → c.Shear → IsEmpty (c.Both c₁ c₂ b₀ s e)
def ScaleProperty : Prop := ∀ (n l d : ℕ) (Δ : Seeded n) (D : Datum Δ l d) (t : ℕ → ℤ) (c₁ c₂ : ℤ),
  l.Prime → 0 < d → D.Spread → IsCoprime c₁ c₂ → (c₂ ≠ 0 ∨ Fat {p | D.Tr p (t p) ∧ ¬ (p : ℤ) ∣ t p}) →
  ¬ Thin {p | D.Tr p (t p) ∧ (p : ℤ) ∣ c₁ * t p + c₂} → ∃ b₀ s, ∀ e, 0 < e → ∃ (A : Arith) (c : Cx A D), Nonempty (c.Both c₁ c₂ b₀ s e)

theorem coneSystem_conclusion_of_scale_of_end (hS : ScaleProperty) (hE : LetterConclusionStatement) (h : AllCx fun c => c.Carried ∧ c.RunOne ∧ c.RunTwo ∧ c.Shear) : ConeSystemTheorem := by
  intro n l d Δ D t c₁ c₂ a₁ a₂ a₃ a₄ a₅
  by_contra k
  obtain ⟨b₀, s, hs⟩ := hS n l d Δ D t c₁ c₂ a₁ a₂ a₃ a₄ a₅ k
  obtain ⟨e, he, h'⟩ := hE n l d Δ D b₀ s
  obtain ⟨A, c, ⟨x⟩⟩ := hs e he
  obtain ⟨k₁, k₂, k₃, k₄⟩ := h A n l d Δ D c
  exact (h' A c c₁ c₂ k₁ k₂ k₃ k₄).elim x

end PeriodBoundConeSystems
