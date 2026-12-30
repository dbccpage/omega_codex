import Gln.AbelianVarieties.UniformBounds.Hecke
import Gln.AbelianVarieties.UniformBounds.Markings.BlockSum
import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory
open SiegelZilberPink SiegelEffective SiegelEffective.U Matrix
open AbelianUniformBounds.P.MarkedBlockSum (ee)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g h : ℕ}

def blk (τ : Pt g) (s : Pt h) : Pt (g + h) := AbelianUniformBounds.P.MarkedBlockSum.bl finSumFinEquiv finSumFinEquiv τ s
def up {R : Type} [CommRing R] (A : Mat g R) (B : Mat h R) : Mat (g + h) R :=
  AbelianUniformBounds.P.MarkedBlockSum.bl (ee finSumFinEquiv) (ee finSumFinEquiv) A B
def pb (s : Pt h) (W : Set (Pt (g + h))) : Set (Pt g) := {τ ∈ siegel g | blk τ s ∈ W}
def io (N : ℕ) (s : Pt h) (W : Set (Pt g)) : Set (Pt (g + h)) := orb (stab (g + h) N) ((fun τ => blk τ s) '' W)
def specialSubvarietyAt (N : ℕ) (s : Pt h) (p : Pt g) : Set (Pt g) := orb (stab g N) (pb s (domain (mt (blk p s))))
abbrev IsThetaClosed (N : ℕ) (W : Set (Pt g)) : Prop := Closed (thForms N) W
abbrev OpT (N : ℕ) (s : Pt h) (V W : Set (Pt g)) : Prop := F.Optimal (siegel g) (thForms N) (SpecialAt (stab g N) s) V W
def FewOptimalAt (N : ℕ) (s : Pt h) (ω : ℕ) (V : Set (Pt g)) : Prop := {W | OpT N s V W}.Finite ∧ {W | OpT N s V W}.ncard ≤ ω ∧
  ∀ W, OpT N s V W → DegSt Set.univ N (dm N W) ω W
def OpP (N : ℕ) (s : Pt h) (V : Set (Pt g)) (τ : Pt g) : Prop := ∃ W, OpT N s V W ∧ τ ∈ W ∧ dm N W = 0
def om (δ N : ℕ) : ℕ := ack 8 (E 1 (ack 8 N) + δ + N)
def ForallGoodLevels (P : ℕ → ∀ h : ℕ, ℕ → Pt h → Prop) : Prop := ∀ g h N, IsAdmissibleLevel₃ g N → IsAdmissibleLevel₃ (g + h) N → ∀ s ∈ siegel h, P g h N s
structure Frame (Γ : Subgroup (Sp g)) (s : Pt h) : Prop where
  noeth : F.Noeth (siegel g) (forms Γ)
  sound : SoundAt Γ s
  dense : ∀ S Z, SpecialAt Γ s S → Closed (forms Γ) Z → S ∩ orbit g s ⊆ Z → S ⊆ Z
  pts : ∀ τ ∈ siegel g, Weak Γ (orb Γ {τ}) ∧ τ ∈ orb Γ {τ} ∧ dim (forms Γ) (orb Γ {τ}) = 0 ∧
    ∀ Z, Closed (forms Γ) Z → τ ∈ Z → orb Γ {τ} ⊆ Z

def RealSpanCharacterisation : Prop := ∀ g h, Countable (Pair g h) ∧ Countable (Lie g) ∧ ∀ (𝔥 : Pair g h) Y,
  Y ∈ rspan 𝔥 ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, (Y.1.map l, Y.2.map l) ∈ 𝔥
def IsogenyOrbitPairs : Prop := (∀ g n, ∀ τ ∈ siegel g, ∀ s, Isog n s τ → τ ∈ quotients g s) ∧ ∀ g h (s : Pt h),
  quotients g s ⊆ hecke g s ∧ hecke g s ⊆ orbit g s ∧ ∀ 𝔱 : Lie g, ∃ 𝔥 : Pair g h, IsLie 𝔥 ∧ fibre 𝔥 s = domain 𝔱
def FibreSymplecticTranslation : Prop := ∀ g h (γ : Sp g), (∀ 𝔥 : Pair g h, IsLie 𝔥 → ∃ 𝔥' : Pair g h, IsLie 𝔥' ∧ ∀ s, fibre 𝔥' s = act γ.1 '' fibre 𝔥 s) ∧
  ∀ γ' : Sp h, ∃ γ'' : Sp (g + h), ∀ τ ∈ siegel g, ∀ s ∈ siegel h, act γ''.1 (blk τ s) = blk (act γ.1 τ) (act γ'.1 s)
def BlockSumLieSlices : Prop := ∀ g h, (∀ 𝔪 : Lie (g + h), ∃ 𝔥 : Pair g h, IsLie 𝔥 ∧ (∀ A, A ∈ 𝔥 ↔ up A.1 A.2 ∈ 𝔪) ∧
    ∀ s ∈ siegel h, fibre 𝔥 s = pb s (domain 𝔪)) ∧
  ∀ 𝔥 : Pair g h, IsLie 𝔥 → ∃ 𝔪 : Lie (g + h), (∀ X, X ∈ 𝔪 ↔ ∃ A ∈ 𝔥, X = up A.1 A.2) ∧
    ∀ s ∈ siegel h, fibre 𝔥 s = pb s (domain 𝔪)
def FibreLieAlgebra : Prop := ∀ g h (𝔥 : Pair g h), IsLie 𝔥 → ∃ 𝔩 : Lie g, (∀ A, A ∈ 𝔩 ↔ IsSymplecticLie A ∧ (A, 0) ∈ 𝔥) ∧
  ∀ s, ∀ τ ∈ fibre 𝔥 s, Nor 𝔩 τ ∧ fibre 𝔥 s = ws 𝔩 τ
def SecondProjectionDimension : Prop := ∀ g h (𝔩 : Lie g) p, ∀ s ∈ siegel h, Nor 𝔩 p → (∀ A, A ∈ 𝔩 ↔ IsSymplecticLie A ∧ up A 0 ∈ mt (blk p s)) →
  md 𝔩 p + sd s = sd (blk p s)
def FullSymplecticSummand : Prop := ∀ g h, ∃ 𝔩 : Lie (g + h), ∀ τ ∈ siegel g, ∀ s ∈ siegel h,
  Nor 𝔩 (blk τ s) ∧ ws 𝔩 (blk τ s) = (fun x => blk x s) '' siegel g
def WeaklySpecialDensity : Prop := ∀ g (𝔩 : Lie g) τ₀, Nor 𝔩 τ₀ →
  τ₀ ∈ closure {τ₁ ∈ ws 𝔩 τ₀ | ∃ t ∈ 𝔩, ∀ τ ∈ ws 𝔩 τ₀, cx τ * toR t = toR t * cx τ ↔ τ = τ₁}
def FibreOrbitDensity : Prop := ∀ g, (∀ h (𝔥 : Pair g h) s, IsLie 𝔥 → fibre 𝔥 s ⊆ closure (fibre 𝔥 s ∩ orbit g s)) ∧
  ∀ (Γ : Subgroup (Sp g)) Z, Closed (forms Γ) Z → orb Γ Z ⊆ Z ∧ siegel g ∩ closure Z ⊆ Z
def WeaklySpecialFibre : Prop := ∀ g h (𝔩 : Lie g) (s : Pt h), ∀ τ ∈ orbit g s, Nor 𝔩 τ → ∃ 𝔥 : Pair g h, IsLie 𝔥 ∧ fibre 𝔥 s = ws 𝔩 τ
def FibreOverSpecialPoint : Prop := ∀ g h (𝔥 : Pair g h) (𝔱 : Lie h) s, domain 𝔱 = {s} → IsLie 𝔥 → (fibre 𝔥 s).Nonempty →
  ∃ 𝔪 : Lie g, domain 𝔪 = fibre 𝔥 s

def LeastSpecialSubvariety : Prop := ForallGoodLevels fun g _ N s => (∀ S, SpecialAt (stab g N) s S → Sub N S) ∧ ∀ p ∈ siegel g,
  IsLeast {S | SpecialAt (stab g N) s S ∧ p ∈ S} (specialSubvarietyAt N s p) ∧ dm N (specialSubvarietyAt N s p) + sd s = sd (blk p s)
def BlockSumEmbedding : Prop := ForallGoodLevels fun g h N s => (∀ W : Set (Pt (g + h)), IsThetaClosed N W → IsThetaClosed N (pb s W) ∧ io N s (pb s W) = W ∩ io N s (siegel g)) ∧
  (∀ W : Set (Pt g), IsThetaClosed N W → IsThetaClosed N (io N s W) ∧ pb s (io N s W) = W) ∧
  ∀ δ₀ δ (W : Set (Pt g)), CutBy Set.univ N δ₀ (io N s (siegel g)) → CutBy Set.univ N δ W → CutBy Set.univ N (δ₀ + δ) (io N s W)
def DegreeScaling : Prop := ForallGoodLevels fun g _ N s => ∀ W ⊆ siegel g, ∀ (w : ℕ) (ω : ℝ), 1 ≤ ω →
  (DegSt Set.univ N w ω (io N s W) ↔ DegSt Set.univ N w ω W)
def SliceOrderCorrespondence : Prop := ForallGoodLevels fun g h N s => (∀ W : Set (Pt g), Sub N W → Sub N (io N s W) ∧ dm N (io N s W) = dm N W) ∧
  (∀ W' : Set (Pt (g + h)), Sub N W' → W' ⊆ io N s (siegel g) → ∃ W, Sub N W ∧ io N s W = W') ∧
  ∀ W V : Set (Pt g), IsThetaClosed N W → IsThetaClosed N V → (io N s W ⊆ io N s V ↔ W ⊆ V)
def GenericPointSpecialClosure : Prop := ForallGoodLevels fun g h N s => ∀ W : Set (Pt g), Sub N W → ∃ p ∈ W,
  IsLeast {S | SpecialAt (stab g N) s S ∧ W ⊆ S} (specialSubvarietyAt N s p) ∧
  IsLeast {S | Special (stab (g + h) N) S ∧ io N s W ⊆ S} (spA N (blk p s))
def ExistsOptimalSubvariety : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (Spc : Set A → Prop), F.Noeth X 𝓕 → F.Sound0 X 𝓕 Spc →
  ∀ W, F.Subvariety X 𝓕 W →
    (∀ S, IsLeast {S | Spc S ∧ W ⊆ S} S → F.defect X 𝓕 Spc W = F.dim X 𝓕 S - F.dim X 𝓕 W) ∧
    0 ≤ F.defect X 𝓕 Spc W ∧ (F.defect X 𝓕 Spc W = 0 ↔ Spc W) ∧
    ∀ V, W ⊆ V → ∃ W', F.Optimal X 𝓕 Spc V W' ∧ W ⊆ W' ∧ F.defect X 𝓕 Spc W' ≤ F.defect X 𝓕 Spc W
def OptimalityTransfer : Prop := ForallGoodLevels fun g _ N s => ∀ V W : Set (Pt g), IsThetaClosed N V → OpT N s V W → Opt N (io N s V) (io N s W)
def FewOptimalAtLevel : Prop := ∀ g N, 0 < N → lev g ∣ N → IsAdmissibleLevel₃ g N ∧ ∀ δ, FewThetaPointsBound Set.univ g N δ (ack 8 (δ + N))
def FewOptimalOfBoundedDegree : Prop := ∀ g h N δ (V : Set (Pt g)), 0 < N → lev (g + h) ∣ N → CutBy Set.univ N δ V → ∀ s ∈ siegel h, FewOptimalAt N s (om δ N) V
def OptimalGaloisInvariance : Prop := ForallGoodLevels fun g _ N s => ∀ (σ : ℂ ≃+* ℂ) (K : Set ℂ) (V : Set (Pt g)) τ τ', σ (zt N) = zt N → (∀ y ∈ K, σ y = y) →
  (∀ c₀ c, ratio N c₀ s c ∈ K) → Closed (thFormsOver K N) V → F.Conj (siegel g) (thetaNull₂ N) σ τ τ' → OpP N s V τ → OpP N s V τ'
def OptimalPointDegreeBound : Prop := ForallGoodLevels fun g _ N s => ∀ (K : Subfield ℂ) δ ω (V : Set (Pt g)) τ, CutBy K N δ V → DegLe K N 1 s → FewOptimalAt N s ω V →
  OpP N s V τ → DegLe K N (2 * N ^ 2 * ω) τ

def QuotientPassage : Prop := ForallGoodLevels fun g _ N s => ∀ Γ : Subgroup (Sp g), Over Γ N → F.Noeth (siegel g) (forms Γ) ∧
  F.Sound0 (siegel g) (forms Γ) (SpecialAt Γ s) ∧ (∀ S, Weak Γ S → Subvariety (forms Γ) S) ∧
  ∀ V W', Closed (forms Γ) V → OptimalAt Γ s V W' → (∃ W, OpT N s V W ∧ orb Γ W = W') ∧
    ∀ τ ∈ W', ∃ W, OpT N s V W ∧ τ ∈ W ∧ dm N W = dim (forms Γ) W'
def CongruenceSubgroupFrame : Prop := ∀ g h, ∀ s ∈ siegel h, ∀ Γ : Subgroup (Sp g), Congruence Γ → Frame Γ s
def LevelChangeOfCuts : Prop := ForallGoodLevels fun g _ N s => ∀ M δ ω R (Γ : Subgroup (Sp g)) V, IsAdmissibleLevel₃ g M → M ∣ N → Over Γ M → Closed (forms Γ) V →
  CutBy Set.univ M δ V → (CutBy Set.univ N δ V → FewOptimalAt N s ω V) → Big R → M ^ (2 * g) ≤ R → M ≤ R → ω ^ 2 ≤ R →
    FewAt Γ s M (powerTower 12 R) V
def AckermannInequalities : Prop := ∀ g M δ, 0 < M → lev g ∣ M → 2 * M ^ 2 * om δ M ≤ ack 9 (δ + M) ∧ ∀ h, ∃ R, Big R ∧ M ^ (2 * g) ≤ R ∧ M ≤ R ∧
  om δ (M * lev (g + h)) ^ 2 ≤ R ∧ powerTower 12 R ^ 2 ≤ ack 9 (δ + M + h)
def Fr (P : ∀ {g h : ℕ}, Subgroup (Sp g) → Pt h → ℕ → ℕ → Set (Pt g) → Prop) : Prop :=
  ∀ g h (Γ : Subgroup (Sp g)) (s : Pt h) M ω ω' V, Frame Γ s → Closed (forms Γ) V → FewAt Γ s M ω V → ω ^ 2 ≤ ω' → P Γ s M ω' V
def OptimalDefectZeroBound : Prop := Fr fun Γ s M ω V => FewAt Γ s M ω V ∧ Closure Γ s M ω V
def IsolatedPointOptimal : Prop := ∀ g h (Γ : Subgroup (Sp g)) (s : Pt h) V, Frame Γ s → Closed (forms Γ) V →
  ∀ τ ∈ orbit g s, Isolated Γ V τ → OptimalAt Γ s V (orb Γ {τ})
def IsolatedPointsBound : Prop := Fr fun Γ s _ ω V => Points Γ s ω V
def PinkAtFrames : Prop := Fr fun Γ s M ω V => PinkAt Γ s M ω V
def AndrePinkZannierOfUniform : Prop := Uniform → AndrePinkZannier

end AndrePinkZannierTheory
