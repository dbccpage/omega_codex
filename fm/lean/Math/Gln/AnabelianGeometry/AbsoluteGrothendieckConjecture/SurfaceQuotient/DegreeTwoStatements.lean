import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SurfaceQuotientGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Statement

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

inductive IndexPCharacterChain {G : Type} [Group G] (Z A : Subgroup G) : Subgroup G → Prop
  | refl : Z ≤ A → IndexPCharacterChain Z A A
  | step (B B' : Subgroup G) (lam : B →* Multiplicative (ZMod (p ^ 2))) : IndexPCharacterChain Z A B → Function.Surjective lam →
      (∀ y : B, (y : G) ∈ Z → lam y = 1) → B' ≤ B →
      (∀ y : B, (y : G) ∈ B' ↔ (p : ZMod (p ^ 2)) ∣ (lam y).toAdd) → IndexPCharacterChain Z A B'

section
variable {G : Type} [Group G] [TopologicalSpace G]
def IsCofinalOpenNormalTower (N : Subgroup G) (U : ℕ → Subgroup G) : Prop :=
  N.Normal ∧ IsClosed (N : Set G) ∧ U 0 = ⊤ ∧
    (∀ i : ℕ, (U i).Normal ∧ IsOpen (U i : Set G) ∧ U (i + 1) ≤ U i ∧ N ≤ U i) ∧
    ∀ O : Subgroup G, IsOpen (O : Set G) → N ≤ O → ∃ i : ℕ, U i ≤ O
def BB (N : Subgroup G) (c : ℕ) : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A] [DistribMulAction G A], (∃ k : ℕ, ∀ a : A, p ^ k • a = 0) →
    IsOpen {y : G | ∀ a : A, y • a = a} → (∀ n ∈ N, ∀ a : A, n • a = a) →
    ∀ β : G → A, IsLocallyConstant (fun n : N => β n) → (∀ n ∈ N, ∀ n' ∈ N, β (n * n') = β n + β n') →
      (∀ y : G, ∀ n ∈ N, β (y * n * y⁻¹) = y • β n) →
      ∃ φ : G → A, IsLocallyConstant φ ∧ (∀ y z : G, φ (y * z) = φ y + y • φ z) ∧ ∀ n ∈ N, φ n = p ^ c • β n
def Cvr {g : ℕ} (s : ProPSurfaceGroupDuality.Gen g 0 → G) {Φ : Type} [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
    (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (pr : Φ →* G) : Prop :=
  ProP p Φ ∧ (∃ e : Fin (2 * g) ≃ ProPSurfaceGroupDuality.Gen g 0,
      FreeSys p (⊤ : Subgroup Φ) (2 * g) fun i : Fin (2 * g) => ⟨x (e i), Subgroup.mem_top _⟩) ∧
    Continuous pr ∧ Function.Surjective pr ∧ (∀ j : ProPSurfaceGroupDuality.Gen g 0, pr (x j) = s j) ∧
    pr.ker = (Subgroup.normalClosure {ProPSurfaceGroupDuality.surfaceRelator₄ x}).topologicalClosure

variable {M : Type} [AddCommGroup M] [TopologicalSpace M]
def IsContinuousHomOn (U : Subgroup G) (χ : G → M) : Prop := ContinuousOn χ U ∧ ∀ y ∈ U, ∀ z ∈ U, χ (y * z) = χ y + χ z
def Inv (R U : Subgroup G) (β : G → M) : Prop := IsContinuousHomOn R β ∧ ∀ u ∈ U, ∀ r ∈ R, β (u * r * u⁻¹) = β r
def Ext (R U : Subgroup G) (β : G → M) : Prop := ∃ χ : G → M, IsContinuousHomOn U χ ∧ ∀ r ∈ R, χ r = β r
def cor (U U' : Subgroup G) (β : G → M) (r : G) : M :=
  ∑ᶠ q : U ⧸ U'.subgroupOf U, β ((q.out : G)⁻¹ * r * (q.out : G))
def Fam (R : Subgroup G) (U : ℕ → Subgroup G) (β : ℕ → G → M) : Prop :=
  (∀ i : ℕ, Inv R (U i) (β i)) ∧ ∀ i : ℕ, ∀ r ∈ R, β i r = cor (U i) (U (i + 1)) (β (i + 1)) r
def Fix (R : Subgroup G) (U : ℕ → Subgroup G) (β : ℕ → G → M) : Prop :=
  ∀ (i : ℕ) (y : G), Ext R (U i) fun r : G => β i (y * r * y⁻¹) - β i r
end

def SurfaceGroupFreeCoverExists : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (g : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → G), ProP p G →
    IsProPSurfacePresentation p g (fun i : Fin g => ⟨s (ProPSurfaceGroupDuality.ga i), Subgroup.mem_top _⟩) (fun i : Fin g => ⟨s (ProPSurfaceGroupDuality.gb i), Subgroup.mem_top _⟩) →
    ∃ (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ) (_ : IsTopologicalGroup Φ) (_ : CompactSpace Φ)
      (_ : T2Space Φ) (_ : TotallyDisconnectedSpace Φ) (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (pr : Φ →* G), Cvr p s x pr

def H2_Cut : Prop := ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
    [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ] (Φ' : Type) [Group Φ'] [TopologicalSpace Φ'] [IsTopologicalGroup Φ']
    [CompactSpace Φ'] [T2Space Φ'] [TotallyDisconnectedSpace Φ']
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
    (R B : Subgroup Φ) (θ : Φ' →* Φ) (β : Φ → M), R.Normal → IsClosed (R : Set Φ) → R ≤ B → Continuous θ →
    (∀ y : Φ', θ y ∈ B) → (∀ y ∈ B, ∃ z : Φ', y * (θ z)⁻¹ ∈ R) → Inv R B β →
    Ext (R.comap θ) ⊤ (fun z : Φ' => β (θ z)) → Ext R B β

def CorestrictedCupProductUnitMulForm : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
    [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (g : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → G) (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (pr : Φ →* G) (W : Subgroup G) (g' : ℕ) (a' b' : Fin g' → W),
    ProP p G → Cvr p s x pr → IsOpen (W : Set G) → SurfSys p W g' a' b' →
    ∃ u : ℤ_[p]ˣ, ∀ l l' : G → ℤ_[p], IsHom p W l → IsHom p W l' →
      (∃ z : Φ → ℤ_[p], ContinuousOn z (W.comap pr) ∧
        ∀ y ∈ W.comap pr, ∀ y' ∈ W.comap pr, z (y * y') = z y + z y' + l (pr y) * l' (pr y')) ∧
      ∀ z : Φ → ℤ_[p], ContinuousOn z (W.comap pr) →
        (∀ y ∈ W.comap pr, ∀ y' ∈ W.comap pr, z (y * y') = z y + z y' + l (pr y) * l' (pr y')) →
        cor ⊤ (W.comap pr) z (ProPSurfaceGroupDuality.surfaceRelator₄ x) = (u : ℤ_[p]) * om p a' b' l l'

def Lam_Cut : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
    [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (g : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → G) (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (pr : Φ →* G) (N : Subgroup G) (U : ℕ → Subgroup G) (c : ℕ),
    ProP p G → 1 ≤ g → Cvr p s x pr → IsCofinalOpenNormalTower N U → (∀ i : ℕ, U (i + 1) ≠ U i) → BB p N c →
    (∃ (i : ℕ) (β : Φ → ℤ_[p]), Inv (N.comap pr) ((U i).comap pr) β ∧
      cor ⊤ ((U i).comap pr) β (ProPSurfaceGroupDuality.surfaceRelator₄ x) ≠ 0) →
    ∃ lam : ℕ → Φ → ℤ_[p], Fam (N.comap pr) (fun i : ℕ => (U i).comap pr) lam ∧
      Fix (N.comap pr) (fun i : ℕ => (U i).comap pr) lam ∧ lam 0 (ProPSurfaceGroupDuality.surfaceRelator₄ x) ≠ 0

def FixedClassFamilyModPNonzero : Prop := ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
    [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (x : Φ) (lam : ℕ → Φ → ℤ_[p]), ProP p Φ → IsFreeProP p (⊤ : Subgroup Φ) →
    IsCofinalOpenNormalTower R U → x ∈ R → (∀ l : Φ → ℤ_[p], IsHom p ⊤ l → l x = 0) → Fam R U lam → Fix R U lam → lam 0 x ≠ 0 →
    ∃ b : ℕ → Φ → ZMod p, Fam R U b ∧ Fix R U b ∧ ∃ i : ℕ, ¬ Ext R (U i) (b i)

def One {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R B : Subgroup Φ) (β₀ : Φ → ZMod p) : Prop :=
  ∃ (Φ' : Type) (_ : Group Φ') (_ : TopologicalSpace Φ') (_ : IsTopologicalGroup Φ') (_ : CompactSpace Φ')
    (_ : T2Space Φ') (_ : TotallyDisconnectedSpace Φ') (d : ℕ) (x : Fin d → (⊤ : Subgroup Φ')) (θ : Φ' →* Φ) (r : Φ'),
    ProP p Φ' ∧ FreeSys p ⊤ d x ∧ Continuous θ ∧ (∀ y : Φ', θ y ∈ B) ∧ (∀ y ∈ B, ∃ z : Φ', y * (θ z)⁻¹ ∈ R) ∧
    θ r ∈ R ∧ β₀ (θ r) ≠ 0 ∧ (Subgroup.normalClosure {r}).topologicalClosure = R.comap θ ∧
    ∀ (O : Subgroup Φ') [O.Normal], IsOpen (O : Set Φ') → R.comap θ ≤ O →
      DualityKoszulLatticeNorm.HasPoincareDualityClassAtLevel p (R.comap θ) (fun z : Φ' => β₀ (θ z)) O

def One_Cut : Prop := H2_Cut → ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
    [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (b : ℕ → Φ → ZMod p) (B : Subgroup Φ) (j : ℕ), ProP p Φ →
    IsFreeProP p (⊤ : Subgroup Φ) → IsCofinalOpenNormalTower R U → Fam R U b → Fix R U b → U j ≤ B → ¬ Ext R B (cor B (U j) (b j)) →
    One p R B (cor B (U j) (b j))

def Cl_Cut : Prop := H2_Cut → One_Cut p → ∀ (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
    [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (R : Subgroup Φ) (U : ℕ → Subgroup Φ) (b : ℕ → Φ → ZMod p), ProP p Φ → IsFreeProP p (⊤ : Subgroup Φ) → IsCofinalOpenNormalTower R U →
    Fam R U b → Fix R U b → (∀ i : ℕ, IndexPCharacterChain p (U (i + 1)) ⊤ (U i)) → (∃ i : ℕ, ¬ Ext R (U i) (b i)) →
    One p R ⊤ (b 0)

def End_Cut : Prop := H2_Cut → SurfaceGroupFreeCoverExists p → FreeQuotientIsSurfaceGroup p → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (Φ : Type) [Group Φ] [TopologicalSpace Φ] [IsTopologicalGroup Φ]
    [CompactSpace Φ] [T2Space Φ] [TotallyDisconnectedSpace Φ]
    (g : ℕ) (s : ProPSurfaceGroupDuality.Gen g 0 → G) (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (pr : Φ →* G) (N : Subgroup G) (β₀ : Φ → ZMod p)
    (lam : Φ → ℤ_[p]), ProP p G → Cvr p s x pr → N.Normal → IsClosed (N : Set G) → One p (N.comap pr) ⊤ β₀ →
    Inv (N.comap pr) ⊤ lam → lam (ProPSurfaceGroupDuality.surfaceRelator₄ x) ≠ 0 →
    (∃ g' : ℕ, IsProPSurfaceQuotient p ⊤ N g') ∧ ∃ l l' : G → ℤ_[p], IsContinuousHomKilling p ⊤ N l ∧ IsContinuousHomKilling p ⊤ N l' ∧ ProPSurfaceGroupDuality.omG p s l l' ≠ 0

def GroupProperty : Prop := FreeQuotientIsSurfaceGroup p → ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup G)) (N : Subgroup G) (U : ℕ → Subgroup G) (c : ℕ), ProP p G →
    SurfSys p ⊤ g a b → IsCofinalOpenNormalTower N U → (∀ i : ℕ, U (i + 1) ≠ U i) → (∀ i : ℕ, IndexPCharacterChain p (U (i + 1)) ⊤ (U i)) → BB p N c →
    (∃ (i g' : ℕ) (a' b' : Fin g' → U i) (l l' : G → ℤ_[p]), SurfSys p (U i) g' a' b' ∧ IsContinuousHomKilling p (U i) N l ∧
      IsContinuousHomKilling p (U i) N l' ∧ om p a' b' l l' ≠ 0) →
    (∃ g' : ℕ, IsProPSurfaceQuotient p ⊤ N g') ∧ ∃ l l' : G → ℤ_[p], IsContinuousHomKilling p ⊤ N l ∧ IsContinuousHomKilling p ⊤ N l' ∧ om p a b l l' ≠ 0

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
