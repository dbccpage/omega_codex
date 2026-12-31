import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
section
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

def RosatiPullbackIsogeny : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (g : ℕ) (X X' : AbS Ω g) (O : Type)
  [Ring O] [StarRing O] (i : O →+* End X) (i' : O →+* End X') (φ : Hom X X') (ψ : Hom X' X) (n : ℕ)
  (L : X.A.Modules), 0 < n → IsOrderLinearHom i i' φ → Hom.comp ψ φ = n • Hom.id X → Hom.comp φ ψ = n • Hom.id X' →
  Inv L → Ros X i L → Ros X' i' (pb (Hom.m ψ) L)

def PullPos : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (g : ℕ) (X X' : AbS Ω g)
  (φ : Hom X X') (ψ : Hom X' X) (n : ℕ) (L : X.A.Modules), 0 < n → Hom.comp ψ φ = n • Hom.id X →
  Hom.comp φ ψ = n • Hom.id X' → Inv L → Pos X L → Pos X' (pb (Hom.m ψ) L)

def PullPair : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (g : ℕ) (X X' : AbS Ω g)
  (φ : Hom X X') (ψ : Hom X' X) (n : ℕ) (L : X.A.Modules), 0 < n → Hom.comp ψ φ = n • Hom.id X →
  Hom.comp φ ψ = n • Hom.id X' → Inv L →
  ∀ (r : ℕ) (x x' : X'.P Ω) (c : Ω), 0 < r → r • x = 0 → r • x' = 0 →
    RiemannForm.IsLevelPairingValue X.f X.L L r (Hom.app ψ (spm (algebraMap Ω Ω)) x)
      (Hom.app ψ (spm (algebraMap Ω Ω)) x') c →
    RiemannForm.IsLevelPairingValue X'.f X'.L (pb (Hom.m ψ) L) r x x' c

theorem polPull_of (hCl : ClCalc) (hR : RosatiPullbackIsogeny) (hPo : PullPos) (hPa : PullPair) : PolPull := by
  intro Ω _ _ _ g X X' O _ _ i i' φ ψ n L hn hOL e1 e2 hL hros hpos
  refine ⟨hR Ω g X X' O i i' φ ψ n L hn hOL e1 e2 hL hros, hPo Ω g X X' φ ψ n L hn e1 e2 hL hpos, ?_,
    hPa Ω g X X' φ ψ n L hn e1 e2 hL⟩
  have hC := hCl Ω g g X X
  have hm : Hom.m φ ≫ Hom.m ψ = Hom.m (n • Hom.id X) := by rw [← Hom.comp_m, e1]
  have e : pb (Hom.m φ) (pb (Hom.m ψ) L) ≅ pb (Hom.m (n • Hom.id X)) L :=
    (Scheme.Modules.pullbackComp (Hom.m φ) (Hom.m ψ)).app L ≪≫ (Scheme.Modules.pullbackCongr hm).app L
  have h1 : SameCl X (pb (Hom.m φ) (pb (Hom.m ψ) L)) (pb (Hom.m (n • Hom.id X)) L) :=
    hC.2.1 _ _ (Cl.invertible_pullback _ (Cl.invertible_pullback _ hL)) (Cl.invertible_pullback _ hL) (Cl.locIso_of_iso X.f ⟨e⟩)
  exact hC.1.trans (x := ⟨_, Cl.invertible_pullback _ (Cl.invertible_pullback _ hL)⟩) (y := ⟨_, Cl.invertible_pullback _ hL⟩)
    (z := ⟨_, Cl.invertible_tensorPower hL _⟩) h1 (hC.2.2.2.2.1 L n hL)

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace LevelGroupActionPolarization

def WeilPairingDeterminesKernel : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (X : AbS Ω D.g) (M : X.A.Modules) (η : D.V →+ X.P Ω) (t : ℕ) (ζ : Multiplicative RatModInt →* Ωˣ),
  0 < t → Inv M → (∀ y, η y = 0 ↔ y ∈ D.Λ) → (∀ (x : X.P Ω) (N : ℕ), 0 < N → N • x = 0 → ∃ y, η y = x) →
  Function.Injective ζ →
  (∀ (r : ℕ) (y y' : D.V), 0 < r → r • y ∈ D.Λ → r • y' ∈ D.Λ →
    RiemannForm.IsLevelPairingValue X.f X.L M r (η y) (η y') (ζ (Multiplicative.ofAdd (D.ψ ((t * r) • y) y')) : Ωˣ)) →
  ∀ x : X.P Ω, MemPolarisationKernel X M x ↔ t • x = 0

def PairCl : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (g : ℕ) (X : AbS Ω g)
  (M M' : X.A.Modules) (r : ℕ) (x x' : X.P Ω) (c : Ω), Inv M → Inv M' → SameCl X M M' → 0 < r → r • x = 0 →
  r • x' = 0 →
  RiemannForm.IsLevelPairingValue X.f X.L M r x x' c → RiemannForm.IsLevelPairingValue X.f X.L M' r x x' c

def PairDesc : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (g : ℕ) (X : AbS Ω g)
  (M : X.A.Modules) (r s : ℕ) (x x' : X.P Ω) (c : Ω), Inv M → 0 < r → 0 < s → (r * s) • x = 0 →
  (r * s) • x' = 0 →
  RiemannForm.IsLevelPairingValue X.f X.L (tp M s) (r * s) x x' c →
  RiemannForm.IsLevelPairingValue X.f X.L M r (s • x) (s • x') c

def PullbackTensorPower : Prop := ∀ (A B : SmallScheme₄) (f : A ⟶ B) (M : B.Modules) (n : ℕ), Inv M → Nonempty (pb f (tp M n) ≅ tp (pb f M) n)

end LevelGroupActionPolarization
end UnitaryShimuraModels
end
end
