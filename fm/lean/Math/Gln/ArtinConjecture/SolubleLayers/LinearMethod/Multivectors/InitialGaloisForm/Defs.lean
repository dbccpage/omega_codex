import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.MultivectorDefs
open Filter
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] (D : Setting p) (T : Fix.Lev D.K) (ρ₀ : D.GK → Matrix (ZMod p) (ZMod p) C)

abbrev PrimeVertex : Type := D.B.PrimesAboveP D.K × ZMod p
abbrev Idx : Type := Σ b : PrimeVertex D, Fin (half b.1.K)

structure Form where
  Λ : Type
  [ring : CommRing Λ]
  [completeNoetherianLocalForm : CA.IsCNL Λ]
  [pComplete : PComplete p Λ]
  ι : Λ →+* C
  point : IsPoint ι
  ρ : MatRep D.GK (ZMod p) (Iwasawa Λ (Torus D.K.toSubgroup T.S))
  rep : ρ.IsRep (Iwasawa Λ (Torus D.K.toSubgroup T.S)) T.S
  ev_ρ : ∀ (χ : Chars _ C) g i j, ev ι (ρ g i j) χ = χ (toTorus _ _ g) * ρ₀ g i j
  M : Rep.GModel (K := D.K) (Iwasawa Λ (Torus D.K.toSubgroup T.S)) ρ T.S (T.S \ pPlaces p) (Idx D)

namespace Form
attribute [instance] ring completeNoetherianLocalForm pComplete
variable {D T ρ₀} (X : Form D T ρ₀) (χ : Chars (Torus D.K.toSubgroup T.S) C)

def B : Matrix (Fin X.M.n) (Fin X.M.n ⊕ Idx D) C := X.M.B.map (ev X.ι · χ)
def u (g : D.GK) : Matrix (ZMod p) (Fin X.M.n ⊕ Idx D) C := (X.M.u (X.M.z, g • X.M.z)).map (ev X.ι · χ)
def row (b : PrimeVertex D) (s : b.1.K.fixingSubgroup) : Fin X.M.n ⊕ Idx D → C := X.u χ (D.B.loc D.K b.1.emb s) b.2
def val (c : ∀ k : Idx D, k.1.1.K.fixingSubgroup →₀ C) : C :=
  ((X.B χ).fromRows (Matrix.of fun k : Idx D => Finsupp.linearCombination C (X.row χ k.1) (c k))).det
end Form

variable [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

def IsTrue (𝔏 : Locals p) (Θ : Bool → Chars (Cl D.K.toSubgroup T.S) C → C) : Prop :=
  ∀ ψ : ∀ b : PrimeVertex D, b.1.K.fixingSubgroup →ₜ* Cˣ, (∀ (b : PrimeVertex D) s, ρ₀ (D.B.loc D.K b.1.emb s) b.2 b.2 = ψ b s) →
    letI δ (χ : Chars _ C) (b : PrimeVertex D) := Blk.twist (onUnits (ψ b)) (D.B.comp b.1.emb (toTorus D.K.toSubgroup T.S)) χ
    ∃ (X : Form D T ρ₀) (e : _ → C), Chars.HolOn {χ | ∀ b, Blk.Off (δ χ b)} e ∧ (∀ χ, (∀ b, Blk.Off (δ χ b)) → e χ ≠ 0) ∧
      ∀ᶠ χ in (T.edge D.B).near C, ∃ V : ∀ b : PrimeVertex D, Emb p b.1.K → Fin X.M.n ⊕ Idx D → C,
        (∀ x, X.B χ *ᵥ x = 0 → ∀ b, Blk.ofGal _ (fun s _ => X.row χ b s ⬝ᵥ x) = ∑ σ, (V b σ ⬝ᵥ x) • (𝔏.Bd b.1.K).h (δ χ b) σ) ∧
        ∏ t, Θ t (χ.comp (Torus.ofCl _ _)) = e χ * ∏ t, ((X.B χ).fromRows (.of fun k : Idx D => V k.1 (enum _ t k.2))).det

end ArtinSoluble.L.Multivectors.SeedGaloisForm

namespace ArtinSoluble.L.Crys.Root
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D : Setting p} (Z : R.Zeta D)

def Zeta.IsTrue : Prop := ∀ (L : R.Level D) (T : Fix.Lev D.K), L.T ⊆ T.S → D.IsGoodModulus T.S →
  Multivectors.SeedGaloisForm.IsTrue D T (L.geo.ρ.map L.geo.ι₀) Z.𝔏 fun t χ =>
    IsJet.r (C := C) ((Fam.edge D.B D.K T.S).val R.ι (Edge.spec _ Z.f (Z.V.Θ Z.X 1 T.S t)) χ)

end ArtinSoluble.L.Crys.Root
