import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Defs
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {K : PField p} {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ_[p] V]

def diag : (Fin N → Kˣ) →* GL (Fin N) K :=
  (Units.map (Matrix.diagonalRingHom (Fin N) K).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom
@[simp] theorem coe_diag (d : Fin N → Kˣ) : (diag d).1 = .diagonal fun k => (d k : K) := rfl

def delta (act : GL (Fin N) K → GL (Fin N) K → Module.End ℂ_[p] V) (u : Fin N → Fin N → Kˣ) (L : List (Fin N × Fin N × ℤ)) :
    Module.End ℂ_[p] V :=
  (L.map fun x => Multivectors.modul (u x.1 x.2.1 : K) ^ x.2.2 •
    act (diag (Pi.mulSingle x.1 (u x.1 x.2.1))) (diag (Pi.mulSingle x.2.1 (u x.1 x.2.1)⁻¹)) - 1).prod

def IsEta {X A M : Type} [CommRing A] [Algebra ℂ_[p] A] [AddCommGroup M] [Module A M] (η : Fin N → Kˣ →* Aˣ)
    (act : GL (Fin N) K → GL (Fin N) K → X → X) (S : Set X) (Z : X → M) : Prop :=
  ∀ α ∈ S, ∀ b d b' d', Multivectors.Upper b d → Multivectors.Upper b' d' → (Multivectors.borel η true d * Multivectors.borel η false d') • Z (act b b' α) = Z α
end ArtinSoluble.L.BerkovichSpaces
