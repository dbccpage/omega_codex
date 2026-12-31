import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.EndomorphismObstruction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceZeroAdjointModule
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {n : ℕ} {R : Type} [CommRing R]

abbrev M0 (n : ℕ) (R : Type) [CommRing R] : Type := AddMonoidHom.ker (Matrix.traceAddMonoidHom (Fin (n + 1)) R)

theorem mem_M0 {M : Mat n R} : M ∈ AddMonoidHom.ker (Matrix.traceAddMonoidHom (Fin (n + 1)) R) ↔ M.trace = 0 :=
  AddMonoidHom.mem_ker

variable {G : Type} [Group G]

def adHom (x : G → Mat n R) (hx : ∀ g h, x (g * h) = x g * x h) (h1 : x 1 = 1) (g : G) : M0 n R →+ M0 n R where
  toFun M := ⟨x g * M.1 * x g⁻¹, by
    rw [mem_M0, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hx, inv_mul_cancel, h1, Matrix.one_mul]
    exact mem_M0.1 M.2⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [Matrix.mul_add, Matrix.add_mul]

@[simp] theorem adHom_val (x : G → Mat n R) (hx : ∀ g h, x (g * h) = x g * x h) (h1 : x 1 = 1) (g : G) (M : M0 n R) :
    (adHom x hx h1 g M).1 = x g * M.1 * x g⁻¹ := rfl

def adRep (x : G → Mat n R) (hx : ∀ g h, x (g * h) = x g * x h) (h1 : x 1 = 1) : Representation ℤ G (M0 n R) where
  toFun g := (adHom x hx h1 g).toIntLinearMap
  map_one' := by ext M : 2; simp [h1]
  map_mul' g h := by
    ext M : 2
    simp [hx, mul_inv_rev, Matrix.mul_assoc]

abbrev M0D (p n : ℕ) (R : Type) [CommRing R] : Type := M0 n R →+ ZMod p

def dualRep (p : ℕ) (x : G → Mat n R) (hx : ∀ g h, x (g * h) = x g * x h) (h1 : x 1 = 1) :
    Representation ℤ G (M0D p n R) where
  toFun g := (AddMonoidHom.compHom' (adHom x hx h1 g⁻¹) : M0D p n R →+ M0D p n R).toIntLinearMap
  map_one' := by
    ext φ M : 3
    show φ _ = φ _
    congr 1; exact Subtype.ext (by simp [h1])
  map_mul' g h := by
    ext φ M : 3
    show φ _ = φ _
    congr 1; apply Subtype.ext; simp [hx, mul_inv_rev, Matrix.mul_assoc]

def smulHom (u : R) : M0 n R →+ M0 n R where
  toFun M := ⟨u • M.1, by rw [mem_M0, Matrix.trace_smul, mem_M0.1 M.2, smul_zero]⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [mul_add]

def smulHomD (p : ℕ) (u : R) : M0D p n R →+ M0D p n R := AddMonoidHom.compHom' (smulHom u)

end ArtinAllFieldsProofs.TraceZeroAdjointModule
