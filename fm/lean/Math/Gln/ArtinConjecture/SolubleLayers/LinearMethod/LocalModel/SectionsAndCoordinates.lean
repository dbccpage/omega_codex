import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
noncomputable section
namespace ArtinSoluble.L.Loc
open C.Rec
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]

structure Legs (F : Model 𝔈 K) where
  U : Unif p K
  T : Tower U (F.m + F.a)
  t : Emb p K → (T.G 0 (Nat.zero_le _)).X
  base : ∀ j (h : j ≤ F.m + F.a) (I : Fin (j + 1) → Emb p K), Function.Injective I → (T.G j h).IsBase (cEmb ∘ I) (T.prod j h (t ∘ I))
  iso : (T.G F.m (Nat.le_add_right _ _)).X ≃+ (Fin F.a → 𝔈.X)
  iso_smul : ∀ (k : K) x, iso (k • x) = 𝔈.lin (.of fun i i' => F.repr (k * F.b i') i) (iso x)
  mor : (T.G F.m (Nat.le_add_right _ _)).D.IsMor (𝔈.disc (Fin F.a)) (CompletedUnramifiedIntegers p K) iso
  mor_symm : (𝔈.disc (Fin F.a)).IsMor (T.G F.m (Nat.le_add_right _ _)).D (CompletedUnramifiedIntegers p K) iso.symm
  c : Emb p K → ℂ_[p]
  c_mem : ∀ σ, c σ ∈ CompletedUnramifiedField p K
  c_ne : ∀ σ, c σ ≠ 0
  l_iso : ∀ σ x, F.l σ (iso x) = c σ * (T.G F.m (Nat.le_add_right _ _)).q (cEmb σ) x
  iso_t : ∀ s, iso (T.prod F.m (Nat.le_add_right _ _) fun i => t (F.emb (s, i))) = 𝔈.pt s (F.repr 1)

namespace Legs
variable {F : Model 𝔈 K} (Λ : Legs F)

abbrev B1 : Cover p K (Fin 1) := Λ.T.G 0 (Nat.zero_le _)

def prod (x : Fin F.a → Λ.B1.X) : Fin F.a → 𝔈.X := Λ.iso (Λ.T.prod F.m (Nat.le_add_right _ _) x)

def matProd {N : ℕ} (x : Fin F.a → Matrix (Fin N) (Fin N) Λ.B1.X) (i : F.Idx N) : 𝔈.X :=
  ∑ w : Fin (F.a + 1) → Fin N with w 0 = i.2.1 ∧ w (Fin.last _) = i.2.2, Λ.prod (fun j => x j (w j.castSucc) (w j.succ)) i.1

def det {n : ℕ} (h : n ≤ F.m + F.a) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) Λ.B1.X) : (Λ.T.G n h).X :=
  ∑ w : Equiv.Perm (Fin (n + 1)), Equiv.Perm.sign w • Λ.T.prod n h fun i => x (w i) i

def l (σ : Emb p K) : Λ.B1.X → ℂ_[p] := Λ.B1.q (cEmb σ)

def per (σ τ : Emb p K) : ℂ_[p] :=
  if τ = σ then Λ.c σ ^ 2 / p ^ rot (side σ) * ∏ τ' ∈ Finset.univ.erase σ, Λ.l σ (Λ.t τ') else (Λ.l τ (Λ.t σ))⁻¹

def coord (σ τ : Emb p K) (x : Λ.B1.X) : ℂ_[p] := Λ.per σ τ * Λ.l τ x

def leg (σ : Emb p K) (δ : Kˣ →ₜ* ℂ_[p]ˣ) (Φ : Kˣ → ℂ_[p]) : M p (Fin 1) :=
  (∏ τ, Λ.per σ τ ^ (-integerWeights δ τ)) •
    Λ.B1.frac (fun _ => cEmb σ) (Λ.t σ) (ext0 fun u => Φ u / sm δ u) (Function.extend cEmb (integerWeights δ) 0)

end Legs
end ArtinSoluble.L.Loc
