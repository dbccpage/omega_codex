import Gln.ArtinConjecture.AllFields.Monodromy.InitialPoint
noncomputable section
namespace ArtinAllFields.Fld.Lev
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev) {N : ℕ}

abbrev Fam (N : ℕ) : Type := S.primes → Finset (Fin N)

def Below (I J : S.Fam N) : Prop := ∀ v, (I v).card = (J v).card ∧ ∀ i,
  (v.1.place ∉ E.P → ((J v).filter (· ≤ i)).card ≤ ((I v).filter (· ≤ i)).card) ∧
  (v.1.place ∈ E.P → ((J v).filter (i ≤ ·)).card ≤ ((I v).filter (i ≤ ·)).card)

def IsSupport (𝒮 : Set (S.Fam N)) : Prop := ∀ I J, S.Below I J → J ∈ 𝒮 → I ∈ 𝒮

def Ignores (𝒮 : Set (S.Fam N)) (v : S.primes) : Prop := ∀ I ∈ 𝒮, ∀ J : S.Fam N, (∀ w ≠ v, J w = I w) → J ∈ 𝒮

def ends (e : ℕ → Bool) (N : ℕ) : Set (S.Fam N) := {I | (∃ J, S.Below I fun _ => J) ∧
  ∀ J, (∀ v, I v = J) → ∃ m : Fin N, 0 < m.1 ∧ (m ∈ J ↔ e m) ∧ ∀ i < m, i ∉ J ↔ e m}

def raise {S : F.Lev} (T : F.Lev) (𝒮 : Set (S.Fam N)) : Set (T.Fam N) := {I | ∃ J ∈ 𝒮, ∀ v w, v.1 = w.1 → I v = J w}

def coroot (v : F.Prime) (i j : Fin N) : v.H →ₜ* S.Tor N := (S.emb i / S.emb j).comp (S.incl v)

def IsUBasis {r : ℕ} (b : Fin (r + 1) → S.H) : Prop := ∃ e : Multiplicative (ZMod F.q × (Fin r → ℤ_[p])) ≃ₜ* S.U,
  b 0 = e (.ofAdd (1, 0)) ∧ ∀ a : Fin r, b a.succ = e (.ofAdd (0, Pi.single a 1))

end ArtinAllFields.Fld.Lev
