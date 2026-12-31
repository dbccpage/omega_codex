import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.FormsAndMeasures
import Gln.ArtinConjecture.GaloisFields.Statements.HermitianSpaces.GroupRingQuotient
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TVal
open NumberField IsDedekindDomain ArtinGalois.AutZ ArtinGalois.TameGroupRingLocalAlgebra
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

def hpow (χ : HeckeCharacter₂ K) : ℕ → HeckeCharacter₂ K
  | 0 => 1
  | n + 1 => hpow χ n * χ

def IsChiOf {Γ : Type} [CommGroup Γ] {J : Type} {τ : J → Γ} {P : ℕ} (ι : ℂ ≃+* ℂ_[p]) (rec : (FiniteAdeles₇ K)ˣ →* Γ)
    (φ : GroupRingQuotient p Γ J τ P →ₐ[O p] ℂ_[p]) (χ : HeckeCharacter₂ K) : Prop :=
  ∀ y, ι (χ.χ y : ℂ) = φ (cl (rec (finPart y)))

def chiOf {Γ : Type} [CommGroup Γ] {J : Type} {τ : J → Γ} {P : ℕ} (ι : ℂ ≃+* ℂ_[p]) (rec : (FiniteAdeles₇ K)ˣ →* Γ)
    (φ : GroupRingQuotient p Γ J τ P →ₐ[O p] ℂ_[p]) : HeckeCharacter₂ K :=
  Classical.epsilon (IsChiOf ι rec φ)

def thetaSharp {Γ : Type} [CommGroup Γ] {J : Type} {τ : J → Γ} {P : ℕ} (ι : ℂ ≃+* ℂ_[p]) (L : LL)
    (Φ : Set (Emb K)) (Ω : Emb K → ℂ_[p]) (Somit Tbar : Finset (RamanujanSelberg.Pl K)) (Pi : Form K) (α θ : HeckeCharacter₂ K)
    (wt : Emb K → ℤ) (rec : (FiniteAdeles₇ K)ˣ →* Γ) (φ : GroupRingQuotient p Γ J τ P →ₐ[O p] ℂ_[p]) : ℂ :=
  ι.symm (val ι.toRingHom L Φ Ω Somit Tbar Pi (α * (θ * chiOf ι rec φ)) wt)

def wtOf (χ : HeckeCharacter₂ K) : Emb K → ℤ := Classical.epsilon χ.Alg

def padicAvatar (j : ℂ →+* ℂ_[p]) (χ : HeckeCharacter₂ K) (y : (FiniteAdeles₇ K)ˣ) : ℂ_[p] :=
  j (χ.χ (ofFin y) : ℂ) * ∏ σ, (if h : ∃ e, IsPadicAdelicExtension j e then h.choose σ (y : FiniteAdeles₇ K) else 1) ^ wtOf χ σ

def omega (Pi : Form K) : HeckeCharacter₂ K := Classical.epsilon Pi.IsCC

def xi0 (Pi : Form K) (α θ : HeckeCharacter₂ K) : HeckeCharacter₂ K :=
  omega Pi * hpow (α * θ) Pi.f.n * hpow (nu K) (Pi.f.n * ((Pi.f.n - 1) / 2))

def yComp (a β : K) (MS : Finset (RamanujanSelberg.Pl K)) (Mod : Set (RamanujanSelberg.Pl K)) (z dd : ∀ w : RamanujanSelberg.Pl K, w.adicCompletion K)
    (w : RamanujanSelberg.Pl K) : w.adicCompletion K :=
  if w ∈ MS then -((a * β : K) : w.adicCompletion K) * z w ^ 2
  else if w ∈ Mod then ((a * β : K) : w.adicCompletion K) * dd w else 1

def IsPrescribedIdele (a β : K) (MS : Finset (RamanujanSelberg.Pl K)) (Mod : Set (RamanujanSelberg.Pl K)) (z dd : ∀ w : RamanujanSelberg.Pl K, w.adicCompletion K)
    (y : (FiniteAdeles₇ K)ˣ) : Prop :=
  ∀ w, (y : FiniteAdeles₇ K) w = yComp a β MS Mod z dd w

def IsDiffGen (dd : ∀ w : RamanujanSelberg.Pl K, w.adicCompletion K) (w : RamanujanSelberg.Pl K) : Prop :=
  Valued.v (dd w) = WithZero.exp (-((Associates.mk w.asIdeal).count
    (Associates.mk (differentIdeal ℤ (𝓞 K))).factors : ℤ))

def ya (a β : K) (MS : Finset (RamanujanSelberg.Pl K)) (Mod : Set (RamanujanSelberg.Pl K)) (z dd : ∀ w : RamanujanSelberg.Pl K, w.adicCompletion K) :
    (FiniteAdeles₇ K)ˣ :=
  Classical.epsilon (IsPrescribedIdele a β MS Mod z dd)

def IsXiHat {Γ : Type} [CommGroup Γ] {J : Type} {τ : J → Γ} {P : ℕ} (ι : ℂ ≃+* ℂ_[p]) (Pi : Form K)
    (α θ : HeckeCharacter₂ K) (recF : (FiniteAdeles₇ K)ˣ →* Γ) (y : (FiniteAdeles₇ K)ˣ) (e : GroupRingQuotient p Γ J τ P) : Prop :=
  ∀ φ : GroupRingQuotient p Γ J τ P →ₐ[O p] ℂ_[p], φ e = padicAvatar ι.toRingHom (xi0 Pi α θ) y * φ (cl (recF y)) ^ Pi.f.n

def heckeAvatarValue {Γ : Type} [CommGroup Γ] {J : Type} {τ : J → Γ} {P : ℕ} (ι : ℂ ≃+* ℂ_[p]) (Pi : Form K) (α θ : HeckeCharacter₂ K)
    (recF : (FiniteAdeles₇ K)ˣ →* Γ) (y : (FiniteAdeles₇ K)ˣ) : GroupRingQuotient p Γ J τ P :=
  Classical.epsilon (IsXiHat (J := J) (τ := τ) ι Pi α θ recF y)

end ArtinGalois.TVal
