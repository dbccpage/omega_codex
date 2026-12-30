import Gln.ArtinConjecture.GaloisFields.LFunctions.KatzComparison.ArithmeticValues
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.OddCardinalityValueVanishing
open NumberField IsDedekindDomain LocalCorrespondence ArtinGalois.AutZ
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def epsAt (L : LL) (π : Form K) (β : HeckeCharacter₂ K) (w : RamanujanSelberg.Pl K) (ψw : AddChar (lf w).K Circle) : ℂ :=
  (par L π β w).eps L.ε (frob _) ψw 0

def Cond {x : LF} (ψ : AddChar x.K Circle) (c : ℤ) : Prop :=
  (∀ t : x.K, Valued.v t ≤ WithZero.exp c → ψ t = 1) ∧ ∃ t : x.K, Valued.v t = WithZero.exp (c + 1) ∧ ψ t ≠ 1

def Invol (c : K ≃+* K) : Prop := (∀ x, c (c x) = x) ∧ ∃ x, c x ≠ x

def NoReal (c : K ≃+* K) : Prop := ∀ σ : Emb K, σ.comp c.toRingHom ≠ bar σ

def IsPsiAnti (c : K ≃+* K) (ψ' : ∀ w : RamanujanSelberg.Pl K, AddChar (lf w).K Circle) : Prop :=
  ∃ Ψ : AddChar (RamanujanSelberg.Ad K) Circle, Continuous Ψ ∧ Ψ ≠ 1 ∧ (∀ x : K, Ψ (algebraMap K _ x) = 1) ∧
    (∀ i, AdExt c i → ∀ z, i z = z → Ψ z = 1) ∧
    ∀ w y, ψ' w y = Ψ ((0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) w y) : InfiniteAdeles₂ K × FiniteAdeles₇ K)

def NormNu (c : K ≃+* K) (β : HeckeCharacter₂ K) : Prop :=
  ∀ i, AdExt c i → ∀ z : (RamanujanSelberg.Ad K)ˣ, (β.χ z : ℂ) * (β.χ (Units.map i.toRingHom.toMonoidHom z) : ℂ) = ((nu K).χ z : ℂ)

def Anti (c : K ≃+* K) (χ : HeckeCharacter₂ K) : Prop :=
  ∀ i, AdExt c i → ∀ z : (RamanujanSelberg.Ad K)ˣ, (χ.χ z : ℂ) * (χ.χ (Units.map i.toRingHom.toMonoidHom z) : ℂ) = 1

def UnrAt (β : HeckeCharacter₂ K) (w : RamanujanSelberg.Pl K) : Prop := ∀ u : (w.adicCompletion K)ˣ, Valued.v u.val = 1 → β.χ (locId w u) = 1

def TameAt (β : HeckeCharacter₂ K) (w : RamanujanSelberg.Pl K) : Prop :=
  ∀ u : (w.adicCompletion K)ˣ, Valued.v (u.val - 1) < 1 → β.χ (locId w u) = 1

structure Hyp (L : LL) (c : K ≃+* K) (π : Form K) (β : HeckeCharacter₂ K) : Prop where
  invol : Invol c
  form : π.IsAdmissiblePolarisedForm c
  odd : Odd π.f.n
  two : 2 ≤ π.f.n
  nu : NormNu c β

def LocSplit : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (L : LL) (c : K ≃+* K) (π : Form K) (β : HeckeCharacter₂ K)
    (ψ' : ∀ w : RamanujanSelberg.Pl K, AddChar (lf w).K Circle) (w w' : RamanujanSelberg.Pl K),
    Hyp L c π β → IsPsiAnti c ψ' → Carries c.toRingHom w w' → w ≠ w' →
    epsAt L π β w (ψ' w) * epsAt L π β w' (ψ' w') = 1

def LocInert : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (L : LL) (c : K ≃+* K) (π : Form K) (α χ : HeckeCharacter₂ K)
    (ψ' : ∀ w : RamanujanSelberg.Pl K, AddChar (lf w).K Circle) (w : RamanujanSelberg.Pl K) (e : ℤ),
    Hyp L c π (α * χ) → Anti c χ → IsPsiAnti c ψ' → Carries c.toRingHom w w → UnrAt α w → TameAt χ w →
    Cond (ψ' w) e → Even e →
    epsAt L π (α * χ) w (ψ' w) = if UnrAt χ w then 1 else -1

def PsiEven : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : K ≃+* K), Invol c → NoReal c →
    ∃ ψ' : ∀ w : RamanujanSelberg.Pl K, AddChar (lf w).K Circle, IsPsiAnti c ψ' ∧
      ∀ w, Carries c.toRingHom w w → ∃ e : ℤ, Even e ∧ Cond (ψ' w) e

def FERoot : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (L : LL) (c : K ≃+* K) (π : Form K) (β : HeckeCharacter₂ K)
    (ψ' : ∀ w : RamanujanSelberg.Pl K, AddChar (lf w).K Circle),
    Hyp L c π β → NoReal c → IsPsiAnti c ψ' →
    (Function.mulSupport fun w => epsAt L π β w (ψ' w)).Finite →
    ∏ᶠ w, epsAt L π β w (ψ' w) = -1 → ∀ S : Finset (RamanujanSelberg.Pl K), br0 L π β S ∅ = 0

def Centre : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (L : LL) (c : K ≃+* K) (π : Form K) (β : HeckeCharacter₂ K)
    (S T : Finset (RamanujanSelberg.Pl K)),
    Hyp L c π β → T ⊆ S → br0 L π β S ∅ = 0 → br0 L π β S T = 0

def Lemma : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (j : ℂ →+* ℂ_[p]) (L : LL) (c : K ≃+* K)
    (Φ : Set (Emb K)) (Ω : Emb K → ℂ_[p]) (π : Form K) (α χ : HeckeCharacter₂ K) (wt : Emb K → ℤ) (Somit T : Finset (RamanujanSelberg.Pl K))
    (J : Finset (RamanujanSelberg.Pl K)),
    Hyp L c π (α * χ) → NoReal c → α.Alg wt → Crit Φ π wt → Anti c χ → (∃ k : ℕ, ArtinGalois.TVal.hpow χ (p ^ k) = 1) →
    (∀ w, Carries c.toRingHom w w → UnrAt α w) →
    (∀ w, w ∈ J ↔ Carries c.toRingHom w w ∧ ¬ UnrAt χ w) → Odd J.card → J ⊆ Somit → T ⊆ Somit →
    val j L Φ Ω Somit T π (α * χ) wt = 0

def LemmaJ : Prop := LocSplit → LocInert → PsiEven → FERoot → Centre → Lemma

end ArtinGalois.OddCardinalityValueVanishing
