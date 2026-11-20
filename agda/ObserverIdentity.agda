{-# OPTIONS --safe --cubical --guardedness #-}
module ObserverIdentity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool; false; true; not; notEquiv; isSetBool; false≢true)
open import Cubical.Data.Empty as Empty using (⊥)
import XorPresentation as X

Sorts = Type₀ × Type₀
Raw : Sorts → Type₁
Raw (A , R) = (A → A → R) × (R → hProp ℓ-zero)

module _ {S : Sorts} (u : Raw S) where
  Z : fst S → fst S → Type₀
  Z a b = u .snd (u .fst a b) .fst

  Laws = isSet (fst S) × isSet (snd S) × ((a : fst S) → Z a a)
         × ((a b : fst S) → Z a b → Z b a)
         × ((a b c : fst S) → Z a b → Z b c → Z a c)

  lawsProp : isProp Laws
  lawsProp = isProp×4 isPropIsSet isPropIsSet
    (isPropΠ λ a → u .snd _ .snd)
    (isPropΠ3 λ a b _ → u .snd _ .snd)
    (isPropΠ5 λ a b c _ _ → u .snd _ .snd)

Observer : Sorts → Type₁
Observer S = Σ[ u ∈ Raw S ] Laws {S} u
Presentation = Σ Sorts Observer

Maps : Sorts → Sorts → Type₀
Maps (A , R) (B , T) = (A ≃ B) × (R ≃ T)

module _ {S T : Sorts} (u : Observer S) (v : Observer T) (e : Maps S T) where
  δ = u .fst .fst
  δ′ = v .fst .fst
  z = u .fst .snd
  z′ = v .fst .snd
  f = e .fst .fst
  g = e .snd .fst
  Keeps = ((a b : fst S) → g (δ a b) ≡ δ′ (f a) (f b))
        × ((r : snd S) → (z r .fst → z′ (g r) .fst) × (z′ (g r) .fst → z r .fst))

  keepsProp : isProp Keeps
  keepsProp = isProp× (isPropΠ2 λ a b → v .snd .snd .fst _ _)
    (isPropΠ λ r → isProp× (isPropΠ λ _ → z′ _ .snd) (isPropΠ λ _ → z _ .snd))

PresIso : Presentation → Presentation → Type₀
PresIso (S , u) (T , v) = Σ[ e ∈ Maps S T ] Keeps u v e

sortEquiv : (S T : Sorts) → (S ≡ T) ≃ Maps S T
sortEquiv S T = isoToEquiv (iso
  (λ p → pathToEquiv (cong fst p) , pathToEquiv (cong snd p))
  (λ e → ≡-× (ua (e .fst)) (ua (e .snd)))
  (λ e → ≡-× (pathToEquiv-ua _) (pathToEquiv-ua _))
  (λ p → ≡-×-path p))
  where
  ≡-×-path : (p : S ≡ T) → ≡-× (ua (pathToEquiv (cong fst p))) (ua (pathToEquiv (cong snd p))) ≡ p
  ≡-×-path p i j = ua-pathToEquiv (cong fst p) i j , ua-pathToEquiv (cong snd p) i j

module _ {S : Sorts} (u v : Observer S) where
  private
    ids : Maps S S
    ids = idEquiv (fst S) , idEquiv (snd S)
    pathProp : isProp (u ≡ v)
    pathProp = isSetΣ (isSet× (isSetΠ2 λ _ _ → u .snd .snd .fst) (isSetΠ λ _ → isSetHProp))
                 (λ a → isProp→isSet (lawsProp {S} a)) u v

    toKeeps : u ≡ v → Keeps u v ids
    toKeeps p = (λ a b i → p i .fst .fst a b) ,
      λ r → transport (λ i → p i .fst .snd r .fst) ,
            transport (λ i → p (~ i) .fst .snd r .fst)

    fromKeeps : Keeps u v ids → u ≡ v
    fromKeeps (d , z) = Σ≡Prop (lawsProp {S}) (≡-× (funExt λ a → funExt (d a))
      (funExt λ r → Σ≡Prop (λ _ → isPropIsProp)
        (hPropExt (u .fst .snd r .snd) (v .fst .snd r .snd) (z r .fst) (z r .snd))))

  fixed : (u ≡ v) ≃ Keeps u v ids
  fixed = propBiimpl→Equiv pathProp (keepsProp u v ids) toKeeps fromKeeps

observerFiber : {S T : Sorts} (u : Observer S) (p : S ≡ T) (v : Observer T)
  → PathP (λ i → Observer (p i)) u v ≃ Keeps u v (sortEquiv S T .fst p)
observerFiber {S} u = J (λ T p → (v : Observer T) →
  PathP (λ i → Observer (p i)) u v ≃ Keeps u v (sortEquiv S T .fst p))
  (λ v → subst (λ e → (u ≡ v) ≃ Keeps u v e)
    (sym (≡-× pathToEquivRefl pathToEquivRefl)) (fixed u v))

abstract
  presentationIdentity : (P Q : Presentation) → (P ≡ Q) ≃ PresIso P Q
  presentationIdentity (S , u) (T , v) = compEquiv (invEquiv ΣPath≃PathΣ)
    (Σ-cong-equiv (sortEquiv S T) (λ p → observerFiber u p v))

-- Iso supplies an explicit inverse and the two inverse equations, as in Lean's Bij.
ExplicitPresIso : Presentation → Presentation → Type₀
ExplicitPresIso (S , u) (T , v) =
  Σ[ e ∈ (Iso (S .fst) (T .fst) × Iso (S .snd) (T .snd)) ]
    Keeps u v (isoToEquiv (e .fst) , isoToEquiv (e .snd))

explicitIdentity : (P Q : Presentation) → (P ≡ Q) ≃ ExplicitPresIso P Q
explicitIdentity P@(S , u) Q@(T , v) = compEquiv (presentationIdentity P Q) (invEquiv toEquivs)
  where
  car = isoToEquiv (isSet→Iso-Iso-≃ (u .snd .fst) (v .snd .fst))
  res = isoToEquiv (isSet→Iso-Iso-≃ (u .snd .snd .fst) (v .snd .snd .fst))
  toEquivs : ExplicitPresIso P Q ≃ PresIso P Q
  toEquivs = Σ-cong-equiv (≃-× car res) (λ _ → idEquiv _)

identity : (P : Presentation) → PresIso P P
identity ((A , R) , u) = (idEquiv A , idEquiv R) ,
  (λ _ _ → refl) , (λ _ → (λ x → x) , (λ x → x))

compose : {P Q T : Presentation} → PresIso P Q → PresIso Q T → PresIso P T
compose ((a , b) , d , h) ((c , e) , d′ , h′) =
  (compEquiv a c , compEquiv b e) ,
  (λ x y → cong (e .fst) (d x y) ∙ d′ (a .fst x) (a .fst y)) ,
  (λ r → (λ z → h′ _ .fst (h r .fst z)) , (λ z → h r .snd (h′ _ .snd z)))

inverse : {P Q : Presentation} → PresIso P Q → PresIso Q P
inverse {P} {Q} ((a , b) , d , h) = (invEquiv a , invEquiv b) ,
  (λ x y → cong (invEq b) (sym (cong₂ (Q .snd .fst .fst) (secEq a x) (secEq a y))
      ∙ sym (d (invEq a x) (invEq a y))) ∙ retEq b _) ,
  (λ r → (λ z → h _ .snd (subst (λ t → Q .snd .fst .snd t .fst) (sym (secEq b r)) z)) ,
          (λ z → subst (λ t → Q .snd .fst .snd t .fst) (secEq b r) (h _ .fst z)))

mapsDetermine : {P Q : Presentation} {u v : PresIso P Q}
  → u .fst ≡ v .fst → u ≡ v
mapsDetermine {P} {Q} = Σ≡Prop (keepsProp (P .snd) (Q .snd))

module _ {P Q : Presentation} (k : PresIso P Q) where
  leftId : compose {P} {P} {Q} (identity P) k ≡ k
  leftId = mapsDetermine {P} {Q} (≡-× (equivEq refl) (equivEq refl))

  rightId : compose {P} {Q} {Q} k (identity Q) ≡ k
  rightId = mapsDetermine {P} {Q} (≡-× (equivEq refl) (equivEq refl))

  leftInverse : compose {Q} {P} {Q} (inverse {P} {Q} k) k ≡ identity Q
  leftInverse = mapsDetermine {Q} {Q} (≡-× (equivEq (funExt (secEq (k .fst .fst))))
                                   (equivEq (funExt (secEq (k .fst .snd)))))

  rightInverse : compose {P} {Q} {P} k (inverse {P} {Q} k) ≡ identity P
  rightInverse = mapsDetermine {P} {P} (≡-× (equivEq (funExt (retEq (k .fst .fst))))
                                    (equivEq (funExt (retEq (k .fst .snd)))))

associative : {P Q T U : Presentation} (u : PresIso P Q) (v : PresIso Q T) (w : PresIso T U)
  → compose {P} {T} {U} (compose {P} {Q} {T} u v) w ≡ compose {P} {Q} {U} u (compose {Q} {T} {U} v w)
associative {P} {Q} {T} {U} u v w = mapsDetermine {P} {U} (≡-× (equivEq refl) (equivEq refl))

private
  diag : (a : Bool) → X.xor a a ≡ false
  diag false = refl
  diag true = refl

  zeroEq : (a b : Bool) → X.xor a b ≡ false → a ≡ b
  zeroEq false false _ = refl
  zeroEq true true _ = refl
  zeroEq false true p = Empty.rec (false≢true (sym p))
  zeroEq true false p = Empty.rec (false≢true (sym p))

  eqZero : (a b : Bool) → a ≡ b → X.xor a b ≡ false
  eqZero a _ p = cong (X.xor a) (sym p) ∙ diag a

xorObserver : Presentation
xorObserver = (Bool , Bool) , (X.xor , (λ b → (b ≡ false) , isSetBool _ _)) ,
  isSetBool , isSetBool , diag , (λ a b p → eqZero b a (sym (zeroEq a b p))) ,
  (λ a b c p q → eqZero a c (zeroEq a b p ∙ zeroEq b c q))

xorFlip : PresIso xorObserver xorObserver
xorFlip = (notEquiv , idEquiv Bool) , X.xor-preserved , (λ _ → (λ z → z) , (λ z → z))

xorLoopsDistinct : invEq (presentationIdentity xorObserver xorObserver) (identity xorObserver)
                ≡ invEq (presentationIdentity xorObserver xorObserver) xorFlip → ⊥
xorLoopsDistinct p = false≢true (cong (λ k → k .fst .fst .fst false)
  (sym (secEq (presentationIdentity xorObserver xorObserver) _) ∙ cong (presentationIdentity xorObserver xorObserver .fst) p
    ∙ secEq (presentationIdentity xorObserver xorObserver) _))
