import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.IndependenceModConstants
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameDescent.TransportReduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def OrderPCharacterPullbackConstExt : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (x0 : B.HPlace ka K), x0.deg = 1 →
  ∀ ch ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) p, TrivAt x0 ch →
    ∃ (f : ℕ) (K1 : IntermediateField K (HE.Cl K)), IsConstantExtensionOfDegree ka K1 f ∧ FiniteDimensional K K1 ∧
    (∃ et0 : HE.GK K →* (PadicAlgCl l)ˣ, et0.ker = K1.fixingSubgroup ∧
      IsOpen ((K1.fixingSubgroup : Subgroup (HE.GK K)) : Set (HE.GK K)) ∧
      ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → et0 i = 1) ∧
    ∃ (ka1 : Type) (_ : Field ka1) (_ : Finite ka1) (_ : CharP ka1 p) (_ : Algebra ka1 K1),
      B.IsFunField ka1 K1 ∧ Nat.card ka1 = Nat.card ka ^ f ∧
      ∃ pi1 : B.HPlace ka1 K1 → K1ˣ, (∀ V, B.IsUnif V (pi1 V : K1)) ∧
        HasEnoughArtinSchreierModConst (ka := ka1) (K := K1) l p ∧
        ∃ ch1 ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka1 K1)) p,
          HasPullbackValues pi (∅ : Finset (B.HPlace ka1 K1)) ch (fun w => ch1 (piE pi1 (Finsupp.single w 1)))

def UnramifiedCharacterTransport : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (n : ℕ) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (K1 : IntermediateField K (HE.Cl K)), FiniteDimensional K K1 →
  ∀ (ka1 : Type) [Field ka1] [Finite ka1] [CharP ka1 p] [Algebra ka1 K1], B.IsFunField ka1 K1 →
  ∀ pi1 : B.HPlace ka1 K1 → K1ˣ, (∀ V, B.IsUnif V (pi1 V : K1)) →
  ∀ ch1 : Ide ka1 K1 →* (PadicAlgCl l)ˣ,
    HasPullbackValues pi (∅ : Finset (B.HPlace ka1 K1)) ch (fun w => ch1 (piE pi1 (Finsupp.single w 1))) →
  ∀ et2 ∈ GaloisCharacterSet l (∅ : Finset (B.HPlace ka1 K1)) n, GalOf pi1 ∅ ch1 et2 →
    ∃ et1' : K1.fixingSubgroup →* (PadicAlgCl l)ˣ,
      IsOpen ((et1'.ker : Subgroup K1.fixingSubgroup) : Set K1.fixingSubgroup) ∧
      (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ →
        ∀ i : K1.fixingSubgroup, HE.InertAt (i : HE.GK K) w → et1' i = 1) ∧
      (∀ h, et1' h ^ n = 1) ∧
      ∀ x : B.HPlace ka K, ∀ F, IsFrobeniusOverPlace x F → ∀ (r : ℕ) (hr : F ^ r ∈ K1.fixingSubgroup),
        et1' ⟨F ^ r, hr⟩ = ch (piE pi (Finsupp.single x 1)) ^ r

def PrimePowerOrderReduction : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (x0 : B.HPlace ka K) (a : ℕ), x0.deg = 1 →
  ∀ ch ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) (p ^ (a + 1)), TrivAt x0 ch →
  ∀ et1 ∈ GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) p,
    GalOf pi ∅ ((powMonoidHom (p ^ a)).comp ch) et1 →
    ∃ K1 : IntermediateField K (HE.Cl K), FiniteDimensional K K1 ∧ K1.fixingSubgroup = et1.ker ∧
    ∃ (ka1 : Type) (_ : Field ka1) (_ : Finite ka1) (_ : CharP ka1 p) (_ : Algebra ka1 K1),
      B.IsFunField ka1 K1 ∧
      ∃ pi1 : B.HPlace ka1 K1 → K1ˣ, (∀ V, B.IsUnif V (pi1 V : K1)) ∧
      ∃ x1 : B.HPlace ka1 K1, x1.deg = 1 ∧
      ∃ ch1 ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka1 K1)) (p ^ a), TrivAt x1 ch1 ∧
        HasPullbackValues pi (∅ : Finset (B.HPlace ka1 K1)) ch (fun w => ch1 (piE pi1 (Finsupp.single w 1)))

theorem galoisCharacter_descent_order_prime (hG : OrderPCharacterPullbackConstExt) (hT : UnramifiedCharacterTransport) (hD : GaloisCharacterDescentSubgroup)
    (l p : ℕ) [Fact l.Prime] (hp : p.Prime) (hlp : l ≠ p)
    (hBig : ∀ (ka' K' : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K'] [Algebra ka' K'],
      B.IsFunField ka' K' → ∀ (pi' : B.HPlace ka' K' → K'ˣ), (∀ V, B.IsUnif V (pi' V : K')) →
      HasEnoughArtinSchreierModConst (ka := ka') (K := K') l p →
      ∀ ch' ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka' K')) p,
        ∃ et' ∈ GaloisCharacterSet l (∅ : Finset (B.HPlace ka' K')) p, GalOf pi' ∅ ch' et')
    (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (x0 : B.HPlace ka K) (hdeg : x0.deg = 1) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (hch : ch ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) p) (hT0 : TrivAt x0 ch) :
    ∃ et ∈ GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) p, GalOf pi ∅ ch et := by
  obtain ⟨f, K1, hCE, hfd, ⟨et0, hker, hop, hin⟩, ka1, _, _, _, _, hK1, hcard, pi1, hpi1, norms_le_uniformBound,
    ch1, hch1, hrel⟩ := hG l p hp hlp ka K hK pi hpi x0 hdeg ch hch hT0
  obtain ⟨et2, het2, hG2⟩ := hBig ka1 K1 hK1 pi1 hpi1 norms_le_uniformBound ch1 hch1
  obtain ⟨et1', ho1, hu1, hn1, hr1⟩ := hT l p hp hlp ka K hK pi hpi p ch K1 hfd ka1 hK1 pi1 hpi1
    ch1 hrel et2 het2 hG2
  exact hD l p hp hlp ka K hK pi hpi ∅ p hp.pos (Or.inr rfl) ch hch _ et0 hker hop hin et1' ho1
    (fun w hw _ i hi => hu1 w hw i hi) hn1 (fun x _ F hF r hr => hr1 x F hF r hr)

theorem pPartDescent_induction (hG : OrderPCharacterPullbackConstExt) (hT : UnramifiedCharacterTransport) (hD : GaloisCharacterDescentSubgroup) (hC : PrimePowerOrderReduction)
    (l p : ℕ) [Fact l.Prime] (hp : p.Prime) (hlp : l ≠ p)
    (hBig : ∀ (ka' K' : Type) [Field ka'] [Finite ka'] [CharP ka' p] [Field K'] [Algebra ka' K'],
      B.IsFunField ka' K' → ∀ (pi' : B.HPlace ka' K' → K'ˣ), (∀ V, B.IsUnif V (pi' V : K')) →
      HasEnoughArtinSchreierModConst (ka := ka') (K := K') l p →
      ∀ ch' ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka' K')) p,
        ∃ et' ∈ GaloisCharacterSet l (∅ : Finset (B.HPlace ka' K')) p, GalOf pi' ∅ ch' et') (a : ℕ) :
    ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
      B.IsFunField ka K → ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
      ∀ (x0 : B.HPlace ka K), x0.deg = 1 →
      ∀ ch ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) (p ^ a), TrivAt x0 ch →
        ∃ et ∈ GaloisCharacterSet l (∅ : Finset (B.HPlace ka K)) (p ^ a), GalOf pi ∅ ch et := by
  induction a with
  | zero =>
    intro ka K _ _ _ _ _ hK pi hpi x0 hdeg ch hch hT0
    have h1 : ∀ x, ch x = 1 := fun x => by simpa using hch.2 x
    refine ⟨1, ⟨by simp, fun _ _ _ _ _ => rfl, fun _ => by simp⟩, by simp,
      fun _ _ _ _ _ => rfl, fun x _ g _ => by simp [h1]⟩
  | succ a ih =>
    intro ka K _ _ _ _ _ hK pi hpi x0 hdeg ch hch hT0
    have hch' : (powMonoidHom (p ^ a)).comp ch ∈ HeckeCharacterSet l (∅ : Finset (B.HPlace ka K)) p := by
      refine ⟨isHecke_powMonoidHom_comp hch.1 (p ^ a), fun x => ?_⟩
      simp only [MonoidHom.comp_apply, powMonoidHom_apply]
      rw [← pow_mul, ← pow_succ]
      exact hch.2 x
    obtain ⟨et1, het1, hG1⟩ := galoisCharacter_descent_order_prime hG hT hD l p hp hlp hBig ka K hK pi hpi x0 hdeg _ hch'
      (trivAt_powMonoidHom_comp hT0 (p ^ a))
    obtain ⟨K1, hfd, hfix, ka1, _, _, _, _, hK1, pi1, hpi1, x1, hx1, ch1, hch1, hT1, hrel⟩ :=
      hC l p hp hlp ka K hK pi hpi x0 a hdeg ch hch hT0 et1 het1 hG1
    obtain ⟨et2, het2, hG2⟩ := ih ka1 K1 hK1 pi1 hpi1 x1 hx1 ch1 hch1 hT1
    obtain ⟨et1', ho1, hu1, hn1, hr1⟩ := hT l p hp hlp ka K hK pi hpi (p ^ a) ch K1 hfd ka1 hK1
      pi1 hpi1 ch1 hrel et2 het2 hG2
    have hopH : IsOpen ((K1.fixingSubgroup : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
      rw [hfix]; exact het1.1
    exact hD l p hp hlp ka K hK pi hpi ∅ (p ^ (a + 1)) (pow_pos hp.pos _) (Or.inr rfl) ch hch
      K1.fixingSubgroup et1 hfix.symm hopH (fun w hw i hi => het1.2.1 w hw (by simp) i hi) et1' ho1
      (fun w hw _ i hi => hu1 w hw i hi)
      (fun h => by rw [pow_succ, pow_mul, hn1 h, one_pow]) (fun x _ F hF r hr => hr1 x F hF r hr)

theorem pPartExistenceDescentModConst_of (hG : OrderPCharacterPullbackConstExt) (hT : UnramifiedCharacterTransport) (hD : GaloisCharacterDescentSubgroup) (hC : PrimePowerOrderReduction) :
    PPartExistenceDescentModConst := by
  intro l p _ hp hlp hBig ka K _ _ _ _ _ hK pi hpi x0 k hdeg ch hch hT0
  exact pPartDescent_induction hG hT hD hC l p hp hlp hBig k ka K hK pi hpi x0 hdeg ch hch hT0

end FunctionFieldLFunctionRoots
end G
end PadicSections
