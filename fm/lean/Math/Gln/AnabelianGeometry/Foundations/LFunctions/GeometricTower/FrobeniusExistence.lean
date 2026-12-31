import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTowerRestriction

open B GeometricTowerFields Polynomial

private theorem pow_pow_mul_eq_self₆ {F : Type} [Field F] (y : F) (p n : ℕ) (hy : y ^ (p ^ n) = y) (k : ℕ) :
    y ^ (p ^ (n * k)) = y := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hy]

theorem exists_frobenius_holds : ExF := by
  intro p ka K _ _ _ _ _ hp hFK
  haveI := Fact.mk hp
  have := Fintype.ofFinite ka
  obtain ⟨d, -, hd⟩ := FiniteField.card ka p
  have hq : Nat.card ka = p ^ (d : ℕ) := by rw [Nat.card_eq_fintype_card, hd]
  haveI hKc : CharP K p := charP_of_injective_ringHom (algebraMap ka K).injective p
  haveI hCc : CharP (HE.Cl K) p :=
    charP_of_injective_ringHom (algebraMap K (HE.Cl K)).injective p
  haveI : ExpChar (HE.Cl K) p := ExpChar.prime hp
  obtain ⟨g, hg⟩ := exists_algEquiv_frobenius_on_constants (ka := ka) (K := K) (L := separableClosure K (HE.Cl K)) hFK.2.2
  let σ : HE.GK K := g.liftNormal (HE.Cl K)
  have hsep : ∀ c ∈ HE.kSet (K := K) p, c ∈ separableClosure K (HE.Cl K) := by
    rintro c ⟨n, hn, hc⟩
    rw [mem_separableClosure_iff]
    have hs : (X ^ (p ^ n) - X : K[X]).Separable :=
      galois_poly_separable p (p ^ n) (dvd_pow_self p (by omega))
    refine hs.of_dvd (minpoly.dvd K c ?_)
    simp [hc]
  have hk : ∀ c ∈ HE.kSet (K := K) p, σ c = c ^ Nat.card ka := by
    intro c hc
    obtain ⟨n, hn, hcn⟩ := hc
    let y : separableClosure K (HE.Cl K) := ⟨c, hsep c ⟨n, hn, hcn⟩⟩
    have h1 := AlgEquiv.liftNormal_commutes g (HE.Cl K) y
    have h2 := hg y ⟨n, hn, Subtype.ext (by
      show c ^ (Nat.card ka ^ n) = c
      rw [hq, ← pow_mul, mul_comm]
      exact pow_pow_mul_eq_self₆ c p n hcn d)⟩
    have h3 : σ c = ((g y : separableClosure K (HE.Cl K)) : HE.Cl K) := h1
    rw [h3, h2]
    rfl
  let fr : HE.Cl K →+* HE.Cl K := iterateFrobenius (HE.Cl K) p d
  have hle : kk p K ≤ (σ : HE.Cl K →+* HE.Cl K).eqLocusField fr := by
    refine Subfield.closure_le.2 (fun c hc => ?_)
    show σ c = fr c
    rw [hk c hc, iterateFrobenius_def, hq]
  refine ⟨σ, fun c hc => ?_⟩
  have h4 : σ c = fr c := hle hc
  rw [h4, iterateFrobenius_def, hq]

end FrobeniusTowerRestriction
end G
end PadicSections
