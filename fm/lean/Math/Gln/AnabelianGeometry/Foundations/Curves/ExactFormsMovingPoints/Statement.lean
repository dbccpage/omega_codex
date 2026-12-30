import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def IsAdmissibleMovingPlace {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ} (zP : Fin N → HPlace k K₁ → HPlace k F)
    (G : HDiv k F) (t : F) (P : HPlace k K₁) : Prop :=
  Function.Injective (fun j => zP j P) ∧ (∀ j, G (zP j P) = 0) ∧
    ∀ j, ∃ c : k, IsUnif (zP j P) (t - algebraMap k F c)

def MovingPointsDivisor {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ} (zP : Fin N → HPlace k K₁ → HPlace k F)
    (rr : Fin N → ℕ) (P : HPlace k K₁) : HDiv k F :=
  ∑ j, ((rr j : ℕ) : ℤ) • Finsupp.single (zP j P) 1

def JRedZero {K₁ : Type} [Field K₁] [Algebra k K₁] {r r' : ℕ} (P : HPlace k K₁)
    (h : MvPolynomial (Fin r ⊕ Fin r') K₁) (s : Fin r → k) (s' : Fin r' → k) : Prop :=
  P.1.valuation (MvPolynomial.eval (fun x => algebraMap k K₁ (Sum.elim s s' x)) h) < 1

variable (k F) in
def MovingExactFormLocus (p : ℕ) (K₁ : Type) [Field K₁] [Algebra k K₁] : Prop :=
  ∀ (G : HDiv k F) (e : ℕ), e < p → ∀ (r r' : ℕ) (a : Fin r → F) (b : Fin r' → F)
    (N : ℕ) (z : Fin N → F →ₐ[k] K₁) (zP : Fin N → HPlace k K₁ → HPlace k F),
    (∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom) → ∀ (rr : Fin N → ℕ) (t : F),
    ∃ HH : Finset (MvPolynomial (Fin r ⊕ Fin r') K₁), (∀ h ∈ HH, JBiHom h) ∧
      ∀ P : HPlace k K₁, IsAdmissibleMovingPlace zP G t P →
        (∀ h ∈ HH, ∀ c ∈ h.coeffs, c ∈ P.1) ∧
        ∀ (s : Fin r → k) (s' : Fin r' → k) (A B : HDiv k F),
          LinearSystemMember a s ≠ 0 → LinearSystemMember b s' ≠ 0 → IsDivOf k F (LinearSystemMember a s) A → IsDivOf k F (LinearSystemMember b s') B →
          (HasExactFormDivisorGe (G + (e : ℤ) • A - ((e + 1 : ℕ) : ℤ) • B + MovingPointsDivisor zP rr P) ↔
            ∀ h ∈ HH, JRedZero P h s s')

variable (k F) in
def MovingJetMinorCondition (p : ℕ) (K₁ : Type) [Field K₁] [Algebra k K₁] : Prop :=
  IsAlgClosed k → CharP k p → p.Prime → IsFunField k F →
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier p C →
    ∀ (G : HDiv k F), FiniteDimensional k (BoundedPoleForms k F (-G)) → ∀ (e f r r' : ℕ)
    (a : Fin r → F) (b : Fin r' → F)
    (N : ℕ) (z : Fin N → F →ₐ[k] K₁) (zP : Fin N → HPlace k K₁ → HPlace k F),
    (∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom) → ∀ (rr : Fin N → ℕ) (t : F),
    ∃ HH : Finset (MvPolynomial (Fin r ⊕ Fin r') K₁), (∀ h ∈ HH, JBiHom h) ∧
      ∀ P : HPlace k K₁, IsAdmissibleMovingPlace zP G t P →
        (∀ h ∈ HH, ∀ c ∈ h.coeffs, c ∈ P.1) ∧
        ∀ (s : Fin r → k) (s' : Fin r' → k),
          ((∃ η : KaehlerDifferential k F, η ≠ 0 ∧ FormIn (-(G + MovingPointsDivisor zP rr P)) η ∧
              C ((LinearSystemMember a s ^ e * LinearSystemMember b s' ^ f) • η) = 0) ↔
            ∀ h ∈ HH, JRedZero P h s s')

theorem j_main (p : ℕ) (K₁ : Type) [Field K₁] [Algebra k K₁] (hF : IsFunField k F)
    (hIn : HasCartierKernelExact k F p) (hR : CartierReduction k F p) (hP : MovingJetMinorCondition k F p K₁) : MovingExactFormLocus k F p K₁ := by
  intro G e he r r' a b N z zP hzP rr t
  obtain ⟨hk, hp, hpr, hfd, C, hC, hK⟩ := hIn
  obtain ⟨HH, hHH, hE⟩ := hP hk hp hpr hF C hC G (hfd G) e (p - 1 - e) r r' a b N z zP hzP rr t
  refine ⟨HH, hHH, fun P hP' => ⟨(hE P hP').1, fun s s' A B ha hb hA hB => ?_⟩⟩
  have hG : G + (e : ℤ) • A - ((e + 1 : ℕ) : ℤ) • B + MovingPointsDivisor zP rr P =
      (G + MovingPointsDivisor zP rr P) + (e : ℤ) • A - ((e + 1 : ℕ) : ℤ) • B := by abel
  rw [hG, hR C hC hK (G + MovingPointsDivisor zP rr P) A B e _ _ he ha hb hA hB]
  exact (hE P hP').2 s s'

end G
end PadicSections

end
