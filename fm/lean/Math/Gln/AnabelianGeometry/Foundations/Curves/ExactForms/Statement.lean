import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def JBiHom {R : Type} [CommSemiring R] {r r' : ℕ} (h : MvPolynomial (Fin r ⊕ Fin r') R) : Prop :=
  ∃ d₁ d₂ : ℕ,
    h.IsWeightedHomogeneous (Sum.elim (fun _ => (1 : ℕ)) (fun _ => 0)) d₁ ∧
    h.IsWeightedHomogeneous (Sum.elim (fun _ => (0 : ℕ)) (fun _ => 1)) d₂

def LinearSystemMember {r : ℕ} (a : Fin r → F) (s : Fin r → k) : F := ∑ i, algebraMap k F (s i) * a i

variable (k F) in
def ExactFormBihomogeneousLocus (p : ℕ) : Prop :=
  ∀ (G : HDiv k F) (e : ℕ), e < p → ∀ (r r' : ℕ) (a : Fin r → F) (b : Fin r' → F),
    ∃ HH : Finset (MvPolynomial (Fin r ⊕ Fin r') k), (∀ h ∈ HH, JBiHom h) ∧
      ∀ (s : Fin r → k) (s' : Fin r' → k) (A B : HDiv k F),
        LinearSystemMember a s ≠ 0 → LinearSystemMember b s' ≠ 0 → IsDivOf k F (LinearSystemMember a s) A → IsDivOf k F (LinearSystemMember b s') B →
        (HasExactFormDivisorGe (G + (e : ℤ) • A - ((e + 1 : ℕ) : ℤ) • B) ↔
          ∀ h ∈ HH, MvPolynomial.eval (Sum.elim s s') h = 0)

variable (k F) in
def HasCartierKernelExact (p : ℕ) : Prop :=
  IsAlgClosed k ∧ CharP k p ∧ p.Prime ∧ (∀ G : HDiv k F, FiniteDimensional k (BoundedPoleForms k F (-G))) ∧
  ∃ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier p C ∧
    ∀ ω, C ω = 0 ↔ ∃ g : F, ω = dd (k := k) g

variable (k F) in
def CartierReduction (p : ℕ) : Prop :=
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier p C →
    (∀ ω, C ω = 0 ↔ ∃ g : F, ω = dd (k := k) g) →
    ∀ (G A B : HDiv k F) (e : ℕ) (a b : F), e < p → a ≠ 0 → b ≠ 0 →
      IsDivOf k F a A → IsDivOf k F b B →
      (HasExactFormDivisorGe (G + (e : ℤ) • A - ((e + 1 : ℕ) : ℤ) • B) ↔
        ∃ η : KaehlerDifferential k F, η ≠ 0 ∧ FormIn (-G) η ∧ C ((a ^ e * b ^ (p - 1 - e)) • η) = 0)

variable (k F) in
def CartierKernelPolynomialCondition (p : ℕ) : Prop :=
  IsAlgClosed k → CharP k p → p.Prime →
  ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier p C →
    ∀ (G : HDiv k F), FiniteDimensional k (BoundedPoleForms k F (-G)) → ∀ (e f r r' : ℕ) (a : Fin r → F) (b : Fin r' → F),
      ∃ HH : Finset (MvPolynomial (Fin r ⊕ Fin r') k), (∀ h ∈ HH, JBiHom h) ∧
        ∀ (s : Fin r → k) (s' : Fin r' → k),
          ((∃ η : KaehlerDifferential k F, η ≠ 0 ∧ FormIn (-G) η ∧
              C ((LinearSystemMember a s ^ e * LinearSystemMember b s' ^ f) • η) = 0) ↔
            ∀ h ∈ HH, MvPolynomial.eval (Sum.elim s s') h = 0)

theorem j0_main (p : ℕ) (hIn : HasCartierKernelExact k F p) (hR : CartierReduction k F p) (hP : CartierKernelPolynomialCondition k F p) :
    ExactFormBihomogeneousLocus k F p := by
  intro G e he r r' a b
  obtain ⟨hk, hp, hpr, hfd, C, hC, hK⟩ := hIn
  obtain ⟨HH, hHH, hE⟩ := hP hk hp hpr C hC G (hfd G) e (p - 1 - e) r r' a b
  refine ⟨HH, hHH, fun s s' A B ha hb hA hB => ?_⟩
  rw [hR C hC hK G A B e _ _ he ha hb hA hB]
  exact hE s s'

end G
end PadicSections

end
