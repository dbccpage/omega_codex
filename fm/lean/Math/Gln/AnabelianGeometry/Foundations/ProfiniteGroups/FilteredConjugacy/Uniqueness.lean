import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.CocycleStatements

namespace PadicSections
namespace G

structure PshData {A P : Type} [Group A] [TopologicalSpace A] [Group P] (F : PshFilt A)
    (N : Subgroup P) (ph : P) (R : Set (P →* A)) (rho' : P →* A) where
  normal : N.Normal
  gen : ∀ x : P, ∃ g ∈ N, ∃ s : ℤ, x = g * ph ^ s
  stab : ∀ r ∈ R, ∀ ka ∈ F.K 1, (MulAut.conj ka).toMonoidHom.comp r ∈ R
  M : ℕ → Type
  instM : ∀ j, AddCommGroup (M j)
  nu : ∀ j, F.K j →* Multiplicative (M j)
  nu_surj : ∀ j, 1 ≤ j → Function.Surjective (nu j)
  nu_ker : ∀ j, 1 ≤ j → ∀ a : F.K j, nu j a = 1 ↔ (a : A) ∈ F.K (j + 1)
  norm : ∀ r ∈ R, ∀ j x (a : A), a ∈ F.K j → r x * a * (r x)⁻¹ ∈ F.K j
  act : (P →* A) → ∀ j, P → M j →+ M j
  act_nu : ∀ (r : P →* A) (hr : r ∈ R) j x (a : F.K j),
    nu j ⟨r x * a * (r x)⁻¹, norm r hr j x a a.2⟩ =
      Multiplicative.ofAdd (act r j x (Multiplicative.toAdd (nu j a)))
  act_one : ∀ r ∈ R, ∀ j, act r j 1 = AddMonoidHom.id (M j)
  act_mul : ∀ r ∈ R, ∀ j x y m, act r j (x * y) m = act r j x (act r j y m)
  inv0 : ∀ r ∈ R, ∀ j, 1 ≤ j → ∀ m, (∀ g ∈ N, act r j g m = m) → m = 0
  adm : (P →* A) → ∀ j, (P → M j) → Prop
  adm_sub : ∀ r ∈ R, ∀ j c m, adm r j c → adm r j (fun x => c x - (act r j x m - m))
  adm_d : ∀ r ∈ R, ∀ j, 1 ≤ j → ∀ hd : (∀ x, rho' x * (r x)⁻¹ ∈ F.K j),
    adm r j (fun x => Multiplicative.toAdd (nu j ⟨rho' x * (r x)⁻¹, hd x⟩))
  res : ∀ r ∈ R, ∀ j, 1 ≤ j → ∀ c, adm r j c → IsAdditiveActionCocycle (act r j) c →
    ∃ m, ∀ g ∈ N, c g = act r j g m - m

attribute [instance] PshData.instM

theorem pshConjugate (hL : FiltrationConjugatorLimit) (hS : FiltrationStepCorrection) (hI : CocycleInflationRestriction)
    {A P : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group P]
    (F : PshFilt A) (hc : PshConv F) (N : Subgroup P) (ph : P) (R : Set (P →* A))
    (rho rho' : P →* A) (D : PshData F N ph R rho') (hr : rho ∈ R)
    (h1 : ∀ x, rho' x * (rho x)⁻¹ ∈ F.K 1) :
    ∃ ka ∈ F.K 1, ∀ x, pshConj ka rho x = rho' x := by
  classical
  refine hL A P F hc {f | ∃ r ∈ R, ⇑r = f} rho rho' ⟨rho, hr, rfl⟩ ?_ ?_ h1
  · rintro f ⟨r, hr', rfl⟩ ka hka
    exact ⟨(MulAut.conj ka).toMonoidHom.comp r, D.stab r hr' ka hka, rfl⟩
  · rintro j hj f ⟨r, hr', rfl⟩ hd
    exact hS A P (D.M j) F j (D.nu j) (D.nu_surj j hj) (D.nu_ker j hj) r rho' (D.act r j)
      (D.norm r hr' j) (D.act_nu r hr' j) hd (D.adm r j) (D.adm_d r hr' j hj hd)
      (fun c ha hcc => hI P (D.M j) N D.normal ph D.gen (D.act r j) (D.act_one r hr' j)
        (D.act_mul r hr' j) (D.inv0 r hr' j hj) (D.adm r j) (D.adm_sub r hr' j)
        (D.res r hr' j hj) c ha hcc)

end G
end PadicSections
