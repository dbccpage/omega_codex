import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.MatrixRoots.RankOneTrace

noncomputable section

namespace PadicSections
namespace G
namespace PsiStableImage

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def psi (M : Model W p Sg) : (k : ℕ) → M.A (k + 1) →+ M.A 1
  | 0 => AddMonoidHom.id _
  | k + 1 => (psi M k).comp (M.ps (k + 1))

theorem psi_T (M : Model W p Sg)
    (hps : ∀ d κ (x : M.A (κ + 1)), M.ps κ (M.T d (κ + 1) x) = M.T d κ (M.ps κ x)) (d : Sg) :
    ∀ k (x : M.A (k + 1)), psi M k (M.T d (k + 1) x) = M.T d 1 (psi M k x)
  | 0, _ => rfl
  | k + 1, x => by
    show psi M k (M.ps (k + 1) (M.T d (k + 1 + 1) x)) = M.T d 1 (psi M k (M.ps (k + 1) x))
    rw [hps, psi_T M hps d k]

theorem psi_Tw (M : Model W p Sg)
    (hps : ∀ d κ (x : M.A (κ + 1)), M.ps κ (M.T d (κ + 1) x) = M.T d κ (M.ps κ x)) (u : List Sg) :
    ∀ k (x : M.A (k + 1)), psi M k (M.ModelWordOperator (k + 1) u x) = M.ModelWordOperator 1 u (psi M k x) := by
  induction u with
  | nil => intro k x; rfl
  | cons d u ih =>
    intro k x
    rw [TracePowerCommute.tw_cons, Module.End.mul_apply, ih, psi_T M hps d, TracePowerCommute.tw_cons,
      Module.End.mul_apply]

theorem psi_smul (M : Model W p Sg)
    (hsm : ∀ κ (c : PowerQuotientRing W p (κ + 1)) (x : M.A (κ + 1)), M.ps κ (c • x) = red W p κ c • M.ps κ x)
    (a : W) : ∀ k (x : M.A (k + 1)),
      psi M k ((Ideal.Quotient.mk (Ideal.span {p ^ (k + 1)}) a : PowerQuotientRing W p (k + 1)) • x) =
        (Ideal.Quotient.mk (Ideal.span {p ^ 1}) a : PowerQuotientRing W p 1) • psi M k x
  | 0, _ => rfl
  | k + 1, x => by
    show psi M k (M.ps (k + 1) ((Ideal.Quotient.mk (Ideal.span {p ^ (k + 1 + 1)}) a :
      PowerQuotientRing W p (k + 1 + 1)) • x)) = _
    rw [hsm]
    have : red W p (k + 1) (Ideal.Quotient.mk (Ideal.span {p ^ (k + 1 + 1)}) a) =
        Ideal.Quotient.mk (Ideal.span {p ^ (k + 1)}) a := by
      simp [red, Ideal.Quotient.factor_mk]
    rw [this, psi_smul M hsm a k]
    rfl

theorem psi_surj (M : Model W p Sg) (u : List Sg)
    (hs : ∀ κ, Set.SurjOn (M.ps κ) (StabOn (M.ModelWordOperator (κ + 1) u) (M.L (κ + 1)) : Set (M.A (κ + 1)))
      (StabOn (M.ModelWordOperator κ u) (M.L κ) : Set (M.A κ))) :
    ∀ k, Set.SurjOn (psi M k) (StabOn (M.ModelWordOperator (k + 1) u) (M.L (k + 1)) : Set (M.A (k + 1)))
      (StabOn (M.ModelWordOperator 1 u) (M.L 1) : Set (M.A 1))
  | 0 => by
    intro y hy
    exact ⟨y, hy, rfl⟩
  | k + 1 => by
    have h := Set.SurjOn.comp (psi_surj M u hs k) (hs (k + 1))
    exact h

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N]

theorem mem_stab (f : Module.End R N) (L : Submodule R N) (v : N) (hv : v ∈ L) (hf : f v = v) :
    v ∈ StabOn f L := by
  have hp : ∀ m : ℕ, (f ^ m) v = v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, hf]
  unfold StabOn
  rw [Submodule.mem_iInf]
  intro m
  exact ⟨v, hv, hp m⟩

theorem stab_img (f : Module.End R N) (L : Submodule R N) (x : N) (hx : x ∈ StabOn f L) :
    ∃ y ∈ L, f y = x := by
  unfold StabOn at hx
  rw [Submodule.mem_iInf] at hx
  obtain ⟨y, hy, h⟩ := hx 1
  exact ⟨y, hy, by simpa using h⟩

end PsiStableImage
end G
end PadicSections
