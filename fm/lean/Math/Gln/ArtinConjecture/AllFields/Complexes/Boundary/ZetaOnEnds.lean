import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Solenoid.Main
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.EndZeta
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.TraceCommutes
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Kunneth
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.ParabolicKernel
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Zeta
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Bd
open Matrix Ch ArtinAllFields.Cx
open Kron (Site IsTest IsDist kuhn)
open Zeta (kernel inc Hyp)
variable {p n : ℕ} [Fact p.Prime] [NeZero n] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} (b : Bool)

section
variable {S S' : Set (Pl K)} (H : Hyp n R X S) (χ : (Af K)ˣ →* Rˣ)

variable {H χ} (h : Ok H χ S') {c c' : Ker (n + 1) (n + 1) K R} {la : (Af K)ˣ → R}
include h

theorem Ok.commute (hc : X.IsKernel c) (hl : IsClassFn S' la) :
    Htpy R (-(deg K * n : ℕ)) (toMid b H χ S' ∘ parZeta X S' b c la _) (parZeta X S' b c la _ ∘ toMid b H χ S') :=
  let ⟨_, _, T⟩ := h.exists_two b
  TraceCommutation.commute T hc hl (Md.isFund_par n X b).1 ((h.isPar_end b).isPull hl) ((h.isPar_mid b).isPull hl) ((h.isPar_end b).isCocycle (Md.par_cocycle hc))
    ((h.isPar_mid b).isCocycle (Md.par_cocycle hc))

end

variable (R) in
def schwartzSpan₂ (Y : Type) [TopologicalSpace Y] : Submodule R (Y → R) := .span R ((Set.indicator · 1) '' {U | IsTest .univ U})

variable (X) in
structure IsSolenoid (t : Fin (2 * (deg K * n)) → Fin n → K) (V : Set (Fin n → Af K)) (r : R)
    (τ : List (GeneralLinearOver K (n + 1)) → LA n K → Set (Fin n → Af K) → R) : Prop where
  dist : ∀ s m, IsDist .univ (τ s m)
  smooth : ∀ s U, IsTest .univ U → IsLocallyConstant (τ s · U)
  closed : ∀ s m U, IsTest .univ U → cob (τ · m U) s = 0
  eqv : ∀ γ ∈ par (endSub n K b), ∀ s m U, IsTest .univ U →
    τ (s.map (γ * ·)) ((split b γ).2.map X.emb X.emb * m) ((fun w => (split b (rat γ * rad b w)).1) '' U) = τ s m U
  period : ∀ m, kuhn (τ · m V) (fun I => rad b (∑ i ∈ I, t i)) = r

theorem solenoid (nil : IsNilpotent (p : R)) {f : LeviFamily₂ n K} (hf : IsLFund X f) (t : Fin (2 * (deg K * n)) → Fin n → K) (V : AddSubgroup (Fin n → Af K))
    (hV : IsTest .univ (V : Set (Fin n → Af K))) (ht : ∀ i, algebraMap K (Af K) ∘ t i ∈ V) {r : R} (hr : (p : R) ∣ r - 1) :
    ∃ u : ℤ_[p]ˣ, ∀ τ, IsSolenoid X b t V r τ → ∀ x : GA K (n + 1),
      let Φ := (leviFib n K).sys (fun γ (h : LA n K → R) a => h ((X.emb γ.1, X.emb γ.2)⁻¹ * a)) (schwartzSpan₂ R _)
      ∃ y, (parFib n K b).cls (fun a => (parFib n K b).keep (X.fund (n + 1) (n + 1) a))
          (fun z : _ × LA n K => (X.cell b z.1 z.2 * x) • (cong p K (n + 1) : Set (GA K (n + 1))))
          (cup (2 * (deg K * n)) (fun s => Φ.of (s.map (leviFramedVertex b))) fun s h m => integ (τ (s.map Vx.g) m) fun w => h (w, m)) (fun _ => (1 : R)) =
        (u.val • r) • (leviFib n K).cls f (fun m : LA n K => (m.1 • (cong p K n : Set (GA K n)), m.2 • (cong p K 1 : Set (GA K 1)))) Φ.of 1 + d y := by
  have : IsNilpotent (r - 1) := by obtain ⟨k, e⟩ := nil; exact ⟨k, by simpa [e] using pow_dvd_pow_of_dvd hr k⟩
  obtain ⟨u, h⟩ := Sol.main X b t V hV ht nil hf (r := r) (by simpa using this.isUnit_add_one)
  exact ⟨u, fun τ k => h τ k.dist k.smooth k.closed k.eqv k.period⟩

variable (X) in
def HasPeriod (T : List (GeneralLinearOver K (n + 1) × GeneralLinearOver K (n + 1)) → LeviMatrix₅ n K → Set (Fin n → Af K) → R) (r : R) : Prop :=
  (p : R) ∣ r - 1 ∧ ∃ (t : Fin (2 * (deg K * n)) → Fin n → K) (V : AddSubgroup (Fin n → Af K)), IsTest .univ (V : Set (Fin n → Af K)) ∧
    (∀ i, (idem X.P - idem X.Pᶜ) • (algebraMap K (Af K) ∘ t i) ∈ V) ∧ kuhn (T · 1 V) (fun I => (rad b (∑ i ∈ I, t i), 1)) = r

variable (n X) in
theorem kunneth : ∃ f : LeviFamily₂ n K, IsLFund X f ∧ ∀ S S' (H : Hyp n R X S) χ, Ok H χ S' → ∀ c₁ c₂, X.IsKernel c₁ → X.IsKernel c₂ →
    ∀ (ι : Type) [Fintype ι] (la₁ la₂ : ι → (Af K)ˣ → R), (∀ i, IsClassFn S' (la₁ i) ∧ IsClassFn S' (la₂ i)) →
      Htpy R 0 (toTens H χ ∘ leviZeta X S' _ _ f (prodKer c₁ c₂) fun x y => ∑ i, la₁ i x * la₂ i y)
        (⇑(∑ i, TensorProduct.map (X.zeta S' c₁ (la₁ i) H.low) (X.zeta S' c₂ (la₂ i) (X.one S χ))) ∘ toTens H χ) :=
  (LeviKunneth.exists_fund n X).imp fun _ k => ⟨k.1, fun _ _ _ _ h _ _ a b _ _ _ _ => LeviKunneth.kunneth k.1 k.2 h a b⟩

end ArtinAllFields.Bd
