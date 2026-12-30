import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Action
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Fractions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SupersingularCoverCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ClassicalVectorsCauchy
noncomputable section
open Filter Topology Function
open scoped Nat
namespace ArtinSoluble.L.Loc.Curve
open C.Rec
variable {p : ℕ} [Fact p.Prime] (𝔈 : Curve p) (s t : Bool)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem isZeros : (𝔈.disc ι).IsZeros (fun i x => 𝔈.coord s s (x i)) (𝔈.pt s) := ClassicalVectors.isZeros 𝔈 s
theorem coord_mem (i : ι) : (fun x => 𝔈.coord s t (x i)) ∈ (𝔈.disc ι).hol := ClassicalVectors.coord_mem 𝔈 s t i

abbrev Ok (Ψ : (ι → Q2 p) → ℂ_[p]) (g : (ι → 𝔈.X) → ℂ_[p]) : Prop :=
  (𝔈.disc ι).IsRationalFractionData (fun i x => 𝔈.coord s s (x i)) (𝔈.pt s) Ψ g

variable {𝔈 s} {Ψ : (ι → Q2 p) → ℂ_[p]} {g : (ι → 𝔈.X) → ℂ_[p]}

theorem ok_of_mem_hol (h : IsCc Ψ) (hg : g ∈ (𝔈.disc ι).hol) : 𝔈.Ok s Ψ g := ⟨𝔈.isZeros s, h.1, h.2, Disc.hol_le_ratOn hg⟩
theorem isRationalFractionData_lin (h : 𝔈.Ok s Ψ g) {A : Matrix ι ι (Q2 p)} (hA : IsUnit A) : 𝔈.Ok s (Ψ ∘ A.mulVec) (g ∘ 𝔈.lin A) := ClassicalVectors.isRationalFractionData_lin h hA

theorem pull_cls (h : 𝔈.Ok s Ψ g) {A : Matrix ι ι (Q2 p)} (hA : IsUnit A) (P : MvPolynomial ι ℂ_[p]) :
    𝔈.pull A (𝔈.cls s Ψ g P) =
      (e2 s A.det)⁻¹ • 𝔈.cls s (Ψ ∘ A.mulVec) (g ∘ 𝔈.lin A) (linSubst (A⁻¹.transpose.map (e2 s)) P) := ClassicalVectors.pull_cls h hA P
theorem pull_add_cls (h : 𝔈.Ok s Ψ g) (k : ι → Q2 p) (P : MvPolynomial ι ℂ_[p]) :
    (𝔈.disc ι).pull (𝔈.disc ι) (· + 𝔈.pt s k) (𝔈.cls s Ψ g P) =
      𝔈.cls s (fun a => Ψ (a + k)) (fun x => g (x + 𝔈.pt s k)) P := ClassicalVectors.pull_add_cls h k P
theorem cls_weil (h : 𝔈.Ok s Ψ g) (u : ι → Q2 p) (P : MvPolynomial ι ℂ_[p]) :
    𝔈.cls s Ψ ((fun x => ∏ i, 𝔈.E (x i) (𝔈.pt (!s) u i)) * g) P =
      𝔈.cls s (fun k => psi 𝔈.toRoots (u ⬝ᵥ k) * Ψ k) g (MvPolynomial.aeval (fun i => .X i + .C (e2 s (u i))) P) := ClassicalVectors.cls_weil h u P

theorem cls_equiv (h : 𝔈.Ok s Ψ g) (e : ι ≃ κ) (P : MvPolynomial ι ℂ_[p]) (a : Pole p κ) :
    𝔈.cls s (fun k => Ψ (k ∘ e)) (fun x => g (x ∘ e)) (MvPolynomial.rename e P) a = 𝔈.cls s Ψ g P (subPole e a) := ClassicalVectors.cls_equiv h e P a
theorem cls_sigma {I : κ → Type} [∀ w, Fintype (I w)] [∀ w, DecidableEq (I w)] {Ψ : ∀ w, (I w → Q2 p) → ℂ_[p]}
    {g : ∀ w, (I w → 𝔈.X) → ℂ_[p]} (h : ∀ w, 𝔈.Ok s (Ψ w) (g w)) (P : ∀ w, MvPolynomial (I w) ℂ_[p]) (a : Pole p (Σ w, I w)) :
    𝔈.cls s (fun k => ∏ w, Ψ w (k ∘ Sigma.mk w)) (fun x => ∏ w, g w (x ∘ Sigma.mk w))
      (∏ w, MvPolynomial.rename (Sigma.mk w) (P w)) a = ∏ w, 𝔈.cls s (Ψ w) (g w) (P w) (subPole (Sigma.mk w) a) := 
  (ClassicalVectors.cls_prod κ Sigma.mk bijective_id h).2 P a
theorem cls_pi {Ψ : ι → (Unit → Q2 p) → ℂ_[p]} {g : ι → (Unit → 𝔈.X) → ℂ_[p]} (h : ∀ i, 𝔈.Ok s (Ψ i) (g i))
    (P : ι → MvPolynomial Unit ℂ_[p]) (a : Pole p ι) :
    𝔈.cls s (fun k => ∏ i, Ψ i fun _ => k i) (fun x => ∏ i, g i fun _ => x i) (∏ i, MvPolynomial.rename (fun _ => i) (P i)) a =
      ∏ i, 𝔈.cls s (Ψ i) (g i) (P i) (subPole (fun _ => i) a) := 
  (ClassicalVectors.cls_prod ι (fun i (_ : Unit) => i) (Equiv.sigmaPUnit ι).bijective h).2 P a

theorem cls_cauchy {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (m : ℕ) {c : ℚ → ℂ_[p]}
    (hc : Tendsto (fun e : ℚ => ‖c e‖ * ρ ^ (e : ℝ)) cofinite (𝓝 0))
    (h : ∀ e : ℚ, ∑' b, 𝔈.D.coeff (𝔈.coord s s ^ (m + 1)) b * c (e - b ()) = if e = 0 then 1 else 0) (a : Pole p Unit) :
    𝔈.cls s (Set.indicator {k | 𝔈.D.rad (k () • 𝔈.ξ s) < ρ} 1) 1 (.X () ^ m) a = m ! * c (-a.e ()) := 
  ClassicalVectors.cls_cauchy h0 h1 m hc h a

end ArtinSoluble.L.Loc.Curve
