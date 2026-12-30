import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Chart.Stages

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B PadicSections.O

def HasCentreAndDiscCharts {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) : Prop :=
  ∃ (d : ℕ) (e0 : Fin D.C.h → ℤ_[D.q]) (ρ : ℝ) (chartPlaces₂ : Fin d → HPlace D.C.E D.C.FZ)
    (tpar : Fin d → D.C.FZ) (cexp : Fin d → Fin D.C.h → ℕ → D.C.E)
    (bred : Fin d → HPlace (IsLocalRing.ResidueField ((PadicComplexInt D.q).comap D.C.io)) D.C.Fb)
    (S : Finset D.C.E),
    (d : ℤ) = 2 * D.C.G.genus - 2 ∧ 0 < ρ ∧ ρ ≤ ‖(D.q : ℂ_[D.q])‖ ∧
    (∀ i i', i ≠ i' → bred i = bred i' →
      ∃ c' : D.C.E, tpar i' = tpar i - algebraMap D.C.E D.C.FZ c' ∧ ρ < ‖D.C.io c'‖) ∧
    (∀ i, (chartPlaces₂ i).deg = 1 ∧ D.C.G.RedAt (chartPlaces₂ i) (bred i) ∧ tpar i ∈ D.C.G.discRing2 (bred i) ∧
      IsUnif (bred i) (D.C.G.red (tpar i)) ∧ IsUnif (chartPlaces₂ i) (tpar i) ∧
      ∀ j, IsFormSer (chartPlaces₂ i) (tpar i) (B.et j) (cexp i j)) ∧
    (∀ i j n, ‖D.C.io (cexp i j n)‖ ≤ 1) ∧
    (∀ i, ∃ t0 : ℂ_[D.q], ‖t0‖ ≤ ρ ∧
      (fun j => PadicIntToPadicComplex₇ (e0 j)) ⬝ᵥ L6_ev (fun n => B.Peᵀ *ᵥ fun j => D.C.io (cexp i j n)) t0 = 0 ∧
      (fun j => PadicIntToPadicComplex₇ (e0 j)) ⬝ᵥ
        L6_ev (VectorSeriesDerivative (fun n => B.Peᵀ *ᵥ fun j => D.C.io (cexp i j n))) t0 ≠ 0 ∧
      ∀ t : ℂ_[D.q], ‖t‖ ≤ ρ →
        (fun j => PadicIntToPadicComplex₇ (e0 j)) ⬝ᵥ L6_ev (fun n => B.Peᵀ *ᵥ fun j => D.C.io (cexp i j n)) t = 0 →
        t = t0) ∧
    FormNonvanishingAtReducedPoint D.C B.et B.Pe e0 ∧
    ∀ γ : D.C.Γ, D.C.IsIsom γ → (∀ c ∈ S, D.C.sE γ c = c) →
      ∀ i, HPlace.push (D.C.act γ) (chartPlaces₂ i) = chartPlaces₂ i ∧ (D.C.act γ).σ (tpar i) = tpar i

def HasLocalDivisorExpansion {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) : Prop :=
  ∀ (d : ℕ) (chartPlaces₂ : Fin d → HPlace D.C.E D.C.FZ), (∀ i, (chartPlaces₂ i).deg = 1) →
  ∃ (gZ M0 : ℕ) (Qpl : Fin gZ → HPlace D.C.E D.C.FZ) (tQ : Fin gZ → D.C.FZ)
    (cexpQ : Fin gZ → Fin D.C.h → ℕ → D.C.E)
    (Qred : Fin gZ → HPlace (IsLocalRing.ResidueField ((PadicComplexInt D.q).comap D.C.io)) D.C.Fb)
    (Rpl : Fin d → Fin gZ → HPlace D.C.E D.C.FZ) (rR : Fin d → Fin gZ → D.C.E)
    (kfun : Fin d → D.C.FZ) (cexp0 : Fin D.C.h → ℕ → D.C.E) (S : Finset D.C.E),
    0 < M0 ∧ Function.Injective Qpl ∧
    (∀ a, (Qpl a).deg = 1 ∧ D.C.G.RedAt (Qpl a) (Qred a) ∧ tQ a ∈ D.C.G.discRing2 (Qred a) ∧
      IsUnif (Qred a) (D.C.G.red (tQ a)) ∧ IsUnif (Qpl a) (tQ a) ∧
      ∀ j, IsFormSer (Qpl a) (tQ a) (B.et j) (cexpQ a j)) ∧
    (∀ i a, (Rpl i a).deg = 1 ∧ D.C.G.RedAt (Rpl i a) (Qred a) ∧
      (Rpl i a).1.valuation (tQ a - algebraMap D.C.E D.C.FZ (rR i a)) < 1 ∧
      ‖D.C.io (rR i a)‖ ≤ ‖(D.q : ℂ_[D.q])‖) ∧
    (∀ i, kfun i ≠ 0 ∧ IsDivOf D.C.E D.C.FZ (kfun i)
      ((M0 : ℤ) • (Finsupp.single (chartPlaces₂ i) 1 - Finsupp.single (D.C.xs 0) 1) -
        ∑ a, Finsupp.single (Rpl i a) (1 : ℤ) + ∑ a, Finsupp.single (Qpl a) (1 : ℤ))) ∧
    (IsUnif (D.C.xs 0) (D.C.t0 - algebraMap D.C.E D.C.FZ (D.C.tx 0)) ∧
      ∀ j, IsFormSer (D.C.xs 0) (D.C.t0 - algebraMap D.C.E D.C.FZ (D.C.tx 0)) (B.et j) (cexp0 j)) ∧
    (∀ a j n, ‖D.C.io (cexpQ a j n)‖ ≤ 1) ∧ (∀ j n, ‖D.C.io (cexp0 j n)‖ ≤ 1) ∧
    ∀ γ : D.C.Γ, D.C.IsIsom γ → (∀ c ∈ S, D.C.sE γ c = c) →
      (∀ a, HPlace.push (D.C.act γ) (Qpl a) = Qpl a ∧ (D.C.act γ).σ (tQ a) = tQ a) ∧
      ∀ i a, D.C.sE γ (rR i a) = rR i a

def FrobeniusIsometriesExist {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] (D : L0Data K F)
    (B : PadicSections.K.FormsClassesData D.C.io D.C.G D.C.h) : Prop :=
  ∀ S : Finset D.C.E, ∃ (ph : RingAut ℂ_[D.q]) (ps : ℕ → RingAut ℂ_[D.q])
    (A : ℕ → Matrix (Fin D.C.h) (Fin D.C.h) ℤ_[D.q]),
    (∀ x, ‖ph x‖ = ‖x‖) ∧
    (∀ x : ℚ_[D.q], ph (algebraMap ℚ_[D.q] ℂ_[D.q] x) = algebraMap ℚ_[D.q] ℂ_[D.q] x) ∧
    (∀ x : ℂ_[D.q], ‖x‖ ≤ 1 → ‖ph x - x ^ D.q‖ < 1) ∧
    ∀ m : ℕ, (∃ γ : D.C.Γ, D.C.IsIsom γ ∧ (∀ c ∈ S, D.C.sE γ c = c) ∧
        ∀ x : D.C.E, ps m (D.C.io x) = D.C.io (D.C.sE γ x)) ∧
      ps m D.C.tt = D.C.tt ∧ (∀ x, ‖ps m x‖ = ‖x‖) ∧
      (∀ x : ℚ_[D.q], ps m (algebraMap ℚ_[D.q] ℂ_[D.q] x) = algebraMap ℚ_[D.q] ℂ_[D.q] x) ∧
      B.Pe.map (ps m) = B.Pe * (A m).map PadicIntToPadicComplex₇ ∧
      (∃ M, A m = 1 + ((D.q : ℤ_[D.q]) ^ m) • M) ∧ A m ≠ 1

end Y
end PadicSections
