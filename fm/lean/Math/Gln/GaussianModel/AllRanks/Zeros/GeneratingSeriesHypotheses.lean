import Gln.GaussianModel.AllRanks.Zeros.LabelContinuity

noncomputable section
namespace Grand.Zero
open Limit Tube Zeta 𝔸 Filter Topology
open RamanujanBound.Cusp (GA global)
open Grand.Cusp (detNorm detNorm_pos)
open scoped SchwartzMap
variable {n k M : ℕ} [HasField n] {P ι B : Type} [Setting n P] {N : Window} [NormedAddCommGroup B] [NormedSpace ℂ B]

def term (F Z : ι → Test (Fin n × Fin k) B) (a : ι) (γ : GA k (Fld n)) : B := theta (F a).mat γ - Real.log (detNorm γ) • theta (Z a).mat γ

def upTo (F Z : ℤ × ι → Test (Fin n × Fin k) B) (j : ℤ) (γ : GA k (Fld n)) : B := ∑' a : {a : ℤ × ι // a.1 < j}, term F Z a γ

structure Closed (F Z : ℤ × ι → Test (Fin n × Fin k) B) : Prop where
  main : Family F
  log : Family Z
  total (γ) : ∑' a, term F Z a γ = 0

def faces (f : Bool) (F : ℤ × ι → Test (Fin n × Fin (k + 1)) B) : GA k (Fld n) → B := thetas fun a : {a : ℤ × ι // a.1 < 0} => face f (F a).mat

def jump (U : Chart n N) (j : ℤ) (p : P) : ℝ := U.E (fun x => exactCut N (j + 1) 0 (U.datum.ball x) - exactCut N j 0 (U.datum.ball x)) (chain p)

structure StandsIn (N : Window) (u : ℝ → P → ℝ) (v : P → ℝ) : Prop where
  tame : BoundedTame id u
  eq (R p) : chain p ∈ Omega N R → u R p = v p

variable [NeZero M] (h : 3 ≤ (Window.sym M).size) (Ψ : Test (Fin n × Fin (frank n)) ℂ)

structure IsLocal (B : Space P) (F Z : ℤ × Index n (.sym M) → Test (Fin n × Fin (frank n)) B) (x : Index n (.sym M) → ℤ → P → ℝ) : Prop where
  cut (i j) : (Chart.of h i).Adapted j → Tame (x i j) ∧ ∀ p, (Chart.of h i).IsSharp (chain p) → x i j p = (Chart.of h i).cutTime j (chain p)
  log (i j γ) : ∃ (w : P → ℂ) (Y : Class P), B.incl (theta (Z (j, i)).mat γ) = cls (z (P := P)) * cls (fun p => w p * jump (.of h i) j p) * Y
  restrict (i j) (D : P → ℝ) : (Chart.of h i).Adapted j → (Chart.of h i).Supports D → ∃ (B' : Space P) (G : Test (Fin n × Fin (frank n)) B'), ∀ γ,
    cls D * B.incl (upTo F Z j γ) = B'.incl (theta G.mat γ) - (Real.log (detNorm γ) / fdeg n : ℂ) •
      (cls (z (P := P)) * cls (fun p => value (.of h i) (theta (chartTest (.of h i) Ψ).mat γ) p * D p) * cls (x i j) ^ (frank n - 1))
  flux (i j γ W) (X Y : Class P) :
    (∀ D : P → ℂ, (Chart.of h i).Supports D → cls D * X = cls (z (P := P)) * cls (fun p => value (.of h i) W p * D p) * Y) →
    X * B.incl (theta (F (j, i)).mat γ) = X * (cls (fun p : P => value (.of h i) (theta (chartTest (.of h i) Ψ).mat γ) p * jump (.of h i) j p) *
      ∑ a ∈ Finset.range (frank n), cls (x i (j + 1)) ^ a * cls (x i j) ^ (frank n - 1 - a))

structure Generates (𝒜 : GA (frank n) (Fld n) → Class P) : Prop where
  orders : AllOrders (frank n - 1) fun B => ∃ F Z : ℤ × Index n (.sym M) → Test (Fin n × Fin (frank n)) B, Closed F Z ∧ ∀ γ, B.incl (upTo F Z 0 γ) = 𝒜 γ
  terms : ∃ B F Z x, IsLocal h Ψ B F Z x ∧ Closed F Z ∧ ∀ γ, B.incl (upTo F Z 0 γ) = 𝒜 γ
  hodge (f : Bool) (φ : 𝓢(Euc (Fin n), ℝ)) : ∃ (B : Space P) (F Z : ℤ × Index n (.sym M) → Test (Fin n × Fin (frank n + 1)) B) (u : ℝ → P → ℝ),
    Closed F Z ∧ SparseFaces F ∧ SparseFaces Z ∧
    StandsIn (.sym M) u (fun p => if f then -hodge' (.sym M) 0 φ (chain p) else Tube.hodge (exactCut (.sym M) 0 0) φ (chain p)) ∧ ∀ γ,
      B.incl (faces f Z γ) = (φ 0 / fdeg n : ℂ) • (cls (if f then z' else z : P → ℝ) * 𝒜 γ) ∧
      Tendsto (fun R => cls (u R) * 𝒜 γ) atTop (𝓝 (B.incl (faces f F γ - Real.log (detNorm γ) • faces f Z γ)))

variable (P) in
class HasSeries : Prop where
  out {M : ℕ} [NeZero M] (h : 3 ≤ (Window.sym M).size) {ℓ} {Ψ : Test (Fin n × Fin (frank n)) ℂ} :
    Admissible ℓ Ψ → (∀ i, ℓ i ∣ M) → Ψ.level ∣ M → fieldLevel n ∣ M → ∃ 𝒜, Generates (P := P) h Ψ 𝒜

end Grand.Zero
