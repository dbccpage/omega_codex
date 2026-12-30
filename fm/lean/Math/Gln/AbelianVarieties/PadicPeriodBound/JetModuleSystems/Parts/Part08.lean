import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.DividedDerivatives.Defs

open MvPolynomial Matrix WittVector Fintype
noncomputable section
namespace MumfordTateTateForms.AW
open MumfordTateTateForms.AS (hd)
variable (q : ℕ) [Fact q.Prime] (w : ℕ) {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
abbrev Pu (σ R : Type) [CommRing R] := MvPolynomial (σ × Fin w) R
def wt : σ × Fin w → ℕ := fun x => q ^ (x.2 : ℕ)
def UU (R : Type) [CommRing R] (e : σ) : WittVector q (Pu w σ R) := .mk q fun i => if h : i < w then X (e, ⟨i, h⟩) else 0
def tau (c : Matrix σ σ (WittVector q R)) (b : σ → WittVector q R) : Pu w σ R →ₐ[R] Pu w σ R :=
  aeval fun x => (∑ e, .map C (c x.1 e) * UU q w R e + .map C (b x.1)).coeff x.2
def VI (R : Type) [CommRing R] (j : ℕ) : Ideal (WittVector q R) := RingHom.ker (WittVector.truncate j)
def Fil (d : ℕ → AddSubgroup R) : Prop := Monotone d ∧ 1 ∈ d 0 ∧ ∀ i j, ∀ x ∈ d i, ∀ y ∈ d j, x * y ∈ d (i + j)
def FD (d : ℕ → AddSubgroup R) (δ : ℕ) (x : WittVector q R) : Prop := ∀ i < w, x.coeff i ∈ d (δ * q ^ i)
def gam (σ R : Type) [CommRing R] : Pu w σ R →ₐ[R] Pu w σ R := aeval fun x => ghostComponent x.2 (UU q w R x.1)
def aff (g : ℕ → Matrix σ σ R) (a : ℕ → σ → R) : Pu w σ R →ₐ[R] Pu w σ R :=
  aeval fun x => ∑ e, C (g x.2 x.1 e) * X (e, x.2) + C (a x.2 x.1)
def n1 {τ : Type} (N : RingSeminorm R) (p : MvPolynomial τ R) : ℝ := ∑ m ∈ p.support, N (p.coeff m)

def TauStmt : Prop := ∀ (σ R : Type) [Fintype σ] [DecidableEq σ] [CommRing R] (c c' : Matrix σ σ (WittVector q R)) b b',
  tau q w (1 : Matrix σ σ (WittVector q R)) 0 = AlgHom.id _ _ ∧ (tau q w c' b').comp (tau q w c b) = tau q w (c * c') (c *ᵥ b' + b) ∧
  ((∀ x y, c x y - c' x y ∈ VI q R w) → (∀ x, b x - b' x ∈ VI q R w) → tau q w c b = tau q w c' b') ∧
  (∀ p, weightedTotalDegree (wt q w) (tau q w c b p) ≤ weightedTotalDegree (wt q w) p) ∧
  (tau q w c b).comp (gam q w σ R) = (gam q w σ R).comp (aff w (fun l => c.map (ghostComponent l)) fun l e => ghostComponent l (b e)) ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S) p,
    MvPolynomial.map f (tau q w c b p) = tau q w (c.map (WittVector.map f)) (fun e => .map f (b e)) (MvPolynomial.map f p)) ∧
  ((q : R) = 0 → IsUnit (c.map (·.coeff 0)) → ∃ c₁ : Matrix σ σ (WittVector q R), ∀ x y, (c * c₁ - 1) x y ∈ VI q R w ∧ (c₁ * c - 1) x y ∈ VI q R w) ∧
  (∀ (d : ℕ → AddSubgroup R) (δ : ℕ), Fil d → (∀ x y, FD q w d δ (c x y)) → (∀ x, FD q w d δ (b x)) →
    ∀ m m', (tau q w c b (monomial m 1)).coeff m' ∈ d (δ * Finsupp.weight (wt q w) m)) ∧
  ∀ (N : RingSeminorm R) (H : ℝ), N 1 ≤ 1 → (∀ y, N (q * y) = q * N y) → 1 ≤ H →
    (∀ l < w, ∀ x, N (ghostComponent l (b x)) ≤ H ^ q ^ l ∧ ∀ y, N (ghostComponent l (c x y)) ≤ H ^ q ^ l) →
    ∀ m, n1 N (tau q w c b (monomial m 1)) ≤ ((card σ + 1) * q * H) ^ Finsupp.weight (wt q w) m
def GhostStmt : Prop := ∀ (σ R : Type) [Fintype σ] [DecidableEq σ] [CommRing R],
  (∀ p, weightedTotalDegree (wt q w) (gam q w σ R p) ≤ weightedTotalDegree (wt q w) p) ∧
  ((∀ y : R, q * y = 0 → y = 0) → Function.Injective (gam q w σ R)) ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S) p, MvPolynomial.map f (gam q w σ R p) = gam q w σ S (MvPolynomial.map f p)) ∧
  ∀ m, ∃ p, weightedTotalDegree (wt q w) p ≤ Finsupp.weight (wt q w) m ∧ gam q w σ R p = monomial m ((q : R) ^ Finsupp.weight (wt q w) m) ∧
    ∀ N : RingSeminorm R, N 1 ≤ 1 → n1 N p ≤ q ^ Finsupp.weight (wt q w) m ∧ n1 N (gam q w σ R (monomial m 1)) ≤ q ^ Finsupp.weight (wt q w) m
def a0 (σ R : Type) [CommRing R] : Ideal (Pu w σ R) := Ideal.span (Set.range fun x => X x ^ q ^ (w - 1 - x.2))
def node (t : σ × Fin w → ℕ → ℤ) (d : σ × Fin w → ℕ) (e : σ) : ℤ := ∑ i : Fin w, t (e, i) (d (e, i)) * q ^ (i : ℕ)
def GridStmt : Prop := ∀ (σ R : Type) [Fintype σ] [DecidableEq σ] [CommRing R] (k : ℕ),
  (∀ t : σ × Fin w → ℕ → ℤ, (q : R) = 0 → (∀ x, ∀ i ≤ k, ∀ j < i, ¬(q : ℤ) ∣ t x i - t x j) → ∀ y : (σ × Fin w → ℕ) → Pu w σ R,
    ∃ p, weightedTotalDegree (wt q w) p ≤ q ^ (w - 1) * k ∧ ∀ d, ∑ x, d x + card σ * w ≤ k →
      tau q w 1 (fun e => (node q w t d e : WittVector q R)) p - y d ∈ a0 q w σ R) ∧
  (k - (card σ * w) ^ 2 : ℝ) * Nat.card {m : σ × Fin w →₀ ℕ // Finsupp.weight (wt q w) m ≤ q ^ (w - 1) * k} ≤
    k * Nat.card {d : σ × Fin w → ℕ // ∑ x, d x + card σ * w ≤ k} * ∏ x : σ × Fin w, (q : ℝ) ^ (w - 1 - x.2) ∧
  (∀ p, p ∈ a0 q w σ R ↔ ∀ m : σ × Fin w →₀ ℕ, (∀ x, m x < q ^ (w - 1 - x.2)) → p.coeff m = 0) ∧
  ∀ e, ∀ l < w, ghostComponent l (UU q w R e) ^ (w * q ^ (w - 1 - l)) ∈ a0 q w σ R
def PartsDef42 : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] (k : ℕ) (t : ι → ℕ → F) (g : MvPolynomial ι F), g ≠ 0 →
  (∀ x, ∀ i ≤ k, ∀ j < i, t x i ≠ t x j) →
  k * Nat.card {d : ι → ℕ // ∑ x, d x ≤ k ∧ eval (fun x => t x (d x)) g = 0} ≤ card ι * g.totalDegree * Nat.card {d : ι → ℕ // ∑ x, d x ≤ k}
def PartsDef39 : Prop := ∀ (R : Type) [CommRing R],
  (∀ j x, x ∈ VI q R j ↔ ∀ i < j, x.coeff i = 0) ∧
  (∀ (x : WittVector q R) (a : ℕ → R), (∀ l < w, (q : R) ^ (l + 1) ∣ a l - ghostComponent l x) →
    ∃ y : WittVector q R, ∀ l < w, ghostComponent l y = a l ∧ (q : R) ∣ y.coeff l - x.coeff l) ∧
  ((∀ y : R, q * y = 0 → y = 0) → ∀ x : WittVector q R, (∀ l < w, ghostComponent l x = 0) → x ∈ VI q R w) ∧
  ((q : R) = 0 → (∀ i j, VI q R i * VI q R j ≤ VI q R (i + j)) ∧ (q : WittVector q R) ∈ VI q R 1) ∧
  (∀ (S ι : Type) [CommRing S] (f : R →+* S) (ε : ι → R) j, Function.Surjective f →
    ∀ x ∈ VI q S j ⊔ Ideal.span (Set.range fun i => teichmuller q (f (ε i))), ∃ y : WittVector q R, WittVector.map f y = x ∧
      ∀ l < j, ghostComponent l y ∈ Ideal.span (Set.range fun i => ε i ^ q ^ l)) ∧
  ∀ d : ℕ → AddSubgroup R, Fil d →
    (∀ δ δ' x y, FD q w d δ x → (FD q w d δ y → FD q w d δ (x + y) ∧ FD q w d δ (x - y)) ∧ (FD q w d δ' y → FD q w d (δ + δ') (x * y))) ∧
    (∀ (τ : Type) (g : MvPolynomial τ ℤ) (x : τ → WittVector q R) δ, (∀ i, FD q w d δ (x i)) → FD q w d (δ * g.totalDegree) (aeval x g)) ∧
    ((∀ i y, (q : R) * y ∈ d i → y ∈ d i) → ∀ δ x, (∀ l < w, ghostComponent l x ∈ d (δ * q ^ l)) → FD q w d δ x)
def DworkPartsDef5 : Prop := ∀ (R : Type) [CommRing R] (F : R →+* R), (∀ y : R, q * y = 0 → y = 0) → (∀ y, (q : R) ∣ F y - y ^ q) →
  ∃ s : R →+* WittVector q R, (∀ y l, ghostComponent l (s y) = F^[l] y) ∧ (∀ y, s y - teichmuller q y ∈ VI q R 1) ∧
    (∀ y, F y = y ^ q → s y = teichmuller q y) ∧ ∀ y, s (F y) = WittVector.map F (s y)
def TayStmt : Prop := ∀ (A R τ : Type) [CommRing A] [CommRing R] [Fintype τ] (φ : A →+* WittVector q R) (N : Ideal (WittVector q R))
  (g : MvPolynomial τ A) (x y : τ → WittVector q R) (j : ℕ), (q : R) = 0 → (∀ i, x i - y i ∈ VI q R 1 ⊔ N) →
  (∀ α, α.degree < j → eval₂ φ y (hd α g) ∈ VI q R (j - α.degree) ⊔ N) → ∀ β, eval₂ φ x (hd β g) ∈ VI q R (j - β.degree) ⊔ N
def W2Stmt : Prop := PartsDef42 ∧ ∀ (q : ℕ) [Fact q.Prime], DworkPartsDef5 q ∧ TayStmt q ∧ ∀ w, TauStmt q w ∧ GhostStmt q w ∧ GridStmt q w ∧ PartsDef39 q w
end MumfordTateTateForms.AW
