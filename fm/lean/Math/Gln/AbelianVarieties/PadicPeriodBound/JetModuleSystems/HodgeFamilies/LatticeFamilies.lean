import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part01
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.PolynomialFractions.Defs

open Matrix MvPolynomial Filter Topology Complex

noncomputable section
namespace MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.AE (U o Hol Pv)
open MumfordTateTateForms.Q (md)
open MumfordTateTateForms.T (Over Frob)

variable {m n k : ℕ}
structure Fam (m n k : ℕ) where
  M : ℕ
  c : ℕ
  d : ℕ
  M_ne : M ≠ 0
  De : MvPolynomial (Fin m) ℤ
  s₀ : R m
  s : R m
  s_eq : s = X none * s₀ * rename some De
  sep : ∀ (F : Type) [Field F] (v : Fin m → F), (M : F) ≠ 0 → aeval v De ≠ 0 → (line v (X none * s₀)).Separable ∧ (line v s₀).natDegree = d
  x : U s
  x_int : ∃ a : Option (Fin m) → ℤ, ∀ i, x.1 i = a i
  ρ : FundamentalGroup (U s) x →* GL (Fin n) ℤ
  qu : ∀ κ : ℂ → UniversalCover₂ x, Cusp κ → ∀ g w, 0 < w.im → κ (w + 2 * Real.pi) = g • κ w → ∃ j, j ≠ 0 ∧ IsNilpotent ((ρ g).1 ^ j - 1)
  pure : ∀ (y : UniversalCover₂ x) (W : Submodule ℚ (Fin n → ℚ)), (∀ g, JoinedInLine y (g • y) → ∀ u ∈ W, (ρ g).1.map (↑) *ᵥ u ∈ W) →
    ∃! W' : Submodule ℚ (Fin n → ℚ), IsCompl W W' ∧ ∀ g, JoinedInLine y (g • y) → ∀ u ∈ W', (ρ g).1.map (↑) *ᵥ u ∈ W'
  noinv : ∀ (y : UniversalCover₂ x) (u : Fin n → ℤ), (∀ g, JoinedInLine y (g • y) → (ρ g).1 *ᵥ u = u) → u = 0
  Y : UniversalCover₂ x → Matrix (Fin n) (Fin n) ℂ
  Y_mod : ∀ a b, Mod fun y => Y y a b
  Y_unit : ∀ y, IsUnit (Y y)
  Y_mon : ∀ g y, Y (g • y) * (ρ g).1.map (↑) = Y y
  A : Option (Fin m) → PolynomialFractionsAmbient m n
  A_eq : ∀ i a b y, pd i (Y · a b) y = ((A i).map (aeval y.1.1) * Y y) a b / aeval y.1.1 s ^ c
  flat : ∀ i j, s ^ c • (A j).map (pderiv i) - pderiv i (s ^ c) • A j + A j * A i = s ^ c • (A i).map (pderiv j) - pderiv j (s ^ c) • A i + A i * A j
  log : ∀ a b, (X none * s₀) ^ c ∣ rename some De ^ c * (X none * s₀) * A none a b
  h : Fin n → ℕ
  griffiths_transversality : ∀ i a b, h a + 1 < h b → A i a b = 0
  sum : ∑ a, h a = n * k
  J : Matrix (Fin n) (Fin n) ℤ
  J_ne : J.det ≠ 0
  B : PolynomialFractionsAmbient m n
  B_inv : ∃ (B' : PolynomialFractionsAmbient m n) (j : ℕ), B * B' = ((M : R m) * s) ^ j • 1
  form : ∀ y, (Y y)ᵀ * B.map (aeval y.1.1) * Y y = (aeval y.1.1 s ^ c / (2 * Real.pi * I) ^ (2 * k)) • J.map (↑)
  orth : ∀ a b, 2 * k < h a + h b → B a b = 0
  f : Fin n → ℕ → MvPolynomial (Fin m) ℤ
  f_deg : ∀ a j, (f a j).totalDegree ≤ c * c * (j + 1)
  f_flat : ∀ (S : Type) [CommRing S] (v : Fin m → S) (u : S), M * aeval v De * u = 1 → ∀ i a,
    (line v (s ^ c) : PowerSeries S) * (.mk fun r => i.elim ((r + 1 : S) * (aeval v (f a (r + 1)) * u ^ (c * (r + 2)))) fun i =>
      aeval v (pderiv i (f a r)) * u ^ (c * (r + 1)) - (c * (r + 1) : ℕ) * aeval v (f a r * ((M : MvPolynomial (Fin m) ℤ) * pderiv i De)) * u ^ (c * (r + 1) + 1)) =
    ∑ b, (line v (A i a b) : PowerSeries S) * .mk fun r => aeval v (f b r) * u ^ (c * (r + 1))
  lab : UniversalCover₂ x → Fin n → ℤ
  seed : ∀ y, Near s₀ y → ∀ a, At (((M : MvPolynomial (Fin m) ℤ) * De) ^ c) (f a) y ((Y y *ᵥ fun b => (lab y b : ℂ)) a)
  spans : ∀ y, Submodule.span ℤ (lab '' {y' | JoinedInLine y y' ∧ Near s₀ y'}) = ⊤
  e : ℤ
  e_ne : e ≠ 0
  pr : Matrix (Fin n × Fin n) (Fin n × Fin n) ℤ
  pr_eq : ∀ (y : UniversalCover₂ x) (Z : Matrix (Fin n) (Fin n) ℤ), (∀ g, JoinedInLine y (g • y) → ap pr (ρ g).1 = e • (ρ g).1 ∧ ((ap pr Z - e • Z) * (ρ g).1).trace = 0) ∧
    (ap pr Z).map (Int.cast : ℤ → ℚ) ∈ Submodule.span ℚ ((fun g => (ρ g).1.map (Int.cast : ℤ → ℚ)) '' {g | JoinedInLine y (g • y)})
  Pr : Matrix (Fin n × Fin n) (Fin n × Fin n) (R m)
  Pr_eq : ∀ y Z, ap (Pr.map (aeval y.1.1)) (Y y * Z * (Y y)⁻¹) = aeval y.1.1 s ^ c • (Y y * ap (pr.map (↑)) Z * (Y y)⁻¹)

namespace Fam
variable (Δ : Fam m n k)
open Classical in
structure Short (N b η : ℕ) where
  G : Subgroup (GL (Fin n) (ZMod N))
  [fin : Fintype G]
  ρ : FundamentalGroup (U Δ.s) Δ.x →* G
  ρ_eq : ∀ γ, (ρ γ).1.1 = md N (Δ.ρ γ).1
  nrm : ∀ (y : UniversalCover₂ Δ.x) (g : G) γ, JoinedInLine y (γ • y) → ∃ γ', JoinedInLine y (γ' • y) ∧ ρ γ' = g * ρ γ * g⁻¹
  projection_conj_equivariant : ∀ (g : G) Z, ap (Δ.pr.map (↑)) (g.1.1 * Z * g.1⁻¹.1) = g.1.1 * ap (Δ.pr.map (↑)) Z * g.1⁻¹.1
  h : G → G → UniversalCover₂ Δ.x → ℂ
  hol : ∀ j g, Hol (h j g)
  mon : ∀ j g γ y, h j g (γ • y) = h j (g * ρ γ) y
  le : ∀ j g y, ‖h j g y‖ ≤ Real.exp b * (1 + ‖y.1.1‖) ^ b
  int : ∀ j, ∃ Q : Polynomial (R m), Q.Monic ∧ ∀ g y, Q.eval₂ (aeval y.1.1).toRingHom (h j g y) = 0
  deck : ∀ (P : MvPolynomial (G × G) ℤ) (a : Fin n → ZMod N), ∃ (q : R m) (t : ℕ → MvPolynomial (Fin m) ℤ) (c₁ : ℕ), q ≠ 0 ∧
    (∀ j, (t j).totalDegree ≤ Δ.c * Δ.c * (j + 1) + c₁) ∧ ∀ y, Near Δ.s₀ y → At (((Δ.M : MvPolynomial (Fin m) ℤ) * Δ.De) ^ Δ.c) t y
      (aeval y.1.1 q * ∑ g : G with g.1.1 *ᵥ (fun i => (Δ.lab y i : ZMod N)) = a, aeval (fun j => h j.1 (j.2 * g) y) P)
  deckJ : ∀ (P : MvPolynomial (G × G × List (Option (Fin m))) ℤ) (a : Fin n → ZMod N), ∃ (c₀ : ℤ) (e c₁ : ℕ) (t : ℕ → MvPolynomial (Fin m) ℤ), c₀ ≠ 0 ∧
    (∀ j, (t j).totalDegree ≤ Δ.c * Δ.c * (j + 1) + c₁) ∧ ∀ y, Near Δ.s₀ y → At (((Δ.M : MvPolynomial (Fin m) ℤ) * Δ.De) ^ Δ.c) t y
      (c₀ * aeval y.1.1 Δ.s ^ e * ∑ g : G with g.1.1 *ᵥ (fun i => (Δ.lab y i : ZMod N)) = a, aeval (fun j => j.2.2.foldr pd (h j.1 (j.2.1 * g)) y) P)
  sep : ∀ γ : G, (∀ j g, h j (g * γ) (o Δ.x) = h j g (o Δ.x)) → γ = 1
  rank : η * (Fintype.card G - (Matrix.of fun g j => h j g (o Δ.x)).rank) ≤ Fintype.card G

namespace Short
variable {Δ} {N b η : ℕ} (Λ : Δ.Short N b η)
def Int (u : Λ.G → UniversalCover₂ Δ.x → ℂ) : Prop := (∀ g, Hol (u g)) ∧ (∀ g γ y, u g (γ • y) = u (g * Λ.ρ γ) y) ∧
  ∃ Q : Polynomial (R m), Q.Monic ∧ ∀ g y, Q.eval₂ (aeval y.1.1).toRingHom (u g y) = 0
def Tame : Prop := ∀ i u, Λ.Int u → Λ.Int fun g y => (Δ.M : ℂ) ^ b * aeval y.1.1 Δ.s * pd i (u g) y
def Moves (σ : ℂ ≃+* ℂ) (y y' : UniversalCover₂ Δ.x) (γ : Λ.G) : Prop :=
  ∀ j g (L : List (Option (Fin m))), σ (L.foldr pd (Λ.h j g) y) = L.foldr pd (Λ.h j (g * γ)) y'
end Short

structure Tower (l : ℕ) where
  C : ℕ
  Λ : ∀ a, Δ.Short (l ^ a) ((a + 2) ^ C) a
  tame : ∀ a, (Λ a).Tame
  Δ₀ : N.Seeded 2
  simple₀ : A.Simple Δ₀
  T₀ : A.Tower Δ₀ l
  deck₀ : ∀ a, A.Deck (T₀.Λ a)
  det₀ : ∀ g, (Δ₀.ρ g).1.det = 1
  cyc : ∀ p v σ a, p ≠ l → Over p v → Frob p v σ → (T₀.r a σ⁻¹).1.det = p
  χ_eq : ∀ a (σ : ℂ ≃+* ℂ) (ζ : ℂ), ζ ^ l ^ a = 1 → σ ζ = ζ ^ (T₀.r a σ⁻¹).1.det.val
  γ : ∀ a, (ℂ ≃+* ℂ) → UniversalCover₂ Δ.x → UniversalCover₂ Δ.x → (Λ a).G
  mov : ∀ a (σ : ℂ ≃+* ℂ) y y', y'.1.1 = σ ∘ y.1.1 → (Λ a).Moves σ y y' (γ a σ y y') ∧
    (γ a σ y y').1.1ᵀ * md _ Δ.J * (γ a σ y y').1.1 = (T₀.r a σ⁻¹).1.det ^ (2 * k) • md _ Δ.J
  γ_mul : ∀ a (σ σ' : ℂ ≃+* ℂ) y y' y'', y'.1.1 = σ ∘ y.1.1 → y''.1.1 = σ' ∘ y'.1.1 → γ a (σ' * σ) y y'' = γ a σ y y' * γ a σ' y' y''
  γ_one : ∀ a g y, γ a 1 (g • y) y = (Λ a).ρ g
  compat : ∀ {a b : ℕ} (h : l ^ a ∣ l ^ b) (σ : ℂ ≃+* ℂ) y y', y'.1.1 = σ ∘ y.1.1 → (γ b σ y y').1.1.map (ZMod.castHom h _) = (γ a σ y y').1.1
  unr : ∀ p v (y₀ y₀' : UniversalCover₂ Δ.x), Over p v → ∃ c : ∀ a, (Λ a).G, ∀ σ σ' (z z' : Option (Fin m) → ℤ) (y y' : UniversalCover₂ Δ.x), Frob p v σ → Frob p v σ' →
    JoinedInLine y₀ y → JoinedInLine y₀' y' → ¬(p : ℤ) ∣ l * Δ.M * eval z Δ.s → (∀ i, (p : ℤ) ∣ z i - z' i ∧ y.1.1 i = z i ∧ y'.1.1 i = z' i) →
    ∃ g : ∀ a, (Λ a).G, (∀ a, g a * γ a σ' y' y' = γ a σ y y * g a ∧ ∃ δ, JoinedInLine y' (δ • y') ∧ g a = c a * (Λ a).ρ δ) ∧
      ∀ {a b : ℕ} (h : l ^ a ∣ l ^ b), (g b).1.1.map (ZMod.castHom h _) = (g a).1.1
  gen : ∀ a, Subgroup.closure (Set.range (γ a · (o Δ.x) (o Δ.x)) ∪ Set.range (Λ a).ρ) = ⊤
def Tower.χ {Δ : Fam m n k} {l : ℕ} (T : Δ.Tower l) (a : ℕ) (σ : ℂ ≃+* ℂ) : ZMod (l ^ a) := (T.T₀.r a σ⁻¹).1.det

def MatrixCongruentMod₃ {S : Type} [CommRing S] (q : ℕ) (P P' : Matrix (Fin n) (Fin n) S) : Prop := ∀ a b, (q : S) ∣ P a b - P' a b
def fm {S : Type} [CommRing S] (v : Fin m → S) (u : S) (a : Fin n) (j : ℕ) : S := aeval v (Δ.f a j) * u ^ (Δ.c * (j + 1))
structure Phi (p C : ℕ) where
  φ : ℕ → PolynomialFractionsAmbient m n
  deg : ∀ j a b, (φ j a b).totalDegree ≤ C * C * p * j
  step : ∀ j, MatrixCongruentMod₃ (p ^ j) (φ (j + 1)) (Δ.s ^ (C * p) • φ j)
  hor : ∀ j i, MatrixCongruentMod₃ (p ^ j) ((Δ.s ^ Δ.c * expand p Δ.s ^ Δ.c) • (Δ.s • (φ j).map (pderiv i) - ((C * p * j : ℕ) * pderiv i Δ.s) • φ j))
    ((Δ.s * expand p Δ.s ^ Δ.c) • (Δ.A i * φ j) - ((p : R m) * X i ^ (p - 1) * Δ.s ^ (Δ.c + 1)) • (φ j * (Δ.A i).map (expand p)))
  col : ∀ j a b, (p ^ Δ.h b : R m) ∣ φ j a b
  sim : ∀ j, MatrixCongruentMod₃ (p ^ j) (expand p Δ.s ^ Δ.c • ((φ j)ᵀ * Δ.B * φ j)) (((p : R m) ^ (2 * k) * Δ.s ^ (2 * (C * p * j) + Δ.c)) • Δ.B.map (expand p))
  fix : ∀ j (S : Type) [CommRing S] (v : Fin m → S) (u u' : S), (p : S) ^ j = 0 → Δ.M * aeval v Δ.De * u = 1 →
    Δ.M * aeval (v · ^ p) Δ.De * u' = 1 → ∀ a,
    ∑ b, (line v (φ j a b) : PowerSeries S) * .mk (fun i => if p ∣ i then Δ.fm (v · ^ p) u' b (i / p) else 0) =
      (line v (Δ.s ^ (C * p * j)) : PowerSeries S) * .mk (Δ.fm v u a)
def Crys : Prop := ∃ C, ∀ p, C < p → p.Prime → Nonempty (Δ.Phi p C)

variable {Δ} {l p C : ℕ}
def tm (p j : ℕ) (a : Option (Fin m) → ℤ) : R m →+* ℤ := eval (a · ^ p ^ j)
def Tower.Split (T : Δ.Tower l) (F : Δ.Phi p C) (a : Option (Fin m) → ℤ) : Prop :=
  (∀ v σ (y : UniversalCover₂ Δ.x) b, Over p v → Frob p v σ → (∀ i, y.1.1 i = a i) → ap (Δ.pr.map (↑)) (T.γ b σ y y).1.1 = Δ.e • (T.γ b σ y y).1.1) ∧
  ∀ j, MatrixCongruentMod₃ (p ^ j) (ap (Δ.Pr.map (tm p j a)) ((F.φ j).map (tm p j a))) ((Δ.e * tm p j a Δ.s ^ Δ.c) • (F.φ j).map (tm p j a))
def Phi.Tr (F : Δ.Phi p C) (C' : ℕ) (a : Option (Fin m) → ℤ) : Prop := ∃ t : ℤ, |t| ≤ C' * p ^ k ∧
  ∀ j, (p ^ j : ℤ) ∣ ((F.φ j).map (tm p j a)).trace - t * tm p j a Δ.s ^ (C * p * j)
def Tower.Wit (T : Δ.Tower l) : Prop := ∃ C₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∃ C, ∀ᶠ X₀ : ℕ in atTop, ∃ X₁ : ℕ, X₀ ≤ X₁ ∧ X₁ ≤ X₀ ^ C₀ ∧
  X₁ ≤ C₀ * Real.log X₁ * Set.ncard {p : ℕ | p.Prime ∧ p % 4 = 1 ∧ X₁ ≤ p ∧ p ≤ 2 * X₁ ∧ ∃ F : Δ.Phi p C₀, p ^ m ≤ C₀ * Set.ncard {v : Fin m → Fin p |
    ¬(p : ℤ) ∣ eval (fun i => (v i : ℤ)) Δ.De ∧ (∀ z : Fin p, ¬(p : ℤ) ∣ eval (zv (z : ℤ) fun i => v i) Δ.s → T.Split F (zv (z : ℤ) fun i => v i)) ∧
      Set.ncard {z : Fin p | ¬F.Tr C (zv (z : ℤ) fun i => v i)} ≤ ε * p}}

variable (Δ)
def deRhamCoordinates₃ (u : Fin n → ℂ) (y : UniversalCover₂ Δ.x) : Fin n → ℂ := (2 * Real.pi * I)⁻¹ ^ k • u ᵥ* (Δ.Y y)⁻¹
def Hdg (u : Fin n → ℂ) (y : UniversalCover₂ Δ.x) : Prop := ∀ b, k < Δ.h b → Δ.deRhamCoordinates₃ u y b = 0
structure Pol (d t : ℕ) where
  V : Pv d t
  sl : Option (Fin m) → Fin d ⊕ ℚ
  sl_eq : ∀ j, ∃! i, sl i = .inl j
  s_eq : ∃ e : ℤ, e ≠ 0 ∧ ∀ w : Fin d → ℂ, aeval w V.s = e * aeval (fun i => (sl i).elim w (↑)) Δ.s
  η : UniversalCover₂ V.x → UniversalCover₂ Δ.x
  cont : Continuous η
  η_eq : ∀ y i, (η y).1.1 i = (sl i).elim y.1.1 (↑)
  ι : Matrix (Fin t) (Fin n) ℤ
  inj : ∀ a, a ᵥ* ι = 0 → a = 0
  mon : ∀ g, ∃ g', (∀ y, η (g • y) = g' • η y) ∧ ι * (Δ.ρ g').1 = (V.ρ g⁻¹).1ᵀ * ι
  hdg : ∀ y (a : Fin t → ℤ), V.Hdg y (a ·) ↔ Δ.Hdg (fun i => (a ᵥ* ι) i) (η y)
  mod : ∃ c : ℕ, ∀ y (a : Fin t → ℤ), V.Hdg y (a ·) → ‖Δ.deRhamCoordinates₃ (fun i => (a ᵥ* ι) i) (η y)‖ ^ 2 ≤ (2 + ‖V.co y‖) ^ c * (a ⬝ᵥ V.Q *ᵥ a : ℤ)
end Fam

end MumfordTateTateForms.AH
