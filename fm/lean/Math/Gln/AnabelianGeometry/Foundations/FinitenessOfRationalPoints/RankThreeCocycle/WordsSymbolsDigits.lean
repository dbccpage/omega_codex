import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs

namespace PadicSections
namespace B

abbrev WordCombination₃ (E : Type) := List E →₀ ℤ

abbrev WdP (p : ℕ) (E : Type) := List E →₀ ZMod p

def wordWeight {E : Type} (wt : E → ℕ) (l : List E) : ℕ := (l.map wt).sum

def Fil {E : Type} (p : ℕ) (wt : E → ℕ) (n : ℕ) : AddSubgroup (WordCombination₃ E) where
  carrier := {f | ∀ l, (p : ℤ) ^ (n - wordWeight wt l) ∣ f l}
  zero_mem' := fun l => by simp
  add_mem' := fun {a b} ha hb l => by
    rw [Finsupp.add_apply]; exact dvd_add (ha l) (hb l)
  neg_mem' := fun {a} ha l => by
    rw [Finsupp.neg_apply]; exact (dvd_neg).2 (ha l)

def Homog {E : Type} {R : Type} [Zero R] (d : ℕ) (f : List E →₀ R) : Prop :=
  ∀ l ∈ f.support, l.length = d

noncomputable def prj {E : Type} (d : ℕ) (f : WordCombination₃ E) : WordCombination₃ E := f.filter (fun l => l.length = d)

noncomputable def wordWeightPart₂ {E : Type} (wt : E → ℕ) (n : ℕ) (f : WordCombination₃ E) : WordCombination₃ E :=
  f.filter (fun l => wordWeight wt l = n)

noncomputable def red {E : Type} (p : ℕ) (f : WordCombination₃ E) : WdP p E :=
  Finsupp.mapRange (fun c : ℤ => (c : ZMod p)) (by simp) f

noncomputable def vec {E : Type} {R : Type} [Semiring R] (x : Fin 3 → E) (u : Fin 3 → R) :
    List E →₀ R := ∑ k, Finsupp.single [x k] (u k)

noncomputable def wordBracket₂ {E : Type} {R : Type} [Ring R] (x : Fin 3 → E) (u : Fin 3 → R)
    (f : List E →₀ R) : List E →₀ R :=
  ∑ k, u k • (f.mapDomain (fun l => x k :: l) - f.mapDomain (fun l => l ++ [x k]))

def LetterImage {E : Type} (x : Fin 3 → E) (A : Matrix E E ℤ) (u : Fin 3 → ℤ) : E → ℤ :=
  fun e => ∑ k, u k * A e (x k)

def Prim (p : ℕ) (u : Fin 3 → ℤ) : Prop := ∃ k, ¬ (p : ℤ) ∣ u k

structure WeightedWordData (p : ℕ) (w₁ : ℕ) where
  E : Type
  fin : Fintype E
  dec : DecidableEq E
  wt : E → ℕ
  x : Fin 3 → E
  x_inj : Function.Injective x
  x_wt : ∀ k, wt (x k) = w₁
  wt_ge : ∀ e, w₁ ≤ wt e
  P : AddSubgroup (WordCombination₃ E)
  P_deg : ∀ f ∈ P, ∀ d, prj d f ∈ P
  P_wt : ∀ f ∈ P, ∀ n, wordWeightPart₂ wt n f ∈ P
  P_sat : ∀ f : WordCombination₃ E, (p : ℤ) • f ∈ P → f ∈ P
  P_T : ∀ e c, Finsupp.single [e] c ∈ P
  P_nil : ∀ f ∈ P, f [] = 0
  B1a : ∀ u : Fin 3 → ZMod p, u ≠ 0 → ∀ f : WdP p E, Homog 1 f → wordBracket₂ x u f = 0 →
    ∃ t : ZMod p, f = t • vec x u
  B1 : ∀ u : Fin 3 → ZMod p, u ≠ 0 → ∀ d, 2 ≤ d → ∀ f ∈ P, Homog d f →
    wordBracket₂ x u (red p f) = 0 → red p f = 0
  B3i : ∀ d, 2 ≤ d → ∀ h : WdP p E, Homog d h →
    (∀ k : Fin 3, ∃ f : WdP p E, h = wordBracket₂ x (Pi.single k 1) f) → h = 0
  LinearMapCondition : ∀ d, 2 ≤ d → ∀ θ : (Fin 3 → ZMod p) →ₗ[ZMod p] WdP p E,
    (∀ u, ∃ f ∈ P, Homog (d - 1) f ∧ θ u = wordBracket₂ x u (red p f)) → θ (Pi.single 0 1) = 0 →
    (d = 2 → ∃ c : ZMod p, ∀ u, θ u = c • wordBracket₂ x u (vec x (Pi.single 0 (1 : ZMod p)))) ∧
    (3 ≤ d → θ = 0)

attribute [instance] WeightedWordData.fin WeightedWordData.dec

structure WordSymbolFiltration {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (r : ℕ) (F : Type) [Group F] where
  S : ℕ → Subgroup F
  anti : Antitone S
  top : S w₁ = ⊤
  comm : ∀ m, ⁅(⊤ : Subgroup F), S m⁆ ≤ S (m + r)
  sg : ℕ → F → WordCombination₃ Λ.E
  symbol_mem_P : ∀ m, w₁ ≤ m → ∀ f ∈ S m, sg m f ∈ Λ.P
  auxElement_mem : ∀ m, w₁ ≤ m → ∀ f ∈ S m, sg m f ∈ Fil p Λ.wt m
  symbolMul : ∀ m, w₁ ≤ m → ∀ f ∈ S m, ∀ f' ∈ S m,
    sg m (f * f') - (sg m f + sg m f') ∈ Fil p Λ.wt (m + r)
  auxiliary_compat : ∀ m m', w₁ ≤ m → m ≤ m' → m' ≤ m + r → ∀ f ∈ S m,
    (sg m f ∈ Fil p Λ.wt m' ↔ f ∈ S m')
  succ_relation : ∀ m, w₁ ≤ m → ∀ f ∈ S (m + 1), sg m f - sg (m + 1) f ∈ Fil p Λ.wt (m + r)
  pow : ∀ u : Fin 3 → ℤ, ∀ m, w₁ ≤ m → ∀ μ : ℤ, (p : ℤ) ^ (m - w₁) ∣ μ →
    ∃ f ∈ S m, sg m f - μ • vec Λ.x u ∈ Fil p Λ.wt (m + r)

structure WordDerivationPair {p w₁ : ℕ} (Λ : WeightedWordData p w₁) (r : ℕ) where
  A : Fin 2 → Matrix Λ.E Λ.E ℤ
  A_wt : ∀ k e e', A k e' e ≠ 0 → Λ.wt e' = Λ.wt e
  der : Fin 2 → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E
  der_T : ∀ k e, der k (Finsupp.single [e] 1) = ∑ e', Finsupp.single [e'] (A k e' e)
  der_fil : ∀ k n, ∀ f ∈ Fil p Λ.wt n, der k f ∈ Fil p Λ.wt n
  der_hom : ∀ k d f, Homog d f → Homog d (der k f)
  der_cong : ∀ a : Fin 2 → ℤ, (∀ e e', (p : ℤ) ^ r ∣ a 0 * A 0 e e' + a 1 * A 1 e e') →
    ∀ n, ∀ f ∈ Fil p Λ.wt n, a 0 • der 0 f + a 1 • der 1 f ∈ Fil p Λ.wt (n + r)

noncomputable def WordDerivationPair.D {p w₁ r : ℕ} {Λ : WeightedWordData p w₁} (δ : WordDerivationPair Λ r) (v j : ℕ) (u : Fin 3 → ℤ)
    (a : Fin 2 → ℤ) (f : WordCombination₃ Λ.E) : WordCombination₃ Λ.E :=
  (p : ℤ) ^ v • (a 0 • δ.der 0 f + a 1 • δ.der 1 f) + (p : ℤ) ^ j • wordBracket₂ Λ.x u f

structure PencilAction {p w₁ r : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F] (Φ : WordSymbolFiltration Λ r F)
    (δ : WordDerivationPair Λ r) (v j : ℕ) (G : Type) [Group G] (α : G →* MulAut F) where
  u : G → Fin 3 → ℤ
  a : G → Fin 2 → ℤ
  u_mul : ∀ g h k, (p : ℤ) ^ r ∣ u (g * h) k - u g k - u h k
  a_mul : ∀ g h e e', (p : ℤ) ^ r ∣ ∑ k, (a (g * h) k - a g k - a h k) * δ.A k e e'
  onto : ∀ (u₀ : Fin 3 → ℤ) (a₀ : Fin 2 → ℤ), ∃ g,
    (∀ k, (p : ℤ) ^ r ∣ u g k - u₀ k) ∧ ∀ e e', (p : ℤ) ^ r ∣ ∑ k, (a g k - a₀ k) * δ.A k e e'
  act : ∀ g m, w₁ ≤ m → ∀ f ∈ Φ.S m, dev α g f ∈ Φ.S (m + v) ∧
    Φ.sg (m + v) (dev α g f) - δ.D v j (u g) (a g) (Φ.sg m f) ∈ Fil p Λ.wt (m + v + r)

structure CConst {p w₁ r : ℕ} {Λ : WeightedWordData p w₁} (δ : WordDerivationPair Λ r) (i i₁ : ℕ) : Prop where
  A0 : ∀ u : Fin 3 → ℤ, Prim p u → ∃ e, ¬ (p : ℤ) ^ (i + 1) ∣ LetterImage Λ.x (δ.A 0) u e
  A1 : ∀ e e', (p : ℤ) ^ (i + 1) ∣ δ.A 1 e e'
  wedge : ∀ k : Fin 3, ∃ e e', ¬ (p : ℤ) ^ (i₁ + 1) ∣
    (LetterImage Λ.x (δ.A 0) (Pi.single k 1) e * LetterImage Λ.x (δ.A 1) (Pi.single k 1) e' -
      LetterImage Λ.x (δ.A 0) (Pi.single k 1) e' * LetterImage Λ.x (δ.A 1) (Pi.single k 1) e)

def PencilAction.Test {p w₁ r : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F] {Φ : WordSymbolFiltration Λ r F}
    {δ : WordDerivationPair Λ r} {v j : ℕ} {G : Type} [Group G] {α : G →* MulAut F}
    (s : PencilAction Φ δ v j G α) (g : G) : Prop :=
  Prim p (s.u g) ∧ ¬ (p : ℤ) ∣ s.a g 0

end B
end PadicSections
