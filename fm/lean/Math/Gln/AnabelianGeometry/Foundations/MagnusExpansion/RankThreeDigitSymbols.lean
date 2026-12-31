import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs
import Gln.AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

namespace PadicSections
namespace MagnusFiltration

open Matrix

abbrev IntWordComb (E : Type) := List E →₀ ℤ

abbrev ModPWordComb (p : ℕ) (E : Type) := List E →₀ ZMod p

def listWeight {E : Type} (wt : E → ℕ) (l : List E) : ℕ := (l.map wt).sum

def WordWeightFiltration {E : Type} (p : ℕ) (wt : E → ℕ) (n : ℕ) : AddSubgroup (IntWordComb E) where
  carrier := {f | ∀ l, (p : ℤ) ^ (n - listWeight wt l) ∣ f l}
  zero_mem' := fun l => by simp
  add_mem' := fun {a b} ha hb l => by
    rw [Finsupp.add_apply]; exact dvd_add (ha l) (hb l)
  neg_mem' := fun {a} ha l => by
    rw [Finsupp.neg_apply]; exact (dvd_neg).2 (ha l)

def M3Homog {E : Type} {R : Type} [Zero R] (d : ℕ) (f : List E →₀ R) : Prop :=
  ∀ l ∈ f.support, l.length = d

noncomputable def wordLengthPart {E : Type} (d : ℕ) (f : IntWordComb E) : IntWordComb E := f.filter (fun l => l.length = d)

noncomputable def wordWeightPart {E : Type} (wt : E → ℕ) (n : ℕ) (f : IntWordComb E) : IntWordComb E :=
  f.filter (fun l => listWeight wt l = n)

noncomputable def wordCombModP {E : Type} (p : ℕ) (f : IntWordComb E) : ModPWordComb p E :=
  Finsupp.mapRange (fun c : ℤ => (c : ZMod p)) (by simp) f

noncomputable def letterSpanElement {E : Type} {R : Type} [Semiring R] (x : Fin 3 → E) (u : Fin 3 → R) :
    List E →₀ R := ∑ k, Finsupp.single [x k] (u k)

noncomputable def wordBracket {E : Type} {R : Type} [Ring R] (x : Fin 3 → E) (u : Fin 3 → R)
    (f : List E →₀ R) : List E →₀ R :=
  ∑ k, u k • (f.mapDomain (fun l => x k :: l) - f.mapDomain (fun l => l ++ [x k]))

def LetterMatrixImage {E : Type} (x : Fin 3 → E) (A : Matrix E E ℤ) (u : Fin 3 → ℤ) : E → ℤ :=
  fun e => ∑ k, u k * A e (x k)

def M3Prim (p : ℕ) (u : Fin 3 → ℤ) : Prop := ∃ k, ¬ (p : ℤ) ∣ u k

structure WordLinearData (p : ℕ) (w₁ : ℕ) where
  E : Type
  fin : Fintype E
  dec : DecidableEq E
  wt : E → ℕ
  x : Fin 3 → E
  x_inj : Function.Injective x
  x_wt : ∀ k, wt (x k) = w₁
  wt_ge : ∀ e, w₁ ≤ wt e
  P : AddSubgroup (IntWordComb E)
  P_deg : ∀ f ∈ P, ∀ d, wordLengthPart d f ∈ P
  P_wt : ∀ f ∈ P, ∀ n, wordWeightPart wt n f ∈ P
  P_sat : ∀ f : IntWordComb E, (p : ℤ) • f ∈ P → f ∈ P
  P_T : ∀ e c, Finsupp.single [e] c ∈ P
  P_nil : ∀ f ∈ P, f [] = 0
  B1a : ∀ u : Fin 3 → ZMod p, u ≠ 0 → ∀ f : ModPWordComb p E, M3Homog 1 f → wordBracket x u f = 0 →
    ∃ t : ZMod p, f = t • letterSpanElement x u
  B1 : ∀ u : Fin 3 → ZMod p, u ≠ 0 → ∀ d, 2 ≤ d → ∀ f ∈ P, M3Homog d f →
    wordBracket x u (wordCombModP p f) = 0 → wordCombModP p f = 0
  B3i : ∀ d, 2 ≤ d → ∀ h : ModPWordComb p E, M3Homog d h →
    (∀ k : Fin 3, ∃ f : ModPWordComb p E, h = wordBracket x (Pi.single k 1) f) → h = 0
  LinearMapCondition : ∀ d, 2 ≤ d → ∀ θ : (Fin 3 → ZMod p) →ₗ[ZMod p] ModPWordComb p E,
    (∀ u, ∃ f ∈ P, M3Homog (d - 1) f ∧ θ u = wordBracket x u (wordCombModP p f)) → θ (Pi.single 0 1) = 0 →
    (d = 2 → ∃ c : ZMod p, ∀ u, θ u = c • wordBracket x u (letterSpanElement x (Pi.single 0 (1 : ZMod p)))) ∧
    (3 ≤ d → θ = 0)

attribute [instance] WordLinearData.fin WordLinearData.dec

structure M3Filt {p w₁ : ℕ} (Λ : WordLinearData p w₁) (r : ℕ) (F : Type) [Group F] where
  S : ℕ → Subgroup F
  anti : Antitone S
  top : S w₁ = ⊤
  comm : ∀ m, ⁅(⊤ : Subgroup F), S m⁆ ≤ S (m + r)
  sg : ℕ → F → IntWordComb Λ.E
  symbol_mem_P : ∀ m, w₁ ≤ m → ∀ f ∈ S m, sg m f ∈ Λ.P
  auxElement_mem : ∀ m, w₁ ≤ m → ∀ f ∈ S m, sg m f ∈ WordWeightFiltration p Λ.wt m
  symbolMul₂ : ∀ m, w₁ ≤ m → ∀ f ∈ S m, ∀ f' ∈ S m,
    sg m (f * f') - (sg m f + sg m f') ∈ WordWeightFiltration p Λ.wt (m + r)
  auxiliary_compat : ∀ m m', w₁ ≤ m → m ≤ m' → m' ≤ m + r → ∀ f ∈ S m,
    (sg m f ∈ WordWeightFiltration p Λ.wt m' ↔ f ∈ S m')
  succ_relation : ∀ m, w₁ ≤ m → ∀ f ∈ S (m + 1), sg m f - sg (m + 1) f ∈ WordWeightFiltration p Λ.wt (m + r)
  pow : ∀ u : Fin 3 → ℤ, ∀ m, w₁ ≤ m → ∀ μ : ℤ, (p : ℤ) ^ (m - w₁) ∣ μ →
    ∃ f ∈ S m, sg m f - μ • letterSpanElement Λ.x u ∈ WordWeightFiltration p Λ.wt (m + r)

def RankThreeSurfaceWords : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (g : ℕ), 4 ≤ g →
  ∀ (F : Type) [Group F] [TopologicalSpace F] (x : Fin g × Bool → F),
    IsPresented p F x {surfaceWord g} →
  ∀ (ab : F → (Fin g × Bool → ℤ_[p])), Continuous ab →
    (∀ a b, ab (a * b) = ab a + ab b) → (∀ i, ab (x i) = Pi.single i 1) →
  ∀ (e : Fin 3 → (Fin g × Bool → ℤ_[p])),
    LinearIndependent (ZMod p) (fun k i => PadicInt.toZMod (e k i)) →
  ∀ (w r : ℕ), r + 1 ≤ w →
  ∃ (Λ : WordLinearData p w) (Φ : M3Filt Λ r F)
    (κ : (Fin g × Bool → ℤ_[p]) ≃ₗ[ℤ_[p]] (Λ.E → ℤ_[p])) (gen : Λ.E → F)
    (mulN : IntWordComb Λ.E →+ IntWordComb Λ.E →+ IntWordComb Λ.E) (der : Matrix Λ.E Λ.E ℤ → IntWordComb Λ.E →+ IntWordComb Λ.E),
    (∀ a, Λ.wt a = w) ∧
    (∀ m, (Φ.S m).Normal ∧ IsOpen (Φ.S m : Set F) ∧ IsClosed (Φ.S m : Set F) ∧
      ∀ φ : MulAut F, Continuous φ → ∀ f ∈ Φ.S m, φ f ∈ Φ.S m) ∧
    (⨅ m, Φ.S m) = ⊥ ∧
    (∀ m m', w ≤ m → w ≤ m' → ⁅Φ.S m, Φ.S m'⁆ ≤ Φ.S (m + m')) ∧
    (∀ k, κ (e k) = Pi.single (Λ.x k) 1) ∧
    (∀ a, κ (ab (gen a)) = Pi.single a 1) ∧
    (∀ a, Φ.sg w (gen a) = Finsupp.single [a] 1) ∧
    (∀ m, w ≤ m → ∀ f ∈ Φ.S m, ∀ a, ∃ z : ℤ_[p],
      ((Φ.sg m f [a] : ℤ) : ℤ_[p]) - κ (ab f) a = (p : ℤ_[p]) ^ (m - w + r) * z) ∧
    (∀ m m', ∀ f ∈ WordWeightFiltration p Λ.wt m, ∀ f' ∈ WordWeightFiltration p Λ.wt m', mulN f f' ∈ WordWeightFiltration p Λ.wt (m + m')) ∧
    (∀ (k : Fin 3) a,
      mulN (Finsupp.single [Λ.x k] 1) (Finsupp.single [a] 1) = Finsupp.single [Λ.x k, a] 1 ∧
      mulN (Finsupp.single [a] 1) (Finsupp.single [Λ.x k] 1) = Finsupp.single [a, Λ.x k] 1) ∧
    (∀ m m', w ≤ m → w ≤ m' → ∀ f ∈ Φ.S m, ∀ f' ∈ Φ.S m',
      Φ.sg (m + m') (f * f' * f⁻¹ * f'⁻¹) -
        (mulN (Φ.sg m f) (Φ.sg m' f') - mulN (Φ.sg m' f') (Φ.sg m f)) ∈
        WordWeightFiltration p Λ.wt (m + m' + r)) ∧
    (∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a)) ∧
    (∀ M n, ∀ f ∈ WordWeightFiltration p Λ.wt n, der M f ∈ WordWeightFiltration p Λ.wt n) ∧
    (∀ M d f, M3Homog d f → M3Homog d (der M f)) ∧
    (∀ M M' f, der (M + M') f = der M f + der M' f) ∧
    (∀ (c : ℤ) M f, der (c • M) f = c • der M f) ∧
    (∀ φ : MulAut F, Continuous φ → ∀ v, (∀ a, (gen a)⁻¹ * φ (gen a) ∈ Φ.S (w + v)) →
      ∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + v)) ∧
    (∀ φ : MulAut F, Continuous φ → ∀ (v j : ℕ) (u : Fin 3 → ℤ) (M : Matrix Λ.E Λ.E ℤ),
      r ≤ v → v ≤ w + j →
      (∀ a, (gen a)⁻¹ * φ (gen a) ∈ Φ.S (w + v) ∧
        Φ.sg (w + v) ((gen a)⁻¹ * φ (gen a)) -
          ((p : ℤ) ^ v • der M (Finsupp.single [a] 1) +
            (p : ℤ) ^ j • wordBracket Λ.x u (Finsupp.single [a] 1)) ∈ WordWeightFiltration p Λ.wt (w + v + r)) →
      ∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + v) ∧
        Φ.sg (m + v) (f⁻¹ * φ f) -
          ((p : ℤ) ^ v • der M (Φ.sg m f) + (p : ℤ) ^ j • wordBracket Λ.x u (Φ.sg m f)) ∈
          WordWeightFiltration p Λ.wt (m + v + r)) ∧
    (∀ φ : MulAut F, Continuous φ → (∀ m, w ≤ m → ∀ f ∈ Φ.S m, f⁻¹ * φ f ∈ Φ.S (m + 1)) →
      ∀ n a, (gen a)⁻¹ * (φ ^ p ^ n) (gen a) ∈ Φ.S (w + n) ∧
        Φ.sg (w + n) ((gen a)⁻¹ * (φ ^ p ^ n) (gen a)) -
          wordLengthPart 1 (Φ.sg (w + n) ((gen a)⁻¹ * (φ ^ p ^ n) (gen a))) ∈ WordWeightFiltration p Λ.wt (w + n + r))

end MagnusFiltration
end PadicSections
