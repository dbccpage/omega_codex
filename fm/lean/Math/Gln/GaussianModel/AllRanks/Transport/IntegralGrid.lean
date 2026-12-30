import Gln.GaussianModel.AllRanks.Transport.SystemProduct
import Gln.GaussianModel.AllRanks.Variety.Systems
import Gln.GaussianModel.Ramanujan.Pigeonhole.Defs

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Finset Grand.Variety
open scoped Pointwise

section
variable {L : Lin} [Tensor L] [Complete L] {c J : Type} [Fintype c] {Φ : Type*}

variable (L c) in
def consts : L.Sub c := (⊤ : L.Sub Unit).map (.pull fun _ => ())

def rankAt (p : Φ → c → Op L) (S : Set Φ) (B : Finset c) : ℝ := rk ((spread p S (consts L c)).map (.pull (Subtype.val : B → c)))

def Pigeon (p : Φ → c → Op L) (V : Set Φ) (ι : J → Type) [∀ j, Finite (ι j)] (R : ℕ) (η : ℝ) : Prop :=
  ∀ (G : L.Sub Unit) (P : Fin R → ∀ j, L.Sub (ι j × c)) (S T : Set Site) (δ : ℝ), S.Countable → T.Countable → (∀ f ∈ V, ∀ v, Lies T (p f v)) →
    On Tᶜ G → (∀ a j, On Tᶜ (P a j)) → (∀ a j, P a j ≤ G.pow _) → (∀ a j, exc (spread (fun f v => p f v.2) V (P a j)) (P a j) ≤ δ) →
    ∃ (Q : Bool → Partition L (Fin R)) (φ : c → Op L), (∀ a, Q true a = ⊥ ∨ Q false a = ⊥) ∧ (∀ b, (Q b).In (On (S ∪ T)ᶜ)) ∧
      (∀ v, IsUnit (φ v) ∧ Lies Tᶜ (φ v)) ∧ ∀ j,
        dist ((diag fun v : ι j × c => φ v.2).image ((Q true).mix (P · j))) ((Q false).mix (P · j)) ≤ 4 * δ + η * (Fintype.card c * rk G)

variable (K : Type) {F : Type} [OpField K] [OpField F] [Consts K F]

structure Even (p : c → F →+* Op L) : Prop where
  apart {f g : F} (v w) : f ⫫ g → p v f ⫫ p w g
  even {S : Set F} {B B' : Finset c} : S.Finite → #B = #B' → rankAt (fun f v => p v f) S B = rankAt (fun f v => p v f) S B'
  rich {S : Set F} {B : Finset c} {Λ : ℝ} : S.Finite → B.Nonempty → 0 < Λ →
    excess K Λ S ∅ ≤ rankAt (fun f v => p v f) S B / #B + rankAt (fun f v => p v f) S B / Λ

def onGrid {s : ℕ} (p : c → F →+* Op L) (z : ℕ) (f : F × (Fin s → ℕ)) (v : c × (Fin s → Fin z)) : Op L :=
  p v.1 f.1 * (∏ i, (v.2 i).1 ^ f.2 i : ℕ)
end

class Grids : Prop where
  out (k C : ℝ) (e s q m : ℕ) {J : Type} [Finite J] (ι : J → Type) [∀ j, Finite (ι j)] {η : ℝ} : 4 ≤ q → 0 < η → ∃ R : ℕ,
    ∀ {K F : Type} [OpField K] [OpField F] [Consts K F] {L : Lin} [Tensor L] [Complete L] [Products L] [CharZero (Op L)] {n : ℕ} {μ δ : ℝ}
      (p : Fin n → F →+* Op L) (r : Ray K F e μ δ) (d : ℕ), RamanujanBound.HardWith L k → Even K p → 0 < n → 0 < μ → n ≤ C * μ → δ ≤ 1 →
      rankAt (fun f v => p v f) r.prod univ ≤ n / 4 →
      ∃ V : Fin m → Set F, (∀ j, 1 ∈ V j) ∧ (Pairwise fun i j => ∀ a ∈ V i, ∀ b ∈ V j, a ⫫ b) ∧ (∀ j, ∀ a ∈ V j, ∀ b ∈ r.V (0, 0), a ⫫ b) ∧
        (List.ofFn V).prod * r.V (0, 0) ⊆ r.prod ∧ ∀ j, Pigeon (onGrid (s := s) p (q * (d + 1))) (V j ×ˢ {w | ∀ i, w i ≤ d}) ι R η

end Grand.Transport
