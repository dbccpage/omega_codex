import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set Classical

def sn (n i : ℕ) : Br n := if h : i < n then PresentedGroup.of ⟨i, h⟩ else 1
def up (n k : ℕ) : ℕ → Br n | 0 => 1 | d + 1 => up n k d * sn n (k + d)
def dn (n k : ℕ) : ℕ → Br n | 0 => 1 | d + 1 => sn n (k + d) * dn n k d
def om (n k : ℕ) : ℕ → Br n | 0 => 1 | d + 1 => dn n k (d + 1) * up n k (d + 1) * om n k d
def xl (n j : ℕ) : Br n := dn n j (n - j) * sn n j * (dn n (j + 1) (n - (j + 1)))⁻¹
abbrev PermutationsOfStrands (n : ℕ) : Type := Equiv.Perm (Fin (n + 1))
def adjacentSwap₃ {n : ℕ} (i : Fin n) : PermutationsOfStrands n := Equiv.swap i.castSucc i.succ
def Red {n : ℕ} (v u : PermutationsOfStrands n) : Prop := ∀ i j, i < j → u j < u i → v (u j) < v (u i)
def IsPos {n : ℕ} (q : PermutationsOfStrands n → Br n) : Prop :=
  (∀ i, q (adjacentSwap₃ i) = PresentedGroup.of i) ∧ ∀ v u, Red v u → q (v * u) = q v * q u
def pos (n : ℕ) : PermutationsOfStrands n → Br n := epsilon IsPos
def braidPermutation (n : ℕ) : Br n →* PermutationsOfStrands n := epsilon fun π => ∀ i, π (PresentedGroup.of i) = adjacentSwap₃ i
def IsStrandErasure {n : ℕ} (e : Br (n + 1) → Fin (n + 2) → Br n) : Prop :=
  (∀ g h k, e (g * h) k = e g (braidPermutation _ h k) * e h k) ∧ ∀ (i : Fin (n + 1)) (k : Fin (n + 2)),
    e (PresentedGroup.of i) k = if k.1 < i.1 then sn n (i.1 - 1) else if i.1 + 1 < k.1 then sn n i else 1
def er (n : ℕ) : Br (n + 1) → Fin (n + 2) → Br n := epsilon IsStrandErasure

def lx (z : ℂ) : Lex (ℝ × ℝ) := toLex (z.re, z.im)
section
variable {I : Type}
def IsRk {m : ℕ} (a : PlaneConfiguration I) (e : I ≃ Fin m) : Prop := ∀ i j, e i < e j ↔ lx (a.1 i) < lx (a.1 j)
def rk {m : ℕ} (e : I ≃ Fin m) (a : PlaneConfiguration I) : I ≃ Fin m := @epsilon _ ⟨e⟩ (IsRk a)
def mo {n : ℕ} (e : I ≃ Fin (n + 1)) (a b : PlaneConfiguration I) : PermutationsOfStrands n := (rk e a).symm.trans (rk e b)
def braidOfConfPair {n : ℕ} (e : I ≃ Fin (n + 1)) (a b : PlaneConfiguration I) : Br n := pos n (mo e a b)
def br {n : ℕ} (e : I ≃ Fin (n + 1)) : PathGroupoidUniversalGroup (PlaneConfiguration I) →* Br n := hol (braidOfConfPair e)
def xp [Finite I] (a : PlaneConfiguration I) (z : ℂ) : FreeGroup I :=
  (((List.ofFn (rk (Finite.equivFin I) a).symm).filter fun i => lx (a.1 i) < lx z).map
    FreeGroup.of).prod
def auxCountIdentity [Finite I] (a : PlaneConfiguration I) (p q : PuncturedLine a) : FreeGroup I :=
  if lx q.1 < lx p.1 then (xp a q.1)⁻¹ * xp a p.1 else 1
def fw [Finite I] (a : PlaneConfiguration I) : PathGroupoidUniversalGroup (PuncturedLine a) →* FreeGroup I := hol (auxCountIdentity a)
end

def BraidPermutationStatement : Prop := ∀ n i, braidPermutation n (PresentedGroup.of i) = adjacentSwap₃ i
def Pos : Prop := ∀ n, IsPos (pos n) ∧ ∀ u, braidPermutation n (pos n u) = u
def PosU : Prop := ∀ (n : ℕ) (H : Type) [Group H] (q : PermutationsOfStrands n → H),
  (∀ v u, Red v u → q (v * u) = q v * q u) → ∃ ρ : Br n →* H, ∀ u, ρ (pos n u) = q u
def ErasingStatement : Prop := ∀ n, IsStrandErasure (er n) ∧ ∀ (u : PermutationsOfStrands (n + 1)) (u' : PermutationsOfStrands n) (k : Fin (n + 2)),
  (∀ i, u (k.succAbove i) = (u k).succAbove (u' i)) → er n (pos _ u) k = pos n u'
def PosV : Prop := ∀ (n k d : ℕ) (u : PermutationsOfStrands n), k + d ≤ n → (∀ i, i.1 < k ∨ k + d < i.1 → u i = i) →
  ((∀ i, k ≤ i.1 → i.1 ≤ k + d → (u i).1 + i.1 = 2 * k + d) → pos n u * pos n u = om n k d) ∧
  ((∀ i, k ≤ i.1 → i.1 < k + d → (u i).1 = i.1 + 1) → pos n u = up n k d ∧ pos n u⁻¹ = dn n k d)
def OmC : Prop := ∀ n k d i, k + d ≤ n → i + 1 ≠ k → i ≠ k + d → Commute (om n k d) (sn n i)
def BraidGroupFact1 : Prop := ∀ (I : Type) (m : ℕ) (e : I ≃ Fin m) (a : PlaneConfiguration I),
  IsRk a (rk e a) ∧ ∀ e', IsRk a e' → e' = rk e a
def BraidGroupFact2 : Prop := ∀ (I : Type) (n : ℕ) (e : I ≃ Fin (n + 1)), Coc (braidOfConfPair e) ∧
  ∀ a b, ∀ g ∈ DiscretePathClasses a b, braidPermutation n (br e g) = mo e a b
def BrS : Prop := ∀ (I : Type) (n : ℕ) (e : I ≃ Fin (n + 1)) (a b : PlaneConfiguration I) (γ : Path a b),
  (∀ s i j, lx (a.1 i) < lx (a.1 j) → ((γ s).1 i).re = ((γ s).1 j).re →
    ((γ s).1 i).im < ((γ s).1 j).im) → br e (discretePathClass γ) = braidOfConfPair e a b
def BraidGroupFact3 : Prop := ∀ (I : Type) (n : ℕ) (e : I ≃ Fin (n + 1)) (a b : PlaneConfiguration I),
  BijOn (br e) (DiscretePathClasses a b) {g | braidPermutation n g = mo e a b}
def BrP : Prop := ∀ (I : Type) (n : ℕ) (e : I ≃ Fin (n + 1)) (a b : PlaneConfiguration I),
  BijOn (Hat.map (br e)) (P a b) {g | Hat.map (braidPermutation n) g = Hat.of (mo e a b)}
def BrF : Prop := ∀ (I : Type) (n : ℕ) (e : I ≃ Fin (n + 1)),
  (∀ (J : Type) (e' : J ≃ Fin (n + 1)) (j : I ↪ J), (br e).comp (umap (forgetConfiguration j)) = br e') ∧
  ∀ (J : Type) (e' : J ≃ Fin (n + 2)) (j : I ↪ J) (u : J), u ∉ range j → ∀ a b, ∀ g ∈ DiscretePathClasses a b,
    br e (umap (forgetConfiguration j) g) = er n (br e' g) (rk e' a u)
def BrT : Prop := ∀ (I : Type) (n k d : ℕ) (e : I ≃ Fin (n + 1)) (a : PlaneConfiguration I) (γ : Path a a),
  k + d ≤ n → (∀ i, (a.1 i).im = 0) →
  Turn {i | k ≤ (rk e a i).1 ∧ (rk e a i).1 ≤ k + d} γ → br e (discretePathClass γ) = om n k d
def FrC : Prop := ∀ (I : Type) [Finite I] (a : PlaneConfiguration I), Coc (auxCountIdentity a)
def FrB : Prop := ∀ (I : Type) [Finite I] (n : ℕ) (e : I ≃ Fin n) (e' : Option I ≃ Fin (n + 1))
  (a : PlaneConfiguration I) (u v : PuncturedLine a), ∀ g ∈ DiscretePathClasses u v, ∀ k l : ℕ, k = rk e' (lineToConf a u) none →
  l = rk e' (lineToConf a v) none → br e' (umap (lineToConf a) g) =
    (dn n l (n - l))⁻¹ * FreeGroup.lift (fun i => xl n (rk e a i)) (fw a g) * dn n k (n - k)
def FrU : Prop := ∀ (I : Type) [Finite I] (a : PlaneConfiguration I) (u v : PuncturedLine a) (γ : Path u v),
  ((∀ s i, (a.1 i).re = (γ s).1.re → (a.1 i).im < (γ s).1.im) →
    fw a (discretePathClass γ) = (xp a v.1)⁻¹ * xp a u.1) ∧
  ((∀ s i, (a.1 i).re = (γ s).1.re → (γ s).1.im < (a.1 i).im) → fw a (discretePathClass γ) = 1)
def FrV : Prop := ∀ (I : Type) [Finite I] (a : PlaneConfiguration I) (z : ℂ) (u : PuncturedLine a) (γ : Path u u),
  Circ z γ →
  (∀ i, (∀ k, ‖a.1 k - z‖ < ‖u.1 - z‖ ↔ k = i) → IsConj (FreeGroup.of i) (fw a (discretePathClass γ))) ∧
  ((∀ k, ‖a.1 k - z‖ < ‖u.1 - z‖) → IsConj (xp a (z + ‖u.1 - z‖)) (fw a (discretePathClass γ))) ∧
  ((∀ i, (a.1 i).im = 0) → z.im = 0 → u.1.im = 0 →
    fw a (discretePathClass γ) = (xp a (z - ‖u.1 - z‖))⁻¹ * xp a (z + ‖u.1 - z‖))
def FreenessFact1 : Prop := ∀ (I J : Type) [Finite I] [Finite J] (j : J ↪ I) (a : PlaneConfiguration I),
  (fw (forgetConfiguration j a)).comp (umap (fill j a)) =
    (FreeGroup.lift (Function.extend j FreeGroup.of 1)).comp (fw a)
def FreenessFact2 : Prop := ∀ (I : Type) [Finite I] (a : PlaneConfiguration I) (u v : PuncturedLine a), BijOn (fw a) (DiscretePathClasses u v) univ
def FrP : Prop := ∀ (I : Type) [Finite I] (a : PlaneConfiguration I) (u v : PuncturedLine a), BijOn (Hat.map (fw a)) (P u v) univ
def Hur : Prop := ∀ (I : Type) (L L' : List I), L.Nodup → L.Perm L' →
  ∃ θ : FreeGroup I ≃* FreeGroup I, (∀ i, IsConj (FreeGroup.of i) (θ (FreeGroup.of i))) ∧
    θ (L'.map FreeGroup.of).prod = (L.map FreeGroup.of).prod

structure BraidGroupFacts : Prop where
  braidPermutation₂ : BraidPermutationStatement
  hPos : Pos
  hPosU : PosU
  hEr : ErasingStatement
  hPosV : PosV
  braidFactA : OmC
  hRk : BraidGroupFact1
  braidFirstLemma : BraidGroupFact2
  braidSecondLemma : BrS
  braidThirdLemma : BraidGroupFact3
  braidFourthLemma : BrP
  braidFactB : BrF
  braidSixthLemma : BrT
  hFrC : FrC
  hFrB : FrB
  hFrU : FrU
  hFrV : FrV
  hFrF : FreenessFact1
  hFrD : FreenessFact2
  hFrP : FrP
  hurwitzStatement : Hur

end PadicSections.GrothendieckTeichmullerTheory.T
