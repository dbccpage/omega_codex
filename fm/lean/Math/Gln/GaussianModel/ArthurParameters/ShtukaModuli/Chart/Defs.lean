import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Transfer
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.Defs
import Gln.GaussianModel.ArthurParameters.BottSamelson.HodgeLatticeDeterminantDegree

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}

variable (G 𝔊 w) in
structure Side where
  (front back word : List C.Node)
  eq : front ++ back = w
  word_eq : back ++ front = word
  F : G.ConeData word 𝔊.k
  twist : back = [] ∧ F.q = 1 ∨ back.length = F.len ∧ F.q = 𝔊.q

def half (D : List C.Node) (i : Bool) : List C.Node := bif i then D.reverse else D

variable (𝔊) in
def sides (D : List C.Node) {ξ} (h : G.Contracts ξ) (i : Bool) : Side G 𝔊 (D ++ D.reverse) where
  front := bif i then D else D ++ D.reverse
  back := bif i then D.reverse else []
  word := half D i ++ (half D i).reverse
  eq := by cases i <;> simp
  word_eq := by cases i <;> simp [half]
  F := { len := (half D i).length, q := bif i then 𝔊.q else 1, len_le := by simp, ξ := ξ, contracts := h
         exists_pow := ⟨𝔊.p, bif i then 𝔊.F₀.f else 0, 𝔊.F₀.p_prime, CharP.cast_eq_zero .., by cases i; exacts [rfl, 𝔊.F₀.q_eq.symm]⟩ }
  twist := by cases i <;> simp [half]

def Side.ch (S : Side G 𝔊 w) (m : Gal T) (p : GL n T⸨X⸩) (j : ℕ) : GL n T⸨X⸩ :=
  p * G.chamber S.word m (j - S.front.length) * p⁻¹ * G.chamber S.word (S.F.gal m) (S.back.length + j)

def Shtuka.pos (x : Shtuka R 𝔖) (j : ℕ) : GL n (𝔊.L R) := 𝔊.σ ((x.rel j)⁻¹ * x.rel w.length) * x.rel j

structure System.IsHodge (S : System 𝔖) (j c N : ℕ) : Prop where
  weight (l) : S.weight l = -(c * (∑ b, G.lineDeg b w[l]) * if l < j then 1 else 𝔊.q)
  seshadri : ∃ P : Set S.σ, ∀ (R : Type) [CommRing R] [Algebra 𝔊.k R] [IsReduced R] (x : Family R 𝔖) (g) (I : Ideal R),
    Close G 𝔊 (2 * (G.stride * 𝔖.radius)) (x.pos j) g →
      (GeneralLinearGroup.map (Loop.map (Ideal.Quotient.mk I)) g ∈ G.I (loop _) → ∀ i ∈ P, S.val i x ∈ I ^ N) ∧
      ∀ π : R →ₐ[𝔊.k] 𝔊.k, x.J ⊔ I ≤ RingHom.ker π → I.IsPrime → (∀ i ∈ P, S.val i x ∈ I) →
        GeneralLinearGroup.map (Loop.map (Ideal.Quotient.mk I)) g ∈ G.I (loop _)

end ArthurParameters.Carrier
