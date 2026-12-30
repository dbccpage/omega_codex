import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.Defs
noncomputable section
open scoped Nat
namespace ArtinSoluble.C.Rec.Disc
variable {p : ℕ} [Fact p.Prime] {ι X V : Type}

def power (D : Disc p Unit X) (ι : Type) : Disc p ι (ι → X) where
  T x i := D.T (x i) ()
  inj _ _ h := funext fun i => D.inj (funext fun _ => congrFun h i)
  lt x i := D.lt _ _
  surj t h := by
    choose x hx using fun i => D.surj (fun _ => t i) fun _ => h i
    exact ⟨x, funext fun i => congrFun (hx i) ()⟩

variable [Fintype ι] (D : Disc p ι X)

structure IsDen (Z : Set X) (g w : X → ℂ_[p]) : Prop where
  mem : w ∈ D.hol
  ne : ∀ x ∈ Z, w x ≠ 0
  num : g * w ∈ D.hol

def ratOn (Z : Set X) : Subring (X → ℂ_[p]) where
  carrier := {g | ∃ w, D.IsDen Z g w}
  zero_mem' := ⟨1, one_mem _, by simp, by simp⟩
  one_mem' := ⟨1, one_mem _, by simp, by simp⟩
  neg_mem' := fun ⟨w, h⟩ => ⟨w, h.mem, h.ne, by simpa using h.num⟩
  mul_mem' := fun ⟨w, h⟩ ⟨w', h'⟩ => ⟨w * w', mul_mem h.mem h'.mem, fun x hx => mul_ne_zero (h.ne x hx) (h'.ne x hx),
    by rw [mul_mul_mul_comm]; exact mul_mem h.num h'.num⟩
  add_mem' := fun {g g'} ⟨w, h⟩ ⟨w', h'⟩ => ⟨w * w', mul_mem h.mem h'.mem,
    fun x hx => mul_ne_zero (h.ne x hx) (h'.ne x hx), by
      rw [show (g + g') * (w * w') = g * w * w' + g' * w' * w by ring]
      exact add_mem (mul_mem h.num h'.mem) (mul_mem h'.num h.mem)⟩

variable [DecidableEq ι] (f : ι → X → ℂ_[p]) (v : V → X) (Ψ : V → ℂ_[p]) (g : X → ℂ_[p])

def rationalFractionSymbol : M p ι :=
  let w := Classical.epsilon (D.IsDen (v '' Function.support Ψ) g)
  D.frac f v Ψ (g * w) w

def dfrac : MvPolynomial ι ℂ_[p] →ₗ[ℂ_[p]] M p ι :=
  (MvPolynomial.basisMonomials ι ℂ_[p]).constr ℂ_[p] fun m =>
    (∏ i, ((m i)! : ℂ_[p])) • D.rationalFractionSymbol (fun i => f i ^ (m i + 1)) v Ψ g

structure IsRationalFractionData [TopologicalSpace V] : Prop where
  zeros : D.IsZeros f v
  smooth : IsLocallyConstant Ψ
  compact : HasCompactSupport Ψ
  rat : g ∈ D.ratOn (v '' Function.support Ψ)

end ArtinSoluble.C.Rec.Disc
