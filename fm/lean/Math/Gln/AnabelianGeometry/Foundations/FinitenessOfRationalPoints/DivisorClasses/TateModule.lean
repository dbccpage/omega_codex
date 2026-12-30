import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

universe u

namespace PadicSections
namespace B

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

variable (K F) in
def TateMod (p : ℕ) : AddSubgroup (ℕ → PicardZero K F) where
  carrier := {x | ∀ n, x n ∈ Pic0Tors K F (p ^ n) ∧ p • x (n + 1) = x n}
  zero_mem' := fun n => ⟨(Pic0Tors K F (p ^ n)).zero_mem, by simp⟩
  add_mem' := by
    intro a b ha hb n
    exact ⟨(Pic0Tors K F (p ^ n)).add_mem (ha n).1 (hb n).1, by
      simp only [Pi.add_apply, smul_add, (ha n).2, (hb n).2]⟩
  neg_mem' := by
    intro a ha n
    exact ⟨(Pic0Tors K F (p ^ n)).neg_mem (ha n).1, by
      simp only [Pi.neg_apply, smul_neg, (ha n).2]⟩

noncomputable def TateMod.push (p : ℕ) (s : ConstantPreservingAut₃ K F) : TateMod K F p →+ TateMod K F p where
  toFun x := ⟨fun n => PicardZero.push placeDegreeAutInvariant_holds s (x.1 n), fun n => by
    refine ⟨?_, ?_⟩
    · have h : (p ^ n) • x.1 n = 0 := (x.2 n).1
      change (p ^ n) • PicardZero.push placeDegreeAutInvariant_holds s (x.1 n) = 0
      rw [← map_nsmul, h, map_zero]
    · rw [← map_nsmul, (x.2 n).2]⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero _
  map_add' a b := by
    apply Subtype.ext
    funext n
    exact map_add _ _ _

def IsTateBasis (p : ℕ) [Fact p.Prime] {ι : Type} (φ : TateMod K F p ≃+ (ι → ℤ_[p])) : Prop :=
  ∀ (x : TateMod K F p) (n : ℕ), x.1 n = 0 ↔ ∀ i, ∃ y : ℤ_[p], φ x i = (p : ℤ_[p]) ^ n * y

def ActsBy (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (φ : TateMod K F p ≃+ (ι → ℤ_[p]))
    (s : ConstantPreservingAut₃ K F) (M : Matrix ι ι ℤ_[p]) : Prop :=
  ∀ x, φ (TateMod.push p s x) = M.mulVec (φ x)

def IsTateRep (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (Γ : Type) [Group Γ]
    (act : Γ → ConstantPreservingAut₃ K F) (ρ : Γ →* Matrix ι ι ℤ_[p]) (δ : ConstantPreservingAut₃ K F) (Dt : Matrix ι ι ℤ_[p])
    (χ : Γ →* ℤ_[p]ˣ) : Prop :=
  ∃ φ : TateMod K F p ≃+ (ι → ℤ_[p]), IsTateBasis p φ ∧ (∀ γ, ActsBy p φ (act γ) (ρ γ)) ∧
    ActsBy p φ δ Dt ∧ (∀ γ (f : F), (act γ).σ (δ.σ f) = δ.σ ((act γ).σ f)) ∧
    ∀ (γ : Γ) (n : ℕ) (z : K), z ^ (p ^ n) = 1 → ∃ e : ℕ,
      ((e : ℤ_[p]) - (χ γ : ℤ_[p])) ∈ Ideal.span {(p : ℤ_[p]) ^ n} ∧
      (act γ).σ (algebraMap K F z) = algebraMap K F (z ^ e)

end B
end PadicSections
