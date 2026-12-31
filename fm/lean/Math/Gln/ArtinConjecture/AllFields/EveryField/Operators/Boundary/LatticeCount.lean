import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LatticeCount.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LatticeCount.Class
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.LeviZetaOperator.ZetaPairing
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.MiddleSystem
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.ParabolicZeta
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx
variable {p n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {A : Set (Pos K)} {χ : Kˣ →* R} {σ : Submodule R (LA n n' K → W)}

variable (X b) in
theorem htpy_count {f : LeviFamily n n' K} (hf : IsLFund X f) {t} (ht : IsTorus (n := n) (n' := n') (K := K) t) :
    ∃ u : ℤ_[p]ˣ, ∀ (R W : Type) [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] (σ : Submodule R (LA n n' K → W)) S S' A (χ : Kˣ →* R) T cL la,
      Ok R X S S' A → IsRadTrace X b t T → IsLKer X S' χ cL → IsTwFn S' χ la → (parSite n n' X S' b χ).IsCochain (inflKer X b T cL) →
      ∀ A₁, IsPar X S' A₁ (MiddleSystem X S' b (lcoef p S σ) A) →
      Htpy R 0 (toLev X S' b (lcoef p S σ) A ∘ parZeta X S' b (inflKer X b T cL) la _)
        (⇑(algebraMap _ R u.val • leviZeta X S' (lcoef p S σ) A f cL fun x y => (eps p .univ R x⁻¹ : R) ^ n' * la (x * y)) ∘ toLev X S' b (lcoef p S σ) A) := by
  refine (LatticeCount.exists_class b hf ht).imp fun u hu R W _ _ _ _ σ S S' A χ T cL la h hT hc hl ker A₁ pa => ?_
  have k := Lev.isTw X h.lev h.nil hl n'
  rw [Lev.zeta_eq h k hf hc]
  exact LatticeCount.Data.htpy (cL := cL) ⟨hT, hl, fun s => hc.1.dist s ⟨trivial, trivial⟩, ker, pa, ⟨_, pa.isPull hl⟩, h.isMap b, Md.count_lin, fun _ => h.unr b,
    fun k m => h.unr (σ := σ) true ((mem_mcoef ..).2 (by simpa [tw] using m))⟩ (Lev.isPairing h k) (fun _ _ _ _ => rfl) (C := Lev.push cL) (fun _ _ _ => rfl)
    (Lev.isCocycle hc) hf _ (hu R T h.nil hT S')

end ArtinAllFields.EF.Op.Bd
