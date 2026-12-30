import Gln.ArtinConjecture.AllFields.Chains.FundamentalFamily
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Main
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Main
noncomputable section
open NumberField
namespace ArtinAllFields.Ch
variable {K 𝒜 : Type} [Field K] [NumberField K] [IsTotallyComplex K] {N m i : ℕ} [NeZero N] [NeZero m] {Δ : Subgroup (GeneralLinearOver K N)} {F : CoordSubspace K N}
  {α : GeneralLinearOver K N →* Equiv.Perm 𝒜} {f : List 𝒜 → List (FibreVertex₂ K N) → ℤ}

theorem exists_fund (m : ℕ) [NeZero m] (α : GeneralLinearOver K N →* Equiv.Perm 𝒜) : ∃ f, (fib K N m).IsFund (dimX K N) α {a | IsNeat (stab α [a])} f :=
  PD.exists_fund_fib m α

theorem Fib.IsFund.cut (h : (fib K N m).IsFund (dimX K N) α {a | IsNeat (stab α [a])} f) (F : CoordSubspace K N) (lo : 0 < i) (hi : i < m) :
    (cut m F i).IsFund (dimX K N) (α.comp (par F).subtype) {a | IsNeat (stab α [a])} fun a => (cut m F i).keep (f a) :=
  Cut.isFund_cut (fun _ => id) h F lo hi

theorem Fib.IsFund.face (h : (fib K N m).IsFund (dimX K N) α {a | IsNeat (stab α [a])} f) (e : i = 0 ∧ F ≠ ⊥ ∨ i = m ∧ F ≠ ⊤) :
    (Ch.cut m F i).IsFund (dimX K N - 1) (α.comp (par F).subtype) {a | IsNeat (stab α [a])}
      fun a => (-1) ^ (a.length + 1) • (Ch.cut m F i).keep (bdry (f a)) := Cut.isFund_face (fun _ => id) h e

theorem exists_fund_tits (α : GeneralLinearOver K N →* Equiv.Perm 𝒜) : ∃ f, (tits K N).IsFund (dimX K N - 1) α {a | IsNeat (stab α [a])} f :=
  (exists_fund 1 α).elim fun _ h => ⟨_, Cut.isFund_tits (fun _ => id) h⟩

end ArtinAllFields.Ch
