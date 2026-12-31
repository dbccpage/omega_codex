import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HighDegreeVanishing.TransferLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem transfer (N s : ℕ) : ∃ c : ℕ, ∀ (R : Type) [CommRing R] [IsSt p R] (S : Set (Pl K)), IsLev p S → S.ncard ≤ s →
    ∀ {A : Set (Pos K)}, (A = ∅ ∨ A = .univ) → ∀ V : Rep.{0} R (GA K N), IsMod S V →
    ∃ (U' : Subgroup (GA K N)) (_ : IsLevelSubgroup p U') (_ : IsNeatOff S U') (u : R) (_ : IsUnit u)
      (inc : (chains X S (idRel N R S) A).obj V ⟶ (X.valid_sys (S := S) (U := U') (π := indSub (idRel N R S) V) (A := A)).isDifferentialGraded₂.cx)
      (tr : (X.valid_sys (S := S) (U := U') (π := indSub (idRel N R S) V) (A := A)).isDifferentialGraded₂.cx ⟶ (chains X S (idRel N R S) A).obj V),
      inc ≫ tr = (u * (p : R) ^ c) • 𝟙 _ := by
  obtain ⟨L, hL, hpr⟩ := exists_primes p s
  refine ⟨∑ ℓ ∈ L, (cong ℓ K N).relIndex (cong p K N), ?_⟩
  intro R _ _ S lev card A hA V _
  obtain ⟨ℓ, hℓL, free⟩ := exists_free hL (fun ℓ h => (hpr ℓ h).1) lev.finite card
  have hℓ := hpr ℓ hℓL
  have : Fact ℓ.Prime := ⟨hℓ.1⟩
  have odd : ℓ ≠ 2 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨v, hv⟩ := EpsilonCharacter.wild_nonempty ℓ K
  have hvS : v ∉ S := fun h => free v h hv
  have hU : IsLevelSubgroup p (cong p K N ⊓ cong ℓ K N) := isLv_cong_inf_cong
  obtain ⟨hT, m1, mle⟩ := count (p := p) S hU.isOpen hU.le
  have hsupp : X.IsSupp S A := by
    rcases hA with rfl | rfl
    · intro I h; exact absurd h (Set.notMem_empty I)
    · intro _ _ _ _; trivial
  obtain ⟨inc, tr, e⟩ := chain X lev hvS hU (indSub (idRel N R S) V) A hsupp hT
  have bound : (cong p K N ⊓ cong ℓ K N).relIndex (cong p K N) ≤ ∑ ℓ ∈ L, (cong ℓ K N).relIndex (cong p K N) := by
    rw [Subgroup.inf_relIndex_left]
    exact Finset.single_le_sum (f := fun ℓ => (cong ℓ K N).relIndex (cong p K N)) (fun _ _ => Nat.zero_le _) hℓL
  obtain ⟨u, r, hu, hr⟩ := scalar (p := p) (R := R) m1 (mle.trans bound)
  refine ⟨cong p K N ⊓ cong ℓ K N, hU, isNeatOff_of_le_cong odd hv hvS inf_le_right, u, hu, inc, r • tr, ?_⟩
  refine (Linear.comp_smul _ _ _ inc r tr).trans ?_
  refine (congrArg (r • ·) e).trans ?_
  exact (smul_smul r _ _).trans (congrArg (· • 𝟙 _) hr)

end ArtinAllFieldsProofs.NeatLevelResolution
