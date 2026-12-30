import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.AbelianGroups
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLift
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.PrincipalLift

noncomputable section

namespace PadicSections
namespace G
namespace PicZeroUltraproduct₂

open B UltralimitFunctionField LimitDivisorLift LiftedDivisorDegree

def HasRiemannRochFacts (g : ℤ) : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F], IsAlgClosed K → IsFunField K F → IsGenus K F g →
    (∀ V : HPlace K F, V.deg = 1) ∧ Nonempty (HPlace K F) ∧ (∀ V : HPlace K F, ∃ t : F, IsUnif V t) ∧
    (∀ f : F, f ≠ 0 → ∃ D, IsDivOf K F f D) ∧ Prin K F ≤ DegreeZeroDivisors K F ∧
    (∀ (f : F) (r : ℕ) (Q : Fin r → HPlace K F) (n : Fin r → ℤ), f ≠ 0 →
      IsDivOf K F f (∑ j, Finsupp.single (Q j) (n j)) → (functionDegree₂ K F f : ℤ) ≤ ∑ j, |n j|)

section one

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem deg_single (hdeg : ∀ V : HPlace K F, V.deg = 1) (V : HPlace K F) (n : ℤ) :
    HDiv.deg (Finsupp.single V n) = n := by
  rw [DivisorDegreeElementary.deg_eq_sum hdeg, Finsupp.sum_single_index rfl]

theorem deg_add (D E : HDiv K F) : HDiv.deg (D + E) = HDiv.deg D + HDiv.deg E :=
  (degHom K F).map_add D E

theorem repr (g : ℤ) (hgen : IsGenus K F g) (hdeg : ∀ V : HPlace K F, V.deg = 1)
    (hunif : ∀ V : HPlace K F, ∃ t, IsUnif V t) (hdiv : ∀ f : F, f ≠ 0 → ∃ D, IsDivOf K F f D)
    (hprin : Prin K F ≤ DegreeZeroDivisors K F) (P0 : HPlace K F) (x : PicardZero K F) :
    ∃ Q : Fin g.toNat → HPlace K F, ∃ h : Finsupp.single P0 (-(g.toNat : ℤ)) +
        ∑ j, Finsupp.single (Q j) (1 : ℤ) ∈ DegreeZeroDivisors K F,
      (QuotientAddGroup.mk ⟨_, h⟩ : PicardZero K F) = x := by
  obtain ⟨D0, rfl⟩ := QuotientAddGroup.mk_surjective x
  set A : HDiv K F := D0.1 + Finsupp.single P0 (g.toNat : ℤ) with hA
  have hD0 : HDiv.deg D0.1 = 0 := AddMonoidHom.mem_ker.1 D0.2
  have hdA : HDiv.deg A = g.toNat := by rw [hA, deg_add, hD0, deg_single hdeg, zero_add]
  have hdim := (hgen.1 A).2
  have hne : LSp A ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hdim
    omega
  obtain ⟨f, hfA, hf0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨Df, hDf⟩ := hdiv f hf0
  have hDfP : Df ∈ Prin K F := ⟨f, hf0, hDf⟩
  have hdDf : HDiv.deg Df = 0 := AddMonoidHom.mem_ker.1 (hprin hDfP)
  have hE := DivisorDegreeElementary.add_effective_of_inRiemannRoch (DivisorDegreeElementary.inRiemannRoch_of_mem hfA) hDf hunif
  have hsE : (A + Df).sum (fun _ n => n) = (g.toNat : ℤ) := by
    rw [← DivisorDegreeElementary.deg_eq_sum hdeg, deg_add, hdA, hdDf, add_zero]
  obtain ⟨Q, hQ⟩ := DivisorDegreeElementary.eff_decomp g.toNat (A + Df) hE hsE
  have key : Finsupp.single P0 (-(g.toNat : ℤ)) + ∑ j, Finsupp.single (Q j) (1 : ℤ) = D0.1 + Df := by
    rw [← hQ, hA, Finsupp.single_neg]
    abel
  have hmem : D0.1 + Df ∈ DegreeZeroDivisors K F := (DegreeZeroDivisors K F).add_mem D0.2 (hprin hDfP)
  have hmem' : Finsupp.single P0 (-(g.toNat : ℤ)) + ∑ j, Finsupp.single (Q j) (1 : ℤ) ∈ DegreeZeroDivisors K F :=
    key ▸ hmem
  refine ⟨Q, hmem', ?_⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add, AddSubgroup.coe_neg]
  show -(Finsupp.single P0 (-(g.toNat : ℤ)) + ∑ j, Finsupp.single (Q j) (1 : ℤ)) + D0.1 ∈ Prin K F
  rw [key, show -(D0.1 + Df) + D0.1 = -Df by abel]
  exact (Prin K F).neg_mem hDfP

end one

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]
  {S : IntermediateField (UP U k) (UP U L)} {pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) S}

abbrev PicardZeroFamily (k L : ℕ → Type) [∀ i, Field (k i)] [∀ i, Field (L i)] [∀ i, Algebra (k i) (L i)]
    (i : ℕ) : Type := PicardZero (k i) (L i)

def lh (hs : Function.Surjective pl)
    (hm : ∀ i (D : HDiv (UP U k) S), D ∈ DegreeZeroDivisors (UP U k) S → liftDivisor hs D i ∈ DegreeZeroDivisors (k i) (L i)) (i : ℕ) :
    DegreeZeroDivisors (UP U k) S →+ DegreeZeroDivisors (k i) (L i) :=
  AddMonoidHom.codRestrict
    ((Finsupp.mapDomain.addMonoidHom (fun V => ch hs V i)).comp (DegreeZeroDivisors (UP U k) S).subtype) _
    (fun D => hm i D.1 D.2)

def Phi (hs : Function.Surjective pl)
    (hm : ∀ i (D : HDiv (UP U k) S), D ∈ DegreeZeroDivisors (UP U k) S → liftDivisor hs D i ∈ DegreeZeroDivisors (k i) (L i)) :
    DegreeZeroDivisors (UP U k) S →+ AbelianGroupUltraproduct.AddGroupUltraproduct U (PicardZeroFamily k L) :=
  (QuotientAddGroup.mk' _).comp (AddMonoidHom.pi fun i => (QuotientAddGroup.mk' _).comp (lh hs hm i))

theorem Phi_apply (hs : Function.Surjective pl)
    (hm : ∀ i (D : HDiv (UP U k) S), D ∈ DegreeZeroDivisors (UP U k) S → liftDivisor hs D i ∈ DegreeZeroDivisors (k i) (L i))
    (D : DegreeZeroDivisors (UP U k) S) :
    Phi hs hm D = QuotientAddGroup.mk (fun i =>
      (QuotientAddGroup.mk ⟨liftDivisor hs D.1 i, hm i D.1 D.2⟩ : PicardZeroFamily k L i)) := rfl

end PicZeroUltraproduct₂
end G
end PadicSections
