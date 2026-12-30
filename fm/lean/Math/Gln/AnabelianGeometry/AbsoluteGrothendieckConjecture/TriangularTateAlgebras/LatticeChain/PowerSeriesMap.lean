import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.QuotientNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def expCharacter (a : padicRationalSpace p S.h) : S.PS := S.expLin (S.lin a)

theorem expCharacter_add (a b : padicRationalSpace p S.h) : expCharacter S (a + b) = expCharacter S a * expCharacter S b := by
  unfold expCharacter; rw [aedeca_lin_add, aedeca_expLin_add]

theorem expCharacter_zero : expCharacter S 0 = 1 := by
  unfold expCharacter; rw [aedeca_lin_zero, aedeca_expLin_zero]

theorem expCharacter_nsmul (m : ℕ) (a : padicRationalSpace p S.h) : expCharacter S (m • a) = expCharacter S a ^ m := by
  induction m with
  | zero => rw [zero_smul, pow_zero, expCharacter_zero]
  | succ m ih => rw [succ_nsmul, expCharacter_add, ih, pow_succ]

theorem expCharacter_ne_zero (a : padicRationalSpace p S.h) : expCharacter S a ≠ 0 := by
  intro h
  have := expCharacter_add S a (-a)
  rw [add_neg_cancel, expCharacter_zero, h, zero_mul] at this
  exact one_ne_zero this

def expCharacterHom : Multiplicative (padicRationalSpace p S.h) →* S.PS where
  toFun a := expCharacter S (Multiplicative.toAdd a)
  map_one' := expCharacter_zero S
  map_mul' _ _ := expCharacter_add S _ _

def groupRingToPowerSeries : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+* S.PS :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id S.PS) (expCharacterHom S) fun _ _ => Commute.all _ _

theorem groupRingToPowerSeries_single (a : padicRationalSpace p S.h) (f : S.PS) :
    groupRingToPowerSeries S (AddMonoidAlgebra.single a f) = expCharacter S a * f := by
  rw [mul_comm]; exact AddMonoidAlgebra.liftNC_single _ _ _ _

theorem span_rel_le_ker_groupRingToPowerSeries : Ideal.span S.rel ≤ RingHom.ker (groupRingToPowerSeries S) := by
  rw [Ideal.span_le]
  rintro y ⟨t, -, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, groupRingToPowerSeries_single, groupRingToPowerSeries_single, expCharacter_zero,
    one_mul, mul_one, sub_eq_zero]
  rfl

def ainfToPowerSeries : S.Ainf →+* S.PS :=
  Ideal.Quotient.lift _ (groupRingToPowerSeries S) fun _ hx => RingHom.mem_ker.mp (span_rel_le_ker_groupRingToPowerSeries S hx)

theorem toPowerSeries_mk_eq_groupRingToPowerSeries (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    ainfToPowerSeries S (Ideal.Quotient.mk _ y) = groupRingToPowerSeries S y := Ideal.Quotient.lift_mk _ _ _

theorem latticeToPowerSeries_monomial (a : padicRationalSpace p S.h) (f : S.PS) : ainfToPowerSeries S (S.mono a f) = expCharacter S a * f := by
  rw [W4Base.mono, toPowerSeries_mk_eq_groupRingToPowerSeries, groupRingToPowerSeries_single]

theorem eq_zero_of_latticeToPowerSeries_eq_zero (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {x : S.Ainf} (hx : x ∈ S.A n ⊤) (h0 : ainfToPowerSeries S x = 0) : x = 0 := by
  by_contra hne
  obtain ⟨y, -, f, -, hf0, hxy⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.Kum_thm S hW ⊤ (by simp) le_top n hT x hx hne
  have := congrArg (ainfToPowerSeries S) hxy
  rw [map_mul, h0, zero_mul, latticeToPowerSeries_monomial, expCharacter_zero, one_mul] at this
  exact hf0 this.symm

theorem eq_of_latticeToPowerSeries_eq (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {x y : S.Ainf} (hx : x ∈ S.A n ⊤) (hy : y ∈ S.A n ⊤) (h : ainfToPowerSeries S x = ainfToPowerSeries S y) : x = y :=
  sub_eq_zero.1 (eq_zero_of_latticeToPowerSeries_eq_zero S hW hT (sub_mem hx hy) (by rw [map_sub, h, sub_self]))

open Classical in
def subgroupPartToPowerSeries (L : AddSubgroup (padicRationalSpace p S.h)) : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+ S.PS where
  toFun x := x.coeff.sum fun a f => if a ∈ L then expCharacter S a * f else 0
  map_zero' := by simp
  map_add' x y := by
    rw [AddMonoidAlgebra.coeff_add]
    refine Finsupp.sum_add_index' (fun a => by simp) (fun a f₁ f₂ => ?_)
    split_ifs <;> simp [mul_add]

open Classical in
theorem latticePartSeries_apply (L : AddSubgroup (padicRationalSpace p S.h)) (x : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    subgroupPartToPowerSeries S L x = ∑ a ∈ x.coeff.support, if a ∈ L then expCharacter S a * x.coeff a else 0 := rfl

open Classical in
theorem latticePartSeries_single (L : AddSubgroup (padicRationalSpace p S.h)) (a : padicRationalSpace p S.h) (f : S.PS) :
    subgroupPartToPowerSeries S L (AddMonoidAlgebra.single a f) = if a ∈ L then expCharacter S a * f else 0 := by
  change (AddMonoidAlgebra.single a f).coeff.sum (fun a f =>
    if a ∈ L then expCharacter S a * f else 0) = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

theorem latticePartSeries_mul_rel_eq_zero {L : AddSubgroup (padicRationalSpace p S.h)} (hL : S.T ⊆ (L : Set (padicRationalSpace p S.h)))
    (c : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) {r : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (hr : r ∈ S.rel) : subgroupPartToPowerSeries S L (c * r) = 0 := by
  obtain ⟨t, ht, rfl⟩ := hr
  have htc : t ∈ L := hL ht
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
  | single a f =>
    rw [mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, map_sub,
      latticePartSeries_single, latticePartSeries_single, add_zero, mul_one]
    have hiff : a + t ∈ L ↔ a ∈ L := AddSubgroup.add_mem_cancel_right _ htc
    by_cases h : a ∈ L
    · rw [if_pos (hiff.2 h), if_pos h, sub_eq_zero, expCharacter_add]
      unfold expCharacter; ring
    · rw [if_neg (mt hiff.1 h), if_neg h, sub_zero]

theorem latticePartSeries_eq_zero_of_mem_span_rel {L : AddSubgroup (padicRationalSpace p S.h)} (hL : S.T ⊆ (L : Set (padicRationalSpace p S.h)))
    {z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hz : z ∈ Ideal.span S.rel) : subgroupPartToPowerSeries S L z = 0 := by
  have key : ∀ c, subgroupPartToPowerSeries S L (c * z) = 0 := by
    induction hz using Submodule.span_induction with
    | mem r hr => exact fun c => latticePartSeries_mul_rel_eq_zero S hL c hr
    | zero => intro c; simp
    | add x y _ _ hx hy => intro c; rw [mul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro c; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  simpa using key 1

theorem latticePartSeries_congr_of_mk_eq {L : AddSubgroup (padicRationalSpace p S.h)} (hL : S.T ⊆ (L : Set (padicRationalSpace p S.h)))
    {y z : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (h : Ideal.Quotient.mk (Ideal.span S.rel) y = Ideal.Quotient.mk _ z) :
    subgroupPartToPowerSeries S L y = subgroupPartToPowerSeries S L z := by
  rw [← sub_eq_zero, ← map_sub]
  exact latticePartSeries_eq_zero_of_mem_span_rel S hL (Ideal.Quotient.eq.1 h)

end

end AbsoluteGrothendieck.UltrametricPolydiscs
