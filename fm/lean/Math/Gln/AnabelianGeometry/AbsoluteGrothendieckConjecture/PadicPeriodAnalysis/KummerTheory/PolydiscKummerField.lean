import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscKummerHypothesis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerAlgebraField

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def smallExpInTate {F : Subfield Cp} (hF : S.F' ≤ F) (x : padicRationalSpace p S.h) (hx : x ∈ aedeca_small S) :
    S.PolydiscTateAlgebra F :=
  ⟨S.expLin (S.lin x), w_exp_mem (S.lin x) (fun j => hF (w_lin_mem S x j))
    ((aedeca_mem_small S).mp hx)⟩

lemma smallExpInTate_add {F : Subfield Cp} (hF : S.F' ≤ F) {x y : padicRationalSpace p S.h}
    (hx : x ∈ aedeca_small S) (hy : y ∈ aedeca_small S) :
    smallExpInTate S hF (x + y) (add_mem hx hy) = smallExpInTate S hF x hx * smallExpInTate S hF y hy := by
  apply Subtype.ext
  show S.expLin (S.lin (x + y)) = S.expLin (S.lin x) * S.expLin (S.lin y)
  rw [aedeca_lin_add, aedeca_expLin_add]

lemma smallExpInTate_zero {F : Subfield Cp} (hF : S.F' ≤ F) :
    smallExpInTate S hF 0 (zero_mem _) = 1 := by
  apply Subtype.ext
  show S.expLin (S.lin 0) = 1
  rw [aedeca_lin_zero, aedeca_expLin_zero]

def expCharacterTateUnits {F : Subfield Cp} (hF : S.F' ≤ F) (A : AddSubgroup (padicRationalSpace p S.h)) :
    Multiplicative ((aedeca_small S).addSubgroupOf A) →* (S.PolydiscTateAlgebra F)ˣ where
  toFun t :=
    { val := smallExpInTate S hF (((Multiplicative.toAdd t : _) : A) : _)
        (AddSubgroup.mem_addSubgroupOf.mp (Multiplicative.toAdd t).2)
      inv := smallExpInTate S hF (-(((Multiplicative.toAdd t : _) : A) : _))
        (neg_mem (AddSubgroup.mem_addSubgroupOf.mp (Multiplicative.toAdd t).2))
      val_inv := Subtype.ext (by
        show S.expLin (S.lin _) * S.expLin (S.lin (-_)) = 1
        rw [← aedeca_expLin_add, ← aedeca_lin_add, add_neg_cancel, aedeca_lin_zero,
          aedeca_expLin_zero])
      inv_val := Subtype.ext (by
        show S.expLin (S.lin (-_)) * S.expLin (S.lin _) = 1
        rw [← aedeca_expLin_add, ← aedeca_lin_add, neg_add_cancel, aedeca_lin_zero,
          aedeca_expLin_zero]) }
  map_one' := Units.ext (Subtype.ext (by
    show S.expLin (S.lin 0) = 1
    rw [aedeca_lin_zero, aedeca_expLin_zero]))
  map_mul' x y := Units.ext (Subtype.ext (by
    show S.expLin (S.lin (_ + _)) = S.expLin (S.lin _) * S.expLin (S.lin _)
    rw [aedeca_lin_add, aedeca_expLin_add]))

def expCharacterFracUnits {F : Subfield Cp} (hF : S.F' ≤ F) (A : AddSubgroup (padicRationalSpace p S.h)) :
    Multiplicative ((aedeca_small S).addSubgroupOf A) →* (FractionRing (S.PolydiscTateAlgebra F))ˣ :=
  (Units.map (algebraMap (S.PolydiscTateAlgebra F) (FractionRing (S.PolydiscTateAlgebra F))).toMonoidHom).comp (expCharacterTateUnits S hF A)

lemma w_roots {F : Subfield Cp} (hF : S.F' ≤ F) (k : ℕ) :
    ∃ ζ : FractionRing (S.PolydiscTateAlgebra F), IsPrimitiveRoot ζ (p ^ k) := by
  haveI : NeZero ((p ^ k : ℕ) : Cp) := ⟨by exact_mod_cast pow_ne_zero k hp.out.ne_zero⟩
  obtain ⟨ζ0, hζ0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Cp (p ^ k)
  have hpos : 0 < p ^ k := pow_pos hp.out.pos k
  have halg : IsAlgebraic S.K' ζ0 := by
    refine ⟨(Polynomial.X ^ (p ^ k) - Polynomial.C 1 : Polynomial S.K'), ?_, ?_⟩
    · exact Polynomial.X_pow_sub_C_ne_zero hpos 1
    · simp [hζ0.pow_eq_one]
  have hζF : ζ0 ∈ F := hF (S.C_le_F' (S.C_alg ζ0 halg))
  have hCmem : (MvPowerSeries.C ζ0 : S.PS) ∈ S.PolydiscTateAlgebra F := by
    refine Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C S.rad ζ0, ?_⟩
    show ∀ I, MvPowerSeries.coeff I (MvPowerSeries.C ζ0 : S.PS) ∈ F
    intro I
    rw [MvPowerSeries.coeff_C]
    split_ifs
    · exact hζF
    · exact zero_mem F
  have h1 : IsPrimitiveRoot (MvPowerSeries.C ζ0 : S.PS) (p ^ k) :=
    hζ0.map_of_injective (f := (MvPowerSeries.C : Cp →+* S.PS)) (MvPowerSeries.C_injective)
  have h2 : IsPrimitiveRoot (⟨_, hCmem⟩ : S.PolydiscTateAlgebra F) (p ^ k) :=
    IsPrimitiveRoot.of_map_of_injective (f := (S.PolydiscTateAlgebra F).subtype) h1 Subtype.val_injective
  exact ⟨_, h2.map_of_injective (IsFractionRing.injective (S.PolydiscTateAlgebra F) (FractionRing (S.PolydiscTateAlgebra F)))⟩

theorem w_field (hN : W4Norm S) {F : Subfield Cp} (hF : S.F' ≤ F)
    (A : AddSubgroup (padicRationalSpace p S.h))
    (hfin : Finite (A ⧸ (aedeca_small S).addSubgroupOf A))
    (hpg : ∀ a : A, ∃ k : ℕ, p ^ k • a ∈ (aedeca_small S).addSubgroupOf A) :
    IsField (AddMonoidAlgebra (FractionRing (S.PolydiscTateAlgebra F)) A ⧸
      Ideal.span (Set.range fun t : (aedeca_small S).addSubgroupOf A =>
        AddMonoidAlgebra.single (t : A) (1 : FractionRing (S.PolydiscTateAlgebra F)) -
          AddMonoidAlgebra.single 0
            ((expCharacterFracUnits S hF A (Multiplicative.ofAdd t) : (FractionRing (S.PolydiscTateAlgebra F))ˣ) :
              FractionRing (S.PolydiscTateAlgebra F)))) := by
  refine kummerTheoryPGroup_of (FractionRing (S.PolydiscTateAlgebra F)) p hp.out (w_roots S hF) A
    ((aedeca_small S).addSubgroupOf A) hfin hpg (expCharacterFracUnits S hF A) ?_
  intro a ha hpa β
  have ha' : (a : padicRationalSpace p S.h) ∉ aedeca_small S := fun h =>
    ha (AddSubgroup.mem_addSubgroupOf.mpr h)
  have hpa' : p • (a : padicRationalSpace p S.h) ∈ aedeca_small S := AddSubgroup.mem_addSubgroupOf.mp hpa
  exact kummer_hypothesis_polydisc_exp S hN hF (a : padicRationalSpace p S.h) ha' hpa' β

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
