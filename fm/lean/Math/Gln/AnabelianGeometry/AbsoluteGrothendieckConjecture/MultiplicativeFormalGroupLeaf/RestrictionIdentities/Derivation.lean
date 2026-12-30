import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionIdentities.LogExpSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG

noncomputable section

section Gen

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem base_be_add (a b : padicRationalSpace p S.h) : S.be (a + b) = S.be a + S.be b := by
  unfold W4Base.be
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_add, add_mul]

theorem base_be_zero : S.be 0 = 0 := by
  unfold W4Base.be
  simp

theorem pderiv_expLin (lam : Fin S.g → Cp) :
    MvPowerSeries.pderiv (R := Cp) 0 (S.expLin lam) = MvPowerSeries.C (lam 0) * S.expLin lam := by
  ext I
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_C_mul]
  show (∏ i : Fin (S.e + 1), lam i ^ ((I + Finsupp.single 0 1 : Fin (S.e + 1) →₀ ℕ) i) /
      (((I + Finsupp.single 0 1 : Fin (S.e + 1) →₀ ℕ) i).factorial : Cp)) * _ =
    lam 0 * ∏ i : Fin (S.e + 1), lam i ^ (I i) / ((I i).factorial : Cp)
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hs : ∀ k : Fin S.e, (I + Finsupp.single 0 1 : Fin (S.e + 1) →₀ ℕ) k.succ = I k.succ := by
    intro k
    rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Fin.succ_ne_zero k).symm, add_zero]
  simp only [hs]
  rw [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, pow_succ]
  have hf : ((I 0).factorial : Cp) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h1 : ((I 0 : Cp) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (I 0)
  push_cast
  field_simp

def twistedCoeffDerivation (n : ℕ) (a : padicRationalSpace p S.h) : S.PS →+ S.PS where
  toFun f := MvPowerSeries.C ((p : Cp) ^ n) *
    (MvPowerSeries.C (S.be a) * f + MvPowerSeries.pderiv (R := Cp) 0 f)
  map_zero' := by simp
  map_add' f g := by rw [map_add]; ring

def groupAlgebraDerivation (n : ℕ) : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+ AddMonoidAlgebra S.PS (padicRationalSpace p S.h) :=
  (AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    (Finsupp.liftAddHom fun a => (Finsupp.singleAddHom a).comp (twistedCoeffDerivation S n a))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

theorem groupAlgebraDerivation_single (n : ℕ) (a : padicRationalSpace p S.h) (f : S.PS) :
    groupAlgebraDerivation S n (AddMonoidAlgebra.single a f) =
      AddMonoidAlgebra.single a (MvPowerSeries.C ((p : Cp) ^ n) *
        (MvPowerSeries.C (S.be a) * f + MvPowerSeries.pderiv (R := Cp) 0 f)) := by
  show AddMonoidAlgebra.coeffAddEquiv.symm
      (Finsupp.liftAddHom (fun a => (Finsupp.singleAddHom a).comp (twistedCoeffDerivation S n a))
        (Finsupp.single a f)) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

theorem groupAlgebraDerivation_mul (n : ℕ) (x y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    groupAlgebraDerivation S n (x * y) = groupAlgebraDerivation S n x * y + x * groupAlgebraDerivation S n y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x1 x2 h1 h2 => rw [add_mul, map_add, h1, h2, map_add, add_mul, add_mul]; abel
  | single a f =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y1 y2 h1 h2 => rw [mul_add, map_add, h1, h2, map_add, mul_add, mul_add]; abel
    | single b g =>
      rw [AddMonoidAlgebra.single_mul_single, groupAlgebraDerivation_single, groupAlgebraDerivation_single, groupAlgebraDerivation_single,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        ← AddMonoidAlgebra.single_add, base_be_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        map_add]
      congr 1
      ring

theorem groupAlgebraDerivation_span (n : ℕ) (x : AddMonoidAlgebra S.PS (padicRationalSpace p S.h))
    (hx : x ∈ Ideal.span S.rel) : groupAlgebraDerivation S n x ∈ Ideal.span S.rel := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, ht, rfl⟩ := hy
    have hlin : S.lin t 0 = S.be t := by simp [W4Base.lin]
    have e : groupAlgebraDerivation S n (AddMonoidAlgebra.single t 1 -
        AddMonoidAlgebra.single 0 (S.expLin (S.lin t))) =
        AddMonoidAlgebra.single 0 (MvPowerSeries.C ((p : Cp) ^ n * S.be t)) *
          (AddMonoidAlgebra.single t 1 - AddMonoidAlgebra.single 0 (S.expLin (S.lin t))) := by
      rw [map_sub, groupAlgebraDerivation_single, groupAlgebraDerivation_single, mul_sub, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, zero_add, zero_add, base_be_zero,
        pderiv_expLin, hlin, Derivation.map_one_eq_zero, map_mul]
      congr 2 <;> simp only [map_zero, zero_mul, add_zero, zero_add, mul_one]; ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, ht, rfl⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Ideal.add_mem _ hy hz
  | smul r y hy' hy =>
    rw [smul_eq_mul, groupAlgebraDerivation_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy') (Ideal.mul_mem_left _ _ hy)

def ainfDerivationFun (n : ℕ) (x : S.Ainf) : S.Ainf :=
  Quotient.liftOn' x (fun y => Ideal.Quotient.mk _ (groupAlgebraDerivation S n y)) fun y z h => by
    rw [Ideal.Quotient.eq, ← map_sub]
    exact groupAlgebraDerivation_span S n _ ((Submodule.quotientRel_def _).mp h)

theorem ainfDerivationFun_mk (n : ℕ) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    ainfDerivationFun S n (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (groupAlgebraDerivation S n y) := rfl

def ainfDerivation (n : ℕ) : S.Ainf →+ S.Ainf where
  toFun := ainfDerivationFun S n
  map_zero' := by
    rw [← map_zero (Ideal.Quotient.mk (Ideal.span S.rel)), ainfDerivationFun_mk, map_zero]
  map_add' x y := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, ainfDerivationFun_mk, ainfDerivationFun_mk, ainfDerivationFun_mk, map_add, map_add]

theorem ainfDerivation_mono (n : ℕ) (a : padicRationalSpace p S.h) (f : S.PS) :
    ainfDerivation S n (S.mono a f) = S.mono a (MvPowerSeries.C ((p : Cp) ^ n) *
      (MvPowerSeries.C (S.be a) * f + MvPowerSeries.pderiv (R := Cp) 0 f)) := by
  show ainfDerivationFun S n (Ideal.Quotient.mk _ _) = _
  rw [ainfDerivationFun_mk, groupAlgebraDerivation_single]
  rfl

theorem ainfDerivation_one (n : ℕ) (t : padicRationalSpace p S.h) :
    ainfDerivation S n (S.mono t 1) = S.mono t (MvPowerSeries.C ((p : Cp) ^ n * S.be t)) := by
  rw [ainfDerivation_mono, Derivation.map_one_eq_zero, add_zero, mul_one, map_mul]

theorem ainfDerivation_exp (n : ℕ) (t : padicRationalSpace p S.h) :
    ainfDerivation S n (S.mono 0 (S.expLin (S.lin t))) =
      S.mono 0 (MvPowerSeries.C ((p : Cp) ^ n * S.be t) * S.expLin (S.lin t)) := by
  have hlin : S.lin t 0 = S.be t := by simp [W4Base.lin]
  rw [ainfDerivation_mono, base_be_zero, pderiv_expLin, hlin, map_zero, zero_mul, zero_add,
    map_mul, mul_assoc]

end Gen

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities
