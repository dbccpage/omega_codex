import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.FibreSurjectivity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.RestrictionToLine

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem derivative_rescale_exp_eq_C_mul (c : Cp) :
    CompatibilityTheory.PowerSeries.derivative Cp (PowerSeries.rescale c (PowerSeries.exp Cp)) =
      PowerSeries.C c * PowerSeries.rescale c (PowerSeries.exp Cp) := by
  ext k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  simp only [one_div, map_inv₀, map_natCast, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((k : Cp) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h2 : ((k.factorial : ℕ) : Cp) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  push_cast
  field_simp

theorem be_apply_zero₂ : S.be 0 = 0 := by simp [W4Base.be]

theorem be_map_add₂ (a b : padicRationalSpace p S.h) : S.be (a + b) = S.be a + S.be b := by
  simp [W4Base.be, add_mul, Finset.sum_add_distrib]

def twistedExpHom (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ) :
    Multiplicative (padicRationalSpace p S.h) →* PowerSeries Cp where
  toFun a := PowerSeries.C ((ψ a : Cpˣ) : Cp) * PowerSeries.rescale (S.be a.toAdd) (PowerSeries.exp Cp)
  map_one' := by
    simp [be_apply_zero₂]
  map_mul' a b := by
    rw [toAdd_mul, be_map_add₂, ← PowerSeries.exp_mul_exp_eq_exp_add, map_mul, Units.val_mul,
      map_mul]
    ring

theorem coordLineRestriction_expLin (lam : Fin S.g → Cp) :
    coordLineRestriction (0 : Fin S.g) (S.expLin lam) = PowerSeries.rescale (lam 0) (PowerSeries.exp Cp) := by
  ext k
  rw [coordLineRestriction_coeff, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_coeff_expLin, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Fin.prod_univ_succ]
  simp [div_eq_mul_inv]

def twistedRestrictionGroupRing (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ) :
    AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+* PowerSeries Cp :=
  AddMonoidAlgebra.liftNCRingHom (coordLineRestriction (0 : Fin S.g)) (twistedExpHom S ψ)
    (fun _ _ => Commute.all _ _)

theorem twistedRestrictionGroupRing_rel (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) :
    Ideal.span S.rel ≤ RingHom.ker (twistedRestrictionGroupRing S ψ) := by
  rw [Ideal.span_le]
  rintro r ⟨t, ht, rfl⟩
  show twistedRestrictionGroupRing S ψ _ = 0
  rw [map_sub, twistedRestrictionGroupRing, AddMonoidAlgebra.liftNCRingHom_single,
    AddMonoidAlgebra.liftNCRingHom_single, coordLineRestriction_expLin, map_one]
  simp only [twistedExpHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hψ t ht, Units.val_one,
    map_one, one_mul, be_apply_zero₂, W4Base.lin, Fin.cons_zero]
  rw [show ψ (Multiplicative.ofAdd (0 : padicRationalSpace p S.h)) = 1 by rw [ofAdd_zero, map_one]]
  simp

def twistedRestriction (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) : S.Ainf →+* PowerSeries Cp :=
  Ideal.Quotient.lift _ (twistedRestrictionGroupRing S ψ) fun _ hx => (RingHom.mem_ker).1 (twistedRestrictionGroupRing_rel S ψ hψ hx)

variable {S}

theorem twistedRestriction_mono (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) (a : padicRationalSpace p S.h) (f : S.PS) :
    twistedRestriction S ψ hψ (S.mono a f) = coordLineRestriction (0 : Fin S.g) f *
      (PowerSeries.C ((ψ (Multiplicative.ofAdd a) : Cpˣ) : Cp) *
        PowerSeries.rescale (S.be a) (PowerSeries.exp Cp)) := by
  unfold W4Base.mono
  rw [twistedRestriction, Ideal.Quotient.lift_mk, twistedRestrictionGroupRing, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

theorem twistedRestriction_u (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) (l : Fin S.e) :
    twistedRestriction S ψ hψ (S.mono 0 (MvPowerSeries.X (Fin.succ l))) = 0 := by
  rw [twistedRestriction_mono, coordLineRestriction_X_ne _ (Fin.succ_ne_zero l), zero_mul]

theorem twistedRestriction_C (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) (c : Cp) :
    twistedRestriction S ψ hψ (S.mono 0 (MvPowerSeries.C c)) = PowerSeries.C c := by
  rw [twistedRestriction_mono, coordLineRestriction_C, be_apply_zero₂]
  rw [show ψ (Multiplicative.ofAdd (0 : padicRationalSpace p S.h)) = 1 by rw [ofAdd_zero, map_one]]
  simp

variable {L : LeafData S} (Y : leafFunctionData S L)

theorem twistedRestriction_dA (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ)
    (hψ : ∀ t ∈ S.T, ψ (Multiplicative.ofAdd t) = 1) (n : ℕ) (x : S.Ainf) :
    twistedRestriction S ψ hψ (Y.dA n x) =
      PowerSeries.C ((p : Cp) ^ n) * CompatibilityTheory.PowerSeries.derivative Cp (twistedRestriction S ψ hψ x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz, mul_add]
  | single a f =>
    have hm : (Ideal.Quotient.mk (Ideal.span S.rel)) (AddMonoidAlgebra.single a f) = S.mono a f := rfl
    rw [hm, Y.levelDeriv_monomial, twistedRestriction_mono, twistedRestriction_mono]
    simp only [map_mul, map_add, coordLineRestriction_C, coordLineRestriction_pderiv, Derivation.leibniz,
      derivative_rescale_exp_eq_C_mul, PowerSeries.derivative_C, smul_eq_mul]
    ring

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
