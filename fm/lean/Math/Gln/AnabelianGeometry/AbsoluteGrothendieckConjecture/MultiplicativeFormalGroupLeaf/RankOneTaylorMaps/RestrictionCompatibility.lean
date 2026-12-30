import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RankOneTaylorMaps.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.HasseDerivatives.TaylorMap

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Cauchy MvPowerSeries

noncomputable section

section Series

def scaledLogFamilyOneVar (p : ℕ) {Cp : Type} [Field Cp] [CharZero Cp] (n : ℕ) :
    Fin 1 → MvPowerSeries (Fin 1) Cp :=
  fun _ => C ((p : Cp) ^ n) * logOneAddSeries

theorem hasSubst_scaledLogFamily₂ (p : ℕ) {Cp : Type} [Field Cp] [CharZero Cp] (n : ℕ) :
    HasSubst (scaledLogFamilyOneVar p (Cp := Cp) n) :=
  hasSubst_of_constantCoeff_zero fun _ => logOneAddSeries_smul_const _

def scaledLogSubst (p : ℕ) {Cp : Type} [Field Cp] [CharZero Cp] (n : ℕ) :
    MvPowerSeries (Fin 1) Cp →+* MvPowerSeries (Fin 1) Cp :=
  (substAlgHom (hasSubst_scaledLogFamily₂ p (Cp := Cp) n)).toRingHom

theorem scaledLogSubst_apply (p : ℕ) {Cp : Type} [Field Cp] [CharZero Cp] (n : ℕ)
    (g : MvPowerSeries (Fin 1) Cp) : scaledLogSubst p n g = subst (scaledLogFamilyOneVar p n) g := by
  rw [scaledLogSubst, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]

end Series

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem levelRestriction_mono (n : ℕ) (a : padicRationalSpace p (rankOneBase P).h) (f : (rankOneBase P).PS) :
    levelRestriction P n ((rankOneBase P).mono a f) =
      expMulLog ((p : Cp) ^ n * P.ιq (a ⟨0, Nat.zero_lt_one⟩)) * scaledLogSubst p n f := by
  rw [levelRestriction_mono₂]
  congr 1
  exact (scaledLogSubst_apply p n f).symm

theorem levelRestriction_seriesToAinfHom (n : ℕ) (g : MvPowerSeries (Fin 1) Cp) :
    levelRestriction P n (seriesToAinfHom P g) = scaledLogSubst p n g := by
  refine (levelRestriction_mono P n 0 g).trans ?_
  have h0 : ((0 : padicRationalSpace p (rankOneBase P).h) ⟨0, Nat.zero_lt_one⟩) = 0 := rfl
  rw [h0, map_zero, mul_zero, expMulLog_zero, one_mul]

theorem k_comp_mu (n : ℕ) : (levelRestriction P n).comp (seriesToAinfHom P) = scaledLogSubst p n :=
  RingHom.ext fun g => levelRestriction_seriesToAinfHom P n g

theorem k_comp_muC (n : ℕ) :
    (levelRestriction P n).comp ((seriesToAinfHom P).comp C) = (C : Cp →+* MvPowerSeries (Fin 1) Cp) := by
  refine RingHom.ext fun r => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, levelRestriction_seriesToAinfHom, scaledLogSubst_apply, subst_C]

theorem map_levelRestriction_levelTaylorMap (n : ℕ)
    (hE : ∀ c : Cp, hasseMulTaylor (expMulLog c) =
      C (expMulLog c) * map (C : Cp →+* MvPowerSeries (Fin 1) Cp) (expMulLog c))
    (hS : ∀ g : MvPowerSeries (Fin 1) Cp, hasseMulTaylor (scaledLogSubst p n g) =
      subst (fun _ : Fin 1 => map (C : Cp →+* MvPowerSeries (Fin 1) Cp) (C ((p : Cp) ^ n) * logOneAddSeries))
        (map (scaledLogSubst p n) (addTaylor g)))
    (x : (rankOneBase P).Ainf) :
    map (levelRestriction P n) (levelTaylorMap P n x) = hasseMulTaylor (levelRestriction P n x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg, map_add]
  | single a f =>
    have h := levelTaylorMap_mono P n a f
    have hk := levelRestriction_mono P n a f
    have h1 := levelRestriction_mono P n a 1
    erw [map_one (scaledLogSubst p n), mul_one] at h1
    rw [W4Base.mono] at h hk
    have hZ : (fun i => map (levelRestriction P n) (ainfScaledLog P n i)) =
        fun _ : Fin 1 => map (C : Cp →+* MvPowerSeries (Fin 1) Cp) (C ((p : Cp) ^ n) * logOneAddSeries) := by
      funext i
      rw [ainfScaledLog, map_map, k_comp_muC]
    rw [h, hk, map_mul, map_mul, map_C, h1, map_map, k_comp_muC,
      map_subst (hasSubst_Z P n), map_map, k_comp_mu, hZ]
    exact (congrArg₂ (· * ·) (hE _) (hS f)).symm.trans (map_mul hasseMulTaylor _ _).symm

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneTaylorMaps
