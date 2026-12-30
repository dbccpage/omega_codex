import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.RankOneBase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Defs

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section Int

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def integralSeriesSubring (τ : Type) : Subring (MvPowerSeries τ K) where
  carrier := {f | ∀ I, ‖MvPowerSeries.coeff I f‖ ≤ 1}
  zero_mem' := by intro I; simp
  one_mem' := by
    classical
    intro I
    rw [MvPowerSeries.coeff_one]
    split_ifs <;> simp
  add_mem' := by
    intro a b ha hb I
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha I) (hb I))
  neg_mem' := by
    intro a ha I
    rw [map_neg, norm_neg]
    exact ha I
  mul_mem' := by
    classical
    intro a b ha hb I
    rw [MvPowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (ha _) (norm_nonneg _) (hb _)

theorem subst_int {σ τ : Type} {a : σ → MvPowerSeries τ K} (ha : HasSubst a)
    (hai : ∀ s, a s ∈ integralSeriesSubring (K := K) τ) {f : MvPowerSeries σ K}
    (hf : f ∈ integralSeriesSubring (K := K) σ) : subst a f ∈ integralSeriesSubring (K := K) τ := by
  intro e
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha f e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  have hd : (d.prod fun s e => a s ^ e) ∈ integralSeriesSubring (K := K) τ :=
    Subring.prod_mem _ fun s _ => Subring.pow_mem _ (hai s) _
  rw [smul_eq_mul, norm_mul]
  exact mul_le_one₀ (hf d) (norm_nonneg _) (hd e)

end Int

def baseBinomialSeries (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) : MvPowerSeries (Fin (rankOneBase P).g) Cp :=
  padicBinomialSeries₂ (rankOneBase P).ι c

theorem baseBinomialSeries_coeff (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) (I : Fin (rankOneBase P).g →₀ ℕ) :
    coeff I (baseBinomialSeries P c) = (rankOneBase P).ι (Ring.choose c (I 0)) := rfl

def baseBinomialSeriesSubOne (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) : MvPowerSeries (Fin (rankOneBase P).g) Cp :=
  baseBinomialSeries P c - 1

theorem baseBinomialSeriesSubOne_eq (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) : baseBinomialSeriesSubOne P c = baseBinomialSeries P c - 1 := rfl

def binomialCompositionLaw (P : discreteValuedGaloisData p Cp G) : Prop :=
  ∀ a b : ℤ_[p], subst (fun _ : Fin (rankOneBase P).g => baseBinomialSeriesSubOne P b) (baseBinomialSeries P a) = baseBinomialSeries P (a * b)

def binomialOneLaw (P : discreteValuedGaloisData p Cp G) : Prop :=
  baseBinomialSeries P 1 = 1 + X 0

theorem rankOneBase_norm_iota_le_one (P : discreteValuedGaloisData p Cp G) (x : ℤ_[p]) : ‖(rankOneBase P).ι x‖ ≤ 1 := by
  show ‖P.ιq (x : ℚ_[p])‖ ≤ 1
  rw [P.ιq_norm]
  exact x.2

theorem baseBinomialSeries_const (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) : constantCoeff (baseBinomialSeries P c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, baseBinomialSeries_coeff]
  simp

theorem baseBinomialSeriesSubOne_const (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) : constantCoeff (baseBinomialSeriesSubOne P c) = 0 := by
  rw [baseBinomialSeriesSubOne_eq, map_sub, map_one, baseBinomialSeries_const, sub_self]

theorem hasSubst_baseBinomialSeriesSubOne (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) :
    HasSubst (fun _ : Fin (rankOneBase P).g => baseBinomialSeriesSubOne P c) :=
  hasSubst_of_constantCoeff_zero fun _ => baseBinomialSeriesSubOne_const P c

theorem baseBinomialSeries_int (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) : baseBinomialSeries P c ∈ (rankOneBase P).integralPowerSeries :=
  fun _ => rankOneBase_norm_iota_le_one P _

theorem baseBinomialSeriesSubOne_int (P : discreteValuedGaloisData p Cp G) (c : ℤ_[p]) : baseBinomialSeriesSubOne P c ∈ (rankOneBase P).integralPowerSeries :=
  Subring.sub_mem _ (baseBinomialSeries_int P c) (Subring.one_mem _)

theorem powerSeriesCoeffAction_baseBinomialSeries (P : discreteValuedGaloisData p Cp G) (σ : G) (c : ℤ_[p]) :
    powerSeriesCoeffAction (rankOneBase P) σ (baseBinomialSeries P c) = baseBinomialSeries P c := by
  ext I
  rw [powerSeriesCoeffAction_coeff, baseBinomialSeries_coeff]
  exact ι_fix (rankOneBase P) σ _

theorem powerSeriesCoeffAction_baseBinomialSeriesSubOne (P : discreteValuedGaloisData p Cp G) (σ : G) (c : ℤ_[p]) :
    powerSeriesCoeffAction (rankOneBase P) σ (baseBinomialSeriesSubOne P c) = baseBinomialSeriesSubOne P c := by
  rw [baseBinomialSeriesSubOne_eq, map_sub, map_one, powerSeriesCoeffAction_baseBinomialSeries]

abbrev characterExponentPadicInt (P : discreteValuedGaloisData p Cp G) (σ : G) : ℤ_[p] := ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p])

def twistedBinomialSubst (P : discreteValuedGaloisData p Cp G) (σ : G) :
    MvPowerSeries (Fin (rankOneBase P).g) Cp →+* MvPowerSeries (Fin (rankOneBase P).g) Cp :=
  (substAlgHom (hasSubst_baseBinomialSeriesSubOne P (characterExponentPadicInt P σ))).toRingHom.comp (powerSeriesCoeffAction (rankOneBase P) σ)

theorem twistedBinomialSubst_apply (P : discreteValuedGaloisData p Cp G) (σ : G) (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) :
    twistedBinomialSubst P σ f =
      subst (fun _ : Fin (rankOneBase P).g => baseBinomialSeriesSubOne P (characterExponentPadicInt P σ)) (powerSeriesCoeffAction (rankOneBase P) σ f) := by
  rw [twistedBinomialSubst, RingHom.comp_apply]
  exact congrFun (coe_substAlgHom (hasSubst_baseBinomialSeriesSubOne P _)) _

theorem twistedBinomialSubst_int (P : discreteValuedGaloisData p Cp G) (σ : G) (f : MvPowerSeries (Fin (rankOneBase P).g) Cp)
    (hf : f ∈ (rankOneBase P).integralPowerSeries) : twistedBinomialSubst P σ f ∈ (rankOneBase P).integralPowerSeries := by
  rw [twistedBinomialSubst_apply]
  exact subst_int (hasSubst_baseBinomialSeriesSubOne P _) (fun _ => baseBinomialSeriesSubOne_int P _)
    (powerSeriesCoeffAction_int (rankOneBase P) σ f hf)

theorem mapS_subst (P : discreteValuedGaloisData p Cp G) (σ : G) (c : ℤ_[p])
    (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) :
    powerSeriesCoeffAction (rankOneBase P) σ (subst (fun _ : Fin (rankOneBase P).g => baseBinomialSeriesSubOne P c) f) =
      subst (fun _ : Fin (rankOneBase P).g => baseBinomialSeriesSubOne P c) (powerSeriesCoeffAction (rankOneBase P) σ f) := by
  have h := map_subst (hasSubst_baseBinomialSeriesSubOne P c) (h := MulSemiringAction.toRingHom G Cp σ) f
  refine h.trans ?_
  congr 1
  funext i
  exact powerSeriesCoeffAction_baseBinomialSeriesSubOne P σ c

theorem subst_Y (P : discreteValuedGaloisData p Cp G) (hcomp : binomialCompositionLaw P) (a b : ℤ_[p]) :
    subst (fun _ : Fin (rankOneBase P).g => baseBinomialSeriesSubOne P b) (baseBinomialSeriesSubOne P a) = baseBinomialSeriesSubOne P (a * b) := by
  rw [baseBinomialSeriesSubOne_eq P a, subst_sub (hasSubst_baseBinomialSeriesSubOne P b), hcomp a b, ← coe_substAlgHom (hasSubst_baseBinomialSeriesSubOne P b),
    map_one, baseBinomialSeriesSubOne_eq]

theorem characterExponentPadicInt_mul (P : discreteValuedGaloisData p Cp G) (σ τ : G) :
    characterExponentPadicInt P (σ * τ) = characterExponentPadicInt P τ * characterExponentPadicInt P σ := by
  rw [characterExponentPadicInt, map_mul, Units.val_mul, mul_comm]

theorem twistedBinomialSubst_mul (P : discreteValuedGaloisData p Cp G) (hcomp : binomialCompositionLaw P) (σ τ : G)
    (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) :
    twistedBinomialSubst P (σ * τ) f = twistedBinomialSubst P σ (twistedBinomialSubst P τ f) := by
  rw [twistedBinomialSubst_apply, twistedBinomialSubst_apply, twistedBinomialSubst_apply, powerSeriesCoeffAction_mul, mapS_subst,
    subst_comp_subst_apply (hasSubst_baseBinomialSeriesSubOne P _) (hasSubst_baseBinomialSeriesSubOne P _)]
  congr 1
  funext i
  rw [subst_Y P hcomp, characterExponentPadicInt_mul]

theorem baseBinomialSeriesSubOne_one (P : discreteValuedGaloisData p Cp G) (hone : binomialOneLaw P) : baseBinomialSeriesSubOne P 1 = X 0 := by
  rw [baseBinomialSeriesSubOne_eq, hone, add_sub_cancel_left]

theorem twistedBinomialSubst_one (P : discreteValuedGaloisData p Cp G) (hone : binomialOneLaw P)
    (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) : twistedBinomialSubst P 1 f = f := by
  rw [twistedBinomialSubst_apply, powerSeriesCoeffAction_one]
  have h1 : characterExponentPadicInt P 1 = 1 := by simp [characterExponentPadicInt]
  have h2 : (fun _ : Fin (rankOneBase P).g => baseBinomialSeriesSubOne P (characterExponentPadicInt P 1)) = X := by
    funext i
    rw [h1, baseBinomialSeriesSubOne_one P hone]
    congr 1
    exact (Fin.fin_one_eq_zero i).symm
  rw [h2, subst_self]
  rfl

def integralTwistedSubst (P : discreteValuedGaloisData p Cp G) (σ : G) : (rankOneBase P).integralPowerSeries →+* (rankOneBase P).integralPowerSeries :=
  ((twistedBinomialSubst P σ).comp (rankOneBase P).integralPowerSeries.subtype).codRestrict (rankOneBase P).integralPowerSeries
    fun f => twistedBinomialSubst_int P σ f f.2

theorem integralTwistedSubst_coe (P : discreteValuedGaloisData p Cp G) (σ : G) (f : (rankOneBase P).integralPowerSeries) :
    ((integralTwistedSubst P σ f : (rankOneBase P).integralPowerSeries) : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      twistedBinomialSubst P σ f := rfl

theorem integralTwistedSubst_mul (P : discreteValuedGaloisData p Cp G) (hcomp : binomialCompositionLaw P) (σ τ : G) :
    integralTwistedSubst P (σ * τ) = (integralTwistedSubst P σ).comp (integralTwistedSubst P τ) := by
  ext f : 1
  apply Subtype.ext
  exact twistedBinomialSubst_mul P hcomp σ τ f

theorem integralTwistedSubst_one (P : discreteValuedGaloisData p Cp G) (hone : binomialOneLaw P) :
    integralTwistedSubst P 1 = RingHom.id _ := by
  ext f : 1
  apply Subtype.ext
  exact twistedBinomialSubst_one P hone f

def formalActionOfLaws (P : discreteValuedGaloisData p Cp G) (hcomp : binomialCompositionLaw P) (hone : binomialOneLaw P) :
    G →* ((rankOneBase P).integralPowerSeries ≃+* (rankOneBase P).integralPowerSeries) where
  toFun σ := RingEquiv.ofRingHom (integralTwistedSubst P σ) (integralTwistedSubst P σ⁻¹)
    (by rw [← integralTwistedSubst_mul P hcomp, mul_inv_cancel, integralTwistedSubst_one P hone])
    (by rw [← integralTwistedSubst_mul P hcomp, inv_mul_cancel, integralTwistedSubst_one P hone])
  map_one' := by
    ext f : 1
    apply Subtype.ext
    exact twistedBinomialSubst_one P hone f
  map_mul' := by
    intro σ τ
    ext f : 1
    apply Subtype.ext
    exact twistedBinomialSubst_mul P hcomp σ τ f

theorem formalActionOfLaws_coe (P : discreteValuedGaloisData p Cp G) (hcomp : binomialCompositionLaw P) (hone : binomialOneLaw P)
    (σ : G) (f : (rankOneBase P).integralPowerSeries) :
    ((formalActionOfLaws P hcomp hone σ f : (rankOneBase P).integralPowerSeries) : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      twistedBinomialSubst P σ f := rfl

theorem twistedBinomialSubst_C (P : discreteValuedGaloisData p Cp G) (σ : G) (c : Cp) :
    twistedBinomialSubst P σ (C c) = C (σ • c) := by
  rw [twistedBinomialSubst_apply, powerSeriesCoeffAction, map_C, subst_C]
  rfl

theorem twistedBinomialSubst_C_mul (P : discreteValuedGaloisData p Cp G) (σ : G) (c : Cp)
    (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) :
    twistedBinomialSubst P σ (C c * f) = C (σ • c) * twistedBinomialSubst P σ f := by
  rw [map_mul]
  congr 1
  rw [twistedBinomialSubst_apply, powerSeriesCoeffAction, map_C, subst_C]
  rfl

theorem formalActionOfLaws_semilinear (P : discreteValuedGaloisData p Cp G) (hcomp : binomialCompositionLaw P) (hone : binomialOneLaw P)
    (σ : G) (c : Cp) (f g : (rankOneBase P).integralPowerSeries) (_ : ‖c‖ ≤ 1)
    (hg : (g : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      C c * (f : MvPowerSeries (Fin (rankOneBase P).g) Cp)) :
    (formalActionOfLaws P hcomp hone σ g : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      C (σ • c) * (formalActionOfLaws P hcomp hone σ f : MvPowerSeries (Fin (rankOneBase P).g) Cp) := by
  rw [formalActionOfLaws_coe, formalActionOfLaws_coe, hg, twistedBinomialSubst_C_mul]

theorem constantCoeff_formalActionOfLaws_eq_zero (P : discreteValuedGaloisData p Cp G) (hcomp : binomialCompositionLaw P) (hone : binomialOneLaw P)
    (σ : G) (f : (rankOneBase P).integralPowerSeries)
    (hf : constantCoeff (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) = 0) :
    constantCoeff (formalActionOfLaws P hcomp hone σ f : MvPowerSeries (Fin (rankOneBase P).g) Cp) = 0 := by
  rw [formalActionOfLaws_coe, twistedBinomialSubst_apply]
  refine constantCoeff_subst_eq_zero (hasSubst_baseBinomialSeriesSubOne P _) (fun _ => baseBinomialSeriesSubOne_const P _) ?_
  rw [powerSeriesCoeffAction, constantCoeff_map, hf]
  simp

theorem formalActionOfLaws_preserves_C_mul (P : discreteValuedGaloisData p Cp G) (hcomp : binomialCompositionLaw P) (hone : binomialOneLaw P)
    (σ : G) (κ : Cp) (f g : (rankOneBase P).integralPowerSeries) (_ : ‖κ‖ ≤ 1)
    (hf : (f : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      C κ * (g : MvPowerSeries (Fin (rankOneBase P).g) Cp)) :
    ∃ g' : (rankOneBase P).integralPowerSeries,
      (formalActionOfLaws P hcomp hone σ f : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
        C κ * (g' : MvPowerSeries (Fin (rankOneBase P).g) Cp) := by
  by_cases hκ : κ = 0
  · refine ⟨0, ?_⟩
    rw [formalActionOfLaws_coe, hf, hκ, map_zero, zero_mul, map_zero]
    simp
  · refine ⟨⟨C ((σ • κ) * κ⁻¹) * twistedBinomialSubst P σ g, ?_⟩, ?_⟩
    · intro I
      rw [coeff_C_mul, norm_mul, norm_mul, norm_inv, (rankOneBase P).isom,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hκ), one_mul]
      exact twistedBinomialSubst_int P σ g g.2 I
    · show _ = C κ * (C ((σ • κ) * κ⁻¹) * twistedBinomialSubst P σ g)
      rw [formalActionOfLaws_coe, hf, twistedBinomialSubst_C_mul, ← mul_assoc, ← map_mul]
      congr 2
      rw [mul_comm κ, mul_assoc, inv_mul_cancel₀ hκ, mul_one]

theorem X_mem_integralPowerSeries₄ (P : discreteValuedGaloisData p Cp G) :
    (X 0 : MvPowerSeries (Fin (rankOneBase P).g) Cp) ∈ (rankOneBase P).integralPowerSeries := by
  intro I
  rw [coeff_X]
  split_ifs <;> simp

theorem formalActionOfLaws_X (P : discreteValuedGaloisData p Cp G) (hcomp : binomialCompositionLaw P) (hone : binomialOneLaw P)
    (σ : G) :
    (formalActionOfLaws P hcomp hone σ ⟨X 0, X_mem_integralPowerSeries₄ P⟩ : MvPowerSeries (Fin (rankOneBase P).g) Cp) =
      baseBinomialSeries P (characterExponentPadicInt P σ) - 1 := by
  rw [formalActionOfLaws_coe, twistedBinomialSubst_apply]
  show subst _ (powerSeriesCoeffAction (rankOneBase P) σ (X 0)) = _
  rw [powerSeriesCoeffAction, map_X, subst_X (hasSubst_baseBinomialSeriesSubOne P _), baseBinomialSeriesSubOne_eq]

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries
