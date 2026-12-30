import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnPowerSeries

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem norm_iota_padicInt_le_one₂ (S : W4Base p Cp G) (x : ℤ_[p]) : ‖S.ι x‖ ≤ 1 := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_le (continuous_norm.comp S.ι_cont) continuous_const) fun n => ?_
  rw [map_natCast]
  exact IsUltrametricDist.norm_natCast_le_one Cp n

theorem norm_iota_unit_eq_one (S : W4Base p Cp G) (u : ℤ_[p]ˣ) : ‖S.ι (u : ℤ_[p])‖ = 1 := by
  have h1 := norm_iota_padicInt_le_one₂ S u
  have h2 := norm_iota_padicInt_le_one₂ S ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have h3 : S.ι (u : ℤ_[p]) * S.ι ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  refine le_antisymm h1 (not_lt.mp fun h => ?_)
  have : ‖S.ι (u : ℤ_[p])‖ * ‖S.ι ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])‖ < 1 :=
    calc _ ≤ ‖S.ι (u : ℤ_[p])‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ < 1 := by linarith
  linarith

theorem ι_fix (S : W4Base p Cp G) (σ : G) (x : ℤ_[p]) : σ • S.ι x = S.ι x := by
  have hc : Continuous fun y : Cp => σ • y :=
    (AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom G Cp σ)
      fun y => S.isom σ y).continuous
  refine congrFun (PadicInt.denseRange_natCast.equalizer (hc.comp S.ι_cont) S.ι_cont ?_) x
  funext n
  show σ • S.ι (n : ℤ_[p]) = S.ι (n : ℤ_[p])
  rw [map_natCast]
  exact map_natCast (MulSemiringAction.toRingHom G Cp σ) n

def characterScaling (S : W4Base p Cp G) (σ : G) : Fin S.g → Cp :=
  Function.update 1 0 (S.ι (S.chi σ : ℤ_[p]))

theorem prod_scal (S : W4Base p Cp G) (σ : G) (I : Fin S.g →₀ ℕ) :
    (I.prod fun s m => characterScaling S σ s ^ m) = S.ι (S.chi σ : ℤ_[p]) ^ (I 0) := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rw [Finset.prod_eq_single 0]
  · simp [characterScaling]
  · intro b _ hb
    simp [characterScaling, Function.update_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ 0) h

def twistedPowerSeriesActionHom (S : W4Base p Cp G) (σ : G) : S.PS →+* S.PS :=
  (rescale (characterScaling S σ)).comp (powerSeriesCoeffAction S σ)

theorem twistedPowerSeriesActionHom_eq (S : W4Base p Cp G) (σ : G) (f : S.PS) :
    twistedPowerSeriesActionHom S σ f = S.semilinearActPowerSeries σ f := by
  ext I
  rw [twistedPowerSeriesActionHom, RingHom.comp_apply, coeff_rescale, prod_scal, powerSeriesCoeffAction_coeff]
  rfl

theorem be_act_eq_chi_mul_smul₂ (S : W4Base p Cp G) (σ : G) (a : padicRationalSpace p S.h) :
    S.be (S.act σ a) = S.ι (S.chi σ : ℤ_[p]) * σ • S.be a := by
  unfold W4Base.be
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul', S.H'_fix σ _ (S.pointCoordMem j), S.c_equiv, mul_assoc]

theorem lin_act0 (S : W4Base p Cp G) (σ : G) (a : padicRationalSpace p S.h) :
    S.lin (S.act σ a) 0 = S.ι (S.chi σ : ℤ_[p]) * σ • S.lin a 0 := by
  simp only [W4Base.lin, Fin.cons_zero]
  exact be_act_eq_chi_mul_smul₂ S σ a

theorem lin_actS (S : W4Base p Cp G) (σ : G) (a : padicRationalSpace p S.h) (l : Fin S.e) :
    S.lin (S.act σ a) l.succ = σ • S.lin a l.succ := by
  simp only [W4Base.lin, Fin.cons_succ]
  exact S.up_equiv σ l a

theorem semilinearActPowerSeries_expLin (S : W4Base p Cp G) (σ : G) (a : padicRationalSpace p S.h) :
    S.semilinearActPowerSeries σ (S.expLin (S.lin a)) = S.expLin (S.lin (S.act σ a)) := by
  ext I
  show S.ι (S.chi σ : ℤ_[p]) ^ (I 0) *
      MulSemiringAction.toRingHom G Cp σ (∏ i, S.lin a i ^ I i / ((I i).factorial : Cp)) =
    ∏ i, S.lin (S.act σ a) i ^ I i / ((I i).factorial : Cp)
  rw [map_prod, Fin.prod_univ_succ, Fin.prod_univ_succ, lin_act0]
  simp only [map_div₀, map_pow, map_natCast, MulSemiringAction.toRingHom_apply, lin_actS]
  rw [mul_pow]
  ring

theorem leafExample_gnorm_act (S : W4Base p Cp G) (σ : G) (a : padicRationalSpace p S.h) :
    S.gnorm (S.act σ a) = S.gnorm a := by
  unfold W4Base.gnorm
  congr 1
  funext i
  congr 1
  induction i using Fin.cases with
  | zero => rw [lin_act0, norm_mul, norm_iota_unit_eq_one, one_mul, S.isom]
  | succ l => rw [lin_actS, S.isom]

def groupRingActionHom (S : W4Base p Cp G) (σ : G) :
    AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+* AddMonoidAlgebra S.PS (padicRationalSpace p S.h) :=
  (AddMonoidAlgebra.mapDomainRingHom S.PS (S.act σ).toLinearMap.toAddMonoidHom).comp
    (AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) (twistedPowerSeriesActionHom S σ))

theorem groupRingActionHom_single (S : W4Base p Cp G) (σ : G) (a : padicRationalSpace p S.h) (f : S.PS) :
    groupRingActionHom S σ (AddMonoidAlgebra.single a f) =
      AddMonoidAlgebra.single (S.act σ a) (S.semilinearActPowerSeries σ f) := by
  simp [groupRingActionHom, AddMonoidAlgebra.coe_mapRingHom, AddMonoidAlgebra.map_single,
    AddMonoidAlgebra.mapDomain_single, twistedPowerSeriesActionHom_eq]

theorem groupRingActionHom_rel (S : W4Base p Cp G) (σ : G) (x : AddMonoidAlgebra S.PS (padicRationalSpace p S.h))
    (hx : x ∈ S.rel) : groupRingActionHom S σ x ∈ S.rel := by
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨S.act σ t, ?_, ?_⟩
  · show S.gnorm (S.act σ t) < expConvergenceRadius p
    rw [leafExample_gnorm_act]
    exact ht
  · rw [map_sub, groupRingActionHom_single, groupRingActionHom_single, ← twistedPowerSeriesActionHom_eq S σ 1, map_one, map_zero,
      semilinearActPowerSeries_expLin]

theorem semilinearActPowerSeries_inv_apply (S : W4Base p Cp G) (σ : G) (f : S.PS) :
    S.semilinearActPowerSeries σ⁻¹ (S.semilinearActPowerSeries σ f) = f := by
  ext I
  show S.ι (S.chi σ⁻¹ : ℤ_[p]) ^ (I 0) *
      σ⁻¹ • (S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • coeff I f) = coeff I f
  rw [smul_mul', smul_pow', ι_fix, inv_smul_smul, ← mul_assoc, ← mul_pow, ← map_mul,
    ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one, one_pow, one_mul]

theorem rankOneCharacterAction_inv (S : W4Base p Cp G) (σ : G) (a : padicRationalSpace p S.h) :
    S.act σ⁻¹ (S.act σ a) = a := by
  rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

theorem groupRingActionHom_inv (S : W4Base p Cp G) (σ : G) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    groupRingActionHom S σ⁻¹ (groupRingActionHom S σ y) = y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single a f => rw [groupRingActionHom_single, groupRingActionHom_single, rankOneCharacterAction_inv, semilinearActPowerSeries_inv_apply]

def ainfActionHom (S : W4Base p Cp G) (σ : G) : S.Ainf →+* S.Ainf :=
  Ideal.quotientMap (Ideal.span S.rel) (groupRingActionHom S σ) (by
    rw [Ideal.span_le]
    intro x hx
    exact Ideal.subset_span (groupRingActionHom_rel S σ x hx))

theorem ainfActionHom_mk (S : W4Base p Cp G) (σ : G) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    ainfActionHom S σ (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (groupRingActionHom S σ y) :=
  Ideal.quotientMap_mk

theorem ainfActionHom_inv (S : W4Base p Cp G) (σ : G) :
    (ainfActionHom S σ⁻¹).comp (ainfActionHom S σ) = RingHom.id S.Ainf := by
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun y => ?_
  simp only [RingHom.comp_apply, ainfActionHom_mk, groupRingActionHom_inv, RingHom.id_apply]

def ainfAction (S : W4Base p Cp G) (σ : G) : S.Ainf ≃+* S.Ainf :=
  RingEquiv.ofRingHom (ainfActionHom S σ) (ainfActionHom S σ⁻¹)
    (by simpa using ainfActionHom_inv S σ⁻¹) (ainfActionHom_inv S σ)

theorem ainfAction_mono₂ (S : W4Base p Cp G) (σ : G) (a : padicRationalSpace p S.h) (f : S.PS) :
    ainfAction S σ (S.mono a f) = S.mono (S.act σ a) (S.semilinearActPowerSeries σ f) := by
  show ainfActionHom S σ (Ideal.Quotient.mk _ _) = _
  rw [ainfActionHom_mk, groupRingActionHom_single]
  rfl

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
