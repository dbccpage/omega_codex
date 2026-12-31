import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.ThreeEigenvaluesExample

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def planeInclusion : C(Lat p (Fin 2), Lat p (Fin 3)) :=
  ⟨fun y => ![y 0, y 1, 0], continuous_pi fun i => by
    fin_cases i <;> simp <;> first | exact continuous_apply _ | exact continuous_const⟩

@[simp] theorem incl_0 (y : Lat p (Fin 2)) : planeInclusion y 0 = y 0 := rfl
@[simp] theorem incl_1 (y : Lat p (Fin 2)) : planeInclusion y 1 = y 1 := rfl
@[simp] theorem incl_2 (y : Lat p (Fin 2)) : planeInclusion y 2 = 0 := rfl

theorem incl_ext (y : Lat p (Fin 2)) (x : Lat p (Fin 3)) (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = 0) : x = planeInclusion y := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

def planeHaarDistribution : Dist p (Lat p (Fin 3)) := push p haarDistribution planeInclusion

theorem μP_apply (f : LocallyConstant (Lat p (Fin 3)) ℂ_[p]) :
    planeHaarDistribution f = haarDistribution (LocallyConstant.comap planeInclusion f) := rfl

theorem incl_lev {Y : Type} (f : Lat p (Fin 3) → Y) (n : ℕ) (hf : Lev p f n) :
    Lev p (fun y => f (planeInclusion y)) n := by
  intro x y h
  apply hf
  intro i; fin_cases i
  · exact h 0
  · exact h 1
  · simp only [Fin.reduceFinMk, Fin.isValue, incl_2, sub_self, norm_zero]; positivity

theorem μP_inv (T : Lat p (Fin 3) → Lat p (Fin 3)) (T2 : Lat p (Fin 2) → Lat p (Fin 2))
    (h2 : preservesCongruences T2) (hc : ∀ y, T (planeInclusion y) = planeInclusion (T2 y)) : Inv p planeHaarDistribution T := by
  intro f g hg
  rw [μP_apply, μP_apply]
  apply haarDistribution_invariant T2 h2
  intro y
  simp only [LocallyConstant.coe_comap, Function.comp_apply]
  rw [hg, hc]

def planeEigenvalues : Fin 2 → ℤ_[p] := ![1, wzγ]

theorem norm_planeEigenvalues (i : Fin 2) : ‖planeEigenvalues (p := p) i‖ = 1 := by
  fin_cases i
  · exact norm_U2 _ one_U2
  · exact norm_U2 _ gamma_mem_U2

theorem L3_Inst : OrderTwoGrowthExample p := by
  have hr : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.out.one_lt
  let r2 : Fin 2 → Fin (p ^ 2) := fun _ => ⟨1, hr⟩
  let F : LocallyConstant (Lat p (Fin 3)) ℂ_[p] :=
    ⟨fun x => if padicDigits 2 (x 0) = 1 ∧ padicDigits 2 (x 1) = 1 then 1 else 0,
      IsLocallyConstant.comp₂ ((isLocallyConstant_padicDigits 2).comp_continuous (continuous_apply 0))
        ((isLocallyConstant_padicDigits 2).comp_continuous (continuous_apply 1))
        (fun a b => if a = 1 ∧ b = 1 then (1 : ℂ_[p]) else 0)⟩
  have hF : LocallyConstant.comap planeInclusion F = residueCellIndicator₂ 2 r2 := by
    ext y
    simp only [LocallyConstant.coe_comap, Function.comp_apply, χL_apply]
    show (if padicDigits 2 (planeInclusion y 0) = 1 ∧ padicDigits 2 (planeInclusion y 1) = 1 then (1 : ℂ_[p]) else 0) = _
    congr 1
    apply propext
    rw [funext_iff, Fin.forall_fin_two]
    simp [latticeResidues, r2, Fin.ext_iff]
  refine ⟨planeHaarDistribution, 1, latticeDiagonalMap threeGeometricEigenvalues, fun j => LinearMap.proj j, threeGeometricEigenvalues, Φ3_close,
    fun j x => rfl, u3_U2, u3_inj, ⟨0, fun n a f hf => ?_⟩, fun ψ h0 hm => ?_,
    fun f S hS => ?_, ?_, fun b hb => ?_, fun j => linearMap_proj_ne_zero j, F, ?_, ?_⟩
  · rw [μP_apply]
    have := norm_haarDistribution_le (LocallyConstant.comap planeInclusion f) n
      (incl_lev f n (cell_lev f n a hf)) (fun y => forall_norm_indicator_le_one f _ hf _)
    simpa [Fintype.card_fin, mul_comm] using this
  · rw [μP_apply]
    refine H_char _ ?_ (fun x y => ?_)
    · simp only [LocallyConstant.coe_comap, Function.comp_apply]
      rw [← h0]; congr 1
      exact (incl_ext 0 0 rfl rfl rfl).symm
    · simp only [LocallyConstant.coe_comap, Function.comp_apply]
      rw [← hm]; congr 1
      exact (incl_ext _ _ (by simp) (by simp) (by simp)).symm
  · rw [μP_apply]
    exact H_rat _ (fun y => rat_ind f S hS _)
  · refine μP_inv _ (fun y i => planeEigenvalues i * y i) (iso_scale planeEigenvalues norm_planeEigenvalues) (fun y => ?_)
    refine incl_ext _ _ ?_ ?_ ?_ <;> simp [threeGeometricEigenvalues, planeEigenvalues]
  · refine μP_inv _ (fun y i => b * y i) (iso_scale (fun _ => b) (fun _ => norm_U2 b hb))
      (fun y => ?_)
    refine incl_ext _ _ ?_ ?_ ?_ <;> simp
  · intro x hx
    show (if padicDigits 2 (x 0) = 1 ∧ padicDigits 2 (x 1) = 1 then (1 : ℂ_[p]) else 0) = 0
    rw [if_neg]
    rintro ⟨h0, h1⟩
    rcases hx with hx | hx
    · have hx' : x 0 = 0 := hx
      rw [hx', padicDigits_zero] at h0; exact zero_ne_one h0
    · have hx' : x 1 = 0 := hx
      rw [hx', padicDigits_zero] at h1; exact zero_ne_one h1
  · rw [μP_apply, hF, H_χL]
    exact inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
