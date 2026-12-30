import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.TwoRamifiedCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]

theorem cyc_range (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (t d : F)
    (hd : d ∈ Cyc (t * e (Multiplicative.ofAdd 1) * t⁻¹)) :
    ∃ a : ℤ_[p], d = t * e (Multiplicative.ofAdd a) * t⁻¹ := by
  set f : Multiplicative ℤ_[p] →* F := (MulAut.conj t).toMonoidHom.comp e with hf
  have hfc : Continuous f := (continuous_const.mul he).mul continuous_const
  have hcl : IsClosed (f.range : Set F) := (isCompact_range hfc).isClosed
  have hle : Cyc (t * e (Multiplicative.ofAdd 1) * t⁻¹) ≤ f.range :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨Multiplicative.ofAdd 1, rfl⟩) hcl
  obtain ⟨a, ha⟩ := hle hd
  exact ⟨Multiplicative.toAdd a, ha.symm⟩

theorem map_ofAdd_natCast_mul (e : Multiplicative ℤ_[p] →* F) (a : ℤ_[p]) (j : ℕ) :
    e (Multiplicative.ofAdd ((j : ℤ_[p]) * a)) = e (Multiplicative.ofAdd a) ^ j := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]

theorem hom_conj_padic_power_mul (M : Subgroup F) (hM : IsOpen (M : Set F)) {φ : M → ℂ_[p]}
    (hφ : isContinuousHomToCp p M φ) (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (t : F) (a : ℤ_[p])
    (ha : t * e (Multiplicative.ofAdd a) * t⁻¹ ∈ M) (u : ℤ_[p]) :
    ∃ hu : t * e (Multiplicative.ofAdd (u * a)) * t⁻¹ ∈ M,
      φ ⟨_, hu⟩ = (rankOneBaseCp p).ι u * φ ⟨_, ha⟩ := by
  have hc : Continuous fun u : ℤ_[p] => t * e (Multiplicative.ofAdd (u * a)) * t⁻¹ :=
    (continuous_const.mul (he.comp (continuous_ofAdd.comp
      (continuous_id.mul continuous_const)))).mul continuous_const
  have hnat : ∀ j : ℕ, t * e (Multiplicative.ofAdd ((j : ℤ_[p]) * a)) * t⁻¹ =
      (t * e (Multiplicative.ofAdd a) * t⁻¹) ^ j := fun j => by rw [map_ofAdd_natCast_mul, conj_pow]
  have hmem : ∀ u : ℤ_[p], t * e (Multiplicative.ofAdd (u * a)) * t⁻¹ ∈ M := fun u =>
    PadicInt.denseRange_natCast.induction_on u ((M.isClosed_of_isOpen hM).preimage hc) fun j => by
      rw [hnat]
      exact M.pow_mem ha j
  refine ⟨hmem u, ?_⟩
  refine PadicInt.denseRange_natCast.induction_on
    (p := fun u => φ ⟨_, hmem u⟩ = (rankOneBaseCp p).ι u * φ ⟨_, ha⟩) u
    (isClosed_eq (hφ.1.comp (hc.subtype_mk hmem)) ((rankOneBaseCp p).ι_cont.mul continuous_const)) fun j => ?_
  rw [map_natCast, ← cpHom_map_pow p hφ]
  congr 1
  exact Subtype.ext (hnat j)
end

theorem eigenhomKillsCusps_holds : EigenhomKillsCusps p := by
  intro hLOC H0 F _ _ _ _ _ _ ρ g n α β x hyp M H k φ hMn hMo hH hHH0 hφ hk d hd
  choose e he he1 _ using hyp.2.2
  obtain ⟨H', hH', hH'0, hL⟩ := hLOC H0 F ρ g n α β x hyp e he he1 M hMn hMo
  obtain ⟨c, t, hd⟩ := hd
  rw [← he1 c] at hd
  obtain ⟨a, ha⟩ := cyc_range p (e c) (he c) t d hd
  have haM : t * e c (Multiplicative.ofAdd a) * t⁻¹ ∈ M := ha ▸ d.2
  have hda : d = ⟨_, haM⟩ := Subtype.ext ha
  refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (diffQuotientLimitZero_of_ne_two hyp.1.1) (H ⊓ H') (by rw [Subgroup.coe_inf]; exact hH.inter hH')
    (1 - k) (by omega) _ ?_
  intro σ hσ
  set σ0 : H0 := ⟨σ, hHH0 hσ.1⟩ with hσ0
  obtain ⟨h1, h2⟩ := hL σ0 hσ.2
  obtain ⟨s, hs, hs'⟩ := h2 c
  obtain ⟨hu, hφu⟩ := hom_conj_padic_power_mul p M hMo hφ.1 (e c) (he c) t a haM (inertiaCyclotomicCharVal p σ)
  have hw : t * ((t⁻¹ * ρ σ0 t) * s) * t⁻¹ ∈ M := hMn.conj_mem _ (M.mul_mem (h1 t) hs) t
  have hρ : ρ σ0 (d : F) = (t * ((t⁻¹ * ρ σ0 t) * s) * t⁻¹) *
      (t * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * a)) * t⁻¹) *
      (t * ((t⁻¹ * ρ σ0 t) * s) * t⁻¹)⁻¹ := by
    rw [ha, map_mul, map_mul, map_inv, hs']
    show _ * (s * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * a)) * s⁻¹) * _ = _
    generalize e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * a)) = y
    group
  have hρM : ρ σ0 (d : F) ∈ M := by
    rw [hρ]
    exact M.mul_mem (M.mul_mem hw hu) (M.inv_mem hw)
  have E1 := hφ.2 σ0 hσ.1 d hρM
  have E2 : φ ⟨_, hρM⟩ = φ ⟨_, hu⟩ := by
    rw [← cpHom_map_conj p hφ.1 ⟨_, hw⟩ ⟨_, hu⟩]
    congr 1
    exact Subtype.ext hρ
  rw [E2, hφu, ← hda] at E1
  have E3 : cyclotomicCharPow p σ 1 * φ d = cyclotomicCharPow p σ k * σ • φ d := by
    simp only [cyclotomicCharPow, zpow_one]
    exact E1
  have h3 := congrArg (fun z => cyclotomicCharPow p σ (-k) * z) E3
  simp only [← mul_assoc, chiPow_add, neg_add_cancel, chiPow_zero, one_mul] at h3
  rw [← h3]
  congr 2
  ring

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights
