import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MaximalLeafSemisimplicity.Span
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.SemisimpleJets.Derivation

namespace AbsoluteGrothendieck.UniformWeights.LA
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries
  Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : TM.SurfaceGroupLiftData p} (M : TM.OpenSubgroupAugmentationModule X) {ζ : Fin M.h → ℂ_[p]}

theorem ab_mul_of_mem {x y : X.F} (hx : x ∈ M.V) (hy : y ∈ M.V) : M.ab (x * y) = M.ab x + M.ab y :=
  funext fun i => (M.pair.2.2.1 i).2 x hx y hy

theorem ab_one_eq_zero₂ : M.ab 1 = 0 := by
  have := ab_mul_of_mem M M.V.one_mem M.V.one_mem
  rw [mul_one] at this
  exact left_eq_add.1 this

theorem ab_inv_of_mem {x : X.F} (hx : x ∈ M.V) : M.ab x⁻¹ = - M.ab x := by
  have := ab_mul_of_mem M hx (M.V.inv_mem hx)
  rw [mul_inv_cancel, ab_one_eq_zero₂] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem functional_D_lift_mul (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {j : ℕ} {l : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p]}
    (hl : ∀ x ∈ relationSpanModOrder p M.toDat ζ j, l x = 0) {v y : X.F} (hv : v ∈ M.V) (hy : y ∈ M.V) :
    l (translatedVector hζ (M.D (surfaceGroupLiftSection p X (v * y)))) = l (translatedVector hζ (M.D (surfaceGroupLiftSection p X v))) +
      l (iwasawaShiftRingHom hζ (th p (M.ab v)) • translatedVector hζ (M.D (surfaceGroupLiftSection p X y))) := by
  have h1 := translatedJetFunctional_deriv_lift_cocycle hζ hl hv hy 1
  simp only [one_smul, one_mul, sub_smul, map_sub] at h1
  rw [← translatedVector_smul]
  show translatedJetFunctional hζ l _ = translatedJetFunctional hζ l _ + translatedJetFunctional hζ l _
  linear_combination h1

theorem functional_eq_zero_of_constantCoeff_eq_zero (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {n : ℕ}
    (hn : ∀ a : Fin M.h → ℤ_[p], (∀ i, (p : ℤ_[p]) ^ n ∣ a i) → constantCoeff (iwasawaShiftRingHom hζ (th p a - 1)) = 0)
    {j : ℕ} {μ : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p]} (hl : ∀ x ∈ relationSpanModOrder p M.toDat ζ j, μ x = 0)
    (h0 : ∀ y ∈ M.V, (∀ i, (p : ℤ_[p]) ^ n ∣ M.ab y i) → μ (translatedVector hζ (M.D (surfaceGroupLiftSection p X y))) = 0)
    (x : Fin M.R → padicComplexPowerSeries p M.h) (hx : constantCoeff (∑ r, x r * iwasawaShiftRingHom hζ (th p (M.δ r) - 1)) = 0) : μ x = 0 := by
  classical
  let g : X.F → Fin M.R → padicComplexPowerSeries p M.h := fun y => translatedVector hζ (M.D (surfaceGroupLiftSection p X y))
  let ν : X.F → padicComplexPowerSeries p M.h →ₗ[ℂ_[p]] ℂ_[p] := fun y =>
    { toFun := fun f => μ (f • g y)
      map_add' := fun a b => by rw [add_smul, map_add]
      map_smul' := fun c a => by rw [smul_assoc, map_smul]; rfl }
  have hν : ∀ y (f : padicComplexPowerSeries p M.h), (j : ℕ∞) ≤ order f → ν y f = 0 := fun y f hf =>
    jetFunctional_eq_zero_of_low_coeff_eq_zero hl _ fun r I hI => coeff_of_lt_order
      (lt_of_lt_of_le (by exact_mod_cast hI) ((hf.trans le_self_add).trans le_order_mul))
  have hc : ∀ v ∈ M.V, ∀ y ∈ M.V, μ (g (v * y)) = μ (g v) + ν y (iwasawaShiftRingHom hζ (th p (M.ab v))) :=
    fun v hv y hy => functional_D_lift_mul M hζ hl hv hy
  have s1 : ∀ y ∈ M.V, (∀ i, (p : ℤ_[p]) ^ n ∣ M.ab y i) → ∀ f, ν y f = 0 := fun y hy hd =>
    functional_eq_zero_of_vanish_on_pow_dvd hζ hn (ν y) j (hν y) fun a ha => by
      obtain ⟨u, hu, rfl⟩ := M.pair.2.2.2.1 a
      have := hc u hu y hy
      rw [h0 u hu ha, h0 _ (M.V.mul_mem hu hy) fun i => by
        rw [ab_mul_of_mem M hu hy]; exact dvd_add (ha i) (hd i), zero_add] at this
      exact this.symm
  have s2 : ∀ v ∈ M.V, ∀ f, ν v f = constantCoeff f * μ (g v) := fun v hv f => by
    let ν' : padicComplexPowerSeries p M.h →ₗ[ℂ_[p]] ℂ_[p] := ν v - μ (g v) • coeff 0
    have e : ∀ f, ν' f = ν v f - constantCoeff f * μ (g v) := fun f => by
      simp [ν', mul_comm]
    rw [← sub_eq_zero, ← e]
    refine functional_eq_zero_of_vanish_on_pow_dvd hζ hn ν' (j + 1) (fun f hf => ?_) (fun a ha => ?_) f
    · rw [e, hν v f (le_trans (by exact_mod_cast Nat.le_succ j) hf),
        one_le_order_iff_constCoeff_eq_zero.1 (le_trans (by exact_mod_cast Nat.le_add_left 1 j) hf)]
      simp
    · obtain ⟨y, hy, rfl⟩ := M.pair.2.2.2.1 a
      have hy' : v⁻¹ * y * v ∈ M.V := M.V.mul_mem (M.V.mul_mem (M.V.inv_mem hv) hy) hv
      have hd : M.ab (v⁻¹ * y * v) = M.ab y := by
        rw [ab_mul_of_mem M (M.V.mul_mem (M.V.inv_mem hv) hy) hv, ab_mul_of_mem M (M.V.inv_mem hv) hy, ab_inv_of_mem M hv]
        abel
      have e1 := hc y hy v hv
      have e2 := hc v hv _ hy'
      rw [s1 _ hy' (by rw [hd]; exact ha), show v * (v⁻¹ * y * v) = y * v by group, e1, h0 y hy ha] at e2
      have e3 := hn _ ha
      rw [map_sub, map_sub, map_one, map_one, sub_eq_zero] at e3
      rw [e, e3]
      linear_combination e2
  let c : X.F → ℂ_[p] := fun v => μ (g v)
  let e : X.F → ℂ_[p] := fun v => constantCoeff (iwasawaShiftRingHom hζ (th p (M.ab v)))
  have s3 : ∀ v ∈ M.V, ∀ y ∈ M.V, c (v * y) = c v + e v * c y := fun v hv y hy => by
    show μ _ = _
    rw [hc v hv y hy, s2 y hy]
  have s4 : ∀ v ∈ M.V, ∀ y ∈ M.V, c (v * y) = c (y * v) := fun v hv y hy => by
    have h1 := M.V.mul_mem hv hy
    have h2 := M.V.mul_mem hy hv
    have h3 := M.V.mul_mem h1 (M.V.inv_mem h2)
    have h4 : M.ab (v * y * (y * v)⁻¹) = 0 := by
      rw [ab_mul_of_mem M h1 (M.V.inv_mem h2), ab_inv_of_mem M h2, ab_mul_of_mem M hv hy, ab_mul_of_mem M hy hv]; abel
    have h5 := s3 _ h3 _ h2
    have h6 : c (v * y * (y * v)⁻¹) = 0 := h0 _ h3 fun i => by rw [h4]; exact dvd_zero _
    rw [inv_mul_cancel_right, h6] at h5
    have h7 : e (v * y * (y * v)⁻¹) = 1 := by
      show constantCoeff (iwasawaShiftRingHom hζ (th p (M.ab _))) = 1
      rw [h4, OpenGroupFoxCalculus.binomialMonomial_zero, map_one, map_one]
    rwa [h7, zero_add, one_mul] at h5
  let v : Fin M.R → X.F := fun r => X.pr (M.b r)
  have hv : ∀ r, v r ∈ M.V := fun r => (M.b r).2
  have s5 : μ x = ∑ r, constantCoeff (x r) * c (v r) := by
    have e1 : x = ∑ r, x r • translatedVector hζ (Pi.single r 1) := funext fun s => by
      simp [translatedVector, Pi.single_apply, apply_ite (iwasawaShiftRingHom hζ)]
    conv_lhs => rw [e1]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← s2 _ (hv r)]
    have h3 : M.D (M.b r) = Pi.single r 1 := M.foxDerivationMatrix.2.1 r
    have h4 := (mem_relationSpanModOrder_iff M.toDat ζ j).1 (derivation_sub_mem_relationSpanModOrder_of_pr_eq M hζ j (M.b r).2 (surfaceGroupLiftSection_mem_comap (hv r)) (pr_surfaceGroupLiftSection X _).symm)
    obtain ⟨q, hq⟩ := h4
    have h5 := hl (x r • (translatedVector hζ (M.D (M.b r)) - g (v r))) ((mem_relationSpanModOrder_iff M.toDat ζ j).2 ⟨fun k => x r * q k, fun s => by
      have := Ideal.mul_mem_left _ (x r) (hq s)
      simpa only [mul_sub, Finset.mul_sum, mul_assoc, Pi.smul_apply, smul_eq_mul] using this⟩)
    rw [smul_sub, map_sub, sub_eq_zero, h3] at h5
    exact h5
  have s6 : ∑ r, constantCoeff (x r) * (e (v r) - 1) = 0 := by
    rw [← hx, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, map_sub, map_sub, map_one, map_one, M.δ_eq]
  rw [s5]
  by_cases he : ∃ u ∈ M.V, e u ≠ 1
  · obtain ⟨u, hu, hu1⟩ := he
    have h1 : ∀ r, (e u - 1) * c (v r) = (e (v r) - 1) * c u := fun r => by
      have := s4 u hu _ (hv r)
      rw [s3 u hu _ (hv r), s3 _ (hv r) u hu] at this
      linear_combination this
    apply mul_left_cancel₀ (sub_ne_zero.2 hu1)
    rw [Finset.mul_sum, mul_zero, Finset.sum_congr rfl fun r _ => by rw [mul_left_comm, h1, ← mul_assoc],
      ← Finset.sum_mul, s6, zero_mul]
  · push Not at he
    refine Finset.sum_eq_zero fun r _ => ?_
    have h1 : ∀ N : ℕ, c (v r ^ N) = N * c (v r) ∧ M.ab (v r ^ N) = N • M.ab (v r) := fun N => by
      induction N with
      | zero =>
        rw [pow_zero, ab_one_eq_zero₂]
        exact ⟨by simpa using h0 1 M.V.one_mem fun i => by rw [ab_one_eq_zero₂]; exact dvd_zero _, by simp⟩
      | succ N ih =>
        rw [pow_succ', s3 _ (hv r) _ (M.V.pow_mem (hv r) N), he _ (hv r), ih.1,
          ab_mul_of_mem M (hv r) (M.V.pow_mem (hv r) N), ih.2, succ_nsmul']
        exact ⟨by push_cast; ring, rfl⟩
    have h2 : c (v r ^ p ^ n) = 0 := h0 _ (M.V.pow_mem (hv r) _) fun i => by
      rw [(h1 _).2, Pi.smul_apply, nsmul_eq_mul]; push_cast; exact dvd_mul_right _ _
    have hN : ((p ^ n : ℕ) : ℂ_[p]) ≠ 0 := by exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    rw [(h1 _).1] at h2
    rw [(mul_eq_zero.1 h2).resolve_left hN, mul_zero]

end
end AbsoluteGrothendieck.UniformWeights.LA
