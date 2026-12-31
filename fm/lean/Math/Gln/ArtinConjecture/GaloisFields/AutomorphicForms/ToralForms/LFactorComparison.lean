import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Matrix LocalCorrespondence LocalCorrespondence.LF NumberField Polynomial
noncomputable section
namespace ArtinGaloisProofs.F8B_tor
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem unit_one (ω : x.Kˣ →* ℂˣ) (hω : Continuous ω) (z : x.Kˣ) (hz : ‖(z : x.K)‖ = 1) : ‖(ω z : ℂ)‖ = 1 := by
  haveI : ProperSpace x.K := ProperSpace.of_locallyCompactSpace x.K
  haveI : CompactSpace (Metric.sphere (0 : x.K) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hne : ∀ t : Metric.sphere (0 : x.K) 1, (t : x.K) ≠ 0 := fun t e => by simpa [e] using t.2
  let f : Metric.sphere (0 : x.K) 1 → x.Kˣ := fun t => Units.mk0 t.1 (hne t)
  have hf : Continuous f := Units.continuous_iff.2 ⟨continuous_subtype_val,
    by simpa [f, Function.comp_def, Pi.inv_def] using Continuous.inv₀ continuous_subtype_val hne⟩
  obtain ⟨C, hC⟩ := (isCompact_range ((Units.continuous_val.comp (hω.comp hf)).norm)).bddAbove
  have le : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → ‖(ω u : ℂ)‖ ≤ 1 := fun u hu => by
    by_contra c
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (not_le.1 c)
    have hm : ((u ^ k : x.Kˣ) : x.K) ∈ Metric.sphere (0 : x.K) 1 := by simp [hu]
    have h : ‖(ω (f ⟨_, hm⟩) : ℂ)‖ ≤ C := hC ⟨_, rfl⟩
    rw [show f ⟨_, hm⟩ = u ^ k from Units.ext rfl] at h
    simp at h
    exact absurd h (not_le.2 hk)
  refine le_antisymm (le z hz) ?_
  have h := le z⁻¹ (by simp [hz])
  simp only [map_inv, Units.val_inv_eq_inv_val, norm_inv] at h
  exact (inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))).1 h

def uinv (ω : x.Kˣ →* ℂˣ) : x.Kˣ →* ℂˣ where
  toFun z := Units.mk0 ((‖(ω z : ℂ)‖ : ℂ) / (ω z : ℂ)) (div_ne_zero (by simp) (Units.ne_zero _))
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [mul_div_mul_comm])

theorem mul_uinv_eq_norm (ω : x.Kˣ →* ℂˣ) (z) : (ω z : ℂ) * (uinv ω z : ℂ) = (‖(ω z : ℂ)‖ : ℂ) := by
  simp [uinv, mul_div_cancel₀]

theorem norm_uinv_eq_one (ω : x.Kˣ →* ℂˣ) (z) : ‖(uinv ω z : ℂ)‖ = 1 := by simp [uinv]

theorem continuous_uinv₂ (ω : x.Kˣ →* ℂˣ) (h : Continuous ω) : Continuous (uinv ω) := by
  have hv : Continuous fun z => (ω z : ℂ) := Units.continuous_val.comp h
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact (Complex.continuous_ofReal.comp hv.norm).div hv fun z => Units.ne_zero _
  · simpa [uinv, Function.comp_def, Pi.div_def] using hv.div (Complex.continuous_ofReal.comp hv.norm) fun z => by simp

theorem whittaker_eq_of_iso {ρ ρ' : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)} (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (ψ : AddChar x.K Circle) :
    AutomorphicRepresentationsGL.Wh ρ ψ = AutomorphicRepresentationsGL.Wh ρ' ψ := by
  obtain ⟨e, he⟩ := h
  have he' : ∀ g z, ρ.π g (e.symm z) = e.symm (ρ'.π g z) := fun g z => e.injective (by simp [he])
  ext W
  constructor
  · rintro ⟨Λ, h1, y, rfl⟩
    exact ⟨Λ ∘ₗ e.symm.toLinearMap, fun u hu z => by simp [← he', h1 u hu], e y, funext fun g => by simp [← he]⟩
  · rintro ⟨Λ, h1, y, rfl⟩
    exact ⟨Λ ∘ₗ e.toLinearMap, fun u hu z => by simp [he, h1 u hu], e.symm y, funext fun g => by simp [he]⟩

theorem gen_snd {𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))} {P Pd : ℂ[X]} {ε : ℂ → ℂ} (p0 : Pd.eval 0 = 1)
    (h : LocalCorrespondence.HasLocalFactors x 𝓘 (AutomorphicRepresentationsGL.evq x.v P) (AutomorphicRepresentationsGL.evq x.v Pd) ε) : AutomorphicRepresentationsGL.GeneratesLFactorIdeal x.v (Prod.snd '' 𝓘) Pd :=
  ⟨p0, by
    rintro _ ⟨Ψ, m, rfl⟩
    obtain ⟨e, e', -, a, -⟩ := h.2.2 Ψ m
    exact ⟨e', PairFunctionalEquation.quot_eq.1 a⟩, let ⟨Ψ, a, b⟩ := h.2.1; ⟨Ψ, a, PairFunctionalEquation.quot_eq.1 b⟩⟩

theorem same_poly (D : Ms x) (hn : 1 < n) (σ : Irr x n) (τ : Irr x 1) (gs : σ.Generic)
    {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)} (hi : AutomorphicRepresentationsGL.IsIsomorphicRep σ.rp ρ) {P Pd Q Qd : ℂ[X]} {ε η : ℂ → ℂ}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ τ.rp D.ψ P Pd ε) (L' : LocalCorrespondence.HasLocalLAndEpsilonFactors D σ τ (AutomorphicRepresentationsGL.evq x.v Q) (AutomorphicRepresentationsGL.evq x.v Qd) η)
    (q0 : Q.eval 0 = 1) (d0 : Qd.eval 0 = 1) : P = Q ∧ Pd = Qd := by
  obtain ⟨ω, -, hω⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ x 1 τ
  have L0 : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors σ.rp τ.rp D.ψ P Pd ε := by
    unfold AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors AutomorphicRepresentationsGL.LEpsilonFactorsOfLt at L ⊢
    rw [whittaker_eq_of_iso hi]
    rcases L with L | ⟨l, -⟩ | ⟨l, -⟩
    · exact .inl L
    · omega
    · omega
  have pp : P.eval 0 = 1 ∧ Pd.eval 0 = 1 := by
    rcases L0 with ⟨-, l⟩ | ⟨l, -⟩ | ⟨l, -⟩
    · exact ⟨l.1.1, l.2.1.1⟩
    · omega
    · omega
  have A := (Fin1.jacquet_piatetski_shapiro_shalika_second_property x D.ψ n 1 σ τ P Pd ε D.cont D.ne Nat.one_pos gs (LocalCorrespondence.generic_induced_data_holds.gen1 x τ) L0 ω hω).1 hn
  have B := ((Fin1.aux_term_four x D n 1 σ τ _ _ _).1 L' ω hω).1 hn
  exact ⟨PairFunctionalEquation.lFactor_generator_unique (PairFunctionalEquation.gen_of pp.1 A) (PairFunctionalEquation.gen_of q0 B),
    PairFunctionalEquation.lFactor_generator_unique (gen_snd pp.2 A) (gen_snd d0 B)⟩

end ArtinGaloisProofs.F8B_tor
end
