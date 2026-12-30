import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.EigensectionModule

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.W71.Ch PowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}

def coeffAutAction (σ : CC ≃+* CC) : (Fin R → PowerSeries CC) →+ (Fin R → PowerSeries CC) where
  toFun w r := map σ.toRingHom (w r)
  map_zero' := by funext r; simp
  map_add' v w := by funext r; simp

theorem coeffAutAction_apply (σ : CC ≃+* CC) (w : Fin R → PowerSeries CC) (r : Fin R) :
    coeffAutAction σ w r = map σ.toRingHom (w r) := rfl

theorem coeffAutAction_smul (σ : CC ≃+* CC) (c : CC) (w : Fin R → PowerSeries CC) :
    coeffAutAction σ (c • w) = σ c • coeffAutAction σ w := by
  funext r; ext n; simp [coeffAutAction_apply, coeff_map]

theorem map_ringEquiv_derivative (σ : CC ≃+* CC) (f : PowerSeries CC) :
    map σ.toRingHom (derivative (R := CC) f) = derivative (R := CC) (map σ.toRingHom f) := by
  ext n; simp [coeff_map, coeff_derivative]

theorem map_eq_self_of_coeff_fixed (σ : CC ≃+* CC) {f : PowerSeries CC} (hf : ∀ n, σ (coeff n f) = coeff n f) :
    map σ.toRingHom f = f := by
  ext n; simp [coeff_map, hf]

theorem act_Th (σ : CC ≃+* CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (hT : ∀ i j n, σ (coeff n (T i j)) = coeff n (T i j)) (w : Fin R → PowerSeries CC) :
    ThetaConnection T (coeffAutAction σ w) = coeffAutAction σ (ThetaConnection T w) := by
  funext r
  simp only [ThetaConnection, coeffAutAction_apply, map_add, map_mul, map_X, map_ringEquiv_derivative, Matrix.mulVec, dotProduct, map_sum,
    map_eq_self_of_coeff_fixed σ (hT _ _)]

theorem dividedConnection_coeffAction_comm (σ : CC ≃+* CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (hT : ∀ i j n, σ (coeff n (T i j)) = coeff n (T i j)) (w : Fin R → PowerSeries CC) :
    dividedConnection T (coeffAutAction σ w) = coeffAutAction σ (dividedConnection T w) := by
  funext r
  ext n
  rw [coeff_dividedConnection, act_Th σ T hT, coeffAutAction_apply, coeffAutAction_apply, ← map_sub, coeff_map, coeffAutAction_apply, coeff_map,
    coeff_dividedConnection]

theorem oneJetMap_coeffAutAction (σ : CC ≃+* CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (hT : ∀ i j n, σ (coeff n (T i j)) = coeff n (T i j)) (w : Fin R → PowerSeries CC) (i : Fin R ⊕ Fin R) :
    oneJetMap T (coeffAutAction σ w) i = σ (oneJetMap T w i) := by
  rcases i with r | r
  · simp [oneJetMap_inl, coeffAutAction_apply, coeff_map]
  · rw [oneJetMap_inr, oneJetMap_inr, dividedConnection_coeffAction_comm σ T hT, coeffAutAction_apply, coeffAutAction_apply, coeff_map, coeff_map, map_sub]
    rfl

theorem map_expSeries_ringEquiv (σ : CC ≃+* CC) (y : CC) : map σ.toRingHom (es y) = es (σ y) := by
  ext n
  simp [es, coeff_map, coeff_rescale, coeff_exp]

theorem act_Hol (σ : CC ≃+* CC) (hσ : ∀ c, ‖σ c‖ = ‖c‖) {β0 : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a, σ (β0 a) = β0 a) {f : PowerSeries CC} (hf : Hol β0 f) : Hol β0 (map σ.toRingHom f) := by
  intro r hr
  obtain ⟨S, g, hfg, hg⟩ := hf r hr
  refine ⟨S, fun a => map σ.toRingHom (g a), ?_, fun a ha => ?_⟩
  · rw [hfg, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, map_expSeries_ringEquiv, hβ]
  · have := hg a ha
    simpa [Conv, coeff_map, hσ] using this

theorem N_act (σ : CC ≃+* CC) (hσ : ∀ c, ‖σ c‖ = ‖c‖) (β0 : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → PowerSeries CC)
    (hβ : ∀ a, σ (β0 a) = β0 a) (hT : ∀ i j n, σ (coeff n (T i j)) = coeff n (T i j))
    (hδ : ∀ i n, σ (coeff n (δ i)) = coeff n (δ i)) :
    ∀ w ∈ kernelEigensectionModule β0 T δ, coeffAutAction σ w ∈ kernelEigensectionModule β0 T δ :=
  kernelEigensectionModule_map_mem β0 T δ (coeffAutAction σ) σ (coeffAutAction_smul σ) fun y w hw hd => by
    refine mem_kernelEigensectionModule_of_isEig β0 T δ (y := σ y) ⟨fun r => act_Hol σ hσ hβ (hw.1 r), fun r => ?_⟩ ?_
    · rw [act_Th σ T hT, coeffAutAction_apply, coeffAutAction_apply, hw.2 r, map_mul, map_add, map_one, map_mul, map_C, map_X]
      rfl
    · have := congrArg (map σ.toRingHom) hd
      simp only [dotProduct, map_sum, map_mul, map_zero, map_eq_self_of_coeff_fixed σ (hδ _)] at this
      simpa [dotProduct, coeffAutAction_apply] using this

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
