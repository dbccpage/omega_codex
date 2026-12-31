import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.Lattice.OmegaPowers

namespace AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂
open MvPowerSeries AbsoluteGrothendieck.MultivariableSenOperator.Stmt
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem lat_smul_mem {h : ℕ} (J : Ideal (padicIntMvPowerSeries p h)) (c : ℤ_[p]) {x : padicIntMvPowerSeries p h} (hx : x ∈ J) :
    c • x ∈ J := by
  rw [smul_eq_C_mul]
  exact J.mul_mem_left _ hx

def omegaIdealPowSaturation (h n j : ℕ) : Submodule ℤ_[p] (padicIntMvPowerSeries p h) where
  carrier := {f | ∃ e : ℕ, ((p : ℤ_[p]) ^ e) • f ∈ OmegaIdeal p h n ^ j}
  add_mem' := by
    rintro f g ⟨e, he⟩ ⟨e', he'⟩
    refine ⟨e + e', ?_⟩
    have h1 : ((p : ℤ_[p]) ^ (e + e')) • f = ((p : ℤ_[p]) ^ e') • (((p : ℤ_[p]) ^ e) • f) := by
      rw [smul_smul, pow_add, mul_comm]
    have h2 : ((p : ℤ_[p]) ^ (e + e')) • g = ((p : ℤ_[p]) ^ e) • (((p : ℤ_[p]) ^ e') • g) := by
      rw [smul_smul, pow_add]
    rw [smul_add, h1, h2]
    exact add_mem (lat_smul_mem p _ _ he) (lat_smul_mem p _ _ he')
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c f ⟨e, he⟩
    refine ⟨e, ?_⟩
    rw [smul_comm]
    exact lat_smul_mem p _ _ he

theorem lat_mem_S {h n j : ℕ} {f : padicIntMvPowerSeries p h} :
    f ∈ omegaIdealPowSaturation p h n j ↔ ∃ e : ℕ, ((p : ℤ_[p]) ^ e) • f ∈ OmegaIdeal p h n ^ j :=
  Iff.rfl

theorem lat_sat_of {h n j : ℕ} {f : padicIntMvPowerSeries p h} {a : ℤ_[p]} (ha : a ≠ 0)
    (hf : a • f ∈ omegaIdealPowSaturation p h n j) : f ∈ omegaIdealPowSaturation p h n j := by
  obtain ⟨e, he⟩ := hf
  refine ⟨e + a.valuation, ?_⟩
  have hu := PadicInt.unitCoeff_spec ha
  have hu1 : ((PadicInt.unitCoeff ha)⁻¹ : ℤ_[p]ˣ) * (PadicInt.unitCoeff ha : ℤ_[p]) = 1 :=
    Units.inv_mul _
  have hk : ((p : ℤ_[p]) ^ (e + a.valuation)) • f =
      (((PadicInt.unitCoeff ha)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (((p : ℤ_[p]) ^ e) • a • f) := by
    rw [smul_smul, smul_smul]
    congr 1
    rw [pow_add]
    linear_combination (-((p : ℤ_[p]) ^ e * (p : ℤ_[p]) ^ a.valuation)) * hu1 -
      ((((PadicInt.unitCoeff ha)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) ^ e) * hu
  rw [hk]
  exact lat_smul_mem p _ _ he

theorem isTorsionFree_quotient_omegaIdealPowSaturation (h n j : ℕ) : Module.IsTorsionFree ℤ_[p] (padicIntMvPowerSeries p h ⧸ omegaIdealPowSaturation p h n j) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun a q hq => ?_
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    exact (Submodule.Quotient.mk_eq_zero _).2 (lat_sat_of p ha hq)

theorem lat_span_le (h n j : ℕ) :
    Ideal.span (Set.range fun i => om p h n i ^ j) ≤ OmegaIdeal p h n ^ j := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  exact Ideal.pow_mem_pow (omega_mem_omegaIdeal p h n i) j

theorem lat_fin (hD : PowerSeriesDivisionStep p) (h n j : ℕ) :
    Module.Finite ℤ_[p] (padicIntMvPowerSeries p h ⧸ omegaIdealPowSaturation p h n j) := by
  classical
  refine ⟨⟨Finset.univ.image (fun M : Fin h → Fin (p ^ n * j) =>
    (omegaIdealPowSaturation p h n j).mkQ (∏ i, (X i : padicIntMvPowerSeries p h) ^ (M i : ℕ))), ?_⟩⟩
  rw [eq_top_iff]
  rintro q -
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨c, hc⟩ := hD h (p ^ n * j) (fun i => om p h n i ^ j) (fun i => omega_pow_eq_X_pow_add_p_mul p h n j i) f
  have hS : f - ∑ M, c M • ∏ i, (X i : padicIntMvPowerSeries p h) ^ (M i : ℕ) ∈ omegaIdealPowSaturation p h n j :=
    ⟨0, by rw [pow_zero, one_smul]; exact lat_span_le p h n j hc⟩
  have he : Submodule.Quotient.mk (p := omegaIdealPowSaturation p h n j) f =
      (omegaIdealPowSaturation p h n j).mkQ (∑ M, c M • ∏ i, (X i : padicIntMvPowerSeries p h) ^ (M i : ℕ)) :=
    (Submodule.Quotient.eq _).2 hS
  rw [he, map_sum]
  refine Submodule.sum_mem _ fun M _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ M))))

end
end AbsoluteGrothendieck.IwasawaAlgebraModules.JetLattice₂
