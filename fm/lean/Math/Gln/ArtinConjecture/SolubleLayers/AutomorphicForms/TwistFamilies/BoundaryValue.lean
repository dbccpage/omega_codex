import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.TwoSidedSeries
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies
open ArtinSoluble.P Filter Topology IsLocalRing
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime]

theorem Val.map_tsum (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E] {y : ℕ → Qp p}
    (h : ∀ k, y k ∈ E) : algebraMap _ C (∑' k, y k) = ∑' k, algebraMap _ C (y k) := by
  have := FiniteDimensional.complete ℚ_[p] E
  have k (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] := (AddMonoidHomClass.isometry_of_norm ((algebraMap (Qp p) C).comp E.val.toRingHom)
    fun x => norm_algebraMap' C x.1).isClosedEmbedding.map_tsum (L := .unconditional ℕ) fun k => ⟨_, h k⟩
  exact (congrArg _ (k (Qp p)).symm).trans (k C)

theorem exists_value (h7 : 7 ≤ p) {C σ Λ : Type} [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) [Fintype σ] [CommRing Λ] [IsLocalRing Λ]
    [IsNoetherianRing Λ] {x : Chars p σ → Λ →+* Qp p} (h : IsDisc x) (b : ℕ) (F : Ser Λ) :
    ∃ a : MvPowerSeries σ B.F, Bdd a ∧ ∀ χ, B.Takes atTop (ev a χ) fun n => algebraMap _ C (value b (x χ) (B.ζ n - 1) F) := by
  classical
  have := B.complete
  obtain ⟨E, φ, _, hφ⟩ := h.ex
  have le a μ := ((hφ a).1 μ).2
  obtain ⟨L, L0, dec⟩ := Val.exists_decay p (IsNoetherian.noetherian (maximalIdeal Λ)) φ le fun a m => by
    have := (h.pt 1).lt a m
    rw [(hφ a).2, Disc.ev_eq, tsum_eq_single 0 fun μ ne => mul_eq_zero_of_right _ <|
      (Finsupp.ne_iff.1 ne).elim fun i k => Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [coord] using k)] at this
    simpa [Disc.mon] using this
  have sm χ a : HasSum (fun μ => algebraMap _ C ((φ a).coeff μ) * Disc.mon C χ μ) (algebraMap _ C (x χ a)) := by
    let K := IntermediateField.adjoin ℚ_[p] (.range (coord χ))
    have : FiniteDimensional ℚ_[p] K := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
    have := FiniteDimensional.complete ℚ_[p] ↥(E ⊔ K)
    have s := (Summable.of_norm (f := fun μ => (⟨(φ a).coeff μ * Disc.mon _ χ μ, mul_mem (le_sup_left (a := E) ((hφ a).1 μ).1)
      (le_sup_right (b := K) (prod_mem fun i _ => pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) _))⟩ : ↥(E ⊔ K)))
      (Disc.summable_norm ⟨1, le a⟩ χ)).map (E ⊔ K).val continuous_subtype_val
    rw [(hφ a).2, Disc.ev_eq]
    exact (s.hasSum.map _ (continuous_algebraMap (Qp p) C)).congr_fun fun μ => by simp [Disc.mon]
  obtain ⟨a, bd, k⟩ := Val.has B b E L0 (fun i => (φ ((PowerSeries.coeff i.2 F).1.coeff i.1.2)).coeff i.1.1) (fun _ => ((hφ _).1 _).1)
    fun i => dec _ _ ((PowerSeries.coeff i.2 F).2 _) _
  refine ⟨a, bd, fun χ => Bdry.takes_of_graph ((k χ).mono fun n ⟨u, g, s⟩ => ?_)⟩
  generalize B.ζ n - 1 = t at s ⊢
  suffices algebraMap _ C (value b (x χ) t F) = u by rwa [this]
  obtain ⟨K, _, mem⟩ := (h.pt χ).fin
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) t)
  have mt := le_sup_right (a := K) (IntermediateField.mem_adjoin_simple_self ℚ_[p] t)
  replace s := (Equiv.prodComm _ _).hasSum_iff.2 s
  simp only [value, Polynomial.eval₂_eq_sum, Polynomial.sum]
  rw [Val.map_tsum C _ fun k => mul_mem (sum_mem fun j _ => mul_mem (le_sup_left (a := K) (mem _)) (pow_mem (inv_mem (pow_mem mt _)) _)) (pow_mem mt _),
    ← s.tsum_eq, s.summable.tsum_prod]
  refine tsum_congr fun k => ?_
  have := ((Equiv.prodComm _ _).hasSum_iff.2 (s.summable.prod_factor k).hasSum).prod_fiberwise fun j =>
    ((sm χ ((PowerSeries.coeff k F).1.coeff j)).mul_right ((algebraMap _ C t ^ b)⁻¹ ^ j * algebraMap _ C t ^ k)).congr_fun fun μ => by simp [mul_assoc]
  rw [this.unique (hasSum_sum_of_ne_finset_zero (s := (PowerSeries.coeff k F).1.support) (by simp +contextual))]
  simp [Finset.sum_mul, mul_assoc]

end ArtinSoluble.X.CohomologyInFamilies
