import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TraceEstimate.Main
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))}
variable {ε : Fin N → Kˣ →ₜ* ℂ_[p]ˣ} {ϑ : Kˣ →ₜ* ℂ_[p]ˣ}
variable [NeZero N] {𝔅}

variable (Λ) in
def radialConst (w : Emb p K → ℤ) (σ : LegIndex F N → Emb p K) (u : LegIndex F N → Kˣ) : ℂ_[p] :=
  ∏ τ, (Λ.c τ ^ N * ∏ j, cEmb τ (u j) / Λ.per (σ j) τ) ^ w τ

theorem FarguesFontaineRing.IsFamily.isBounded {e} (he : 𝔅.IsFamily (N := N) e)
    (unit : ∀ V ⊆ Apart Λ _, IsCompact V → deRhamComplex.Exact (𝔅.X {ν | ‖(ν : K)‖ ≠ 1} V) (dimSubLegCount F N) (e V))
    (𝒱 : Weight N) (hε : ∀ k, IsLocallyConstant (ε k))
    {h : (Kˣ →ₜ* ℂ_[p]ˣ) → (LegIndex F N → Emb p K) → (LegIndex F N → Kˣ) → AlexanderSpanierDeRhamCochain p (Hol (MatrixDisc F N))}
    (push : ∀ ϑ : Kˣ →ₜ* ℂ_[p]ˣ, IsLocallyConstant ϑ → ∀ σ u o, ∀ᶠ t in 𝓝[>] 0, ∃ U V, IsEigenclassSheet U V ε ϑ (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) ∧
      𝔅.IsPush U .univ ϑ (AlexanderSpanierDeRhamCochain.beta Λ ε ϑ σ u o t) (e V) (h ϑ σ u)) :
    IsBounded Λ (fun j : LegIndex F N => ε j.1) fun χ σ u => radialConst Λ (integerWeights χ) σ u • vec F 𝒱 (fun τ => integerWeights χ τ - high 𝒱) (h (sm χ) σ u) := by
  obtain ⟨d, d0, n, H⟩ := TraceEstimate.bound (ε := ε) he unit 𝒱
  obtain ⟨z, hz⟩ := NormedField.exists_lt_norm ℂ_[p] ((p : ℝ) ^ ((dimY F N).toNat + 3))
  have z0 : 0 < ‖z‖ := hz.trans_le' (by positivity)
  refine ⟨d / ‖z‖, by positivity, n, fun I _ a χ σ u o hχ ex => ?_⟩
  obtain ⟨t, ex, sh, rad⟩ := (ex.and_eventually ((eventually_all.2 fun i => push _ (hχ i).1.smooth (σ i) (u i) (o i)).and
    (eventually_all.2 fun i => TraceEstimate.isRad (Λ := Λ) (integerWeights (χ i)) (σ i) (u i) (o i) hε (hχ i).1.smooth
      (fun τ => zero_le_one.trans ((hχ i).2 τ)) (z * a i)))).exists
  have ex := ex.weighted_smul (s := decay Λ _ d n) (norm_pos_iff.1 z0) fun x _ =>
    ⟨by rw [decay]; positivity, by rw [decay, ← mul_assoc, mul_div_cancel₀ _ z0.ne', decay]⟩
  have := (H I _ _ _ _ _ _ (fun i => (hχ i).2) sh rad (by
    simpa only [TraceEstimate.radial_eq, map_smul, smul_mul_assoc, mul_smul, Finset.smul_sum] using ex)).trans hz.le
  simp only [mul_smul, ← Finset.smul_sum, norm_smul] at this
  exact (mul_le_iff_le_one_right z0).1 this
end ArtinSoluble.L.BerkovichSpaces
