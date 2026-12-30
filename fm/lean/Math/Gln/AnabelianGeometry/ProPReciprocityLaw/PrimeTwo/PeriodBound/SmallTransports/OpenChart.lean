import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SiegelChart.Existence
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Disc.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Flow
open Filter Topology Matrix MumfordTateTateForms.LG ProP.Family
open ProP.Count (Mat)

variable (ι : ℂ ≃+* ℂ_[2]) {g : ℕ} {Ω : Mat g ℂ} {X σ : Type} {L : Filter X}

section
variable {x : X → σ → ℂ} {a : σ → ℂ} (h : ∀ i, Tendsto (fun t => ι (x t i)) L (𝓝 (ι (a i))))
include h

theorem tendsto_aeval {R : Subring ℂ} (P : MvPolynomial σ R) :
    Tendsto (fun t => ι (MvPolynomial.aeval (x t) P)) L (𝓝 (ι (MvPolynomial.aeval a P))) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.aeval_C] using tendsto_const_nhds
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P j hP => simpa only [map_mul, MvPolynomial.aeval_X] using hP.mul (h j)

theorem tendsto_dotProduct [Fintype σ] (e : σ → ℂ) : Tendsto (fun t => ι (e ⬝ᵥ x t)) L (𝓝 (ι (e ⬝ᵥ a))) := by
  simp only [dotProduct, map_sum, map_mul]
  exact tendsto_finsetSum _ fun i _ => (h i).const_mul _

end

theorem tendsto_normalise {R : Subring ℂ} {C : Family.Chart g R} (mem : Ω ∈ C.domain) {Ω' : X → Mat g ℂ}
    {c : X → ℂ} (period : ∀ t, IsPeriodMatrix (Ω' t))
    (h : ∀ β, Tendsto (fun t => ι ((c t • null (Ω' t)) β)) L (𝓝 (ι (null Ω β)))) :
    (∀ᶠ t in L, Ω' t ∈ C.domain) ∧ ∀ a, Tendsto (fun t => ι (C.normalise (thetaSeries 16 (Ω' t) 0) a)) L
      (𝓝 (ι (C.normalise (thetaSeries 16 Ω 0) a))) := by
  have level (a) : Tendsto (fun t => ι ((levelMatrix g *ᵥ (c t • null (Ω' t))) a)) L
    (𝓝 (ι ((levelMatrix g *ᵥ null Ω) a))) := tendsto_dotProduct ι h _
  simp only [mulVec_smul, null_eq_quarterMatrix (period _), null_eq_quarterMatrix mem.1,
    levelMatrix_quarterMatrix] at level
  have scale := tendsto_dotProduct ι level (R.subtype ∘ C.e)
  have ne : ∀ᶠ t in L, c t ≠ 0 ∧ C.scale (thetaSeries 16 (Ω' t) 0) ≠ 0 :=
    (scale.eventually_ne ((map_ne_zero ι).2 mem.2.1)).mono fun t h => by simpa [Family.Chart.scale] using h
  have normalise (a) : Tendsto (fun t => ι (C.normalise (thetaSeries 16 (Ω' t) 0) a)) L
      (𝓝 (ι (C.normalise (thetaSeries 16 Ω 0) a))) := by
    have := (scale.inv₀ ((map_ne_zero ι).2 mem.2.1)).mul (level a)
    simp only [← map_inv₀, ← map_mul] at this
    exact this.congr' (ne.mono fun t h => congrArg ι (congrFun (Series.normalise_smul (C := C) h.1) a))
  refine ⟨?_, normalise⟩
  filter_upwards [ne, (tendsto_aeval ι (fun j => tendsto_aeval ι normalise (C.t j)) C.d).eventually_ne
    ((map_ne_zero ι).2 mem.2.2)] with t ne d using ⟨period t, ne.2, (map_ne_zero ι).1 d⟩

theorem exists_open_chart (hg : 0 < g) (hΩ : IsPeriodMatrix Ω) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (n : ℕ) (Φ : Raw K₀ n g) (Z : LevelRing.Lin n g), LevelRing.Std Φ Z 0 ∧ Φ.Fam 3 ∧
      ∃ w ∈ Φ.T, Z w = Ω ∧ ∀ V ∈ nearby ι Φ w, ∃ δ > (0 : ℝ), ∀ v c, IsPeriodMatrix (Z v) →
        (∀ β, ‖ι (c * null (Z v) β - null Ω β)‖ ≤ δ) → v ∈ V := by
  obtain ⟨K₀, C, fin, roots, mem⟩ := Chart.exists_mem_domain hΩ (NeZero.pos (2 * 3)) (NeZero.pos (32 * 3))
  obtain ⟨Φ, Z, hS, hF, -, -, hT, -, coordinates⟩ :=
    familyOfChart g 3 _ K₀ C hg.ne' Nat.prime_three (by omega) (NeZero.ne _) dvd_rfl fin roots ⟨Ω, mem⟩
  obtain ⟨w, rfl⟩ := (hS.rng.2 Ω).2 ⟨hΩ.1, by simp⟩
  have hw : w ∈ Φ.T := hT ▸ mem
  refine ⟨K₀, _, Φ, Z, hS, hF, w, hw, rfl, fun V hV => ?_⟩
  let L := comap (fun t : {v // IsPeriodMatrix (Z v)} × ℂ => ι ∘ (t.2 • null (Z t.1))) (𝓝 (ι ∘ null (Z w)))
  obtain ⟨domain, limit⟩ := tendsto_normalise ι (L := L) (c := Prod.snd) mem (fun t => t.1.2)
    (tendsto_pi_nhds.1 tendsto_comap)
  replace domain : ∀ᶠ t in L, t.1.1 ∈ Φ.T := hT ▸ domain
  have near : Tendsto (·.1.1) L (nearby ι Φ w) := by
    rw [Disc.tendsto_nearby, (coordinates w hw).1, (coordinates w hw).2]
    exact ⟨domain, tendsto_pi_nhds.2 fun j => (tendsto_aeval ι limit (C.t j)).congr'
        (domain.mono fun t h => congrArg ι (congrFun (coordinates _ h).1.symm j)),
      (tendsto_aeval ι limit C.a).congr' (domain.mono fun t h => congrArg ι (coordinates _ h).2.symm)⟩
  obtain ⟨δ, hδ, h⟩ := (Metric.nhds_basis_closedBall.comap _).eventually_iff.1 (near.eventually hV)
  exact ⟨δ, hδ, fun v c period le => h (x := (⟨v, period⟩, c))
    ((dist_pi_le_iff hδ.le).2 fun β => by simpa [dist_eq_norm] using le β)⟩

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Flow
