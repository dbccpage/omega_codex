import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Place

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open MumfordTateTateForms.LG ProP.Family

variable {l g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

namespace Chart

theorem exists_hasGoodReduction (hΩ : IsPeriodMatrix Ω) (M : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime) (j : ℂ ≃+* ℂ_[q]), M < q ∧ HasGoodReduction j.toRingHom Ω := by
  classical
  obtain ⟨D, hD⟩ := Seeds.Place.exists_ringEquiv_integral
    (Finset.univ.image fun s : Quarter g × Quarter g => null Ω s.1 / null Ω s.2)
  obtain ⟨q, large, hq⟩ := Nat.exists_infinite_primes (M + D + 1)
  have := Fact.mk hq
  obtain ⟨j, hj⟩ := hD q (by omega)
  refine ⟨q, this, j, by omega, fun β β' => ?_⟩
  obtain ⟨δ, hδ⟩ := (LevelRing.supRow_of LevelRing.stk LevelRing.rieRow_of g Ω hΩ 0).1 β
  rw [thetaCoordinate_eq_coord] at hδ
  have h := hj _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β', β + δ + δ)))
  rw [map_div₀, norm_div] at h
  exact ⟨δ, (div_le_one (norm_pos_iff.2 ((map_ne_zero j).2 hδ))).1 h⟩

theorem exists_mem_domain (hΩ : IsPeriodMatrix Ω) {b m : ℕ} (hb : 0 < b) (hm : 0 < m) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (C : Family.Chart g (IntegersAwayFrom₂ K₀ b)), FiniteDimensional ℚ K₀ ∧
      (∀ ζ : ℂ, ζ ^ m = 1 → ζ ∈ K₀) ∧ Ω ∈ C.domain := by
  obtain ⟨q, _, j, large, good⟩ := exists_hasGoodReduction hΩ (b + 2)
  obtain ⟨K₀, C, fin, roots, mem, -⟩ := Series.exists_chart (chartExists (projectionExists tangentBound
    (deformationBound tangentBound) nullDimension (boundaryDimension nullDimension))) j (by omega)
    (Nat.not_dvd_of_pos_of_lt hb (by omega)) hm hΩ good
  exact ⟨K₀, C, fin, roots, mem⟩

theorem bas_of_fam [Fact l.Prime] {K₀ : IntermediateField ℚ ℂ} {n : ℕ} {Φ : Raw K₀ n g} {Z c}
    (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (roots : ∀ ζ : ℂ, ζ ^ (32 * l) = 1 → ζ ∈ K₀) : LevelRing.Bas Φ l :=
  have pre := (LevelRing.preRow _ _ _ Φ Z c l hS hF).1
  ⟨⟨hF.b_dvd.1, hF.b_dvd.2.1, hF.b_dvd.2.2,
    roots _ (by exact_mod_cast LevelRing.I.exp_two_pi_I_one_div_pow (32 * l) (NeZero.ne _))⟩, pre.dom, pre.chart, pre.an, pre.etale⟩

end Chart

theorem exists_chart [Fact l.Prime] (hl : l ≠ 2) (hg : 0 < g) (hΩ : IsPeriodMatrix Ω) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (n : ℕ) (Φ : Raw K₀ n g) (Z : LevelRing.Lin n g),
      LevelRing.Std Φ Z 0 ∧ LevelRing.Bas Φ l ∧ Φ.Fam l ∧ ∃ w ∈ Φ.T, Z w = Ω := by
  obtain ⟨K₀, C, fin, roots, mem⟩ := Chart.exists_mem_domain hΩ (NeZero.pos (2 * l)) (NeZero.pos (32 * l))
  obtain ⟨Φ, Z, hS, hF, -, -, hT, -⟩ :=
    familyOfChart g l _ K₀ C hg.ne' Fact.out hl (NeZero.ne _) dvd_rfl fin roots ⟨Ω, mem⟩
  obtain ⟨w, rfl⟩ := (hS.rng.2 Ω).2 ⟨hΩ.1, by simp⟩
  exact ⟨K₀, _, Φ, Z, hS, Chart.bas_of_fam hS hF roots, hF, w, hT ▸ mem, rfl⟩

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
