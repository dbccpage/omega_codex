import Gln.AbelianVarieties.ThetaFunctions.ThetaModels.PadicNorms
import Gln.AbelianVarieties.ThetaFunctions.ThetaModel.ProductProjections
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.LevelEightFixer
import Gln.AbelianVarieties.ThetaFunctions.Uniformization.GaloisActionPart02

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M : Fld} {A B C : AbVar K} {e : Qb →+* ℂ} {ε : ℚ → Qb} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A}
variable {T : RationalVectorPair (EightfoldIndex (Fin g)) ≃ₗ[ℚ] RationalVectorPair (EightfoldIndex (Fin g))} {l : ℕ}

theorem ZarhinCoordinates.lift (h : QuotientThetaModel A X π) (z : ZarhinCoordinates π.ker T l) {γ : Gal K} (f : FixesLevelEight A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : RationalVectorPair (Fin g) →ₗ[ℚ] RationalVectorPair (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (sy a b)) = ε (sy (U a) (U b))) →
      ∀ a, 8 • a ∈ ThetaAlgebraization.IntegralVectors₂ _ → T.symm (sigmaSumMap (fun _ : Fin 8 => U) (T a)) - a ∈ ThetaAlgebraization.IntegralVectors₂ _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.av.tht 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have u8 : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : RationalVectorPair (Fin g) →ₗ[ℚ] RationalVectorPair (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (ext_of_prj_eq fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, prj_U, prj_U, map_nsmul T,
      map_nsmul (prj i), hy]
  · obtain ⟨x, rfl⟩ := exists_eq_nsmul_ratVector (m := 8) (by decide) x
    exact hy x ▸ u8 x q
  obtain ⟨x, rfl⟩ := exists_eq_nsmul_ratVector (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (mem_lattice_of_sy_integral fun w p => by
      simpa only [sy_eq_ratSymplecticForm, map_nsmul, LinearMap.smul_apply, smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := exists_eq_nsmul_ratVector c0 b
  have b1 : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.onto _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, b1⟩)
  rw [← hs, ← map_nsmul] at b1
  have w1 : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl b1)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, hv⟩ := exists_eq_nsmul_ratVector (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := CharacterLemmas.exists_int_sy_of_mem_La (k₁ (u1 x1)) (k₁ w1)
  obtain ⟨z₂, e₂⟩ := CharacterLemmas.exists_int_sy_of_mem_La (k₁ x1) (k₁ w1)
  obtain ⟨z₃, e₃⟩ := q _ (u8 v (hv ▸ b1))
  obtain ⟨z₄, e₄⟩ := q _ b1
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 b1)
  have e₆ : sy x (c • s) = z₄ * (1 / 8) := by
    rw [← e₄, sy_eq_ratSymplecticForm (8 • x), map_nsmul (ratSymplecticForm _), LinearMap.smul_apply, nsmul_eq_mul, sy_eq_ratSymplecticForm]
    ring
  rw [e₆, (CharacterLemmas.e_zpow t _ _).1, map_zpow₀, f.2, ← (CharacterLemmas.e_zpow t _ _).1, ← e₆] at e₅
  have e₇ : ε (sy (U x) (U (c • s)) - sy x (c • s)) = 1 := mul_right_cancel₀ (CharacterLemmas.e_zpow t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨z₅, e₈⟩ := (ex_two_mul_rat_eq_one_iff _).1 ((X.md.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have e₉ := congrArg (fun w => sy x (U w - w)) hv
  refine ⟨z₁ - z₂ - z₃ + z₅, ?_⟩
  simp only [hy]
  simp only [sy_eq_ratSymplecticForm, map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply] at e₁ e₂ e₃ e₈ e₉ ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ e₉ ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - e₉

end ThetaUniformization.UniformizationLemmas

end
