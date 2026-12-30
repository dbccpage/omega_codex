import Gln.ArtinConjecture.GaloisFields.LFunctions.MainTermExpansion.HolomorphyReduction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResidueExpansionBound
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem prod_diag {m : ℕ} (f : Fin m → ℂ) (a : Fin m) : ∏ b, f b = f a * ∏ b, (if a ≠ b then f b else 1) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)]
  congr 1
  rw [← Finset.prod_filter]
  congr 1
  ext b
  simp [Finset.mem_erase, ne_comm]

theorem matchedResidueImplication_holds : MatchedResidueImplication := by
  intro h1 h2 h3 A hMO
  have g1 := h1 A hMO
  have g2 := h2 A
  have g3 := h3 A
  unfold ForallTwistData at g1 g2 g3 ⊢
  intro k _ _ k' L K _ _ hSet T gc hb R
  obtain ⟨n₁, M₁, hM1⟩ := g1 k k' L K hSet T gc hb R
  obtain ⟨M₃, hM3⟩ := g3 k k' L K hSet T gc hb R
  refine ⟨n₁, max M₁ M₃ + 1, fun n hn Tw hTw i m m' π π' x e he hR s hinj σ hσ hbox => ?_⟩
  have hth1 : th R ≤ 1 := by
    unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]
  have hs : ∀ j, max M₁ M₃ ≤ (s j).re := fun j => by
    have := (abs_le.1 (hbox j)).1
    have h0 : 0 < th R := by unfold th; positivity
    linarith
  have he' : ∀ a, π' (e a) = π a := by
    have h := he
    unfold FormMatchings at h; rw [Finset.mem_filter] at h; exact h.2
  have hMG := hM1 n hn Tw hTw i m m' π π' e he hR s σ (by linarith [le_max_left M₁ M₃]) hbox
  have hrk : ∑ a, (base T).rank (π a) ≤ R := by rw [sum_rank_eq_of_mem_matchings π π' e he]; exact hR
  have key := hM3 n Tw m π hrk (s ∘ e) (fun a => le_trans (le_max_right _ _) (hs (e a)))
  have hRes : ∀ π : Form k, DEz (W0 T Tw n gc) π π 0 = ((W0 T Tw n gc).Res π : ℂ) :=
    fun π => g2 k k' L K hSet T gc hb Tw n π
  have hden : ∏ a, ∏ b, (if π a = π' b ∧ e a ≠ b then s (e a) - s b else 1) =
      ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then (s ∘ e) a - (s ∘ e) b else 1) := by
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Equiv.prod_comp e (fun b => if π a = π' b ∧ e a ≠ b then s (e a) - s b else 1)]
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [he', e.injective.ne_iff, Function.comp]
    by_cases hab : a = b
    · simp [hab]
    · simp [hab, and_comm]
  have hDff : ∏ a, ∏ b, (if a ≠ b ∧ π a = π b then (s ∘ e) a - (s ∘ e) b else 1) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b _ => ?_
    split_ifs with h
    · exact sub_ne_zero.2 (fun h' => h.1 (e.injective (hinj h')))
    · exact one_ne_zero
  have heps : ∏ a, eps Tw i (π a) ((s ∘ e) a) = ∏ b, eps Tw i (π' b) (s b) := by
    rw [← Equiv.prod_comp e (fun b => eps Tw i (π' b) (s b))]
    exact Finset.prod_congr rfl fun a _ => by rw [he']; rfl
  have norms_le_uniformBound : (∏ a, ∏ b, DEz (W0 T Tw n gc) (π a) (π' b) ((s ∘ e) a - s b) *
        exp (-pr (sh ((W0 T Tw n gc).dat (π a)) ((s ∘ e) a + s b)) ((W0 T Tw n gc).dat (π' b)))) =
      (∏ a, ((W0 T Tw n gc).Res (π a) : ℂ)) *
        (∏ a, ∏ b, if a ≠ b then DEz (W0 T Tw n gc) (π a) (π b) ((s ∘ e) a - (s ∘ e) b) else 1) *
        (∏ a, ∏ b, exp (-pr (sh ((W0 T Tw n gc).dat (π a)) ((s ∘ e) a + (s ∘ e) b)) ((W0 T Tw n gc).dat (π b)))) := by
    have step : ∀ a, (∏ b, DEz (W0 T Tw n gc) (π a) (π' b) ((s ∘ e) a - s b) *
        exp (-pr (sh ((W0 T Tw n gc).dat (π a)) ((s ∘ e) a + s b)) ((W0 T Tw n gc).dat (π' b)))) =
        ∏ b, DEz (W0 T Tw n gc) (π a) (π b) ((s ∘ e) a - (s ∘ e) b) *
        exp (-pr (sh ((W0 T Tw n gc).dat (π a)) ((s ∘ e) a + (s ∘ e) b)) ((W0 T Tw n gc).dat (π b))) := fun a => by
      rw [← Equiv.prod_comp e]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [he']; rfl
    rw [Finset.prod_congr rfl fun a _ => step a]
    rw [Finset.prod_congr rfl fun a _ => Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl fun a _ => prod_diag (fun b => DEz (W0 T Tw n gc) (π a) (π b) ((s ∘ e) a - (s ∘ e) b)) a,
      Finset.prod_mul_distrib]
    simp only [sub_self, hRes]
  unfold PsiE ComplexLeftIntegrand
  dsimp only
  rw [hden, norms_le_uniformBound, hMG, ← heps]
  unfold g0
  have hk : (∏ a, 2 * AsC (W0 T Tw n gc) 1 (π a) ((s ∘ e) a)) *
      (∏ a, ∏ b, if a < b then (if π a = conjugateDualForm (π b) then 1 else (s ∘ e) a + (s ∘ e) b) *
        DEz (W0 T Tw n gc) (π a) (conjugateDualForm (π b)) ((s ∘ e) a + (s ∘ e) b) else 1) *
      (∏ a, ∏ b, exp (-pr (sh ((W0 T Tw n gc).dat (π a)) ((s ∘ e) a + (s ∘ e) b)) ((W0 T Tw n gc).dat (π b)))) =
      (∏ a, ∏ b, if a ≤ b then (s ∘ e) a + (s ∘ e) b else 1) /
        Apm (-1) (∑ a, sh ((W0 T Tw n gc).dat (π a)) ((s ∘ e) a)) := key
  calc _ = ((∏ a, 2 * AsC (W0 T Tw n gc) 1 (π a) ((s ∘ e) a)) *
      (∏ a, ∏ b, if a < b then (if π a = conjugateDualForm (π b) then 1 else (s ∘ e) a + (s ∘ e) b) *
        DEz (W0 T Tw n gc) (π a) (conjugateDualForm (π b)) ((s ∘ e) a + (s ∘ e) b) else 1) *
      (∏ a, ∏ b, exp (-pr (sh ((W0 T Tw n gc).dat (π a)) ((s ∘ e) a + (s ∘ e) b)) ((W0 T Tw n gc).dat (π b))))) *
      (exp (∑ a, ((s ∘ e) a ^ 2 + x a * (s ∘ e) a)) * (∏ a, ((W0 T Tw n gc).Res (π a) : ℂ)) *
        (∏ a, ∏ b, if a ≠ b then DEz (W0 T Tw n gc) (π a) (π b) ((s ∘ e) a - (s ∘ e) b) else 1) *
        (∏ a, eps Tw i (π a) ((s ∘ e) a))⁻¹) *
      ((∏ a, ∏ b, (if a ≠ b ∧ π a = π b then (s ∘ e) a - (s ∘ e) b else 1)) /
        (∏ a, ∏ b, (if a ≠ b ∧ π a = π b then (s ∘ e) a - (s ∘ e) b else 1))) := by ring
    _ = _ := by rw [hk, div_self hDff]; ring
end ArtinGaloisProofs.ResidueExpansionBound
