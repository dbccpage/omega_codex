import Gln.ArtinConjecture.GaloisFields.LFunctions.PairingSeries.FormBound
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.Normalisation
set_option autoImplicit false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.brN
open ArtinGalois.Pair ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers

variable {k : Fld} [NumberField k] [IsCMField k]

theorem rootD_eq (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) (h : ∃ a, RamanujanSelberg.Sat w f.φ a) (m : ℕ) :
    rootD f w m = ArtinGalois.Pair.cuspFormDatum f w m := by
  unfold rootD roots ArtinGalois.Pair.cuspFormDatum sat ps
  rw [dif_pos h, dif_pos h]

theorem norm_formCoeff_le_rootCoeff (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) (m : ℕ) : ‖ArtinGalois.Pair.cuspFormDatum f w m‖ ≤ ‖rootD f w m‖ := by
  by_cases h : ∃ a, RamanujanSelberg.Sat w f.φ a
  · rw [rootD_eq f w h]
  · have : ArtinGalois.Pair.cuspFormDatum f w m = 0 := by
      unfold ArtinGalois.Pair.cuspFormDatum sat ps
      rw [dif_neg h]
      simp
    rw [this, norm_zero]
    exact norm_nonneg _

theorem ae_rootD (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) : EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum f) (rootD f) :=
  hf.mono fun w hw m _ => (rootD_eq f w hw m).symm

theorem ps_le (a : Multiset ℂ) (q e : ℝ) (hq : 0 ≤ q) (ha : ∀ z ∈ a, ‖z‖ ≤ q ^ e) (m : ℕ) :
    ‖ps a m‖ ≤ (Multiset.card a : ℝ) * q ^ (e * m) := by
  unfold ps
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  have h1 : ∀ x ∈ a.map (norm ∘ fun z : ℂ => z ^ m), x ≤ q ^ (e * m) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    simp only [Function.comp, norm_pow]
    rw [Real.rpow_mul hq, Real.rpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha z hz) m
  have := Multiset.sum_le_card_nsmul _ _ h1
  rw [Multiset.card_map, nsmul_eq_mul] at this
  exact this

theorem card_bd (f : RamanujanSelberg.Form k) (hf : ArtinGalois.Aut.Sph f.φ) :
    ∃ C : ℝ, ∀ w, (Multiset.card (roots f w) : ℝ) ≤ C := by
  have hS : {w : RamanujanSelberg.Pl k | ¬ ∃ a, RamanujanSelberg.Sat w f.φ a}.Finite := Filter.eventually_cofinite.1 hf
  refine ⟨f.n + ∑ w ∈ hS.toFinset, (Multiset.card (roots f w) : ℝ), fun w => ?_⟩
  by_cases h : ∃ a, RamanujanSelberg.Sat w f.φ a
  · have hc : Multiset.card (roots f w) = f.n := by
      unfold roots
      rw [dif_pos h]
      exact h.choose_spec.1
    rw [hc]
    have : 0 ≤ ∑ w ∈ hS.toFinset, (Multiset.card (roots f w) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  · have hw : w ∈ hS.toFinset := by simpa using h
    have := Finset.single_le_sum (f := fun w => (Multiset.card (roots f w) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hw
    have h0 : (0 : ℝ) ≤ f.n := Nat.cast_nonneg _
    linarith

theorem rootD_bd (hM : MSd) (f : RamanujanSelberg.Form k) (hf : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f) :
    Bd (1 / ((f.n : ℝ) ^ 2 + 1)) (rootD f) := by
  obtain ⟨C, hC⟩ := card_bd f hf.1
  refine ⟨C, fun w m _ => ?_⟩
  have hq : (0 : ℝ) ≤ RamanujanSelberg.q w := by unfold RamanujanSelberg.q; exact Nat.cast_nonneg _
  have h := ps_le (roots f w) (RamanujanSelberg.q w) (1 / 2 - 1 / ((f.n : ℝ) ^ 2 + 1)) hq
    (fun z hz => by unfold RamanujanSelberg.q; exact hM k f hf w z hz) m
  refine h.trans ?_
  gcongr
  exact hC w

theorem form_out (hO : Orth) (hM : MSd) (f : RamanujanSelberg.Form k) (hf : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ Bd ϑ (rootD f) ∧ Bd ϑ (ArtinGalois.Pair.cuspFormDatum f) ∧ Conv (rootD f) := by
  have hϑ : (0 : ℝ) < 1 / ((f.n : ℝ) ^ 2 + 1) := by positivity
  have h1 := rootD_bd hM f hf
  have h2 := bd_mono h1 (norm_formCoeff_le_rootCoeff f)
  refine ⟨_, hϑ, h1, h2, ?_⟩
  have hP := (hO k f f hf.1 hf.1).2
  exact ((ArtinGalois.Pair.adj_holds k k).2.2.2.2 (ArtinGalois.Pair.cuspFormDatum f) (rootD f) (ArtinGalois.Pair.cuspFormDatum f) _ _ hϑ h2 h1 h2 (ae_rootD f hf.1) hP).1
end ArtinGaloisProofs.brN
