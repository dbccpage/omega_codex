import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.CyclicCentralizerLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02

noncomputable section
namespace ProPGrothendieck.SO.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime]
theorem padicInt_to_padicComplex_injective₃ : Function.Injective (zC p) := fun _ _ h => Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective h)
theorem a1_ho {V : Type} [Group V] [TopologicalSpace V] (F : V →* Multiplicative ℤ_[p]) (cF : Continuous F) : IsZeroExtendedHom ⊤ fun v => zC p (toAdd (F v)) :=
  ⟨((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (continuous_toAdd.comp cF), fun x hx => absurd (Subgroup.mem_top x) hx, fun x _ y _ => by
    change zC p (toAdd (F (x * y))) = zC p (toAdd (F x)) + zC p (toAdd (F y))
    rw [map_mul, toAdd_mul, map_add]⟩
theorem a1_hf {V : Type} [Group V] [TopologicalSpace V] [Pf V] {h k : ℕ} (T : CuspidalExtension.ProPSurfaceGroup p h k V) (σ : V →* V) (cσ : Continuous σ) (R : V → Prop)
    (hR : ∀ μ : V →ₜ* Multiplicative ℤ_[p], (∀ i t, μ (T.c i t) = 1) → ∀ v, R v → μ v = 1) (h1 : ∀ v, R (σ v * v⁻¹)) (h2 : ∀ b, ∃ s, R s ∧ σ (T.c b (ofAdd 1)) = s * T.c b (ofAdd 1) * s⁻¹)
    (F : V →* Multiplicative ℤ_[p]) (cF : Continuous F) : F.comp σ = F := by
  have inv : ∀ μ : V →ₜ* Multiplicative ℤ_[p], (∀ i t, μ (T.c i t) = 1) → ∀ v, μ (σ v) = μ v := fun μ hμ v => by
    have := hR μ hμ _ (h1 v)
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  cases k with
  | zero => exact MonoidHom.ext (inv ⟨F, cF⟩ fun i => i.elim0)
  | succ k =>
    choose s hs1 hs2 using h2
    have key : ∀ μ : V →ₜ* Multiplicative ℤ_[p], (∀ i t, μ (T.c i t) = 1) →
        ∑ i, (zC p (toAdd (μ (T.a i))) * zC p (toAdd (F (σ (T.b i)))) - zC p (toAdd (μ (T.b i))) * zC p (toAdd (F (σ (T.a i))))) =
          ∑ i, (zC p (toAdd (μ (T.a i))) * zC p (toAdd (F (T.b i))) - zC p (toAdd (μ (T.b i))) * zC p (toAdd (F (T.a i)))) := fun μ hμ => by
      have := MotivicMarkedExtensions.W.hf_of p h k V T σ 1 s (fun v => zC p (toAdd (F v))) (fun v => zC p (toAdd (μ v))) cσ hs2 (a1_ho F cF) (a1_ho μ.toMonoidHom μ.continuous) (fun i => by simp [hμ])
      simpa [inv μ hμ, hR μ hμ _ (hs1 _)] using this
    refine continuous_hom_ext_of_topological_generators T.dense _ _ (cF.comp cσ) cF ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · obtain ⟨μ, m1, m2, m3⟩ := CuspidalExtension.exists_padic_character_trivial_on_cusps T 0 (Pi.single i 1)
      have := key μ m3
      simp only [m1, m2, toAdd_ofAdd, Pi.zero_apply, map_zero, zero_mul, zero_sub, Pi.single_apply, apply_ite (zC p), map_one, ite_mul, one_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, neg_inj] at this
      exact toAdd.injective (padicInt_to_padicComplex_injective₃ this)
    · obtain ⟨μ, m1, m2, m3⟩ := CuspidalExtension.exists_padic_character_trivial_on_cusps T (Pi.single i 1) 0
      have := key μ m3
      simp only [m1, m2, toAdd_ofAdd, Pi.zero_apply, map_zero, zero_mul, sub_zero, Pi.single_apply, apply_ite (zC p), map_one, ite_mul, one_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at this
      exact toAdd.injective (padicInt_to_padicComplex_injective₃ this)
    · rw [MonoidHom.comp_apply, hs2, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]
end ProPGrothendieck.SO.M
