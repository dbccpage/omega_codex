import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.CompatibleSystems
import Gln.ArtinConjecture.GaloisFields.Families.Bases.CoefficientRingNorms
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Mathlib.RingTheory.AdicCompletion.Noetherian
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.InverseLimitRing

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]

theorem mem_of_forall [IsNoetherianRing R] (p : ℕ) [IsAdicComplete (Ideal.span {(p : R)}) R] (I : Ideal S) (x : S)
    (h : ∀ k : ℕ, x ∈ I ⊔ Ideal.span {(p : S) ^ k}) : x ∈ I := by
  have hf : Module.Finite R (S ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R I).toLinearMap Ideal.Quotient.mk_surjective
  have hH : IsHausdorff (Ideal.span {(p : R)}) (S ⧸ I) :=
    IsHausdorff.of_le_jacobson _ _ (IsAdicComplete.le_jacobson_bot _)
  refine Ideal.Quotient.eq_zero_iff_mem.1 (hH.haus' _ fun k => ?_)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h k)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hb
  have e : Ideal.Quotient.mk I x = ((p : R) ^ k) • Ideal.Quotient.mk I z := by
    rw [← hab, ← hz, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add, Algebra.smul_def, map_mul, map_pow,
      map_pow, map_natCast, map_natCast, mul_comm]
  rw [SModEq.zero, e, Ideal.span_singleton_pow]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial

theorem exists_sum_ring (p : ℕ) [IsAdicComplete (Ideal.span {(p : R)}) R] (b : ℕ → R) :
    ∃ L : R, ∀ k : ℕ, ∃ u : R, L = (∑ i ∈ Finset.range k, (p : R) ^ i * b i) + (p : R) ^ k * u := by
  obtain ⟨L, hL⟩ := ArtinSoluble.Iwasawa.Adic.exists_lim (Ideal.span {(p : R)})
    (fun k => ∑ i ∈ Finset.range k, (p : R) ^ i * b i) (fun m n hmn => by
      rw [Ideal.span_singleton_pow, ← Finset.sum_range_add_sum_Ico _ hmn, sub_add_cancel_left]
      refine neg_mem (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ ?_)
      exact Ideal.mem_span_singleton.2 (pow_dvd_pow _ (Finset.mem_Ico.1 hi).1))
  refine ⟨L, fun k => ?_⟩
  have := hL k
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  obtain ⟨u, hu⟩ := this
  first
    | exact ⟨u, by linear_combination hu⟩
    | exact ⟨-u, by linear_combination -hu⟩

theorem exists_lim' (p : ℕ) [IsAdicComplete (Ideal.span {(p : R)}) R] (I : Ideal S) (a : ℕ → S)
    (h : ∀ k, a (k + 1) - a k ∈ I ⊔ Ideal.span {(p : S) ^ k}) :
    ∃ x, ∀ k, x - a k ∈ I ⊔ Ideal.span {(p : S) ^ k} := by
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' R S
  choose u hu v hv e using fun k => Submodule.mem_sup.1 (h k)
  choose z hz using fun k => Ideal.mem_span_singleton'.1 (hv k)
  choose b hb using fun k => hf (z k)
  choose L hL using fun t : Fin m => exists_sum_ring p (fun k => b k t)
  choose w hw using hL
  refine ⟨a 0 + f L, fun k => ?_⟩
  have eL : L = (∑ i ∈ Finset.range k, (p : R) ^ i • b i) + (p : R) ^ k • (fun t => w t k) := by
    funext t; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hw t k
  have ef : f L = (∑ i ∈ Finset.range k, v i) + (p : S) ^ k * f (fun t => w t k) := by
    conv_lhs => rw [eL]
    simp only [map_add, map_sum, map_smul, hb]
    simp only [Algebra.smul_def, map_pow, map_natCast, ← hz, mul_comm (z _)]
  have ea : a k = a 0 + (∑ i ∈ Finset.range k, u i) + ∑ i ∈ Finset.range k, v i := by
    rw [add_assoc, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => e i, Finset.sum_range_sub]; ring
  have : a 0 + f L - a k = -(∑ i ∈ Finset.range k, u i) + (p : S) ^ k * f (fun t => w t k) := by
    rw [ef, ea]; ring
  rw [this]
  exact Submodule.add_mem_sup (neg_mem (Ideal.sum_mem _ fun i _ => hu i))
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

end ArtinGaloisProofs.InverseLimitRing

open ArtinGalois.Fam ArtinGaloisProofs.f6_64 in
theorem ArtinGalois.Fam.limRing_holds : ArtinGalois.Fam.LimRing := by
  unfold ArtinGalois.Fam.LimRing
  intro B D c n j a h
  have hpc : ArtinSoluble.PComplete B.p c.O := inferInstance
  have hzp : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) := inferInstance
  have hS : IsAdicComplete (Ideal.span {(B.p : WeightIwasawaAlgebra D c)}) (WeightIwasawaAlgebra D c) := (ArtinSoluble.Iwasawa.instPComplete (p := B.p) (A := c.O) (G := WeightGroup D)).out
  have hN : IsNoetherianRing (WeightIwasawaAlgebra D c) := by
    obtain ⟨⟨_, _, _⟩, _⟩ := ArtinGalois.Fam.coefficientRingProperties_holds B c
    exact ArtinSoluble.Iwasawa.instIsNoetherianRing
  have hF : Module.Finite (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) :=
    inferInstanceAs (Module.Finite (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)))
  choose y hy using fun k => Ideal.Quotient.mk_surjective (a k)
  obtain ⟨x, hx⟩ := ArtinGaloisProofs.InverseLimitRing.exists_lim' (R := WeightIwasawaAlgebra D c) B.p (aFree D c n j) y (fun k => by
    have hk := h k
    rw [← hy k, ← hy (k + 1), levelQuotientReduction₂, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at hk
    exact hk)
  refine ⟨Ideal.Quotient.mk _ x, fun k => ?_, fun x' hx' => ?_⟩
  · rw [← hy k, levelQuotientReduction₂, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    exact hx k
  · obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x'
    refine Ideal.Quotient.eq.2 (ArtinGaloisProofs.InverseLimitRing.mem_of_forall (R := WeightIwasawaAlgebra D c) B.p _ _ fun k => ?_)
    have hk := hx' k
    rw [← hy k, levelQuotientReduction₂, Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at hk
    have := sub_mem hk (hx k)
    rwa [sub_sub_sub_cancel_right] at this
