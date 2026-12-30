import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Basic
set_option autoImplicit false
open Polynomial Filter Topology
noncomputable section
namespace ArtinGaloisProofs.f7_73r

theorem eval_map_hom {A S K : Type} [CommRing A] [CommRing S] [CommRing K] [Algebra A S] (P : A[X])
    (φ : S →+* K) (ψ : A →+* K) (hφ : φ.comp (algebraMap A S) = ψ) (x : S) :
    (P.map ψ).eval (φ x) = φ (aeval x P) := by
  rw [eval_map, aeval_def, hom_eval₂, hφ]

theorem tendsto_eval_map {A K : Type} [CommRing A] [NormedField K] (P : A[X]) (ev : ℕ → A →+* K)
    (ψ : A →+* K) (F : Filter ℕ) (hlim : ∀ a, Tendsto (fun n => ev n a) F (𝓝 (ψ a))) (β : ℕ → K) (α : K)
    (hβ : Tendsto β F (𝓝 α)) :
    Tendsto (fun n => (P.map (ev n)).eval (β n)) F (𝓝 ((P.map ψ).eval α)) := by
  have key : ∀ (φ : A →+* K) (z : K),
      (P.map φ).eval z = ∑ i ∈ Finset.range (P.natDegree + 1), φ (P.coeff i) * z ^ i := by
    intro φ z
    rw [eval_eq_sum_range' (n := P.natDegree + 1)]
    · simp [coeff_map]
    · exact Nat.lt_succ_of_le natDegree_map_le
  simp only [key]
  exact tendsto_finsetSum _ fun i _ => (hlim _).mul (hβ.pow i)

theorem exists_hom {A S K : Type} [CommRing A] [CommRing S] [Field K] [Algebra A S]
    (Pr : StandardEtalePresentation A S) (φ : A →+* K) (b : K)
    (h1 : (Pr.f.map φ).IsRoot b) (h2 : (Pr.g.map φ).eval b ≠ 0) :
    ∃ h : S →+* K, h.comp (algebraMap A S) = φ ∧ h Pr.x = b := by
  let _ : Algebra A K := φ.toAlgebra
  have hm : Pr.HasMap b := by
    refine ⟨?_, ?_⟩
    · rw [aeval_def, ← eval_map]; exact h1
    · rw [aeval_def, ← eval_map]; exact isUnit_iff_ne_zero.mpr h2
  refine ⟨(Pr.P.lift b hm).toRingHom.comp Pr.equivRing.toRingEquiv.toRingHom, ?_, ?_⟩
  · ext a
    simp
    rfl
  · simp [StandardEtalePresentation.equivRing_x]

theorem etale_sections {A K : Type} [CommRing A] [NormedField K] (𝔯 : Ideal A) [𝔯.IsPrime]
    (κ : 𝔯.ResidueField →+* K) (ev : ℕ → A →+* K) (F : Filter ℕ)
    (hlim : ∀ a, Tendsto (fun n => ev n a) F (𝓝 (κ (algebraMap A 𝔯.ResidueField a))))
    (hroot : ∀ P : A[X], P.Monic → ∀ α : K, (P.map (κ.comp (algebraMap A 𝔯.ResidueField))).IsRoot α →
      ¬ (derivative (P.map (κ.comp (algebraMap A 𝔯.ResidueField)))).IsRoot α →
      ∃ β : ℕ → K, (∀ᶠ n in F, (P.map (ev n)).IsRoot (β n)) ∧ Tendsto β F (𝓝 α))
    (A' : Type) [CommRing A'] [Algebra A A'] [Algebra.Etale A A'] (ρ : A' →+* 𝔯.ResidueField)
    (hρ : ρ.comp (algebraMap A A') = algebraMap A 𝔯.ResidueField) :
    ∃ σ : ℕ → A' → K, (∀ᶠ n in F, ∃ h : A' →+* K, ⇑h = σ n ∧ h.comp (algebraMap A A') = ev n) ∧
      ∀ a, Tendsto (fun n => σ n a) F (𝓝 (κ (ρ a))) := by
  classical
  set ψ : A →+* K := κ.comp (algebraMap A 𝔯.ResidueField) with hψ
  have hlim' : ∀ a, Tendsto (fun n => ev n a) F (𝓝 (ψ a)) := hlim
  have : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  obtain ⟨f0, hf0, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) (RingHom.ker ρ)
  let Pr : StandardEtalePresentation A (Localization.Away f0) := hstd.nonempty_standardEtalePresentation.some
  have hu : IsUnit (ρ f0) := isUnit_iff_ne_zero.mpr fun h => hf0 (RingHom.mem_ker.mpr h)
  let ρS : Localization.Away f0 →+* 𝔯.ResidueField := IsLocalization.Away.lift f0 hu
  have hρS : ∀ a, ρS (algebraMap A' (Localization.Away f0) a) = ρ a := fun a =>
    IsLocalization.Away.lift_eq f0 hu a
  let Φ : Localization.Away f0 →+* K := κ.comp ρS
  have hΦ : Φ.comp (algebraMap A (Localization.Away f0)) = ψ := by
    ext a
    simp only [RingHom.comp_apply, Φ, hψ]
    rw [IsScalarTower.algebraMap_apply A A' (Localization.Away f0), hρS, ← RingHom.comp_apply ρ, hρ]
  have hm := Pr.hasMap
  have hr : (Pr.f.map ψ).IsRoot (Φ Pr.x) := by
    rw [IsRoot, eval_map_hom _ Φ ψ hΦ, hm.1, map_zero]
  have hd : ¬ (derivative (Pr.f.map ψ)).IsRoot (Φ Pr.x) := by
    rw [IsRoot, derivative_map, eval_map_hom _ Φ ψ hΦ]
    exact ((StandardEtalePair.HasMap.isUnit_derivative_f _ hm).map Φ).ne_zero
  obtain ⟨β, hβr, hβ⟩ := hroot Pr.f Pr.monic_f (Φ Pr.x) hr hd
  have hg := tendsto_eval_map Pr.g ev ψ F hlim' β (Φ Pr.x) hβ
  have hgα : (Pr.g.map ψ).eval (Φ Pr.x) ≠ 0 := by
    rw [eval_map_hom _ Φ ψ hΦ]; exact (hm.2.map Φ).ne_zero
  have hG : ∀ᶠ n in F, (Pr.f.map (ev n)).IsRoot (β n) ∧ (Pr.g.map (ev n)).eval (β n) ≠ 0 :=
    hβr.and (hg.eventually_ne hgα)
  have H : ∀ n, ((Pr.f.map (ev n)).IsRoot (β n) ∧ (Pr.g.map (ev n)).eval (β n) ≠ 0) →
      ∃ h : Localization.Away f0 →+* K, h.comp (algebraMap A (Localization.Away f0)) = ev n ∧ h Pr.x = β n :=
    fun n hn => exists_hom Pr (ev n) (β n) hn.1 hn.2
  let σ : ℕ → A' → K := fun n a =>
    if hn : (Pr.f.map (ev n)).IsRoot (β n) ∧ (Pr.g.map (ev n)).eval (β n) ≠ 0 then
      (Classical.choose (H n hn)) (algebraMap A' (Localization.Away f0) a) else 0
  refine ⟨σ, ?_, ?_⟩
  · filter_upwards [hG] with n hn
    refine ⟨(Classical.choose (H n hn)).comp (algebraMap A' (Localization.Away f0)), ?_, ?_⟩
    · funext a
      simp only [σ, RingHom.comp_apply]
      rw [dif_pos hn]
    · rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
      exact (Classical.choose_spec (H n hn)).1
  · intro a
    obtain ⟨q, k, hq⟩ := Pr.exists_mul_aeval_x_g_pow_eq_aeval_x (algebraMap A' (Localization.Away f0) a)
    have hlimv : κ (ρ a) = (q.map ψ).eval (Φ Pr.x) / ((Pr.g.map ψ).eval (Φ Pr.x)) ^ k := by
      have e : κ (ρ a) = Φ (algebraMap A' (Localization.Away f0) a) := by
        simp only [Φ, RingHom.comp_apply, hρS]
      have hgα' : Φ (aeval Pr.x Pr.g) ≠ 0 := by rw [← eval_map_hom _ Φ ψ hΦ]; exact hgα
      rw [e, eval_map_hom _ Φ ψ hΦ, eval_map_hom _ Φ ψ hΦ, eq_div_iff (pow_ne_zero _ hgα'), ← map_pow,
        ← map_mul, hq]
    rw [hlimv]
    refine ((tendsto_eval_map q ev ψ F hlim' β _ hβ).div (hg.pow k) (pow_ne_zero _ hgα)).congr' ?_
    filter_upwards [hG] with n hn
    have hs := Classical.choose_spec (H n hn)
    set h := Classical.choose (H n hn)
    have e1 := congrArg h hq
    rw [map_mul, map_pow, ← eval_map_hom _ h (ev n) hs.1, ← eval_map_hom _ h (ev n) hs.1, hs.2] at e1
    simp only [Pi.div_apply, σ]
    rw [dif_pos hn, div_eq_iff (pow_ne_zero _ hn.2)]
    exact e1.symm

end ArtinGaloisProofs.f7_73r
