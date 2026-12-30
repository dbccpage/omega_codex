import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.Adjugate
import Mathlib.RingTheory.Localization.Integer

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable {S : Type} [CommRing S] [IsDomain S] [IsNoetherianRing S] {J : Type} [AddCommGroup J] [Module S J]
  {ι : S ≃+* S}

theorem pow_dvd_algebraMap_gramDet (π : S) [hP : (Ideal.span {π}).IsPrime] (hπ : Prime π) {n : ℕ} (b : J → J → S)
    (hb1 : ∀ (a : S) (z z' w : J), b (a • z + z') w = a * b z w + b z' w)
    (hb2 : ∀ z, b z ∈ semilinearFormsSubmodule ι) (y : Fin n → J)
    (hy : ∀ z : J, ∃ a : S, a ≠ 0 ∧ a • z ∈ Submodule.span S (Set.range y)) (f k : ℕ)
    (l : Fin f → J → S) (hl : ∀ i, l i ∈ semilinearFormsSubmodule ι)
    (hk : ∀ i, l i ∈ saturationAwayFromPrime hπ (LinearMap.range (pairingToForms b hb1)) (k + 1))
    (hind : ∀ c : Fin f → S, ∑ i, c i • l i ∈ saturationAwayFromPrime hπ (LinearMap.range (pairingToForms b hb1)) k → ∀ i, π ∣ c i) :
    algebraMap S (localizationAtPrimeElement π) π ^ ((k + 1) * f) ∣
      algebraMap S (localizationAtPrimeElement π) (Matrix.of fun i j : Fin n => b (y i) (y j)).det := by
  haveI := isDiscreteValuationRing_primeLocalization π hπ
  let e : (J → S) →ₗ[S] (Fin n → localizationAtPrimeElement π) :=
    { toFun := fun l j => algebraMap S (localizationAtPrimeElement π) (l (y j))
      map_add' := fun l l' => funext fun j => by simp
      map_smul' := fun a l => funext fun j => by simp [Algebra.smul_def] }
  let L : J →ₗ[S] (Fin n → localizationAtPrimeElement π) := e ∘ₗ pairingToForms b hb1
  let Λ : Submodule (localizationAtPrimeElement π) (Fin n → localizationAtPrimeElement π) := Submodule.span (localizationAtPrimeElement π) (Set.range L)
  have hΛ : ∀ v ∈ Λ, ∃ s : S, ¬ π ∣ s ∧ s • v ∈ LinearMap.range L := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact ⟨1, hπ.not_dvd_one, by rw [one_smul]; exact hx⟩
    | zero => exact ⟨1, hπ.not_dvd_one, by simp⟩
    | add v w _ _ h h' =>
      obtain ⟨s, hs, h⟩ := h
      obtain ⟨s', hs', h'⟩ := h'
      refine ⟨s * s', fun hd => (hπ.dvd_or_dvd hd).elim hs hs', ?_⟩
      have q : (s * s') • (v + w) = s' • s • v + s • s' • w := by module
      rw [q]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ h')
    | smul r v _ h =>
      obtain ⟨s, hs, h⟩ := h
      obtain ⟨⟨a, t⟩, hr⟩ := IsLocalization.surj (Ideal.span {π}).primeCompl r
      refine ⟨t.1 * s, fun hd => (hπ.dvd_or_dvd hd).elim ((not_dvd_iff_mem_primeCompl_span π t.1).mpr t.2) hs, ?_⟩
      have q : (t.1 * s) • r • v = a • s • v := by
        have hr' : t.1 • r = algebraMap S (localizationAtPrimeElement π) a := by rw [Algebra.smul_def, mul_comm]; exact hr
        rw [mul_comm, mul_smul, ← smul_assoc t.1 r v, hr', algebraMap_smul, smul_comm]
      rw [q]; exact Submodule.smul_mem _ _ h
  rw [RingHom.map_det]
  refine uniformizer_pow_mul_dvd_det _ (prime_algebraMap_primeLocalization π hπ).irreducible n f (k + 1) (by omega) _ Λ (fun i => e (l i))
    (fun i => Submodule.subset_span ⟨y i, rfl⟩) (fun i => ?_) (fun c hc i => ?_)
  · obtain ⟨a, ha, z, hz⟩ := hk i
    obtain ⟨u, hu⟩ := isUnit_algebraMap_localization_of_not_dvd π a ha
    have h1 : L z ∈ Λ := Submodule.subset_span ⟨z, rfl⟩
    have h2 : L z = (u : localizationAtPrimeElement π) • algebraMap S (localizationAtPrimeElement π) π ^ (k + 1) • e (l i) := by
      rw [hu, ← map_pow, algebraMap_smul, algebraMap_smul, ← map_smul, ← map_smul, ← hz]; rfl
    rw [h2] at h1
    exact (Submodule.smul_mem_iff_of_isUnit Λ u.isUnit).mp h1
  · rw [Nat.add_sub_cancel] at hc
    obtain ⟨s, hs, z, hz⟩ := hΛ _ hc
    obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite (Ideal.span {π}).primeCompl c
    choose c' hc' using ht
    have h1 : e (s • π ^ k • ∑ i, c' i • l i) = e (b (t.1 • z)) := by
      have q : e (b (t.1 • z)) = t.1 • L z := by rw [← map_smul]; rfl
      rw [q, hz, map_smul, map_smul, map_sum, ← map_pow, algebraMap_smul, smul_comm t.1 s,
        smul_comm t.1 (π ^ k), Finset.smul_sum (r := t.1)]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← algebraMap_smul (localizationAtPrimeElement π) (c' i), hc' i, smul_assoc]
    have h2 : s • π ^ k • ∑ i, c' i • l i = b (t.1 • z) := by
      refine evalAtFamily_inj y hy (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hl i)))) (hb2 _) (funext fun j => ?_)
      exact algebraMap_primeLocalization_injective π (congrFun h1 j)
    have h3 := map_dvd (algebraMap S (localizationAtPrimeElement π)) (hind c' ⟨s, hs, t.1 • z, h2.symm⟩ i)
    rw [hc' i, Algebra.smul_def] at h3
    exact (IsUnit.dvd_mul_left (isUnit_algebraMap_localization_of_not_dvd π t.1 ((not_dvd_iff_mem_primeCompl_span π t.1).mpr t.2))).mp h3

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
