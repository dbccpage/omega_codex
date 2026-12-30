import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.ExpansionLemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinSoluble.Expansion
open Iwasawa MvPowerSeries
variable {p : ℕ} [Fact p.Prime] {σ σ' ι A B G : Type} [CommRing A] [CommRing B] [CommGroup G]
  [TopologicalSpace G] [IsFiniteZpModule p G] [PComplete p A]

theorem exists_subst [Finite σ] (b : σ → MvPowerSeries σ' B) (hb : ∀ i, constantCoeff (b i) = 0) :
    ∃ s : MvPowerSeries σ B →+* MvPowerSeries σ' B, (∀ r, constantCoeff (s r) = constantCoeff r) ∧
      (∀ a, s (C a) = C a) ∧ ∀ i, s (X i) = b i := by
  have h := hasSubst_of_constantCoeff_zero hb
  have hC : ∀ a : B, substAlgHom (R := B) h (C a) = C a := fun a => (substAlgHom h).commutes a
  refine ⟨(substAlgHom (R := B) h).toRingHom, fun r => ?_, hC, fun i => substAlgHom_X h i⟩
  have := constantCoeff_subst_eq_zero h hb (f := r - C (constantCoeff r)) (by simp)
  rwa [← coe_substAlgHom h, map_sub, hC, map_sub, constantCoeff_C, sub_eq_zero] at this

theorem exists_deformation [Finite σ] {g : σ → G} (hg : IsFreeFamily p g) (f : Iwasawa A G →+* B)
    (b : σ → MvPowerSeries σ' B) (hb : ∀ i, constantCoeff (b i) = 0) :
    ∃ F : Iwasawa A G →+* MvPowerSeries σ' B, (∀ r, constantCoeff (F r) = f r) ∧
      (∀ a, F (algebraMap A _ a) = C (f (algebraMap A _ a))) ∧
      ∀ i, F (of A (g i)) = C (f (of A (g i))) * (1 + b i) := by
  classical
  choose π h1 h2 using hg
  let H := Multiplicative (σ → ℤ_[p])
  let a : G →ₜ* H := ⟨⟨⟨fun x => .ofAdd fun i => (π i x).toAdd, by ext; simp⟩, fun x y => by simp only [map_mul]; rfl⟩,
    continuous_ofAdd.comp (continuous_pi fun i => continuous_toAdd.comp (π i).continuous)⟩
  have ha : ∀ i, a (g i) = (ContinuousMulEquiv.refl H).symm (.ofAdd (Pi.single i 1)) := fun i => by
    refine congrArg Multiplicative.ofAdd (funext fun j => ?_)
    change _ = (Pi.single i 1 : σ → ℤ_[p]) j
    by_cases h : j = i
    · subst h; simp [h1]
    · simp [h, h2 j i (Ne.symm h)]
  let γ := (ContinuousMonoidHom.id G).prod a
  let Φ := coords (p := p) (Iwasawa A G) (ContinuousMulEquiv.refl H)
  obtain ⟨s, s1, s2, s3⟩ := exists_subst b hb
  have hΦ : ∀ r, Φ (algebraMap (Iwasawa A G) _ r) = C r := fun r => Φ.commutes r
  obtain ⟨F, hF⟩ : ∃ F : Iwasawa A G →+* MvPowerSeries σ' B,
      ∀ r, F r = s (MvPowerSeries.map f (Φ (prodEquiv A G H (push A γ r)))) :=
    ⟨s.comp ((MvPowerSeries.map f).comp (Φ.toRingEquiv.toRingHom.comp
      ((prodEquiv A G H).toRingEquiv.toRingHom.comp (push A γ).toRingHom))), fun _ => rfl⟩
  refine ⟨F, fun r => ?_, fun x => ?_, fun i => ?_⟩
  · rw [hF, s1, constantCoeff_map, constantCoeff_coords]
    congr 1
    have k : RingHom.ker (push A (ContinuousMonoidHom.fst G H)) ≤
        RingHom.ker ((aug (Iwasawa A G) H).toRingHom.comp (prodEquiv A G H).toRingEquiv.toRingHom) := by
      rw [ker_push, augIdeal, Ideal.span_le]
      rintro _ ⟨x, hx : x.1 = 1, rfl⟩
      simp [hx]
    have := @k (push A γ r - push A (.inl G H) r) (by
      rw [RingHom.mem_ker, map_sub, push_push, push_push, sub_eq_zero]; rfl)
    simpa [prodEquiv_push_inl, sub_eq_zero] using this
  · rw [hF, AlgHom.commutes, AlgEquiv.commutes, Iwasawa.algebraMap_apply (A := Iwasawa A G), hΦ, map_C, s2]
  · rw [hF, push_of, prodEquiv_of, show γ (g i) = (g i, a (g i)) from rfl, map_mul, hΦ, ha, coords_of_basis]
    simp [s2, s3]

theorem exists_form_of_free [Fintype ι] [DecidableEq ι] {τ φ : ι → G} (hg : IsFreeFamily p (Sum.elim τ φ))
    (H : ι → Polynomial A) (t : Finset ι → Iwasawa A G)
    (ht : ∀ I, ∀ i ∉ I, t I - Polynomial.aeval (of A (φ i)) (H i) * t (insert i I) ∈
      augIdeal A (τ '' (insert i I : Finset ι))) :
    ∃ c, t ∅ = form c (fun i => of A (τ i) - 1) fun i => Polynomial.aeval (of A (φ i)) (H i) := by
  obtain ⟨e, e0, ee, eτ, eφ, ed⟩ : ∃ e : Finset ι → Iwasawa A G →ₐ[A] Iwasawa A G, (∀ r, e ∅ r = r) ∧
      (∀ I J r, e I (e J r) = e (I ∪ J) r) ∧
      (∀ I i, e I (of A (τ i) - 1) = if i ∈ I then 0 else of A (τ i) - 1) ∧
      (∀ I i, e I (of A (φ i) - 1) = of A (φ i) - 1) ∧ ∀ i r, of A (τ i) - 1 ∣ r - e {i} r := by
    have := PComplete.out (p := p) (A := A)
    obtain ⟨N, _, Φ, -, hΦ⟩ := hg.exists_powerSeries (Ideal.span {(p : A)}) (Ideal.mem_span_singleton_self _)
      (fun _ => 1) (by simp)
    simp only [map_one (algebraMap A (Iwasawa A G)), one_mul, Sum.forall, Sum.elim_inl, Sum.elim_inr] at hΦ
    let a : Finset ι → ι ⊕ ι → Iwasawa A N := fun I => Sum.elim (fun i => if i ∈ I then 0 else 1) 1
    obtain ⟨e, he⟩ : ∃ e : Finset ι → Iwasawa A G →ₐ[A] Iwasawa A G, ∀ I r, Φ (e I r) = rescale (a I) (Φ r) :=
      ⟨fun I => Φ.symm.toAlgHom.comp (((rescaleAlgHom (a I)).restrictScalars A).comp Φ.toAlgHom),
        fun I r => by simp [rescaleAlgHom_apply]⟩
    have hX : ∀ I k, rescale (a I) (X k) = a I k • X k := fun I k => by
      rw [rescale_eq_subst, subst_X (HasSubst.smul_X _)]; rfl
    refine ⟨e, fun r => Φ.injective ?_, fun I J r => Φ.injective ?_, fun I i => Φ.injective ?_,
      fun I i => Φ.injective ?_, fun i r => ?_⟩
    · rw [he, show a ∅ = 1 by funext k; cases k <;> simp [a], rescale_one]; rfl
    · rw [he, he, he, rescale_rescale]
      congr 2; funext k
      rcases k with k | k
      · by_cases h : k ∈ I <;> simp [a, h]
      · simp [a]
    · rw [he, apply_ite Φ, hΦ.1, hX]; simp [a]
    · rw [he, hΦ.2, hX]; simp [a]
    · rw [← map_dvd_iff Φ, hΦ.1, map_sub, he, X_dvd_iff]
      intro m hm
      rw [map_sub, coeff_rescale, Finsupp.prod, Finset.prod_eq_one, one_mul, sub_self]
      rintro (k | k) _
      · by_cases h : k = i <;> simp [a, h, hm]
      · simp [a]
  have eH : ∀ I i, e I (Polynomial.aeval (of A (φ i)) (H i)) = Polynomial.aeval (of A (φ i)) (H i) := fun I i => by
    rw [← Polynomial.aeval_algHom_apply, show e I (of A (φ i)) = of A (φ i) by simpa using eφ I i]
  refine exists_form _ _ _ (fun i => (e {i}).toRingHom) ed (fun i j h => (eτ _ _).trans (by simp [h]))
    (fun i j _ => eH _ _) (fun i j r => (ee ..).trans (Finset.union_comm {i} {j} ▸ (ee ..).symm))
    (fun I => e I (t I)) (e0 _) fun I i hi => ?_
  have k : augIdeal A (τ '' (insert i I : Finset ι)) ≤ RingHom.ker (e (insert i I)) := by
    rw [augIdeal, Ideal.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact (eτ _ _).trans (if_pos hj)
  have := k (ht I i hi)
  rw [RingHom.mem_ker, map_sub, map_mul, eH, sub_eq_zero] at this
  exact (ee ..).trans this

end ArtinSoluble.Expansion
