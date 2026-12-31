import Gln.ArtinConjecture.GaloisFields.Families.MinimalComplex.RankZero
set_option autoImplicit false

open Matrix

namespace ArtinGaloisProofs.ComplexSummandSplitting

open ArtinGalois.Fam in
lemma split (hF : IdempotentImageLocallyFree) (A : Type) [CommRing A] (𝔯 : Ideal A) [𝔯.IsPrime] (r : ℕ → ℕ)
    (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) A) (m : ℕ) (hm : ∀ i, m < i → r i = 0)
    (hE : ∀ i, Ep i * Ep i = Ep i) :
    ∃ u : A, u ∉ 𝔯 ∧ ∃ (k : ℕ → ℕ) (U : ∀ i, Matrix (Fin (r i)) (Fin (k i)) (Localization.Away u))
      (V : ∀ i, Matrix (Fin (k i)) (Fin (r i)) (Localization.Away u)),
      (∀ i, m < i → k i = 0) ∧ (∀ i, V i * U i = 1) ∧
      ∀ i, U i * V i = (Ep i).map (algebraMap A (Localization.Away u)) := by
  choose u hu k U V hVU hUV using fun i => hF A 𝔯 (r i) (Ep i) (hE i)
  refine ⟨∏ i ∈ Finset.range (m + 1), u i, fun h => ?_, ?_⟩
  · obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (p := 𝔯)).1 h
    exact hu i hi
  · have key : ∀ i, ∃ (k' : ℕ)
        (U' : Matrix (Fin (r i)) (Fin k') (Localization.Away (∏ i ∈ Finset.range (m + 1), u i)))
        (V' : Matrix (Fin k') (Fin (r i)) (Localization.Away (∏ i ∈ Finset.range (m + 1), u i))),
        (m < i → k' = 0) ∧ V' * U' = 1 ∧ U' * V' = (Ep i).map (algebraMap A _) := by
      intro i
      by_cases hi : m < i
      · refine ⟨0, 0, 0, fun _ => rfl, ?_, ?_⟩
        · ext a b
          exact a.elim0
        · ext a b
          exact absurd a.isLt (by have := hm i hi; omega)
      · have hmem : i ∈ Finset.range (m + 1) := Finset.mem_range.2 (by omega)
        have hunit : IsUnit (algebraMap A (Localization.Away (∏ i ∈ Finset.range (m + 1), u i)) (u i)) :=
          isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem u hmem))
            (IsLocalization.Away.algebraMap_isUnit _)
        let φ : Localization.Away (u i) →+* Localization.Away (∏ i ∈ Finset.range (m + 1), u i) :=
          IsLocalization.Away.lift (u i) hunit
        refine ⟨k i, (U i).map φ, (V i).map φ, fun h => absurd h hi, ?_, ?_⟩
        · rw [← Matrix.map_mul, hVU, Matrix.map_one _ (map_zero φ) (map_one φ)]
        · rw [← Matrix.map_mul, hUV, Matrix.map_map]
          congr 1
          funext a
          exact IsLocalization.Away.lift_eq (u i) hunit a
    choose k' U' V' h1 h2 h3 using key
    exact ⟨k', U', V', h1, h2, h3⟩

open ArtinGalois.Fam in
lemma main (hM : LocalMinimalModelOfComplex) (hF : IdempotentImageLocallyFree) (A : Type) [CommRing A] (K : Type) [Field K] (ρ0 : A →+* K) (r : ℕ → ℕ)
    (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) A) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) A)
    (hd : ∀ i, d (i + 1) * d i = 0) (m : ℕ) (hm : ∀ i, m < i → r i = 0) (hc : IsChain d Ep)
    (hE : ∀ i, Ep i * Ep i = Ep i) :
  ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* K),
    ρ.comp (algebraMap A A') = ρ0 ∧
  ∃ (rD : ℕ → ℕ) (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) A') (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) A')
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) A'),
    (∀ i, dD (i + 1) * dD i = 0) ∧ (∃ m, ∀ i, m < i → rD i = 0) ∧ (∀ i a b, ρ (dD i a b) = 0) ∧
    (∀ i, (d i).map (algebraMap A A') * f i = f (i + 1) * dD i) ∧
    (∀ i, dD i * g i = g (i + 1) * (d i).map (algebraMap A A')) ∧
    ChainHomotopic dD (fun i => g i * f i) 1 ∧
    ChainHomotopic (fun i => (d i).map (algebraMap A A')) (fun i => f i * g i) (fun i => (Ep i).map (algebraMap A A')) := by
  haveI : (RingHom.ker ρ0).IsPrime := RingHom.ker_isPrime ρ0
  obtain ⟨u, hu, k, U, V, hk, hVU, hUV⟩ := split hF A (RingHom.ker ρ0) r Ep m hm hE
  have hu' : IsUnit (ρ0 u) := IsUnit.mk0 _ fun h => hu h
  let ρ1 : Localization.Away u →+* K := IsLocalization.Away.lift u hu'
  haveI : (RingHom.ker ρ1).IsPrime := RingHom.ker_isPrime ρ1
  obtain ⟨s1, s2, s3⟩ := summand (fun i => (d i).map (algebraMap A (Localization.Away u)))
    (fun i => (Ep i).map (algebraMap A (Localization.Away u))) U V
    (fun i => by simp [← Matrix.map_mul, hd i])
    (fun i => by simp only [← Matrix.map_mul, hc i]) hVU hUV
  obtain ⟨g, hg, rD, dD, f, f', hdD, hmem, hf, hf', hgf, hfg⟩ := hM (Localization.Away u) (RingHom.ker ρ1) k
    (fun i => V (i + 1) * (d i).map (algebraMap A (Localization.Away u)) * U i) s3 ⟨m, hk⟩
  have hg' : IsUnit (ρ1 g) := IsUnit.mk0 _ fun h => hg h
  let ρ : Localization.Away g →+* K := IsLocalization.Away.lift g hg'
  have : Algebra.Etale A (Localization.Away g) := inferInstance
  have h0 : ∀ i a b, ρ (dD i a b) = 0 := fun i a b => by
    have hle : (RingHom.ker ρ1).map (algebraMap (Localization.Away u) (Localization.Away g)) ≤ RingHom.ker ρ :=
      Ideal.map_le_iff_le_comap.2 fun x hx => by
        simpa [Ideal.mem_comap, RingHom.mem_ker, ρ] using hx
    exact hle (hmem i a b)
  let φ := algebraMap (Localization.Away u) (Localization.Away g)
  have hφ : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) A),
      (M.map (algebraMap A (Localization.Away u))).map φ = M.map (algebraMap A (Localization.Away g)) := by
    intro a b M
    ext x y
    exact (IsScalarTower.algebraMap_apply A (Localization.Away u) (Localization.Away g) (M x y)).symm
  obtain ⟨t1, t2, t3, t4⟩ := transfer (fun i => (d i).map (algebraMap A (Localization.Away g)))
    (fun i => (Ep i).map (algebraMap A (Localization.Away g))) (fun i => (U i).map φ) (fun i => (V i).map φ)
    (fun i => (V (i + 1) * (d i).map (algebraMap A (Localization.Away u)) * U i).map φ) dD f f'
    (fun i => by rw [← Matrix.map_mul, hVU, Matrix.map_one _ (map_zero φ) (map_one φ)])
    (fun i => by rw [← Matrix.map_mul, hUV, hφ])
    (fun i => by rw [← hφ (d i), ← Matrix.map_mul, ← Matrix.map_mul, s1])
    (fun i => by
      rw [← hφ (d i), ← Matrix.map_mul, ← Matrix.map_mul]
      exact congrArg (fun M => M.map φ) (s2 i))
    hf hf' hgf hfg
  refine ⟨Localization.Away g, inferInstance, inferInstance, inferInstance, ρ, ?_, rD, dD, _, _, hdD,
    ⟨m + 1, fun i hi => ?_⟩, h0, t1, t2, t3, t4⟩
  · ext a
    simp [ρ, ρ1, IsScalarTower.algebraMap_apply A (Localization.Away u) (Localization.Away g) a]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact rank_zero ρ dD f f' h0 hgf j (hk _ (by omega))

end ArtinGaloisProofs.ComplexSummandSplitting

theorem ArtinGalois.Fam.existsMinimalModelOfSummand_holds : ArtinGalois.Fam.ExistsMinimalModelOfSummand := by
  unfold ArtinGalois.Fam.ExistsMinimalModelOfSummand
  intro hM hF A _ K _ ρ0 r d Ep hd hm hc hE
  obtain ⟨m, hm⟩ := hm
  exact ArtinGaloisProofs.ComplexSummandSplitting.main hM hF A K ρ0 r d Ep hd m hm hc hE
