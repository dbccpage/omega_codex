import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.AutomorphismPowers
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.FiniteFixedPlaces

noncomputable section

namespace PadicSections
namespace G
namespace KummerCoverFibreCount

open PadicSections.B Polynomial ConstantCompositumField GeometricGaloisGroup PlaceBelowKummerCover ConstantPreservingAutPower

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

omit [Algebra kk K] in
theorem kummerCoverFibreCount_comap (ι : K →+* L1) (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (W : HPlace (AlgebraicClosure kk) L1) :
    (PlaceBelowCompositum ι hfd W).1.comap (ConstantCompositumEmbedding ι) = W.1.comap ι := by
  ext x; exact Iff.rfl

theorem toK_one (ι : K →+* L1) :
    GaloisToKAut ι (1 : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) = PadicSections.V.CPDesc_id :=
  PadicSections.V.functionFieldAut_ext₂ (by ext z; rfl)

theorem push_galoisToKAut_mul (ι : K →+* L1) (σ τ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1)
    (W : HPlace (AlgebraicClosure kk) L1) :
    HPlace.push (GaloisToKAut ι (σ * τ)) W = HPlace.push (GaloisToKAut ι σ) (HPlace.push (GaloisToKAut ι τ) W) :=
  ConstantDivisorClasses.place_push_comp _ _ _ (fun z => rfl) W

theorem galois_push_injective_of_valuation_eq_one (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (hy : y ^ d = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤)
    (W0 : HPlace (AlgebraicClosure kk) L1) (hyW : W0.1.valuation y = 1)
    (σ₁ σ₂ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1)
    (h : HPlace.push (GaloisToKAut ι σ₁) W0 = HPlace.push (GaloisToKAut ι σ₂) W0) : σ₁ = σ₂ := by
  have h2 : HPlace.push (GaloisToKAut ι (σ₂⁻¹ * σ₁)) W0 = W0 := by
    rw [push_galoisToKAut_mul, h, ← push_galoisToKAut_mul, inv_mul_cancel, toK_one]
    exact PadicSections.V.CPDesc_push_id W0
  have hfix := geoL_apply_eq_self_of_push_eq ι y b hb d hd hy hF hgen W0 hyW (GaloisToKAut ι (σ₂⁻¹ * σ₁))
    (galoisToKAut_geo ι _) h2
  have h1 : σ₂⁻¹ * σ₁ = 1 := AlgEquiv.ext fun z => hfix z
  rw [inv_mul_eq_one] at h1
  exact h1.symm

end KummerCoverFibreCount
end G
end PadicSections

namespace PadicSections
namespace G
namespace KummerCoverFibreCount

open PadicSections.B Polynomial ConstantCompositumField GeometricGaloisGroup PlaceBelowKummerCover ConstantPreservingAutPower

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

theorem kummerCoverFibreCount_fib (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (hy : y ^ d = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤)
    (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (hgal : IsGalois (ConstantFieldCompositum (kk := kk) ι) L1)
    (S : Set (ValuationSubring K))
    (hbS : ∀ W : HPlace (AlgebraicClosure kk) L1, W.1.comap ι ∉ S → (W.1.comap ι).valuation b = 1)
    (V : HPlace (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι)) (hV : V.1.comap (ConstantCompositumEmbedding ι) ∉ S) :
    {W | PlaceBelowCompositum ι hfd W = V}.Finite ∧
      Nat.card {W // PlaceBelowCompositum ι hfd W = V} = Nat.card (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) := by
  obtain ⟨W0, hW0⟩ := placeBelowKummerCover_up ι hfd V
  have hyW : W0.1.valuation y = 1 := by
    apply valuation_root_eq_one_of_comap_valuation_eq_one ι y b d hd hy W0 (hbS W0 _)
    rw [← kummerCoverFibreCount_comap ι hfd W0, hW0]; exact hV
  let f : (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) → {W // PlaceBelowCompositum ι hfd W = V} := fun σ =>
    ⟨HPlace.push (GaloisToKAut ι σ) W0, by rw [placeBelowCompositum_geo ι hι hfd _ (galoisToKAut_geo ι σ), hW0]⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun σ₁ σ₂ h => galois_push_injective_of_valuation_eq_one ι hι y b hb d hd hy hF hgen W0 hyW σ₁ σ₂
      (congrArg Subtype.val h), fun W => ?_⟩
    obtain ⟨σ, hσ⟩ := placeBelowKummerCover_trans ι hfd hgal W0 W.1 (by rw [hW0, W.2])
    exact ⟨σ, Subtype.ext hσ⟩
  haveI : Finite (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) := inferInstance
  refine ⟨?_, (Nat.card_eq_of_bijective f hbij).symm⟩
  apply (Set.finite_range (fun σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1 => HPlace.push (GaloisToKAut ι σ) W0)).subset
  intro W hW
  obtain ⟨σ, hσ⟩ := hbij.2 ⟨W, hW⟩
  exact ⟨σ, congrArg Subtype.val hσ⟩

end KummerCoverFibreCount
end G
end PadicSections

namespace PadicSections
namespace G
namespace KummerCoverFibreCount

open PadicSections.B Polynomial ConstantCompositumField GeometricGaloisGroup PlaceBelowKummerCover ConstantPreservingAutPower

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1]

theorem sum_fixed_pairs_character {R : Type} [AddCommMonoid R] (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd : 1 ≤ d)
    (hy : y ^ d = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤)
    (hfd : FiniteDimensional (ConstantFieldCompositum (kk := kk) ι) L1)
    (hgal : IsGalois (ConstantFieldCompositum (kk := kk) ι) L1)
    [Fintype (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1)]
    (S : Set (ValuationSubring K))
    (hbS : ∀ W : HPlace (AlgebraicClosure kk) L1, W.1.comap ι ∉ S → (W.1.comap ι).valuation b = 1)
    (s : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hs : ∀ x, s.σ (ι x) = ι x) (Q : ℕ)
    (hsQ : ∀ a : AlgebraicClosure kk, s.σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ Q)
    (m e : ℕ) (hQm : 1 ≤ Q ^ m) (hde : d * e = Q ^ m - 1) (f : AlgebraicClosure kk → R)
    (hfin : ∀ σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1,
      {W : HPlace (AlgebraicClosure kk) L1 |
        HPlace.push (PadicSections.V.CPDesc_comp (GaloisToKAut ι σ) (KAutPower s m)) W = W ∧ W.1.comap ι ∉ S}.Finite) :
    ∃ hY : {V : HPlace (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι) |
        (HPlace.push (ConstantCompositumRestrict ι hι s hs))^[m] V = V ∧ V.1.comap (ConstantCompositumEmbedding ι) ∉ S}.Finite,
      ∑ σ, ∑ W ∈ (hfin σ).toFinset,
          f (LFunctionModPrime.chL y (PadicSections.V.CPDesc_comp (GaloisToKAut ι σ) (KAutPower s m))) =
        Nat.card (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) •
          ∑ V ∈ hY.toFinset, f (ConstantBaseChange.residueValue V (ConstantCompositumEmbedding ι b) ^ e) := by
  classical
  set τ : (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) → ConstantPreservingAut₃ (AlgebraicClosure kk) L1 :=
    fun σ => PadicSections.V.CPDesc_comp (GaloisToKAut ι σ) (KAutPower s m) with hτdef
  set FixY := {V : HPlace (AlgebraicClosure kk) (ConstantFieldCompositum (kk := kk) ι) |
        (HPlace.push (ConstantCompositumRestrict ι hι s hs))^[m] V = V ∧ V.1.comap (ConstantCompositumEmbedding ι) ∉ S} with hFixY
  have hτι : ∀ σ x, (τ σ).σ (ι x) = ι x := fun σ x => by
    change (GaloisToKAut ι σ).σ ((KAutPower s m).σ (ι x)) = _
    rw [kAutPower_ι ι s hs m, (galoisToKAut_geo ι σ).1]
  have hτQ : ∀ σ (a : AlgebraicClosure kk), (τ σ).σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ (Q ^ m) :=
    fun σ a => by
      change (GaloisToKAut ι σ).σ ((KAutPower s m).σ (algebraMap _ L1 a)) = _
      rw [kAutPower_const s Q hsQ m, ← map_pow, (galoisToKAut_geo ι σ).2, map_pow]
  have hpushτ : ∀ σ W, HPlace.push (τ σ) W = HPlace.push (GaloisToKAut ι σ) (HPlace.push (KAutPower s m) W) :=
    fun σ W => ConstantDivisorClasses.place_push_comp _ _ _ (fun z => rfl) W
  have hyu : ∀ W : HPlace (AlgebraicClosure kk) L1, W.1.comap ι ∉ S → W.1.valuation y = 1 :=
    fun W hW => valuation_root_eq_one_of_comap_valuation_eq_one ι y b d hd hy W (hbS W hW)
  have hcomap : ∀ W : HPlace (AlgebraicClosure kk) L1,
      (HPlace.push (KAutPower s m) W).1.comap ι = W.1.comap ι :=
    fun W => comap_push_eq_of_fixes (k := kk) ι (KAutPower s m) (kAutPower_ι ι s hs m) W
  have hchar : ∀ σ W, HPlace.push (τ σ) W = W → W.1.comap ι ∉ S →
      LFunctionModPrime.chL y (τ σ) = ConstantBaseChange.residueValue (PlaceBelowCompositum ι hfd W) (ConstantCompositumEmbedding ι b) ^ e := by
    intro σ W hW hWS
    obtain ⟨hc1, -⟩ := chL_mul_eq_and_pow_eq_one ι y b hb d hd hy hF (τ σ) (hτι σ)
    have hyW := hyu W hWS
    have hyin : y ∈ W.1 := (W.1.valuation_le_one_iff y).1 hyW.le
    rw [eq_resV_pow_sub_one_of_fixed_place hF (τ σ) (Q ^ m) hQm (hτQ σ) W hW y hyW _ hc1, placeBelowCompositum_res ι hfd hF W,
      constantCompositumEmbedding_val, ← hy, resV_pow_of_mem hF W y hyin d, ← pow_mul, hde]
  have hdown : ∀ σ W, HPlace.push (τ σ) W = W → W.1.comap ι ∉ S → PlaceBelowCompositum ι hfd W ∈ FixY := by
    intro σ W hW hWS
    refine ⟨?_, ?_⟩
    · rw [← constantPreservingAutPower_dn_pow ι hι hfd s hs m W,
        ← placeBelowCompositum_geo ι hι hfd (GaloisToKAut ι σ) (galoisToKAut_geo ι σ) (HPlace.push (KAutPower s m) W),
        ← hpushτ, hW]
    · rw [kummerCoverFibreCount_comap]; exact hWS
  have hex : ∀ V ∈ FixY, ∀ W, PlaceBelowCompositum ι hfd W = V →
      ∃ σ, HPlace.push (τ σ) W = W ∧ W.1.comap ι ∉ S := by
    intro V hV W hWV
    have h1 : PlaceBelowCompositum ι hfd (HPlace.push (KAutPower s m) W) = PlaceBelowCompositum ι hfd W := by
      rw [constantPreservingAutPower_dn_pow ι hι hfd s hs m W, hWV]; exact hV.1
    obtain ⟨σ, hσ⟩ := placeBelowKummerCover_trans ι hfd hgal _ _ h1
    refine ⟨σ, by rw [hpushτ, hσ], ?_⟩
    rw [← kummerCoverFibreCount_comap ι hfd W, hWV]; exact hV.2
  have huniq : ∀ σ₁ σ₂ W, HPlace.push (τ σ₁) W = W → HPlace.push (τ σ₂) W = W →
      W.1.comap ι ∉ S → σ₁ = σ₂ := by
    intro σ₁ σ₂ W h1 h2 hWS
    apply galois_push_injective_of_valuation_eq_one ι hι y b hb d hd hy hF hgen (HPlace.push (KAutPower s m) W)
      (hyu _ (by rw [hcomap]; exact hWS))
    rw [← hpushτ, ← hpushτ, h1, h2]
  set Fs := fun σ => (hfin σ).toFinset with hFs
  set P := Finset.univ.sigma Fs with hP
  have hmemP : ∀ p : (_ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) × HPlace (AlgebraicClosure kk) L1,
      p ∈ P ↔ HPlace.push (τ p.1) p.2 = p.2 ∧ p.2.1.comap ι ∉ S := by
    intro p
    rw [hP, Finset.mem_sigma, hFs]
    simp only [Finset.mem_univ, true_and, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    rfl
  have e1 : ∑ σ, ∑ W ∈ Fs σ, f (LFunctionModPrime.chL y (τ σ)) =
      ∑ p ∈ P, f (ConstantBaseChange.residueValue (PlaceBelowCompositum ι hfd p.2) (ConstantCompositumEmbedding ι b) ^ e) := by
    rw [hP, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun W hW => ?_
    rw [hFs, Set.Finite.mem_toFinset] at hW
    rw [hchar σ W hW.1 hW.2]
  set Fx := P.image Sigma.snd with hFx
  have hinj : ∀ p ∈ P, ∀ q ∈ P, Sigma.snd p = Sigma.snd q → p = q := by
    rintro ⟨σ₁, W₁⟩ hp ⟨σ₂, W₂⟩ hq h
    change W₁ = W₂ at h
    subst h
    rw [hmemP] at hp hq
    have := huniq σ₁ σ₂ W₁ hp.1 hq.1 hp.2
    subst this
    rfl
  have e2 := (Finset.sum_image (f := fun W => f (ConstantBaseChange.residueValue (PlaceBelowCompositum ι hfd W) (ConstantCompositumEmbedding ι b) ^ e))
    hinj).symm
  have hmemFx : ∀ W, W ∈ Fx ↔ PlaceBelowCompositum ι hfd W ∈ FixY := by
    intro W
    rw [hFx, Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hmemP] at hp
      exact hdown p.1 p.2 hp.1 hp.2
    · intro hV
      obtain ⟨σ, hσ⟩ := hex _ hV W rfl
      exact ⟨⟨σ, W⟩, (hmemP _).2 hσ, rfl⟩
  have hY : FixY.Finite := by
    apply ((Fx.finite_toSet).image (PlaceBelowCompositum ι hfd)).subset
    intro V hV
    obtain ⟨W, hW⟩ := placeBelowKummerCover_up ι hfd V
    exact ⟨W, (hmemFx W).2 (hW ▸ hV), hW⟩
  refine ⟨hY, ?_⟩
  change ∑ σ, ∑ W ∈ Fs σ, f (LFunctionModPrime.chL y (τ σ)) = _
  rw [e1, e2, ← hFx]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Fx) (t := hY.toFinset) (g := PlaceBelowCompositum ι hfd)
    (fun W hW => (Set.Finite.mem_toFinset hY).2 ((hmemFx W).1 hW)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [Set.Finite.mem_toFinset] at hV
  have hc : ∀ W ∈ Fx.filter (fun W => PlaceBelowCompositum ι hfd W = V),
      f (ConstantBaseChange.residueValue (PlaceBelowCompositum ι hfd W) (ConstantCompositumEmbedding ι b) ^ e) = f (ConstantBaseChange.residueValue V (ConstantCompositumEmbedding ι b) ^ e) := by
    intro W hW
    rw [(Finset.mem_filter.1 hW).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const]
  congr 1
  obtain ⟨exists_place_above₆, hcard⟩ := kummerCoverFibreCount_fib ι hι y b hb d hd hy hF hgen hfd hgal S hbS V hV.2
  rw [← hcard, show Nat.card {W // PlaceBelowCompositum ι hfd W = V} = exists_place_above₆.toFinset.card from
    Nat.card_eq_card_finite_toFinset exists_place_above₆]
  congr 1
  ext W
  rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨(hmemFx W).2 (h ▸ hV), h⟩

end KummerCoverFibreCount
end G
end PadicSections
