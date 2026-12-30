import Gln.ArtinConjecture.GaloisFields.Families.FamilyComparison.IsomorphismFromPoints
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F12_three
open ArtinGalois.Fam ArtinGalois.Fam.F12_three

set_option maxHeartbeats 800000 in
theorem comparison_single_embedding [CanP] (hUp : Up) (hF : FamilyThroughAnchorTheorems) (K : Kap) (Lv : Lev) {B : Base} {D : Datum B} {c c' : Coef B}
    {A : F0 D} {H : Type} {C : Cx D c H} (hC0 : C.FamilyComplexHypotheses) {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor C.loci φ0)
    (hseed : Seed A c φ0) (ls : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hls : ∀ s x, IsLimS D c s x ↔ ls s = x)
    (l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ)) (𝒬 : Finset (Ideal (XX C ls hls))) (m : Ideal (XX C ls hls) → (WeightDiamondIwasawaAlgebra D c)[X])
    (hQall : ∀ Q : Ideal (XX C ls hls), Q.IsPrime → Q.comap (sX C ls hls) = ⊥ → Q ∈ 𝒬)
    (hm' : ∀ Q ∈ 𝒬, (m Q).eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∈ Q)
    (hc : c.Ep ≤ c'.Ep) {𝔊' : Loci D c'} {φ0' : RamanujanSelberg.G D.K D.N → ℂ} (𝓕0 : FamilyThroughAnchor 𝔊' φ0')
    (κ0 : XX C ls hls →+* 𝓕0.TT)
    (hκ0s : ∀ s, κ0 (sX C ls hls s) = algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓕0.TT (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc) s))
    (hκ0H : ∀ w, (LimitHeckePolynomial₂ D c w).map (κ0.comp (mkX C ls hls)) = 𝓕0.FamilyHeckePolynomial w)
    (hκ0g : ∀ a : 𝓕0.TT, ∃ u ∈ SubringGeneratedByImages (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓕0.TT) κ0, ∃ v ∈ SubringGeneratedByImages (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓕0.TT) κ0,
      v ≠ 0 ∧ v * a = u)
    (hQ0 : RingHom.ker κ0 ∈ 𝒬)
    (ht0 : κ0 (mkX C ls hls (tB l)) =
      (l.map fun e => (e.1 : 𝓕0.TT) * (𝓕0.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum)
    (hQs0 : (derivative (∏ Q ∈ 𝒬, m Q)).eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∉ RingHom.ker κ0 ∧
      ∀ a, ∃ p q : (WeightDiamondIwasawaAlgebra D c)[X], q.eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∉ RingHom.ker κ0 ∧
        q.eval₂ (sX C ls hls) (mkX C ls hls (tB l)) * a - p.eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∈
          RingHom.ker κ0)
    {𝕂 : Type} [Field 𝕂] (ι0 : 𝓕0.TT →+* 𝕂) (hι0 : Function.Injective ι0)
    (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S) (nn : Ideal (𝓞 D.F)) (hnn : nn ≠ ⊥)
    (𝔊1 : Loci (D.lev S h hq nn hnn) c') (φ : RamanujanSelberg.G D.K D.N → ℂ) (𝓕1 : FamilyThroughAnchor 𝔊1 φ) (ι : 𝓕1.TT →+* 𝕂)
    (hlS : ∀ e ∈ l, ¬ D.LiesAbovePlaceSet₂ S e.2.1) (hunr : ∀ w, ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) (hι : Function.Injective ι)
    (hcomp : ∀ s : WeightDiamondIwasawaAlgebra D c', ι (algebraMap (WeightDiamondIwasawaAlgebra (D.lev S h hq nn hnn) c') _ s) = ι0 (algebraMap _ _ s)) :
    ((∏ Q ∈ 𝒬, m Q).map (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc))).eval₂ (ι0.comp (algebraMap _ _))
        (ι (l.map fun e => (e.1 : 𝓕1.TT) * (𝓕1.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum) = 0 ∧
      (ι (l.map fun e => (e.1 : 𝓕1.TT) * (𝓕1.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum =
          ι0 (l.map fun e => (e.1 : 𝓕0.TT) * (𝓕0.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum →
        ∃ e : 𝓕1.TT ≃+* 𝓕0.TT, ι0.comp e.toRingHom = ι ∧
          ∀ w, Off (D.lev S h hq nn hnn) w → (𝓕1.FamilyHeckePolynomial w).map e.toRingHom = 𝓕0.FamilyHeckePolynomial w) := by
  obtain ⟨𝔊2, 𝓖, e1, he1s, he1H⟩ := Lv B D c' S h hq nn hnn 𝔊1 φ 𝓕1 𝓕.ok.1 𝓕.ok.2 hseed.2.1 hunr
  obtain ⟨κ1, hκ1s, hκ1i, hκ1H, hκ1g, -⟩ := K B D c H C hC0 𝓕.can ls hls c' hc 𝔊2 φ 𝓖
  have hQ1 : RingHom.ker κ1 ∈ 𝒬 := by
    refine hQall _ (RingHom.ker_isPrime κ1) ?_
    rw [RingHom.comap_ker]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hκ1i
  have hroot1 : κ1 ((∏ Q ∈ 𝒬, m Q).eval₂ (sX C ls hls) (mkX C ls hls (tB l))) = 0 :=
    RingHom.mem_ker.mp (prod_mem (sX C ls hls) (mkX C ls hls (tB l)) 𝒬 m (RingHom.ker κ1) hQ1 (hm' _ hQ1))
  let ι1 : 𝓖.TT →+* 𝕂 := ι.comp e1.symm.toRingHom
  have hι1 : Function.Injective ι1 := hι.comp e1.symm.injective
  have h1 : κ1 (mkX C ls hls (tB l)) = (l.map fun e => (e.1 : 𝓖.TT) * (𝓖.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum :=
    sum_map (κ1.comp (mkX C ls hls)) _ hκ1H l
  have h2 : e1 (l.map fun e => (e.1 : 𝓕1.TT) * (𝓕1.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum =
      (l.map fun e => (e.1 : 𝓖.TT) * (𝓖.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum :=
    sum_transport e1.toRingHom 𝓕1.FamilyHeckePolynomial 𝓖.FamilyHeckePolynomial l
      (fun e he => he1H _ (Filter.Eventually.of_forall fun _ => hlS e he))
  have ht1 : ι (l.map fun e => (e.1 : 𝓕1.TT) * (𝓕1.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum =
      ι1 (κ1 (mkX C ls hls (tB l))) := by
    rw [h1, ← h2]
    simp [ι1]
  have hι1s : ∀ s : WeightDiamondIwasawaAlgebra D c', ι1 (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT s) = ι0 (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓕0.TT s) := by
    intro s
    exact (congrArg ι (e1.symm_apply_eq.mpr (he1s s).symm)).trans (hcomp s)
  have hsx : (ι1.comp κ1).comp (sX C ls hls) = (ι0.comp κ0).comp (sX C ls hls) := by
    ext s
    exact (congrArg ι1 (hκ1s s)).trans ((hι1s _).trans (congrArg ι0 (hκ0s s)).symm)
  have hκ1sx : κ1.comp (sX C ls hls) =
      (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT).comp (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc)) := RingHom.ext hκ1s
  have e1' := kap_eval (sX C ls hls) κ1 (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc)) hκ1sx (∏ Q ∈ 𝒬, m Q)
    (mkX C ls hls (tB l))
  have hι1c : ι1.comp (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓖.TT) = ι0.comp (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓕0.TT) := RingHom.ext hι1s
  refine ⟨?_, fun hζ => ?_⟩
  · rw [ht1, ← hι1c, ← Polynomial.hom_eval₂, ← aeval_def]
    exact (congrArg ι1 (e1'.trans hroot1)).trans (map_zero ι1)
  · have hfg : ι1.comp κ1 = ι0.comp κ0 := by
      refine agree (sX C ls hls) (mkX C ls hls (tB l)) 𝒬 m hm' _ _ ?_ ?_ hsx ?_ ?_ ?_
      · rw [ker_comp_inj κ1 ι1 hι1]; exact hQ1
      · rw [ker_comp_inj κ0 ι0 hι0]; exact hQ0
      · exact ht1.symm.trans (hζ.trans (congrArg ι0 ht0.symm))
      · rw [ker_comp_inj κ0 ι0 hι0]; exact hQs0.1
      · rw [ker_comp_inj κ0 ι0 hι0]; exact hQs0.2
    exact isomorphism_of_points_eq hUp hF 𝓕0 𝓖 𝓕1 e1 he1H ι0 ι hι0 hι κ0 κ1 hκ0H hκ1H hκ0g hκ1g hfg hι1c

end ArtinGaloisProofs.F12_three
