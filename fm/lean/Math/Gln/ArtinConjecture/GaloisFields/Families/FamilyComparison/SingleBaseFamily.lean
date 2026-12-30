import Gln.ArtinConjecture.GaloisFields.Families.FamilyComparison.SingleEmbedding
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F12_three
open ArtinGalois.Fam ArtinGalois.Fam.F12_three
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem comparison_single_seed_family [CanP] (hUp : Up) (hF : FamilyThroughAnchorTheorems) (K : Kap) (Lv : Lev) {B : Base} {D : Datum B} {c : Coef B}
    {A : F0 D} {H : Type} {C : Cx D c H} (hC0 : C.FamilyComplexHypotheses) {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor C.loci φ0)
    (hseed : Seed A c φ0) (ls : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hls : ∀ s x, IsLimS D c s x ↔ ls s = x)
    (l : List (ℤ × RamanujanSelberg.Pl D.K × ℕ)) (𝒬 : Finset (Ideal (XX C ls hls))) (m : Ideal (XX C ls hls) → (WeightDiamondIwasawaAlgebra D c)[X])
    (hQall : ∀ Q : Ideal (XX C ls hls), Q.IsPrime → Q.comap (sX C ls hls) = ⊥ → Q ∈ 𝒬)
    (hm' : ∀ Q ∈ 𝒬, (m Q).eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∈ Q)
    (hQs : ∀ Q ∈ 𝒬, (∃ y : XX C ls hls →+* Ql B.p, y.comp (mkX C ls hls) = 𝓕.x0.comp 𝓕.π ∧ Q ≤ RingHom.ker y) →
      (derivative (∏ Q ∈ 𝒬, m Q)).eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∉ Q ∧
      ∀ a, ∃ p q : (WeightDiamondIwasawaAlgebra D c)[X], q.eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∉ Q ∧
        q.eval₂ (sX C ls hls) (mkX C ls hls (tB l)) * a - p.eval₂ (sX C ls hls) (mkX C ls hls (tB l)) ∈ Q)
    (c' : Coef B) (hc : c.Ep ≤ c'.Ep) (𝔊' : Loci D c') (φ0' : RamanujanSelberg.G D.K D.N → ℂ) (𝓕0 : FamilyThroughAnchor 𝔊' φ0')
    (hseed0 : Seed A c' φ0') :
    let P' : (WeightDiamondIwasawaAlgebra D c')[X] := (∏ Q ∈ 𝒬, m Q).map (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc))
    let t0 : 𝓕0.TT := (l.map fun e => (e.1 : 𝓕0.TT) * (𝓕0.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum
    (aeval t0 P' = 0 ∧ aeval t0 (derivative P') ≠ 0) ∧
    ∀ (𝕂 : Type) [Field 𝕂] [IsAlgClosed 𝕂] (ι0 : 𝓕0.TT →+* 𝕂), Function.Injective ι0 →
    ∀ (S : Finset (RamanujanSelberg.Pl D.F)) (h : D.S0 ⊆ S) (hq : ∀ i n, D.q i n ∉ S) nn hnn (𝔊1 : Loci (D.lev S h hq nn hnn) c') φ
      (𝓕1 : FamilyThroughAnchor 𝔊1 φ) (ι : 𝓕1.TT →+* 𝕂), (∀ e ∈ l, ¬ D.LiesAbovePlaceSet₂ S e.2.1) → (∀ w, ¬ D.LiesAbovePlaceSet₂ D.P w → UnrAt w φ) →
      Function.Injective ι → (∀ s : WeightDiamondIwasawaAlgebra D c', ι (algebraMap (WeightDiamondIwasawaAlgebra (D.lev S h hq nn hnn) c') _ s) = ι0 (algebraMap _ _ s)) →
      let t1 : 𝓕1.TT := (l.map fun e => (e.1 : 𝓕1.TT) * (𝓕1.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum
      P'.eval₂ (ι0.comp (algebraMap _ _)) (ι t1) = 0 ∧
      (ι t1 = ι0 t0 → ∃ e : 𝓕1.TT ≃+* 𝓕0.TT, ι0.comp e.toRingHom = ι ∧
        ∀ w, Off (D.lev S h hq nn hnn) w → (𝓕1.FamilyHeckePolynomial w).map e.toRingHom = 𝓕0.FamilyHeckePolynomial w) := by
  obtain ⟨κ0, hκ0s, hκ0i, hκ0H, hκ0g, hκ0seed⟩ := K B D c H C hC0 𝓕.can ls hls c' hc 𝔊' φ0' 𝓕0
  have hQ0 : RingHom.ker κ0 ∈ 𝒬 := by
    refine hQall _ (RingHom.ker_isPrime κ0) ?_
    rw [RingHom.comap_ker]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hκ0i
  have hroot0 : κ0 ((∏ Q ∈ 𝒬, m Q).eval₂ (sX C ls hls) (mkX C ls hls (tB l))) = 0 :=
    RingHom.mem_ker.mp (prod_mem (sX C ls hls) (mkX C ls hls (tB l)) 𝒬 m (RingHom.ker κ0) hQ0 (hm' _ hQ0))
  have ht0 : κ0 (mkX C ls hls (tB l)) =
      (l.map fun e => (e.1 : 𝓕0.TT) * (𝓕0.FamilyHeckePolynomial fun _ => e.2.1).coeff e.2.2).sum :=
    sum_map (κ0.comp (mkX C ls hls)) _ hκ0H l
  have hκ0sx : κ0.comp (sX C ls hls) =
      (algebraMap (WeightDiamondIwasawaAlgebra D c') 𝓕0.TT).comp (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc)) := RingHom.ext hκ0s
  have hh := hκ0seed A φ0 𝓕 hseed hseed0
  have hQs0 := hQs (RingHom.ker κ0) hQ0 (by obtain ⟨y0, hy0, hky0⟩ := hh; exact ⟨y0, hy0, hky0⟩)
  clear hh hκ0seed
  have e0 := kap_eval (sX C ls hls) κ0 (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc)) hκ0sx (∏ Q ∈ 𝒬, m Q)
    (mkX C ls hls (tB l))
  have e0' := kap_eval_deriv (sX C ls hls) κ0 (ArtinSoluble.Iwasawa.mapCoeff _ (Coef.inc hc)) hκ0sx (∏ Q ∈ 𝒬, m Q)
    (mkX C ls hls (tB l))
  intro P' t0
  have ht0' : κ0 (mkX C ls hls (tB l)) = t0 := ht0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← ht0']; exact e0.trans hroot0
  · rw [← ht0']; exact fun h => hQs0.1 (RingHom.mem_ker.mpr (e0'.symm.trans h))
  intro 𝕂 _ _ ι0 hι0 S h hq nn hnn 𝔊1 φ 𝓕1 ι hlS hunr hι hcomp t1
  exact comparison_single_embedding hUp hF K Lv hC0 𝓕 hseed ls hls l 𝒬 m hQall hm' hc 𝓕0 κ0 hκ0s hκ0H hκ0g hQ0 ht0 hQs0 ι0 hι0
    S h hq nn hnn 𝔊1 φ 𝓕1 ι hlS hunr hι hcomp

end ArtinGaloisProofs.F12_three
