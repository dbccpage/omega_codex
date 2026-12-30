import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.FiniteAdeleClosedEmbedding
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Involution
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField IsDedekindDomain Topology Set Filter
namespace ArtinGaloisProofs.FixedPointsIso
open ArtinGaloisProofs.HeckeCharacterRestriction ArtinGaloisProofs.a12_conj DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k]
variable (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c)

theorem conj_real (y : maximalRealSubfield k) :
    IsCMField.complexConj k (algebraMap (maximalRealSubfield k) k y) = algebraMap _ k y :=
  IsCMField.complexConj_apply_eq_self (K := k) y

theorem half_mem (y : k) : (1 / 2 : k) * (y + IsCMField.complexConj k y) ∈ maximalRealSubfield k := by
  rw [← IsCMField.complexConj_eq_self_iff]
  simp [IsCMField.complexConj_apply_apply, add_comm]

include hc in
theorem tau_infAd (a : InfiniteAdeleRing (maximalRealSubfield k)) :
    tau c (infAd (F := maximalRealSubfield k) (K := k) a) = infAd a := by
  have := (InfiniteAdeleRing.denseRange_algebraMap (maximalRealSubfield k)).equalizer
    ((tau_cont c hc).comp infAd_cont) infAd_cont (funext fun y => by
      simp only [Function.comp]
      rw [infAd_alg, tau_alg c hc, conj_real])
  exact congrFun this a

include hc in
theorem sig_finAd (a : FiniteAdeleRing (𝓞 (maximalRealSubfield k)) (maximalRealSubfield k)) :
    sig c (finAd (F := maximalRealSubfield k) (K := k) a) = finAd a := by
  have := (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := maximalRealSubfield k)).equalizer
    ((sig_cont c hc).comp finAd_cont) finAd_cont (funext fun y => by
      simp only [Function.comp]
      rw [finAd_alg, sig_alg c hc, conj_real])
  exact congrFun this a

theorem half_two {A : Type*} [CommRing A] [Algebra k A] (x : A) : algebraMap k A (1 / 2) * (x + x) = x := by
  rw [← two_mul, ← mul_assoc, show (2 : A) = algebraMap k A 2 from (map_ofNat _ 2).symm, ← map_mul,
    show (1 / 2 : k) * 2 = 1 by norm_num, map_one, one_mul]

include hc in
theorem tau_fixed (x : InfiniteAdeleRing k) (hx : tau c x = x) :
    x ∈ range (infAd (F := maximalRealSubfield k) (K := k)) := by
  let T : InfiniteAdeleRing k → InfiniteAdeleRing k := fun z => algebraMap k _ (1 / 2) * (z + tau c z)
  have hT : Continuous T := continuous_const.mul (continuous_id.add (tau_cont c hc))
  have hTx : T x = x := by
    show algebraMap k _ (1 / 2) * (x + tau c x) = x
    rw [hx, half_two]
  have hmap : MapsTo T (range (algebraMap k (InfiniteAdeleRing k)))
      (range (infAd (F := maximalRealSubfield k) (K := k))) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨algebraMap (maximalRealSubfield k) _ ⟨_, half_mem y⟩, ?_⟩
    rw [infAd_alg]
    show _ = algebraMap k _ (1 / 2) * (algebraMap k _ y + tau c (algebraMap k _ y))
    rw [tau_alg c hc, ← map_add, ← map_mul]
    rfl
  have := map_mem_closure hT ((InfiniteAdeleRing.denseRange_algebraMap k) x) hmap
  rwa [hTx, infAd_closedEmb.isClosed_range.closure_eq] at this

include hc in
theorem sig_fixed (x : FiniteAdeleRing (𝓞 k) k) (hx : sig c x = x) :
    x ∈ range (finAd (F := maximalRealSubfield k) (K := k)) := by
  let T : FiniteAdeleRing (𝓞 k) k → FiniteAdeleRing (𝓞 k) k := fun z => algebraMap k _ (1 / 2) * (z + sig c z)
  have hT : Continuous T := continuous_const.mul (continuous_id.add (sig_cont c hc))
  have hTx : T x = x := by
    show algebraMap k _ (1 / 2) * (x + sig c x) = x
    rw [hx, half_two]
  have hmap : MapsTo T (range (algebraMap k (FiniteAdeleRing (𝓞 k) k)))
      (range (finAd (F := maximalRealSubfield k) (K := k))) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨algebraMap (maximalRealSubfield k) _ ⟨_, half_mem y⟩, ?_⟩
    rw [finAd_alg]
    show _ = algebraMap k _ (1 / 2) * (algebraMap k _ y + sig c (algebraMap k _ y))
    rw [sig_alg c hc, ← map_add, ← map_mul]
    rfl
  have := map_mem_closure hT ((AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := k)) x) hmap
  rwa [hTx, finAd_closedEmb.isClosed_range.closure_eq] at this

include hc in
theorem c_adMap (a : RamanujanSelberg.Ad (maximalRealSubfield k)) : c (adMap a) = adMap a := by
  rw [c_eq c hc]
  show inI (tau c (infAd a.1)) + inF (sig c (finAd a.2)) = adMap a
  rw [tau_infAd c hc, sig_finAd c hc]
  exact (split_eq (adMap a)).symm

include hc in
theorem fixed_mem (z : RamanujanSelberg.Ad k) (hz : c z = z) :
    z ∈ range (adMap (F := maximalRealSubfield k) (K := k)) := by
  have e := (c_eq c hc z).symm.trans hz
  have h1 : tau c z.1 = z.1 := by
    have := congrArg Prod.fst e
    change tau c z.1 + 0 = z.1 at this
    rwa [add_zero] at this
  have h2 : sig c z.2 = z.2 := by
    have := congrArg Prod.snd e
    change 0 + sig c z.2 = z.2 at this
    rwa [zero_add] at this
  obtain ⟨a1, ha1⟩ := tau_fixed c hc _ h1
  obtain ⟨a2, ha2⟩ := sig_fixed c hc _ h2
  exact ⟨(a1, a2), Prod.ext ha1 ha2⟩

theorem adMap_closedEmb : IsClosedEmbedding (adMap (F := maximalRealSubfield k) (K := k)) :=
  infAd_closedEmb.prodMap finAd_closedEmb

end ArtinGaloisProofs.FixedPointsIso
