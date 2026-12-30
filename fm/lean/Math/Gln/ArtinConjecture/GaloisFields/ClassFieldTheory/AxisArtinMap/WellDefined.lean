import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.WeilLift
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalArtinImage
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld DecompositionGroupAt Ind Ql)
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace)
open ArtinGalois.Fam.LocalArtinImage (GalTrans EmbSame PowNbhd LocalArtinKernel LocalGaloisImage SplitE)

section wd2
variable {B : Base} {D : Datum B} (A : F0 D) {v : D.P} (r0 : Ref A v) (ar0 : LocalCorrespondence.ArtinMapFamily) (har0 : LocalCorrespondence.IsArt ar0)

theorem continuous_fW (hPN : PowNbhd) (hAK : LocalArtinKernel) : Continuous (fW A r0 ar0 har0 hAK) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  have h' : Filter.Tendsto (fun x => A.a (GaloisArtinPreimage A r0 ar0 har0 x)) (nhds 1)
      (nhds (0 : Fin A.dW → ℤ_[B.p])) := by
    refine tendsto_pi_nhds.2 fun t => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨n, hn, hN⟩ := hAK D.F v.1 ar0 har0 r0.i r0.hov (SmallXiSubgroup A ε hε) (smallXiSubgroup_open A ε hε)
      (fun g hg m hm => smallXiSubgroup_norm A ε hε (gi_H A r0 hg) hm)
      (fun g hg g' hg' => smallXiSubgroup_comm A ε hε (gi_H A r0 hg) (gi_H A r0 hg'))
    obtain ⟨W, hW, hpow⟩ := hPN D.F v.1 n hn
    filter_upwards [hW] with y hy
    obtain ⟨z, hz⟩ := hpow y hy
    have hs := artinPreimage_spec A r0 ar0 har0 y
    have hmem := hN _ _ hs.2 ⟨_, units_coe_pow _ hs.1 hz⟩
    rw [Pi.zero_apply, dist_zero_right]
    exact hmem.2 t
  exact (continuous_ofAdd.tendsto (0 : Fin A.dW → ℤ_[B.p])).comp h'

theorem fW_eq_of_rel (hGT : GalTrans) (hES : EmbSame) (hAK : LocalArtinKernel) (hSE : SplitE)
    (x : (v.1.adicCompletionIntegers D.F)ˣ) (y : A.Wax) (hrel : AxisClassFieldTheory.Rel A ar0 v x y) :
    fW A r0 ar0 har0 hAK x = y := by
  obtain ⟨i2, σ2, P2, u2, g2, hov2, hs2, hsm2, himg2, hx2, rfl⟩ := hrel
  obtain ⟨τ, hτF, hτ⟩ := hES D.F v.1 r0.i i2 r0.hov hov2
  have himg' : RegularReciprocity.St.IsWeilGroupImage r0.i u2 (τ * g2 * τ⁻¹) := by
    intro z
    show r0.i (τ (g2 (τ⁻¹ z))) = _
    rw [← hτ, himg2, hτ, gal_apply_inv_apply]
  have hs := artinPreimage_spec A r0 ar0 har0 x
  have e := key_same A r0 hAK ar0 har0 hs.2 himg' (by rw [hs.1, hx2])
  have hτH := tau_H hGT hSE A r0 hτF hτ hs2 hsm2
  have hc := gi_H A r0 (img_gi himg')
  have hg2 : g2 ∈ Gal (D.kF ⊔ A.M) := by
    have := mul_mem (mul_mem (inv_mem hτH) hc) hτH
    simpa [mul_assoc] using this
  show Multiplicative.ofAdd (A.a (GaloisArtinPreimage A r0 ar0 har0 x)) = Multiplicative.ofAdd (A.a g2)
  rw [e, a_mul A (mul_mem hτH hg2) (inv_mem hτH), a_mul A hτH hg2, a_inv A hτH]
  congr 1
  abel

end wd2

theorem locWd (hGT : GalTrans) (hES : EmbSame) (hPN : PowNbhd) (hAK : LocalArtinKernel) (hSE : SplitE) :
    AxisClassFieldTheory.LocWd := by
  intro B D A hLLC v
  obtain ⟨ar0, ε0, rr0, hL0⟩ := hLLC.2.2.1
  have har0 : LocalCorrespondence.IsArt ar0 := hL0.1
  obtain ⟨r0⟩ := nonempty_referenceEmbedding hGT A v
  refine ⟨fW A r0 ar0 har0 hAK, continuous_fW A r0 ar0 har0 hPN hAK, fun ar ε r hL x y hrel => ?_⟩
  have hae : ar = ar0 := hLLC.2.2.2.1 ar ar0 hL.1 har0
  subst hae
  exact fW_eq_of_rel A r0 ar har0 hGT hES hAK hSE x y hrel

end ArtinGaloisProofs.LocalArtinImage
