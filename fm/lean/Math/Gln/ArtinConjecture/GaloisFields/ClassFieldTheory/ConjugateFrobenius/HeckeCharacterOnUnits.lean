import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.LocalReciprocityNaturality
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.CMField
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.LocalMain
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.EmbeddingRange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InductionSupport.RankOneCharacter
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped NumberField Pointwise
open IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.RamifiedPrimeReciprocity
open DworkFamily.St (Fld Zb AbsGaloisRat)

def toIntegerUnit {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (b : (v.adicCompletion F)ˣ)
    (hb : Valued.v (b : v.adicCompletion F) = 1) : (v.adicCompletionIntegers F)ˣ where
  val := ⟨b, by rw [HeightOneSpectrum.mem_adicCompletionIntegers, hb]⟩
  inv := ⟨((b⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F), by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, Units.val_inv_eq_inv_val, map_inv₀, hb, inv_one]⟩
  val_inv := Subtype.ext (by simp)
  inv_val := Subtype.ext (by simp)

section F
variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B} (A : ArtinGalois.Fam.F0 D)

instance numberField_intermediateField : NumberField ↥(D.kF ⊔ A.M) := { to_finiteDimensional := ArtinGaloisProofs.CMFieldArtinMap.fd_k A }

def thA : ↥(CharactersWithLocalConditions.Gal (D.kF ⊔ A.M)) →* A.Wax where
  toFun g := A.xi g
  map_one' := by
    show Multiplicative.ofAdd (A.a 1) = 1
    rw [ArtinGaloisProofs.LocalArtinImage.a_one A]; rfl
  map_mul' g h := by
    show Multiplicative.ofAdd (A.a (g * h)) = Multiplicative.ofAdd (A.a g) * Multiplicative.ofAdd (A.a h)
    rw [ArtinGaloisProofs.LocalArtinImage.a_mul A g.2 h.2]; rfl

lemma theta_apply_eq_xi (g : ↥(CharactersWithLocalConditions.Gal (D.kF ⊔ A.M))) : thA A g = A.xi g := rfl

lemma continuous_thetaCharacter₂ : Continuous (thA A) := by
  have h := A.isW.cont
  rw [continuousOn_iff_continuous_restrict] at h
  exact continuous_ofAdd.comp h

def ref (v : D.P) : ArtinGaloisProofs.LocalArtinImage.Ref A v :=
  Classical.choice (ArtinGaloisProofs.LocalArtinImage.nonempty_referenceEmbedding ArtinGalois.Fam.LocalArtinImage.galTrans_holds A v)

def wv (v : D.P) : HeightOneSpectrum (𝓞 ↥(D.kF ⊔ A.M)) :=
  (WeilDeligneTheory.ptP (D.kF ⊔ A.M) (ArtinGaloisProofs.CMFieldArtinMap.fd_k A) (ref A v).P (ref A v).max).v

lemma under_ref_eq_wv_asIdeal (v : D.P) : (ref A v).P.under (𝓞 ↥(D.kF ⊔ A.M)) = (wv A v).asIdeal :=
  (WeilDeligneTheory.ptP (D.kF ⊔ A.M) (ArtinGaloisProofs.CMFieldArtinMap.fd_k A) (ref A v).P (ref A v).max).ov

theorem place_link (j : ArtinGalois.Fam.WeightGroup D →* A.Wax) (hj : A.IsWeightToAxisArtinMap j) (v : D.P)
    (z : ((wv A v).adicCompletion ↥(D.kF ⊔ A.M))ˣ)
    (hz : Valued.v (z : (wv A v).adicCompletion ↥(D.kF ⊔ A.M)) = 1) :
    ∃ bO : (v.1.adicCompletionIntegers D.F)ˣ,
      WeilDeligneTheory.hecke _ (thA A) (WeilDeligneTheory.F.atI (wv A v) z) = j (QuotientGroup.mk (ArtinGalois.Fam.atv v bO)) ∧
      ∀ n : ℕ, bO ^ n = 1 → z ^ n = 1 := by
  obtain ⟨ar, ε, rr, hL⟩ := ArtinGaloisProofs.l3b.llc.2.2.1
  have har : LocalCorrespondence.IsArt ar := hL.1
  set r := ref A v with hr
  have hR : r.P.IsMaximal := r.max
  have hpR : (B.p : Zb) ∈ r.P := ArtinGaloisProofs.LocalArtinImage.prime_mem_refEmbedding_ideal A r
  have hov := under_ref_eq_wv_asIdeal A v
  have hInd : PadicHodge.Ind r.j r.P := r.same.1
  have spl := ArtinGaloisProofs.LocalArtinImage.spl_H A r.P ⟨hR, hpR⟩
  have hlocF : PadicHodge.localGaloisComap r.j D.F r.P = PadicHodge.localGaloisComap r.j (D.kF ⊔ A.M) r.P := by
    rw [localSubgroup_eq_comap hInd, localSubgroup_eq_comap hInd]
    ext γ
    simp only [Subgroup.mem_comap]
    exact ⟨fun h => spl ⟨LarsenPink.res_dec hInd γ, h⟩, fun h => ArtinGaloisProofs.LocalArtinImage.H_le_F A h⟩
  have fdK := finiteDimensional_cK (k := D.kF ⊔ A.M) hInd
  let K := cK r.j (D.kF ⊔ A.M) r.P
  let Xk := placeModel K hInd hR (wv A v) hov (fixingSubgroup_cK hInd).symm
  let XF := placeModel (k := D.F) K hInd hR v.1 r.underF (hlocF.trans (fixingSubgroup_cK hInd).symm)
  let u : (↥K)ˣ := Xk.U z
  have hs0 : ArtinSoluble.L.artin K u = ↑(ArtinSoluble.L.art K u) := (ArtinSoluble.L.mk_art_eq_artin K u).symm
  obtain ⟨w1, hw1, hw1'⟩ := Xk.artin_eq_iff.1 hs0
  obtain ⟨w2, hw2, hw2'⟩ := XF.artin_eq_iff.1 hs0
  have ez : WeilDeligneTheory.weilReciprocityMap Xk.x w1 = z := Units.ext (Xk.e.injective (by rw [hw1']; rfl))
  have g12 : (w1 : AbsGaloisRat) = w2 := hw1.trans hw2.symm
  have gk : (w1 : AbsGaloisRat) ∈ CharactersWithLocalConditions.Gal (D.kF ⊔ A.M) := (WeilDeligneTheory.weilGroup_le_loc w1.2).2
  have hz' : Valued.v ((WeilDeligneTheory.weilReciprocityMap Xk.x w1 : Xk.x.K)) = 1 := by rw [ez]; exact hz
  have deg1 : WeilDeligneTheory.deg (D.kF ⊔ A.M) r.P w1 = 0 := by
    have e := (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity Xk.x w1).symm.trans hz'
    rwa [← WithZero.exp_zero, WithZero.exp_inj] at e
  have ii1 : (w1 : AbsGaloisRat) ∈ WeilDeligneTheory.LocalInertiaGroup (D.kF ⊔ A.M) r.P := (WeilDeligneTheory.deg_eq_zero w1.2).1 deg1
  have iiF : (w2 : AbsGaloisRat) ∈ WeilDeligneTheory.LocalInertiaGroup D.F r.P := g12 ▸ ⟨ii1.1, ArtinGaloisProofs.LocalArtinImage.H_le_F A ii1.2⟩
  have deg2 : WeilDeligneTheory.deg D.F r.P w2 = 0 := (WeilDeligneTheory.deg_eq_zero w2.2).2 iiF
  set b := WeilDeligneTheory.weilReciprocityMap XF.x w2 with hbdef
  have hb0 : Valued.v (b : XF.x.K) = 1 := by
    have := WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity XF.x w2
    change _ = WithZero.exp (WeilDeligneTheory.deg D.F r.P w2) at this
    rw [this, deg2]; rfl
  let b' : (v.1.adicCompletion D.F)ˣ := b
  have hb : Valued.v (b' : v.1.adicCompletion D.F) = 1 := hb0
  let bO : (v.1.adicCompletionIntegers D.F)ˣ := toIntegerUnit b' hb
  obtain ⟨u0, g0, hu0, himg⟩ := ArtinGaloisProofs.LocalArtinImage.exists_weil_galois_artin_preimage A r ar har bO
  have hJ := hj.2 ar ε rr hL v r.i r.j r.P r.hov r.same r.small bO u0 g0 himg hu0
  obtain ⟨hP', ho', hbr⟩ := ArtinGaloisProofs.CMFieldArtinMap.bridge v.1 ar har r.i r.hov r.P r.same.2
  obtain ⟨hg0, e0⟩ := hbr u0 g0 himg
  have eb : WeilDeligneTheory.weilReciprocityMap XF.x ⟨g0, hg0⟩ = b := Units.ext (e0.symm.trans hu0)
  have hphi : WeilDeligneTheory.toAb (WeilDeligneTheory.F.weilGroupInclusion XF.x ⟨g0, hg0⟩) = WeilDeligneTheory.toAb (WeilDeligneTheory.F.weilGroupInclusion XF.x w2) := by
    have h1 := WeilDeligneTheory.F.localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity XF.x ⟨g0, hg0⟩
    have h2 := WeilDeligneTheory.F.localArtinMap_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity XF.x w2
    rw [eb] at h1
    rw [h1, WeilDeligneTheory.F.toAb_inv, WeilDeligneTheory.F.toAb_inv] at h2
    exact inv_injective h2
  let θD : ↥XF.x.D →* A.Wax := (thA A).comp (Subgroup.inclusion spl)
  have θDc : Continuous θD := (continuous_thetaCharacter₂ A).comp (continuous_inclusion spl)
  obtain ⟨Fm, -, hFm⟩ := WeilDeligneTheory.F.ab_lift θD θDc
  have hθ : A.xi g0 = A.xi w1 := by
    have := congrArg Fm hphi
    rw [hFm, hFm] at this
    change A.xi g0 = A.xi (w2 : AbsGaloisRat) at this
    rw [this, ← g12]
  have hk := hecke_localReciprocity₃ (continuous_thetaCharacter₂ A) (wv A v) r.P hR hov w1 ⟨w1, gk⟩ rfl
  change WeilDeligneTheory.hecke _ (thA A) (WeilDeligneTheory.F.atI (wv A v) (WeilDeligneTheory.weilReciprocityMap Xk.x w1)) = _ at hk
  rw [ez] at hk
  refine ⟨bO, ?_, fun n hn => ?_⟩
  · rw [hk, theta_apply_eq_xi, hJ]
    exact hθ.symm
  · have hbn : b ^ n = 1 := by
      apply Units.ext
      have := congrArg (fun t : (v.1.adicCompletionIntegers D.F)ˣ =>
        ((t : v.1.adicCompletionIntegers D.F) : v.1.adicCompletion D.F)) hn
      simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, Units.val_one, OneMemClass.coe_one] at this
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact this
    let zz : Xk.x.Kˣ := z
    have e1 : XF.e (b : XF.x.K) = Xk.e (zz : Xk.x.K) := by
      rw [hw2']; rfl
    have e2 : Xk.e ((zz ^ n : Xk.x.Kˣ) : Xk.x.K) = 1 := by
      have h3 : XF.e ((b ^ n : XF.x.Kˣ) : XF.x.K) = 1 := by rw [hbn]; simp
      rw [Units.val_pow_eq_pow_val, map_pow] at h3 ⊢
      rw [← e1]; exact h3
    change zz ^ n = 1
    exact Units.ext (Xk.e.injective (e2.trans (map_one _).symm))

theorem root_of (h0 : ArtinGalois.Fam.AxisWeightMapUnique) (v0 : D.P) [Fintype D.P] (y : (↥(D.kF ⊔ A.M))ˣ)
    (hU : ∀ v : D.P, Valued.v (algebraMap ↥(D.kF ⊔ A.M) ((wv A v).adicCompletion ↥(D.kF ⊔ A.M)) (y : _)) = 1)
    (hprod : ∏ v : D.P, WeilDeligneTheory.hecke _ (thA A)
      (WeilDeligneTheory.F.atI (wv A v) (Units.map (algebraMap ↥(D.kF ⊔ A.M) ((wv A v).adicCompletion _)).toMonoidHom y)) = 1) :
    ∃ n : ℕ, 0 < n ∧ y ^ n = 1 := by
  classical
  obtain ⟨⟨j, hj, -⟩, hinj⟩ := h0 B D A
  choose bO hb1 hb2 using fun v : D.P => place_link A j hj v
    (Units.map (algebraMap ↥(D.kF ⊔ A.M) ((wv A v).adicCompletion _)).toMonoidHom y) (hU v)
  let b : ∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ := bO
  have hjb : j (QuotientGroup.mk b) = 1 := by
    have eb : b = ∏ v, ArtinGalois.Fam.atv v (b v) := (Finset.univ_prod_mulSingle b).symm
    rw [eb, ← QuotientGroup.mk'_apply, map_prod, map_prod]
    rw [← hprod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [QuotientGroup.mk'_apply, hb1 v]
  have hmk : (QuotientGroup.mk b : ArtinGalois.Fam.WeightGroup D) = 1 := (hinj j hj).1 (hjb.trans (map_one j).symm)
  rw [QuotientGroup.eq_one_iff, CommGroup.mem_torsion] at hmk
  obtain ⟨n, hn, hbn⟩ := (isOfFinOrder_iff_pow_eq_one).1 hmk
  refine ⟨n, hn, ?_⟩
  have h1 := hb2 v0 n (by simpa using congrFun hbn v0)
  have h2 : Units.map (algebraMap ↥(D.kF ⊔ A.M) ((wv A v0).adicCompletion ↥(D.kF ⊔ A.M))).toMonoidHom (y ^ n) = 1 := by
    rw [map_pow]; exact h1
  exact Units.map_injective (algebraMap ↥(D.kF ⊔ A.M) ((wv A v0).adicCompletion ↥(D.kF ⊔ A.M))).injective
    (h2.trans (map_one _).symm)

end F
end ArtinGaloisProofs.RamifiedPrimeReciprocity
