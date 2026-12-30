import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.FrobeniusAgreement
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.CoefficientRings
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.CompletedGroupRings
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.SliceCompleteLocal
open ArtinGalois.Fam IsLocalRing ArtinSoluble
open DworkFamily.St (Ql)

variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

theorem delta_pow (b : FiniteOrderDiamondBase D c) : ∃ m : ℕ, ∀ e : Dg D, (b.δ e : b.c'.O) ^ B.p ^ m = 1 := by
  obtain ⟨N, hN, hN1⟩ := isOfFinOrder_iff_pow_eq_one.1 b.fin
  obtain ⟨m, hm⟩ := exists_pow_mem (ContinuousMulEquiv.refl (Dg D)) b.δ.ker hN.ne' fun g => by
    simpa [MonoidHom.mem_ker] using DFunLike.congr_fun hN1 g
  refine ⟨m, fun e => ?_⟩
  have := hm e
  rw [MonoidHom.mem_ker, map_pow] at this
  simpa using congrArg Units.val this

theorem TT_finite (hUp : Up) (hF : FamilyThroughAnchorTheorems) {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) :
    Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT := by
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨-, -, -, -, -, hfinT, -⟩ := (hF B D c H C 𝓕.can h0).2 φ0 𝓕
  exact hfinT

def Res {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c}
    (S : Slice a b) : Prop :=
    IsNoetherianRing S.Λ ∧ CharZero S.Λ ∧ (∃ _ : IsLocalRing S.Λ, IsAdicComplete (maximalIdeal S.Λ) S.Λ) ∧
    IsLocalHom S.s ∧ (∀ x : S.Λ, ∃ o : c.WW, ¬ IsUnit (x - S.s (𝓕.sW (algebraMap c.WW _ o)))) ∧
    (∀ e : Dg D, IsOfFinOrder (S.s (𝓕.sW (ArtinSoluble.Iwasawa.of c.WW (1, e))))) ∧
    S.P.height = 1 ∧ (B.p : S.Λ) ∈ S.P ∧
    ∃ ι : A.IW c ⧸ (Ideal.span {(B.p : A.IW c)}).radical →+* S.Λ ⧸ S.P, Function.Injective ι ∧ ι.Finite ∧
      ∀ t, ι (Ideal.Quotient.mk _ (a.αW t)) = Ideal.Quotient.mk _ (S.s t)

theorem main (hUp : Up) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hF : FamilyThroughAnchorTheorems) (h8 : UltrapowerFamilyRingProperties) (h10 : AxisWeightMapUnique) {A : F0 D} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c} (S : Slice a b) : Res S := by
  let _ := S.alg
  have := S.dom
  have := S.prime
  have := S.fin
  have := TT_finite hUp hF 𝓕
  obtain ⟨-, -, hTWl, -, -⟩ := h8 B D c 𝔊 φ0 𝓕
  obtain ⟨_, _, _, _, _, _, hm⟩ := WW_complete_dvr_properties hO c
  obtain ⟨_, _, _, _, _, _, hm'⟩ := WW_complete_dvr_properties hO b.c'
  obtain ⟨i, hiv, hi, hres⟩ := coef_map hO b.le hm hm'
  have hp0 : ((B.p : ℕ) : b.c'.WW) ≠ 0 := Nat.cast_ne_zero.2 B.fp.out.ne_zero
  obtain ⟨n, ⟨eW⟩⟩ := (hS B D c).1
  obtain ⟨eG⟩ := ArtinGaloisProofs.F8_zero.exists_torusEquiv (r := D.r) eW
  let eH : A.Wax ≃ₜ* Multiplicative (Fin A.dW → ℤ_[B.p]) := ContinuousMulEquiv.refl _
  have : IsFiniteZpModule B.p (WeightGroup D × Dg D) := ArtinGaloisProofs.F8_zero.zpFinite eG
  have : IsFiniteZpModule B.p A.Wax := ArtinGaloisProofs.F8_zero.zpFinite eH
  obtain ⟨-, hfi⟩ := (h10 B D A).2 a.j a.hj
  obtain ⟨m, hq⟩ := exists_pow_mem eH (a.j.comp (MonoidHom.fst (WeightGroup D) (Dg D))).range (N := a.j.range.index)
    hfi.index_ne_zero fun g => by
      obtain ⟨w, hw⟩ := a.j.range.pow_index_mem g
      exact ⟨(w, 1), hw⟩
  let σ : SrW D c →+* A.IW c := iwasawaAlgebraMap (RingHom.id _) (a.j.comp (MonoidHom.fst _ _)) (a.hj.1.comp continuous_fst)
  let θ : A.IW c →+* A.IW b.c' := ArtinSoluble.Iwasawa.mapCoeff _ i
  let al : A.IW b.c' →+* S.Λ := algebraMap _ _
  have hθf : θ.Finite := coeff_finite (p := B.p) i (fun o ho => (hi o).2 ho) hres hp0
  have hσf : σ.Finite := push_finite (p := B.p) _ hq
  have half : al.Finite := RingHom.finite_algebraMap.2 S.fin
  have hdom : IsDomain (A.IW b.c') := (ArtinSoluble.Iwasawa.coords b.c'.WW eH).toRingEquiv.toMulEquiv.isDomain _
  have : CA.IsCNL S.Λ := CA.isCNL_of_finite_of_isDomain al half
  have hnoe : IsNoetherianRing S.Λ := inferInstance
  have hloc : IsLocalRing S.Λ := inferInstance
  have : CharZero S.Λ := charZero_of_injective_ringHom (f := al) S.inj
  have hal : ∀ y, al y ∈ maximalIdeal S.Λ ↔ y ∈ maximalIdeal (A.IW b.c') := fun y =>
    (SetLike.ext_iff.1 (eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' al half.to_isIntegral (maximalIdeal S.Λ))) y)
  have hθσ : ∀ x, al (θ (σ x)) ∈ maximalIdeal S.Λ ↔ x ∈ maximalIdeal (SrW D c) := fun x => by
    simp only [hal, ArtinSoluble.Iwasawa.maximalIdeal_eq, ArtinSoluble.Iwasawa.mem_adicIdeal]
    simpa [σ, θ, iwasawaAlgebraMap] using hi (ArtinSoluble.Iwasawa.aug c.WW _ x)
  let N : Ideal (A.IW c) := (Ideal.span {((B.p : ℕ) : A.IW c)}).radical
  have hpN : ((B.p : ℕ) : A.IW c) ∈ N := Ideal.le_radical (Ideal.mem_span_singleton_self _)
  have hP : ∀ t, S.s t ∈ S.P ↔ a.αW t ∈ N := fun t => SetLike.ext_iff.1 S.ov t
  have hσ : ∀ x, a.αW (𝓕.sW x) = σ x := fun x => a.αWS x
  have hpP : ((B.p : ℕ) : S.Λ) ∈ S.P := by
    rw [← map_natCast S.s]
    exact (hP _).2 (by rwa [map_natCast])
  obtain ⟨k, hk⟩ := delta_pow b
  have hδ : ∀ e : Dg D, (S.s (𝓕.sW (ArtinSoluble.Iwasawa.of c.WW (1, e)))) ^ B.p ^ k = 1 := fun e => by
    rw [S.sG, map_one, map_one, one_mul, ← map_pow, ← map_pow, ← map_pow, hk, map_one, map_one, map_one]
  have hPm : S.P ≤ maximalIdeal S.Λ := le_maximalIdeal Ideal.IsPrime.ne_top'
  let mkP : S.Λ →+* S.Λ ⧸ S.P := Ideal.Quotient.mk S.P
  have : IsLocalHom mkP := isLocalHom_of_le_jacobson_bot S.P (hPm.trans (maximalIdeal_le_jacobson _))
  have : IsLocalRing (S.Λ ⧸ S.P) := IsLocalRing.of_surjective' mkP Ideal.Quotient.mk_surjective
  have hmk : ∀ y ∈ maximalIdeal S.Λ, mkP y ∈ maximalIdeal (S.Λ ⧸ S.P) := fun y hy hu => hy (isUnit_of_map_unit mkP y hu)
  have : IsHausdorff (maximalIdeal (S.Λ ⧸ S.P)) (S.Λ ⧸ S.P) := .of_le_jacobson _ _ (maximalIdeal_le_jacobson _)
  have hG : ∀ g : WeightGroup D × Dg D, mkP (S.s (𝓕.sW (ArtinSoluble.Iwasawa.of c.WW g))) = mkP (al (θ (σ (ArtinSoluble.Iwasawa.of c.WW g)))) := by
    rintro ⟨w, e⟩
    have h1 : mkP (S.s (𝓕.sW (ArtinSoluble.Iwasawa.of c.WW (1, e)))) = 1 := by
      rw [← sub_eq_zero, ← map_one mkP, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact sub_one_mem (p := B.p) hpP (m := k) (by rw [hδ]; simp)
    rw [S.sG, map_one, map_one, one_mul] at h1
    rw [S.sG, map_mul, map_mul, h1, mul_one]
    refine congrArg mkP (congrArg al ?_)
    simp [σ, θ, ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_of₄]
  have hfg : (mkP.comp (S.s.comp 𝓕.sW)) = mkP.comp (al.comp (θ.comp σ)) := by
    refine ArtinSoluble.Iwasawa.ringHom_ext' (p := B.p) (maximalIdeal (S.Λ ⧸ S.P)) ?_ (fun g => ?_) (fun o => ?_) hG
    · rw [← map_natCast mkP, Ideal.Quotient.eq_zero_iff_mem.2 hpP]
      exact zero_mem _
    · rw [RingHom.comp_apply, RingHom.comp_apply, hG, ← map_one mkP, ← map_sub]
      refine hmk _ ?_
      rw [← map_one al, ← map_one θ, ← map_one σ, ← map_sub, ← map_sub, ← map_sub, hθσ,
        ArtinSoluble.Iwasawa.maximalIdeal_eq]
      exact ArtinSoluble.Iwasawa.of_sub_one_mem_adicIdeal _ _
    · simp only [RingHom.comp_apply]
      rw [S.sO o (i o) (hiv o).symm]
      simp [σ, θ, al, ArtinGaloisProofs.F8R_T.iwasawaAlgebraMap_alg]
  have hfg' : ∀ x, mkP (S.s (𝓕.sW x)) = mkP (al (θ (σ x))) := RingHom.congr_fun hfg
  have hfgP : ∀ x, S.s (𝓕.sW x) - al (θ (σ x)) ∈ S.P := fun x => Ideal.Quotient.eq.1 (hfg' x)
  have hsl : IsLocalHom S.s := by
    have hsW := (ArtinGaloisProofs.F8_zero.finite_sW_of_module_finite 𝓕).to_isIntegral
    have hmax : ((maximalIdeal S.Λ).comap S.s).IsMaximal := CA.isMaximal_of_map_le hsW (Ideal.map_le_iff_le_comap.2 fun x hx => by
      have := add_mem (hPm (hfgP x)) ((hθσ x).2 hx)
      rwa [sub_add_cancel] at this)
    refine ⟨fun t ht => not_not.1 fun hu => ?_⟩
    have : t ∈ (maximalIdeal S.Λ).comap S.s := (eq_maximalIdeal hmax).ge ((mem_maximalIdeal t).2 hu)
    exact this ht
  let Q : Ideal (A.IW b.c') := S.P.comap al
  have hNQ : N ≤ Q.comap θ := (Ideal.IsPrime.radical_le_iff inferInstance).2
    ((Ideal.span_singleton_le_iff_mem _).2 (by simp only [Q, Ideal.mem_comap, map_natCast]; exact hpP))
  have hfrob : ∀ x, ∃ y, x ^ B.p ^ m - σ y ∈ N := push_frob (p := B.p) _ hq
  have hQN : Q.comap θ ≤ N := fun x hx => by
    obtain ⟨y, hy⟩ := hfrob x
    have hxq : x ^ B.p ^ m ∈ Q.comap θ := Ideal.pow_mem_of_mem _ hx _ (pow_pos B.fp.out.pos _)
    have h1 : al (θ (σ y)) ∈ S.P := by
      have : σ y ∈ Q.comap θ := by simpa using sub_mem hxq (hNQ hy)
      exact this
    have h2 : S.s (𝓕.sW y) ∈ S.P := by simpa using add_mem (hfgP y) h1
    have h3 : σ y ∈ N := hσ y ▸ (hP _).1 h2
    exact Ideal.radical_isRadical _ ⟨B.p ^ m, by simpa using add_mem hy h3⟩
  have hQ1 : ∀ Q' : Ideal (A.IW b.c'), Q'.IsPrime → Q' < Q → Q' = ⊥ :=
    height_eq_one ((B.p : ℕ) : A.IW b.c') (by simp only [Q, Ideal.mem_comap, map_natCast]; exact hpP) fun Q' hQ' hx hle =>
      eq_of_comap_eq hθf.to_isIntegral hle (hQN.trans ((Ideal.IsPrime.radical_le_iff inferInstance).2
        ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using hx))))
  have hPne : S.P ≠ ⊥ := fun h => B.fp.out.ne_zero (by simpa [h] using hpP)
  have hheight : S.P.height = 1 := height_eq_one_of_integral (R := A.IW b.c') S.inj S.P hQ1 hPne
  have resid_eq_residue : ∀ x : S.Λ, ∃ o : c.WW, ¬ IsUnit (x - S.s (𝓕.sW (algebraMap c.WW _ o))) := fun x => by
    obtain ⟨o', ho'⟩ := resid_alg (p := B.p) al half.to_isIntegral hal x
    obtain ⟨o, ho⟩ := hres o'
    refine ⟨o, (mem_maximalIdeal _).1 ?_⟩
    rw [S.sO o (i o) (hiv o).symm]
    have h1 : al (algebraMap _ _ (o' - i o)) ∈ maximalIdeal S.Λ := (hal _).2 (by
      rw [ArtinSoluble.Iwasawa.maximalIdeal_eq, ArtinSoluble.Iwasawa.mem_adicIdeal]; simpa using ho)
    rw [map_sub, map_sub] at h1
    have h2 := add_mem ho' h1
    rwa [sub_add_sub_cancel] at h2
  let g : A.IW c →+* S.Λ ⧸ S.P := mkP.comp (al.comp θ)
  have hg0 : ∀ x ∈ N, g x = 0 := fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (hNQ hx)
  have hp1 : ((B.p : ℕ) : S.Λ ⧸ S.P) = 0 := by
    rw [← map_natCast mkP]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hpP
  have hagree : ∀ t, g (a.αW t) = (mkP.comp S.s) t :=
    agree (p := B.p) hp1 a.αW 𝓕.sW σ hσ (mkP.comp S.s) g hfg' N (fun t ht => Ideal.Quotient.eq_zero_iff_mem.2 ((hP t).2 ht)) hg0 hfrob
  unfold Res
  refine ⟨hnoe, inferInstance, ⟨hloc, CA.IsCNL.isAdicComplete⟩, hsl, resid_eq_residue, fun e =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos B.fp.out.pos _, hδ e⟩, hheight, hpP, Ideal.Quotient.lift N g hg0, ?_, ?_, fun t => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.lift_mk] at hz
    have h1 : al (θ x) ∈ S.P := Ideal.Quotient.eq_zero_iff_mem.1 hz
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hQN h1)
  · refine lift_finite N g hg0 ?_
    refine comp_finite (f := θ) (g := al) (k := mkP) hθf ?_ ?_
    · exact half
    · exact Ideal.Quotient.mk_surjective
  · exact (Ideal.Quotient.lift_mk N g hg0).trans (hagree t)

end ArtinGaloisProofs.SliceCompleteLocal

open ArtinGalois.Fam in
theorem ArtinGalois.Fam.sliceCompleteLocal_holds : ArtinGalois.Fam.N_F11_2a := by
  unfold ArtinGalois.Fam.N_F11_2a
  intro _ hUp hO hS hF h8 h10
  unfold ArtinGalois.Fam.SliceCompleteLocal ArtinGalois.Fam.AllAx
  intro B D c A 𝔊 φ0 𝓕 a _ b S
  exact ArtinGaloisProofs.SliceCompleteLocal.main hUp hO hS hF h8 h10 S
