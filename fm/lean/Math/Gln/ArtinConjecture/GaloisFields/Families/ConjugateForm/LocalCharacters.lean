import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.CompletionIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.ConjugateForm.Statement
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.Ordinarity
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOneExtensions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.SatakeParameters
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ConjugateFormOrdinary
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem gal_le {k k' : Fld} (h : k ≤ k') {g : AbsGaloisRat} (hg : g ∈ Gal k') : g ∈ Gal k :=
  IntermediateField.fixingSubgroup_le h hg

theorem mem_P {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') {g : AbsGaloisRat} (hg : g ∈ Gal D.F) {P : Ideal Zb}
    {v v0 : RamanujanSelberg.Pl D'.F} (hv : v ∈ D'.P) (hP : Lies P v) (h0 : Lies (g • P) v0) : v0 ∈ D'.P := by
  obtain ⟨v1, hv1, hov⟩ := (L.hP v).1 hv
  refine (L.hP v0).2 ⟨v1, hv1, g • P, h0.1, h0.2, ?_⟩
  rw [ArtinGaloisProofs.F8_pol.under_smul_fix hg, ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver L.hF hov]
  exact AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2

theorem over_iff_of_under_eq {E K : Fld} [NumberField E] [NumberField K] (h : E ≤ K) {P Q : Ideal Zb} {w u : RamanujanSelberg.Pl K}
    (hP : Lies P w) (hQ : Lies Q u) (hPQ : Q.under (𝓞 E) = P.under (𝓞 E)) (e : RamanujanSelberg.Pl E) : PlaceLiesAbove w e ↔ PlaceLiesAbove u e := by
  have key : ∀ (R : Ideal Zb) (x : RamanujanSelberg.Pl K), Lies R x → (PlaceLiesAbove x e ↔ e.asIdeal = R.under (𝓞 E)) := by
    intro R x hR
    rw [ArtinGaloisProofs.F8f_ord.ov_iff_eq_und h x e]
    constructor
    · rintro rfl; exact (AutomorphicTensorProduct.under_eq_placeUnder_of_under hR.2).symm
    · intro he; exact HeightOneSpectrum.ext (he.trans (AutomorphicTensorProduct.under_eq_placeUnder_of_under hR.2))
  rw [key P w hP, key Q u hQ, hPQ]

theorem card_ind {K : Fld} [NumberField K] {p : ℕ} [Fact p.Prime] {g : AbsGaloisRat} (hg : ∀ x ∈ K, g x ∈ K) {P : Ideal Zb}
    {w u : RamanujanSelberg.Pl K} (hP : Lies P w) (hu : Lies (g • P) u) :
    Nat.card {ι : K →+* Ql p // Ind ι w} = Nat.card {ι : K →+* Ql p // Ind ι u} := by
  refine Nat.card_congr
    { toFun := fun ι => ⟨ι.1.comp (gL hg).symm.toRingHom, fun x => ?_⟩
      invFun := fun ι => ⟨ι.1.comp (gL hg).toRingHom, fun x => ?_⟩
      left_inv := fun ι => Subtype.ext (RingHom.ext fun y => by simp)
      right_inv := fun ι => Subtype.ext (RingHom.ext fun y => by simp) }
  · rw [ArtinGaloisProofs.F8_pol.lies_iff hg hP hu x, ι.2]
    rfl
  · have h1 := ArtinGaloisProofs.F8_pol.lies_iff hg hP hu (ArtinGaloisProofs.F8_pol.galoisRingOfIntegersEquiv hg x)
    rw [RingEquiv.symm_apply_apply] at h1
    rw [← h1, ι.2]
    rfl

theorem norm_norm_eq_conj_norm {x y z t : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext y z) (hd : e.deg = 1) (e0 : LocalCorrespondence.Ext x y) (e' : LocalCorrespondence.Ext t z)
    (τ : t.K ≃+* x.K) (h : e.f.comp (e0.f.comp τ.toRingHom) = e'.f) (c : z.K) :
    e0.nm (e.nm c) = τ (e'.nm c) := by
  let E : y.K ≃+* z.K := RingEquiv.ofBijective e.f ⟨e.f.injective, ArtinGaloisProofs.F8f_blk.f_surj e hd⟩
  have hE : e.nm c = E.symm c := E.injective (by
    rw [RingEquiv.apply_symm_apply]; exact ArtinGaloisProofs.F8f_blk.embedding_localNorm_of_deg_one e hd c)
  letI : Algebra t.K z.K := e'.f.toAlgebra
  letI : Algebra x.K y.K := e0.f.toAlgebra
  have he : (algebraMap x.K y.K).comp (τ : t.K →+* x.K) = (E.symm : z.K →+* y.K).comp (algebraMap t.K z.K) := by
    refine RingHom.ext fun a => E.injective ?_
    show e.f (e0.f (τ a)) = E (E.symm (e'.f a))
    rw [RingEquiv.apply_symm_apply, ← h]
    rfl
  have k := Algebra.norm_eq_of_equiv_equiv τ E.symm he c
  rw [hE]
  show _ = τ (Algebra.norm t.K c)
  rw [k, RingEquiv.apply_symm_apply]
  rfl

section chi
variable [CanP] {B : Base} {D D' : Datum B} {A : F0 D} {A' : F0 D'} {f : ℕ}

omit [CanP] in
theorem chi_of (χ : Arith D') (hm : ∀ τ, χ.m τ = 0) (v : D'.P) (x : (v.1.adicCompletionIntegers D'.F)ˣ) :
    (χ.χ v x : Ql B.p) = χ.μ (QuotientGroup.mk (atv v x)) := by
  have q := χ.eq v x
  simp only [hm, Nat.cast_zero, neg_zero, zpow_zero, finprod_one, mul_one] at q
  exact q.symm

omit [CanP] in
theorem cont_mk (v : D'.P) :
    Continuous fun x : (v.1.adicCompletionIntegers D'.F)ˣ => (QuotientGroup.mk (atv v x) : WeightGroup D') :=
  continuous_quot_mk.comp (continuous_mulSingle (A := fun w : D'.P => (w.1.adicCompletionIntegers D'.F)ˣ) v)

theorem chi_rel (Y : Cyc A A' f) (χ χ' : Arith D') (hm : ∀ τ, χ.m τ = 0) (hm' : ∀ τ, χ'.m τ = 0)
    (hrel : ∀ z : WeightGroup D' × Dg D', (χ'.μ z.1 : Ql B.p) * χ'.δ z.2 = (χ.μ (Y.σ z).1 : Ql B.p) * χ.δ (Y.σ z).2)
    (hg : ∀ x ∈ D'.F, Y.γ x ∈ D'.F) (v v0 : D'.P) (hmv : MvP Y.γ v.1 v0.1)
    (τ : v.1.adicCompletion D'.F ≃+* v0.1.adicCompletion D'.F) (hc : Continuous τ)
    (hv : ∀ y, Valued.v (τ y) = Valued.v y)
    (hτ : ∀ c : D'.F, τ (algebraMap D'.F _ c) = algebraMap D'.F _ (gL hg c)) (x : (v.1.adicCompletionIntegers D'.F)ˣ) :
    (χ'.χ v x : Ql B.p) = χ.χ v0 (uMap τ.toRingHom hv x) := by
  have h := Continuous.ext_on (ArtinGaloisProofs.WeightGaloisAction.dense_glob v.1)
    (f := fun x => (χ'.χ v x : Ql B.p)) (g := fun x => (χ.χ v0 (uMap τ.toRingHom hv x) : Ql B.p)) ?_ ?_ ?_
  · exact congrFun h x
  · simp only [chi_of χ' hm' v]; exact χ'.cμ.comp (cont_mk v)
  · have hc' : Continuous τ.toRingHom := hc
    have h2 := (cont_mk v0).comp (uMap_cont τ.toRingHom hc' hv)
    simp only [chi_of χ hm v0]
    exact χ.cμ.comp h2
  · rintro y ⟨c, hyc⟩
    have hs := Y.σW v v0 c (gL hg c) y (uMap τ.toRingHom hv y) hmv (gL_apply hg c) hyc
      ((congrArg τ hyc).trans (hτ c))
    have hr := hrel (QuotientGroup.mk (atv v y), 1)
    rw [hs] at hr
    simp only [map_one, Units.val_one, mul_one] at hr
    show (χ'.χ v y : Ql B.p) = χ.χ v0 (uMap τ.toRingHom hv y)
    rw [chi_of χ' hm' v, chi_of χ hm v0]
    exact hr
end chi

end ArtinGaloisProofs.ConjugateFormOrdinary
