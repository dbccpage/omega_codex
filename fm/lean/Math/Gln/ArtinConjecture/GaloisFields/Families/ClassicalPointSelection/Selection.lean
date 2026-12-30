import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.IntegralExtension
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.FiniteOrderCharacter
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FiniteOrderPointSelection
open ArtinGalois.Fam ArtinSoluble ArtinSoluble.Iwasawa
open DworkFamily.St (Fld Qb Zb Ql)

set_option maxHeartbeats 800000

variable {B : ArtinGalois.Fam.Base}

theorem fin_TT [CanP] (hU : Up) (hF : FamilyThroughAnchorTheorems) {D : Datum B} {c : Coef B} {𝔊 : Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT := by
  obtain ⟨H, C, rfl, h0, -⟩ := hU.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  exact ((hF B D c H C 𝓕.can h0).2 φ0 𝓕).2.2.2.2.2.1

theorem surjective_sm_of_diag {D D' : Datum B} (L : DatumLiesOver D D') (c : Coef B) {f : ℕ} [NeZero f] {m : ℕ}
    (e' : WeightDiamondIwasawaAlgebra D' c ≃ₐ[c.O] ArtinGalois.FA.B0 c.O m f) (e : WeightDiamondIwasawaAlgebra D c ≃ₐ[c.O] MvPowerSeries (Fin m) c.O)
    (h : ∀ s, e (L.sm c s) = ArtinGalois.FA.diag c.O m f (e' s)) : Function.Surjective (L.sm c) := by
  intro t
  obtain ⟨z, hz⟩ := diag_surj c.O m f (e t)
  refine ⟨e'.symm z, e.injective ?_⟩
  rw [h, AlgEquiv.apply_symm_apply, hz]

def piW {D D' : Datum B} (L : DatumLiesOver D D') (c : Coef B) : WeightDiamondIwasawaAlgebra D' c →+* WeightIwasawaAlgebra D c :=
  (push c.O ((ContinuousMonoidHom.fst (WeightGroup D) (Dg D)).comp ⟨L.ν, L.cont⟩)).toRingHom

theorem sm_eq_push {D D' : Datum B} (L : DatumLiesOver D D') (c : Coef B) (x : WeightDiamondIwasawaAlgebra D' c) :
    L.sm c x = push c.O ⟨L.ν, L.cont⟩ x := iwasawaAlgebraMap_push _ _ x

theorem piW_eq_push {D D' : Datum B} (L : DatumLiesOver D D') (c : Coef B) (x : WeightDiamondIwasawaAlgebra D' c) :
    piW L c x = push c.O (ContinuousMonoidHom.fst (WeightGroup D) (Dg D)) (L.sm c x) := by
  rw [sm_eq_push, push_push]
  rfl

theorem piW_of {D D' : Datum B} (L : DatumLiesOver D D') (c : Coef B) (g : WeightGroup D' × Dg D') :
    piW L c (of c.O g) = of c.O (L.ν g).1 := by
  unfold piW
  exact push_of _ _

theorem piW_algebraMap {D D' : Datum B} (L : DatumLiesOver D D') (c : Coef B) (o : c.O) :
    piW L c (algebraMap c.O _ o) = algebraMap c.O _ o := by
  unfold piW
  exact AlgHom.commutes _ o

theorem nu_fst {D D' : Datum B} (L : DatumLiesOver D D') (g : WeightGroup D' × Dg D') : (L.ν g).1 = (L.ν (g.1, 1)).1 := by
  have h1 : g = (g.1, 1) * (1, Multiplicative.ofAdd (Multiplicative.toAdd g.2)) := by
    ext <;> simp
  have h2 := L.νD (Multiplicative.toAdd g.2)
  conv_lhs => rw [h1, map_mul, Prod.fst_mul, h2]
  simp


theorem char_from (hS : WeightRingProperties) {D D' : Datum B} (L : DatumLiesOver D D') (c : Coef B) (ε : WeightIwasawaAlgebra D c →+* Ql B.p) (N : ℕ)
    (hεO : ∀ o : c.O, ε (algebraMap c.O _ o) = o) (hpow : ∀ w : WeightGroup D, ε (of c.O w) ^ (B.p ^ N) = 1)
    (U0 : OpenSubgroup (WeightGroup D)) (hU0 : ∀ x : WeightIwasawaAlgebra D c, proj U0 x = 0 → ε x = 0)
    {T : Type} [CommRing T] [Algebra (WeightDiamondIwasawaAlgebra D' c) T] (x : T →+* Ql B.p)
    (hxk : ∀ s, x (algebraMap (WeightDiamondIwasawaAlgebra D' c) T s) = ε (piW L c s)) :
    ∃ χ : Arith D', IsOfFinOrder χ.μ ∧ χ.δ = 1 ∧ EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) T)) := by
  let κ : WeightDiamondIwasawaAlgebra D' c →+* Ql B.p := ε.comp (piW L c)
  let μ' : WeightGroup D' →* (Ql B.p)ˣ :=
    (κ.toMonoidHom.comp ((of c.O).comp (MonoidHom.inl (WeightGroup D') (Dg D')))).toHomUnits
  have hκof : ∀ g : WeightGroup D' × Dg D', κ (of c.O g) = ε (of c.O (L.ν (g.1, 1)).1) := fun g => by
    show ε (piW L c (of c.O g)) = _
    rw [piW_of, nu_fst]
  have hfin : IsOfFinOrder μ' := isOfFinOrder_iff_pow_eq_one.2 ⟨B.p ^ N, pow_pos B.fp.out.pos _,
    MonoidHom.ext fun g => Units.ext (by
      show (κ (of c.O (g, 1))) ^ (B.p ^ N) = 1
      rw [hκof]
      exact hpow _)⟩
  obtain ⟨χ, hμ, hδ, -⟩ := (hS B D' c).2.2.2.1 μ' 1 hfin IsOfFinOrder.one
  obtain ⟨V, hV⟩ := exists_level ((ContinuousMonoidHom.fst (WeightGroup D) (Dg D)).comp ⟨L.ν, L.cont⟩) U0
  refine ⟨χ, hμ ▸ hfin, hδ, fun o => ?_, fun g => ?_, fun k => ⟨V, fun z hz => ?_⟩⟩
  · rw [RingHom.comp_apply, hxk, piW_algebraMap]
    exact hεO o
  · rw [RingHom.comp_apply, hxk, hμ, hδ]
    have h1 : ε (piW L c (gl g)) = κ (of c.O g) := rfl
    have h2 : ((μ' g.1 : (Ql B.p)ˣ) : Ql B.p) = κ (of c.O (g.1, 1)) := rfl
    rw [h1, h2, MonoidHom.one_apply, Units.val_one, mul_one, hκof, hκof]
  · rw [RingHom.comp_apply, hxk]
    have hz0 : ε (piW L c z) = 0 :=
      hU0 _ (by
        show proj U0 (push c.O ((ContinuousMonoidHom.fst (WeightGroup D) (Dg D)).comp ⟨L.ν, L.cont⟩) z) = 0
        rw [proj_push _ V U0 hV, hz, map_zero])
    rw [hz0, norm_zero]
    positivity

theorem main [CanP] (hU : Up) (hO : CoefficientRingProperties) (hS : WeightRingProperties) (hD : FinOrderCharsZariskiDense) (hF : FamilyThroughAnchorTheorems)
    {D D' : Datum B} {c : Coef B} {A : F0 D} {A' : F0 D'} {f : ℕ} (Y : Cyc A A' f)
    {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕0 : FamilyThroughAnchor 𝔊 φ0} (a : Axis A 𝓕0) {𝔊' : Loci D' c}
    {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (𝓕' : FamilyThroughAnchor 𝔊' φ0') (t0 : 𝓕'.TT →+* 𝓕0.TT) (hbc : IsFamilyBaseChangeMap 𝓕' 𝓕0 Y.L t0)
    (hsurj : Function.Surjective (Y.L.sm c)) (Q : Ideal 𝓕'.TT) [Q.IsPrime]
    (hQd : Q.comap (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) = Y.diag c) (hQP : Q ≤ a.PP.comap t0) (e : 𝓕'.TT)
    (he : e ∉ a.PP.comap t0) :
    ∃ (χ : Arith D') (x : 𝓕'.TT →+* Ql B.p), IsOfFinOrder χ.μ ∧ χ.δ = 1 ∧
      EvSr χ (x.comp (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT)) ∧ Q ≤ RingHom.ker x ∧ x e ≠ 0 := by
  haveI := fin_TT hU hF 𝓕'
  have hN : IsIntegrallyClosed (WeightDiamondIwasawaAlgebra D' c ⧸ Y.diag c) := by
    obtain ⟨_, _⟩ := ArtinGaloisProofs.f6_65.sr_normal (D := D) c
    exact IsIntegrallyClosed.of_equiv (RingHom.quotientKerEquivOfSurjective hsurj).symm
  have hWd : IsDomain (WeightIwasawaAlgebra D c) := (ArtinGaloisProofs.f6_65.weightAlgebra_isDomain_isIntegrallyClosed (D := D) c).1
  let q : Ideal (WeightDiamondIwasawaAlgebra D' c) := RingHom.ker (piW Y.L c)
  haveI : q.IsPrime := RingHom.ker_isPrime _
  have hdq : Y.diag c ≤ q := fun s hs => by
    show piW Y.L c s = 0
    rw [piW_eq_push, RingHom.mem_ker.1 hs, map_zero]
  have hrad : a.PP.comap t0 = (Ideal.comap (a.α.comp t0) (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)})).radical := by
    unfold Axis.PP
    rw [Ideal.comap_comap, Ideal.comap_radical]
  rw [hrad, Ideal.radical_eq_sInf, Ideal.mem_sInf] at he
  push_neg at he
  obtain ⟨P, ⟨hIP, hP⟩, heP⟩ := he
  have hPP : a.PP.comap t0 ≤ P := by
    rw [hrad]
    exact (Ideal.IsPrime.radical_le_iff hP).2 hIP
  have hqP : q ≤ P.comap (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) := fun s hs => by
    apply hPP
    show a.α (t0 (algebraMap _ _ s)) ∈ (Ideal.span {(B.p : A.AxisIwasawaAlgebra c)}).radical
    rw [hbc.1.1 s, a.αS, iwasawaAlgebraMap_push]
    have : push c.O ⟨a.j.comp (MonoidHom.fst (WeightGroup D) (Dg D)), a.hj.1.comp continuous_fst⟩ (Y.L.sm c s) =
        push c.O ⟨a.j, a.hj.1⟩ (piW Y.L c s) := by
      rw [piW_eq_push, push_push]
      rfl
    rw [this, RingHom.mem_ker.1 hs, map_zero]
    exact Ideal.zero_mem _
  obtain ⟨Q1, hQ1, hQQ1, hQ1P, hQ1q⟩ := go_down (Y.diag c) Q hQd q hdq P (hQP.trans hPP) hqP
  have heQ1 : e ∉ Q1 := fun h => heP (hQ1P h)
  haveI : Q1.IsPrime := hQ1
  obtain ⟨b, hb, hkill⟩ := pick_const (S := WeightDiamondIwasawaAlgebra D' c) Q1 heQ1
  rw [hQ1q] at hb
  obtain ⟨ε, N, hεO, hεb, hpow, U0, hU0⟩ :=
    char_W hO hS hD (D := D) (c := c) (h := piW Y.L c b) (fun h0 => hb (RingHom.mem_ker.2 h0))
  let κ : WeightDiamondIwasawaAlgebra D' c →+* Ql B.p := ε.comp (piW Y.L c)
  haveI : Algebra.IsIntegral (WeightDiamondIwasawaAlgebra D' c) (𝓕'.TT ⧸ Q1) := ⟨fun z => by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact (Algebra.IsIntegral.isIntegral (R := WeightDiamondIwasawaAlgebra D' c) z).map (Ideal.Quotient.mkₐ (WeightDiamondIwasawaAlgebra D' c) Q1)⟩
  have hker : RingHom.ker (algebraMap (WeightDiamondIwasawaAlgebra D' c) (𝓕'.TT ⧸ Q1)) ≤ RingHom.ker κ := fun s hs => by
    have h1 : algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT s ∈ Q1 := Ideal.Quotient.eq_zero_iff_mem.1 hs
    have hsq : s ∈ q := by rw [← hQ1q]; exact h1
    show ε (piW Y.L c s) = 0
    rw [RingHom.mem_ker.1 hsq, map_zero]
  obtain ⟨y, hy⟩ := ArtinGaloisProofs.F9_germ.extend (T := WeightDiamondIwasawaAlgebra D' c) (R := 𝓕'.TT ⧸ Q1) (L := Ql B.p) κ hker
  let x : 𝓕'.TT →+* Ql B.p := y.comp (Ideal.Quotient.mk Q1)
  have hxk : ∀ s, x (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT s) = ε (piW Y.L c s) := fun s => by
    show x _ = κ s
    rw [← hy]
    rfl
  have hxQ1 : Q1 ≤ RingHom.ker x := fun t ht => by
    show y (Ideal.Quotient.mk Q1 t) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ht, map_zero]
  obtain ⟨χ, hμ, hδ, hev⟩ := char_from hS Y.L c ε N hεO hpow U0 hU0 x hxk
  refine ⟨χ, x, hμ, hδ, hev, hQQ1.trans hxQ1, fun h0 => hεb ?_⟩
  have h1 := hkill x hxQ1 h0
  rw [hxk] at h1
  exact h1

end ArtinGaloisProofs.FiniteOrderPointSelection
