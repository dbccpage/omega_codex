import Gln.ArtinConjecture.GaloisFields.Families.Approximation.VanishingIdeal
import Gln.ArtinConjecture.GaloisFields.Statements.Families.CommutativeAlgebraLemmas
import Gln.ArtinConjecture.GaloisFields.Statements.Families.PointOfForm
set_option autoImplicit false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_73r
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem main (hA : WeightRingProperties) (hK3 : FormPointUnique) (hL : BoundedSeqSimpleRootLift) (h62 : SimplePointLifting) (h71 : FormsAreSimplePoints) : FiniteOrderSimplePointStructure := by
  intro B D c H C hyp χ y hμ hO hOcc
  by_cases hs : C.Simple D.β y
  swap
  · exact ⟨fun h => absurd h hs, fun hg => absurd hg.2.1.1 hs⟩
  obtain ⟨g, hg, hgl⟩ := exists_points_seq_tendsto hA χ hμ y hO
  let sB : bS D c →+* convergentSubring (K := Ql B.p) NatHyperfilter₂ :=
    (RingHom.pi fun n => (g n).comp (Pi.evalRingHom (fun n => LevelWeightDiamondAlgebra D c n) n)).codRestrict (convergentSubring NatHyperfilter₂)
      fun x => ⟨_, hgl x⟩
  have hsB : ∀ x n, (sB x).1 n = g n (x n) := fun _ _ => rfl
  let 𝔯 := RingHom.ker (limitRingHom (K := Ql B.p) NatHyperfilter₂)
  let y2 : bT D c →+* 𝔯.ResidueField := (residueFieldLimitEquiv (K := Ql B.p) NatHyperfilter₂).symm.toRingHom.comp y
  have hy2 : ((residueFieldLimitEquiv (K := Ql B.p) NatHyperfilter₂ : _ ≃+* Ql B.p) : _ →+* Ql B.p).comp y2 = y := by
    ext t; simp [y2]
  have hkr : ∀ z, residueFieldLimitHom (K := Ql B.p) NatHyperfilter₂ (y2 z) = y z := fun z => by
    rw [← residueFieldLimitEquiv_apply]
    exact (residueFieldLimitEquiv NatHyperfilter₂).apply_symm_apply _
  have hcomp : y2.comp (levelwiseAlgebraMap D c) = (algebraMap (convergentSubring (K := Ql B.p) NatHyperfilter₂) 𝔯.ResidueField).comp sB := by
    ext x
    apply (residueFieldLimitEquiv (K := Ql B.p) NatHyperfilter₂).injective
    simp only [RingHom.comp_apply]
    rw [residueFieldLimitEquiv_apply, residueFieldLimitEquiv_apply, hkr, residueFieldLimitHom_algebraMap]
    exact (limitRingHom_eq NatHyperfilter₂ (sB x) (hgl x)).symm
  have hs2 : C.Simple D.β y2 := simple_of_equiv C (residueFieldLimitEquiv NatHyperfilter₂) y2 D.β (by rw [hy2]; exact hs)
  obtain ⟨A', iR, iA, iE, ρ, hρ, r, I, hI, θ, e, -, hθS, hθy, he, ha, hc⟩ :=
    h62 B D c H C hyp (convergentSubring (K := Ql B.p) NatHyperfilter₂) sB 𝔯 y2 hcomp hs2
  obtain ⟨rD, dD, f0, g0, q1, q2, q3, q4, q5, q6, q7, q8, q9, hlast⟩ := ha
  have hb := (hlast 0).2
  clear q1 q2 q3 q4 q5 q6 q7 q8 q9
  let ev : ℕ → convergentSubring (K := Ql B.p) NatHyperfilter₂ →+* Ql B.p := fun n =>
    (Pi.evalRingHom (fun _ : ℕ => Ql B.p) n).comp (convergentSubring NatHyperfilter₂).subtype
  have hlim : ∀ a, Tendsto (fun n => ev n a) NatHyperfilter₂ (𝓝 (residueFieldLimitHom NatHyperfilter₂ (algebraMap _ 𝔯.ResidueField a))) := fun a => by
    rw [residueFieldLimitHom_algebraMap]; exact limitRingHom_tendsto NatHyperfilter₂ a
  have hroot : ∀ P : (convergentSubring (K := Ql B.p) NatHyperfilter₂)[X], P.Monic → ∀ α : Ql B.p,
      (P.map ((residueFieldLimitHom NatHyperfilter₂).comp (algebraMap _ 𝔯.ResidueField))).IsRoot α →
      ¬ (derivative (P.map ((residueFieldLimitHom NatHyperfilter₂).comp (algebraMap _ 𝔯.ResidueField)))).IsRoot α →
      ∃ β : ℕ → Ql B.p, (∀ᶠ n in NatHyperfilter₂, (P.map (ev n)).IsRoot (β n)) ∧ Tendsto β NatHyperfilter₂ (𝓝 α) := by
    intro P hP α h1 h2
    obtain ⟨β, hβ1, hβ2, -⟩ := hL B.p P.natDegree (fun n => P.map (ev n)) _ α
      (fun n => ⟨hP.map _, hP.natDegree_map _⟩) (fun i => by simp only [coeff_map, RingHom.comp_apply]; exact hlim _) h1 h2
    exact ⟨β, hβ1, hβ2⟩
  obtain ⟨σ, hσ1, hσ2⟩ := etale_sections 𝔯 (residueFieldLimitHom NatHyperfilter₂) ev NatHyperfilter₂ hlim hroot A' ρ hρ
  have hval : (e.map fun p => residueFieldLimitHom (K := Ql B.p) NatHyperfilter₂ (ρ p.2) * y p.1).sum = 1 := by
    have h1 := congrArg ((residueFieldLimitHom (K := Ql B.p) NatHyperfilter₂).comp
      (Ideal.Quotient.lift I ρ fun _ ha => RingHom.mem_ker.mp (hI ha))) he
    rw [map_one, map_list_sum, List.map_map] at h1
    rw [← h1]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, RingHom.comp_apply, map_mul, Ideal.Quotient.lift_mk]
    rw [← hkr p.1, ← hθy]
    rfl
  have hsum : ∀ fs : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p, IsLim y fs →
      ∀ᶠ n in NatHyperfilter₂, (e.map fun p => σ n p.2 * fs n (p.1 n)).sum ≠ 0 := by
    intro fs hfs
    have ht : Tendsto (fun n => (e.map fun p => σ n p.2 * fs n (p.1 n)).sum) NatHyperfilter₂
        (𝓝 (e.map fun p => residueFieldLimitHom (K := Ql B.p) NatHyperfilter₂ (ρ p.2) * y p.1).sum) :=
      tendsto_list_sum (f := fun p n => σ n p.2 * fs n (p.1 n)) e fun p _ => (hσ2 p.2).mul (hfs p.1)
    rw [hval] at ht
    exact ht.eventually_ne one_ne_zero
  have hcompat : ∀ n (h : A' →+* Ql B.p) (fn : AbstractLevelHeckeAlgebra D c n →+* Ql B.p), h.comp (algebraMap _ A') = ev n →
      fn.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = g n →
      (fn.comp (prT D c n)).comp (levelwiseAlgebraMap D c) = h.comp ((algebraMap _ A').comp sB) := by
    intro n h fn hh hfn
    ext x
    have e1 : h (algebraMap _ A' (sB x)) = g n (x n) := by
      rw [← RingHom.comp_apply h, hh]; rfl
    simp only [RingHom.comp_apply]
    rw [e1, ← hfn]
    rfl
  refine ⟨fun _ f f' hf hf' hl hl' => ?_, fun hgood => ?_⟩
  · filter_upwards [hσ1, hg, hf, hf', hsum f hl, hsum f' hl'] with n hn hgn hfn hf'n hs1 hs2
    obtain ⟨h, hh1, hh2⟩ := hn
    obtain ⟨-, -, -, hgu⟩ := hgn
    have e1 := hgu _ hfn.1
    have e2 := hgu _ hf'n.1
    have k1 := hb (Ql B.p) ((f n).comp (prT D c n)) h (hcompat n h (f n) hh2 e1) (by rw [hh1]; exact hs1)
    have k2 := hb (Ql B.p) ((f' n).comp (prT D c n)) h (hcompat n h (f' n) hh2 e2) (by rw [hh1]; exact hs2)
    obtain ⟨ψ1, hψ1, hψθ1⟩ := k1.1.1 hfn.2
    obtain ⟨ψ2, hψ2, hψθ2⟩ := k2.1.1 hf'n.2
    have hψ : ψ1 = ψ2 := Ideal.Quotient.ringHom_ext (hψ1.trans hψ2.symm)
    have hcq : (f n).comp (prT D c n) = (f' n).comp (prT D c n) := by rw [← hψθ1, ← hψθ2, hψ]
    ext u
    have := RingHom.congr_fun hcq (sgT n u)
    simp only [RingHom.comp_apply, prT_sgT] at this
    exact this
  · have hu2 : C.IsUnobstructed₂ D.β y2 := unobstructed_of_comp_equiv C (residueFieldLimitEquiv NatHyperfilter₂) y2 D.β (by rw [hy2]; exact hgood.2.1)
    obtain ⟨hI0, hunob⟩ := hc hu2
    have hE : ∃ a ∈ PrimeSpectrum.vanishingIdeal C.EisensteinPointSet, y a ≠ 0 := by
      have := hgood.2.2; rw [inE_iff_vanishingIdeal] at this; push Not at this; exact this
    obtain ⟨a, haE, hya⟩ := hE
    have hθv : ∀ t a', Ideal.Quotient.mk I a' = θ t → residueFieldLimitHom (K := Ql B.p) NatHyperfilter₂ (ρ a') = y t := by
      intro t a' ht
      rw [← hkr t, ← hθy, RingHom.comp_apply, ← ht, Ideal.Quotient.lift_mk]
    obtain ⟨a0, ha0⟩ := Ideal.Quotient.mk_surjective (θ a)
    have hσa : ∀ᶠ n in NatHyperfilter₂, σ n a0 ≠ 0 := by
      have := hσ2 a0
      rw [hθv a a0 ha0] at this
      exact this.eventually_ne hya
    have hex : ∀ᶠ n in NatHyperfilter₂, ∃ fn : AbstractLevelHeckeAlgebra D c n →+* Ql B.p, 1 ≤ n ∧ χ.Lev n ∧
        EvS χ n (fn.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))) ∧
        C.Good (fn.comp (prT D c n)) ∧ ∀ t a', Ideal.Quotient.mk I a' = θ t → fn (t n) = σ n a' := by
      filter_upwards [hσ1, hg, hσa] with n hn hgn hna
      obtain ⟨h, hh1, hh2⟩ := hn
      obtain ⟨h1n, hlev, hev, -⟩ := hgn
      let ψ : A' ⧸ I →+* Ql B.p := Ideal.Quotient.lift I h fun b hbI => by
        rw [hI0] at hbI; rw [(Submodule.mem_bot _).1 hbI, map_zero]
      have hψ : ∀ b, ψ (Ideal.Quotient.mk I b) = h b := fun b => Ideal.Quotient.lift_mk _ _ _
      have hz : ∀ x : bS D c, (ψ.comp θ) (levelwiseAlgebraMap D c x) = g n (x n) := by
        intro x
        have k1 := RingHom.congr_fun hθS x
        have k2 := RingHom.congr_fun hh2 (sB x)
        simp only [RingHom.comp_apply] at k1 k2
        rw [RingHom.comp_apply, k1, hψ, k2]
        rfl
      obtain ⟨fn, hfn1, hfn2⟩ := point_of (ψ.comp θ) n (g n) hz
      refine ⟨fn, h1n, hlev, by rw [hfn2]; exact hev, ⟨inferInstance, ?_, ?_⟩, ?_⟩
      · rw [← hfn1]; exact hunob _ ψ
      · rw [inE_iff_vanishingIdeal, ← hfn1]
        push Not
        refine ⟨a, haE, ?_⟩
        rw [RingHom.comp_apply, ← ha0, hψ, hh1]
        exact hna
      · intro t a' ht
        have := RingHom.congr_fun hfn1 t
        rw [RingHom.comp_apply, RingHom.comp_apply, ← ht, hψ, hh1] at this
        exact this.symm
    have hne : ∀ n, Nonempty (AbstractLevelHeckeAlgebra D c n →+* Ql B.p) := fun n => ⟨(exists_heckeAlgebra_hom_extension n (g n)).choose⟩
    obtain ⟨f, hf⟩ := choose_ev hne _ hex
    have hlimf : IsLim y f := by
      intro t
      obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (θ t)
      have := hσ2 a'
      rw [hθv t a' ha'] at this
      refine this.congr' ?_
      filter_upwards [hf] with n hn
      exact (hn.2.2.2.2 t a' ha').symm
    have hform : ∀ᶠ n in NatHyperfilter₂, ∃ φ, IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ IsInv φ ∧ EvF n χ φ (f n) := by
      filter_upwards [hf] with n hn
      exact (h71 B D c H C hyp).2 n χ (f n) hn.1 hn.2.1 hμ hn.2.2.1 hn.2.2.2.1
    let Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ := fun n =>
      if h : ∃ φ, IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ IsInv φ ∧ EvF n χ φ (f n) then h.choose else fun _ => 0
    have hFs : ∀ᶠ n in NatHyperfilter₂, IsForm n χ (Fs n) ∧ ArtinGalois.Aut.Sph (Fs n) ∧ IsInv (Fs n) ∧ EvF n χ (Fs n) (f n) := by
      filter_upwards [hform] with n hn
      simp only [Fs, dif_pos hn]
      exact hn.choose_spec
    refine ⟨Fs, ⟨f, hFs.mono fun n hn => ⟨hn.1, hn.2.2.2⟩, hlimf⟩, ?_⟩
    filter_upwards [hFs, hf] with n hn hfn
    refine ⟨hn.2.1, hn.2.2.1, fun f' hf' => ?_⟩
    have : f' = f n := hK3 B D c n χ (Fs n) f' (f n) hn.1 hn.2.1 hf' hn.2.2.2
    rw [this]
    exact hfn.2.2.2.1

end ArtinGaloisProofs.f7_73r
