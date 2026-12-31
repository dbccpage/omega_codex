import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.LimitTrace
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.SphericalForms
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.Lift
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.Descent
import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.FieldExtension
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGalois.Fam.F8t_gen ArtinGaloisProofs.HeckeOperatorTraces
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

theorem ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.pTr_holds : ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.PTr := by
  unfold ArtinGalois.Fam.TwistedEulerPolynomialsAnalytic.PTr
  intro _ hUp _hO _hS _hDn hF B D c H C φ0 𝓕 hC0 _hC9 h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hnull, -⟩ := (hF B D c H C 𝓕.can hC0).2 φ0 𝓕
  have hBc := ArtinGalois.Fam.F8t_gen.unobstructedFieldExtensionCharZero_holds
  have hTr := ArtinGalois.Fam.F8t_gen.traceAtFieldPoint_holds
  have hLift := ArtinGalois.Fam.F8t_gen.p_Lift_holds
  have hDesc := ArtinGalois.Fam.F8t_gen.p_Desc_holds
  have hH := ArtinGalois.Fam.F8t_cl.pHens_holds
  have h62 := hUp.f62
  have hgood : C.Good 𝓕.toCmp.gen := 𝓕.good
  let gA : 𝓕.A →+* (⊥ : Ideal 𝓕.TT).ResidueField := (algebraMap 𝓕.TT _).comp (algebraMap 𝓕.A 𝓕.TT)
  have hgA : Function.Injective gA := (IsFractionRing.injective 𝓕.TT _).comp (ArtinGaloisProofs.F8t_gen.algebraMap_heckeRing_injective 𝓕)
  let ιA : FractionRing 𝓕.A →+* (⊥ : Ideal 𝓕.TT).ResidueField := IsFractionRing.lift hgA
  have := hgood.1
  have : CharZero (⊥ : Ideal 𝓕.TT).ResidueField := (RingHom.charZero_iff ιA.injective).1 inferInstance
  have hgen : C.IsUnobstructed₂ D.β ((algebraMap 𝓕.TT (⊥ : Ideal 𝓕.TT).ResidueField).comp 𝓕.πT) := by
    have h1 := (hBc B D c H C (FractionRing 𝓕.A) _ ιA 𝓕.toCmp.gen D.β).1.2 hgood.2.1
    have e : ιA.comp 𝓕.toCmp.gen = (algebraMap 𝓕.TT _).comp 𝓕.πT := by
      refine RingHom.ext fun t => ?_
      show ιA (algebraMap 𝓕.A (FractionRing 𝓕.A) (𝓕.π t)) = _
      rw [IsFractionRing.lift_algebraMap]
      rfl
    rw [e] at h1
    exact h1
  let lT : (∀ n, LevelWeightDiamondAlgebra D c n) →+* 𝓕.TT := show (∀ n, LevelWeightDiamondAlgebra D c n) →+* 𝓕.TT from 𝓕.πT.comp (levelwiseAlgebraMap D c)
  have rd : ∀ (L : Type) [Field L] (Y : 𝓕.TT →+* L),
      matrixFamilyImage (Y.comp lT) (rankAtPoint (Y.comp 𝓕.πT) fun n => C.rk n D.β) (rankAtPoint (Y.comp 𝓕.πT) fun n => C.rk n D.β)
        (fun n => C.opH n h D.β) = C.hY (Y.comp 𝓕.πT) h D.β :=
    fun L _ Y => opH_read_at_point_eq_hY C (Y.comp 𝓕.πT) (Y.comp lT) (fun s => rfl) h D.β
  have hcb : ∀ (L : Type) [Field L] (Y : 𝓕.TT →+* L),
      ChainAt C D.β (Y.comp 𝓕.πT) (matrixFamilyImage (Y.comp lT) _ _ (fun n => C.opH n h D.β)) ∧
      ∀ x ∈ C.Bc (Y.comp 𝓕.πT) D.β, matrixFamilyImage (Y.comp lT) _ _ (fun n => C.opH n h D.β) *ᵥ x ∈ C.Bc (Y.comp 𝓕.πT) D.β := by
    intro L _ Y
    rw [rd L Y]
    exact ⟨chain_any C _ (fun n i => C.opH n h i) (fun n => C.opHc n h) D.β,
      bd_any C _ (fun n i => C.opH n h i) (fun n => C.opHc n h) D.β⟩
  obtain ⟨u, v, hv, hpts⟩ := core_tr hBc hTr hLift hDesc C hC0 h62 D.β rfl 𝓕.TT (𝓕.πT.comp (levelwiseAlgebraMap D c)) 𝓕.πT rfl
    (ArtinGaloisProofs.F8t_gen.πT_null 𝓕 hnull) lT (fun n => C.opH n h D.β) hgen
    (fun L _ ι => (hcb L (ι.comp (algebraMap 𝓕.TT _))).1) (fun L _ ι => (hcb L (ι.comp (algebraMap 𝓕.TT _))).2)
    (Ql B.p) {Y | ∃ χ, 𝓕.Cl χ Y} (by
      rintro Y ⟨χ, hc⟩
      exact ⟨hc.1.2.1, (hcb _ Y).1, (hcb _ Y).2⟩)
  refine ⟨u, v, hv, ?_⟩
  intro χ x Fs hAp f hfF hlim
  have hc := hAp.1
  have hocc : ∀ᶠ n in NatHyperfilter₂, C.OccursInDegree D.β ((f n).comp (prT D c n)) := by
    filter_upwards [hfF] with n hn
    exact (hC0.form n χ (Fs n) (f n) _ hc.2.1 hn.1 (ArtinGaloisProofs.F8t_cl.sph_of_form hn.1) hn.2 rfl).2.1
  obtain ⟨hh, q, hpos, hd0, ⟨a, hta, haq⟩, hev, hz⟩ := lim_part h62 hBc hTr hLift hH C hC0 h (x.comp 𝓕.πT)
    hc.1.2.1 (fun t ht => by rw [RingHom.comp_apply, ArtinGaloisProofs.F8t_gen.πT_null 𝓕 hnull t ht, map_zero]) f hlim hocc
  obtain ⟨s, t, hs, hst, hw⟩ := hpts x ⟨χ, hc⟩
  have key : x t * (hh : Ql B.p) = a.trace * x s := hw hh a hd0.symm (by rw [rd]; exact hta)
  have hhne : (hh : Ql B.p) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
  refine ⟨hev.mono fun n hn => by rw [hn]; exact hpos.ne', s, t, hs, hst, fun z hz' => ?_⟩
  have h2 : Tendsto (fun n => z n / (C.hdim ((f n).comp (prT D c n)) D.β : Ql B.p)) NatHyperfilter₂ (𝓝 (q / hh)) :=
    ((hz z hz').div_const (hh : Ql B.p)).congr' (hev.mono fun n hn => by show _ = z n / _; rw [hn])
  have eq : q / (hh : Ql B.p) = x t / x s := by
    rw [div_eq_div_iff hhne hs, ← haq, key]
  rw [← eq]
  exact h2
