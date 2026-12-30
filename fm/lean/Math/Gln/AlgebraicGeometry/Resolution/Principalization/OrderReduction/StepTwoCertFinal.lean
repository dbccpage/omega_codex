import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupProperties
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.MaximalContact.AdmissibleHypersurface
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.MaximalContact.TuningBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.CertOpenLocal
import Gln.AlgebraicGeometry.Resolution.Principalization.CertificateBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.StageData
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.StageGood
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.CallBookkeeping
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBoundarySeparation
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCoverTriple
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStepTwo
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StarStepFacts
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StepTwoCertificates
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.TrackedHypersurface
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

private theorem orderCert_congr {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N') (hZ : Z = Z')
    (h : OrderCert W p N μ Mem Z) : OrderCert W p' N' μ Mem Z' := by
  subst hp
  subst hN
  subst hZ
  exact h

private theorem princCert_mult_congr {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m m' : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : m = m') (h : PrincCert W p I m Mem Z) :
    PrincCert W p I m' Mem Z := by
  subst hm
  exact h

private theorem mem_memberLocus_of_boundary_mem {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupData p I m E) (i : ℕ) (J : (s.obj i).IdealSheafData)
    (hJ : J ∈ s.boundary i) (x : ↥(s.obj i))
    (hx : x ∈ (J.support : Set ↥(s.obj i))) : x ∈ (s.stage i).memberLocus := by
  refine (StageData.mem_memberLocus_iff (s.stage i) x).2 ⟨J, ?_, hx⟩
  rw [MarkedBlowupData.stage_boundary]
  exact hJ

private theorem get_zero_of_eq_cons {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (h0 : 0 < l.length) : l.get ⟨0, h0⟩ = a := by
  subst hl
  rfl

private theorem get_mem_tail {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (idx : Fin l.length) (hidx : (idx : ℕ) ≠ 0) : l.get idx ∈ L := by
  subst hl
  obtain ⟨n, hn⟩ := idx
  cases n with
  | zero => exact absurd rfl hidx
  | succ m =>
      have hm : m < L.length := by simpa using hn
      show L.get ⟨m, hm⟩ ∈ L
      simp

private theorem ctrlIdeal_eq_of_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSeq p I m E) (I' : X.IdealSheafData) (m' : ℕ)
    (hI : I' = I) (hm : m' = m) (i : ℕ) (hi : i ≤ s.length) :
    (BlowupData.ofSeq s.toBlowupSeq).ctrlIdeal I' m' i = s.ideal i := by
  subst hI
  subst hm
  exact MarkedBlowupData.ofMarkedSeq_ctrlIdeal s i hi

private theorem isAdmissibleHypersurface_transfer_of_eq {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    (hfp : LocallyOfFiniteType p) (hfp' : LocallyOfFiniteType p')
    {A A' H H' : X.IdealSheafData} {μ μ' : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H') (hμ : μ = μ')
    (hyp : @IsAdmissibleHypersurface k _ X p hfp A μ H) :
    @IsAdmissibleHypersurface k _ X p' hfp' A' μ' H' := by
  subst hp
  subst hA
  subst hH
  subst hμ
  exact hyp

private theorem tuned_of_mult_eq_one {k : Type u} [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (hfp : LocallyOfFiniteType p)
    (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    @Hironaka.tuned k _ _ X p hfp I m = I := by
  subst hm
  exact Hironaka.tuned_one k p I

private theorem support_subset_transport (hstar : StarFacts.{u}) (S : MarkedTriple.{u})
    (hv : S.Valid) [LocallyOfFiniteType S.structMap]
    (hord : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞)) (hm1 : S.mult = 1)
    (H : S.scheme.IdealSheafData)
    (hH : IsAdmissibleHypersurface S.base S.structMap S.ideal S.mult H)
    (u : MarkedBlowupData S.structMap S.ideal S.mult S.boundary) (t : ℕ) (ht : t ≤ u.length)
    (hfti : LocallyOfFiniteType (u.proj t ≫ S.structMap))
    (hsmt : Smooth (u.proj t ≫ S.structMap))
    (hczs : CharZero S.base) :
    ((u.ideal t).support : Set ↥(u.obj t))
      ⊆ ((u.toBlowupData.transport t H).support : Set ↥(u.obj t)) := by
  have := hfti
  have := hsmt
  have := hczs
  have hadm := isAdmissibleHypersurface_trackedIdeal hstar S hv hord H hH u t ht
  have hsub := hadm.coSupport_subset_support (le_of_eq hm1.symm)
  rw [MaxContactStepTwo.trackedIdeal_eq_transport u H t] at hsub
  intro x hx
  apply hsub
  rw [Hironaka.mem_coSupport_iff]
  have hcoe : ((S.mult : ℕ) : ℕ∞) = 1 := by simp [hm1]
  rw [hcoe]
  exact (Hironaka.one_le_orderAt_iff_mem_support (u.ideal t) x).2 hx

private theorem orderCert_of_shape {k : Type u} [Field k] {W : Scheme.{u}}
    (hin : OpenImmersionInputs k) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (Mem : Set ↥W) (Z : W.IdealSheafData) (Dv : W.IdealSheafData)
    (hDsm : IsSmoothDivisor p Dv)
    (hNH : (↑N.support : Set ↥W) ⊆ (↑Dv.support : Set ↥W))
    (hZH : (↑Z.support : Set ↥W) ⊆ (↑Dv.support : Set ↥W))
    (hcase : IsOpen (⇑Dv.subschemeι ⁻¹' (↑Z.support : Set ↥W)) ∨
      ∃ J : Dv.subscheme.IdealSheafData, NonzeroOnComponents J ∧
        (∀ x : ↥Dv.subscheme, Dv.subschemeι x ∉ Mem →
          ∃ V : Dv.subscheme.Opens, x ∈ V ∧
            J.comap V.ι = (N.comap Dv.subschemeι).comap V.ι) ∧
        PrincCert Dv.subscheme (Dv.subschemeι ≫ p) J 1 (⇑Dv.subschemeι ⁻¹' Mem)
          (Z.comap Dv.subschemeι)) :
    OrderCert W p N 1 Mem Z := by
  have hoi : IsOpenImmersion (comapSubscheme (⊤ : W.Opens).ι Dv) :=
    hin.isOpenImmersion_comapSubscheme _ _
  have hkey : ∀ x : ↥(Dv.comap (⊤ : W.Opens).ι).subscheme,
      (⊤ : W.Opens).ι ((Dv.comap (⊤ : W.Opens).ι).subschemeι x)
        = Dv.subschemeι ((comapSubscheme (⊤ : W.Opens).ι Dv) x) := by
    intro x
    have hc := comapSubscheme_comp (⊤ : W.Opens).ι Dv
    have h2 := congrArg
      (fun f : (Dv.comap (⊤ : W.Opens).ι).subscheme ⟶ W => f.base x) hc
    simpa using h2.symm
  have hNH' : ∀ y, y ∈ (N.comap (⊤ : W.Opens).ι).support →
      y ∈ (Dv.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [Hironaka.mem_comap_support_iff_base_mem_support] at hy ⊢
    exact hNH hy
  have hZH' : ∀ y, y ∈ (Z.comap (⊤ : W.Opens).ι).support →
      y ∈ (Dv.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [Hironaka.mem_comap_support_iff_base_mem_support] at hy ⊢
    exact hZH hy
  rcases hcase with hop | ⟨J, hJnz, hLocalJacquetLanglandsExistence, hJcert⟩
  · refine OrderCert.descend (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => Dv.comap (⊤ : W.Opens).ι)
      (fun _ _ => hin.comap_isSmoothDivisor _ p Dv hDsm)
      (fun _ _ => hNH') (fun _ _ => hZH')
      (fun _ _ => none) ?_ ?_ ?_ ?_
    · intro _ _ _
      have key : IsOpen (⇑(comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹'
          (⇑Dv.subschemeι ⁻¹' (↑Z.support : Set ↥W))) :=
        ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ
          (⟨_, hop⟩ : Dv.subscheme.Opens)).isOpen
      convert key using 1
      ext x
      simp only [Set.mem_preimage]
      rw [← hkey x]
      exact Hironaka.mem_comap_support_iff_base_mem_support (⊤ : W.Opens).ι Z _
    · intro _ _ _ hJz; exact absurd hJz (by simp)
    · intro _ _ _ hJz; exact absurd hJz (by simp)
    · intro _ _ _ hJz; exact absurd hJz (by simp)
  · refine OrderCert.descend (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => Dv.comap (⊤ : W.Opens).ι)
      (fun _ _ => hin.comap_isSmoothDivisor _ p Dv hDsm)
      (fun _ _ => hNH') (fun _ _ => hZH')
      (fun _ _ => some (J.comap (comapSubscheme (⊤ : W.Opens).ι Dv))) ?_ ?_ ?_ ?_
    · intro _ _ hcon; exact absurd hcon (by simp)
    · intro _ _ Jz hJz
      obtain rfl : Jz = J.comap (comapSubscheme (⊤ : W.Opens).ι Dv) := by simpa using hJz.symm
      exact hin.comap_nonzeroOnComponents _ J hJnz
    · intro _ _ Jz hJz x hx
      obtain rfl : Jz = J.comap (comapSubscheme (⊤ : W.Opens).ι Dv) := by simpa using hJz.symm
      have hx' : Dv.subschemeι ((comapSubscheme (⊤ : W.Opens).ι Dv) x) ∉ Mem := by
        intro hc
        apply hx
        have hkx := hkey x
        simpa [hkx] using hc
      obtain ⟨V, hV, hVeq⟩ := hLocalJacquetLanglandsExistence _ hx'
      refine ⟨(comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V, hV, ?_⟩
      have e1 : ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V).ι
            ≫ comapSubscheme (⊤ : W.Opens).ι Dv
          = Scheme.Hom.resLE (comapSubscheme (⊤ : W.Opens).ι Dv) V
              ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V) le_rfl ≫ V.ι :=
        (Scheme.Hom.resLE_comp_ι _ _).symm
      calc (J.comap (comapSubscheme (⊤ : W.Opens).ι Dv)).comap
              ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V).ι
          = J.comap (((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V).ι
              ≫ comapSubscheme (⊤ : W.Opens).ι Dv) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = J.comap (Scheme.Hom.resLE (comapSubscheme (⊤ : W.Opens).ι Dv) V
              ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V) le_rfl ≫ V.ι) := by rw [e1]
        _ = (J.comap V.ι).comap (Scheme.Hom.resLE (comapSubscheme (⊤ : W.Opens).ι Dv) V
              ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V) le_rfl) :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = ((N.comap Dv.subschemeι).comap V.ι).comap
              (Scheme.Hom.resLE (comapSubscheme (⊤ : W.Opens).ι Dv) V
                ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V) le_rfl) := by rw [hVeq]
        _ = (N.comap Dv.subschemeι).comap
              (Scheme.Hom.resLE (comapSubscheme (⊤ : W.Opens).ι Dv) V
                ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V) le_rfl ≫ V.ι) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = (N.comap Dv.subschemeι).comap
              (((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V).ι
                ≫ comapSubscheme (⊤ : W.Opens).ι Dv) := by rw [e1]
        _ = ((N.comap Dv.subschemeι).comap (comapSubscheme (⊤ : W.Opens).ι Dv)).comap
              ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V).ι :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = (N.comap (comapSubscheme (⊤ : W.Opens).ι Dv ≫ Dv.subschemeι)).comap
              ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (N.comap ((Dv.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι)).comap
              ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V).ι := by
              rw [comapSubscheme_comp]
        _ = ((N.comap (⊤ : W.Opens).ι).comap (Dv.comap (⊤ : W.Opens).ι).subschemeι).comap
              ((comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
    · intro _ _ Jz hJz
      obtain rfl : Jz = J.comap (comapSubscheme (⊤ : W.Opens).ι Dv) := by simpa using hJz.symm
      have hpc := PrincCert.comap_of_isOpenImmersion hin hJcert
        (comapSubscheme (⊤ : W.Opens).ι Dv)
      have e2 : comapSubscheme (⊤ : W.Opens).ι Dv ≫ (Dv.subschemeι ≫ p)
          = (Dv.comap (⊤ : W.Opens).ι).subschemeι ≫ ((⊤ : W.Opens).ι ≫ p) :=
        comapSubscheme_comp_assoc _ _ _
      have e3 : (⇑(comapSubscheme (⊤ : W.Opens).ι Dv) ⁻¹' (⇑Dv.subschemeι ⁻¹' Mem))
          = ⇑((Dv.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι) ⁻¹' Mem := by
        ext x
        simp only [Set.mem_preimage]
        rw [← hkey x]
        simp
      have e4 : (Z.comap Dv.subschemeι).comap (comapSubscheme (⊤ : W.Opens).ι Dv)
          = (Z.comap (⊤ : W.Opens).ι).comap (Dv.comap (⊤ : W.Opens).ι).subschemeι := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          comapSubscheme_comp]
      rw [e2, e3, e4] at hpc
      exact hpc

namespace MaxContactStepTwo

theorem stepTwoCallCert (hstar : StarFacts.{u})
    (hopen : ∀ (k : Type u) [Field k], OpenImmersionInputs k)
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → Principalization.{u})
    (B : Principalization.{u}) (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T) (hmult : T.mult = 1) :
    StepTwoCallCert hinv A P T h := by
  intro hft hmk i hi
  have hftI : LocallyOfFiniteType ((stepTwoLoopFull T h.valid hinv A).proj
      (stepTwoLoopFull T h.valid hinv A).length ≫
      (MaxContactStep.coverTriple T h.valid).structMap) := hft
  have hSV : (MaxContactStep.coverTriple T h.valid).Valid := valid_coverTriple hstar P T h
  have hSO : ∀ x : ↥(MaxContactStep.coverTriple T h.valid).scheme,
      orderAt (MaxContactStep.coverTriple T h.valid).ideal x
        ≤ (((MaxContactStep.coverTriple T h.valid).mult : ℕ) : ℕ∞) :=
    orderAt_coverTriple_ideal_le hstar P T h
  have hS1 : (MaxContactStep.coverTriple T h.valid).mult = 1 := by
    simp [MaxContactStep.coverTriple_mult, MaxContactStep.tuneMult, hmult, Hironaka.tuneExp_one]
  have hSm : 1 ≤ (MaxContactStep.coverTriple T h.valid).mult := le_of_eq hS1.symm
  have hcz : CharZero (MaxContactStep.coverTriple T h.valid).base := hSV.charZero
  have hsm0 : Smooth ((stepTwoLoopFull T h.valid hinv A).proj
      (stepTwoLoopFull T h.valid hinv A).length ≫
      (MaxContactStep.coverTriple T h.valid).structMap) :=
    smooth_proj_comp hstar (MaxContactStep.coverTriple T h.valid) hSV
      (stepTwoLoopFull T h.valid hinv A) (stepTwoLoopFull T h.valid hinv A).length le_rfl
  have hAdmCover := isAdmissibleHypersurface_coverContact hstar P T h
  have hAdmT := isAdmissibleHypersurface_trackedIdeal hstar
    (MaxContactStep.coverTriple T h.valid) hSV hSO (MaxContactStep.coverContact T h.valid)
    hAdmCover (stepTwoLoopFull T h.valid hinv A) (stepTwoLoopFull T h.valid hinv A).length le_rfl
  have heqT : MaxContactBody.trackedIdeal (stepTwoLoopFull T h.valid hinv A)
      (MaxContactStep.coverContact T h.valid) (stepTwoLoopFull T h.valid hinv A).length
      = MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid) :=
    (MaxContactBody.finalTracked_eq _ _).symm
  have hAdm0 : IsAdmissibleHypersurface (MaxContactStep.coverTriple T h.valid).base
      ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
        (MaxContactStep.coverTriple T h.valid).structMap)
      ((stepTwoLoopFull T h.valid hinv A).ideal (stepTwoLoopFull T h.valid hinv A).length)
      (MaxContactStep.coverTriple T h.valid).mult
      (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)) :=
    isAdmissibleHypersurface_transfer_of_eq
      ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
        (MaxContactStep.coverTriple T h.valid).structMap)
      ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
        (MaxContactStep.coverTriple T h.valid).structMap)
      hftI hftI rfl rfl heqT rfl hAdmT
  obtain ⟨_, hV2, hP2, _, _, _⟩ := stepTwo_eq_concat hstar hinv P hmono A B hspec T h
  have hV' : (stepTwoCallTriple T h.valid hinv A hft).Valid := hV2
  have hP' : P (stepTwoCallTriple T h.valid hinv A hft).dim := hP2
  have hftT : LocallyOfFiniteType (stepTwoCallTriple T h.valid hinv A hft).structMap := by
    rw [MaxContactStep.callTriple_structMap]; exact hft
  have hcz2 : CharZero (stepTwoCallTriple T h.valid hinv A hft).base := hV'.charZero
  have hOB : (stepTwoCallTriple T h.valid hinv A hft).OrderBounded :=
    CallStep.orderBounded_callTriple hstar (MaxContactStep.coverTriple T h.valid) hSV hSm hSO
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length hV'
  have hDB : (stepTwoCallTriple T h.valid hinv A hft).DBalanced hftT :=
    CallStep.dBalanced_callTriple hstar (MaxContactStep.coverTriple T h.valid) hSV hSm hSO
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length hV'
  have hbd : (stepTwoCallTriple T h.valid hinv A hft).boundary
      = MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid)
        :: List.drop (MaxContactStep.coverTriple T h.valid).boundary.length
            ((stepTwoLoopFull T h.valid hinv A).boundary
              (stepTwoLoopFull T h.valid hinv A).length) :=
    MaxContactStep.callTriple_boundary _ _ _ _ _
  have hjlen : 0 < (stepTwoCallTriple T h.valid hinv A hft).boundary.length := by
    rw [hbd]; simp
  obtain ⟨D, b, hDsm, hD0, hDc, hbtrue, hDsucc, _hDfin, hJsh⟩ :=
    (hspec 0).shape (stepTwoCallTriple T h.valid hinv A hft) hV' hP' hOB hDB hjlen
  have hmu : Hironaka.tuneExp (MaxContactStep.coverTriple T h.valid).mult
      = (stepTwoCallTriple T h.valid hinv A hft).mult :=
    (MaxContactStep.callTriple_mult _ _ _ _ _).symm
  have hpeq : ((stepTwoLoopFull T h.valid hinv A).proj
      (stepTwoLoopFull T h.valid hinv A).length ≫
      (MaxContactStep.coverTriple T h.valid).structMap)
      = (stepTwoCallTriple T h.valid hinv A hft).structMap :=
    (MaxContactStep.callTriple_structMap _ _ _ _ _).symm
  have htm : Hironaka.tuneExp (MaxContactStep.coverTriple T h.valid).mult = 1 := by
    rw [hS1]; exact Hironaka.tuneExp_one
  have hm22 : (stepTwoCallTriple T h.valid hinv A hft).mult = 1 := hmu.symm.trans htm
  have hIdeal : (stepTwoCallTriple T h.valid hinv A hft).ideal
      = CallStep.tunedTop (MaxContactStep.coverTriple T h.valid)
        (stepTwoLoopFull T h.valid hinv A) hft :=
    CallStep.ideal_callTriple _ _ hft _ _
  have hIdeal2 : CallStep.tunedTop (MaxContactStep.coverTriple T h.valid)
        (stepTwoLoopFull T h.valid hinv A) hft
      = Hironaka.tuned (MaxContactStep.coverTriple T h.valid).base
        ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
          (MaxContactStep.coverTriple T h.valid).structMap)
        ((stepTwoLoopFull T h.valid hinv A).ideal (stepTwoLoopFull T h.valid hinv A).length)
        (MaxContactStep.coverTriple T h.valid).mult :=
    CallStep.tunedTop_eq _ _ hft
  have hI22 : (stepTwoCallTriple T h.valid hinv A hft).ideal
      = (stepTwoLoopFull T h.valid hinv A).ideal (stepTwoLoopFull T h.valid hinv A).length :=
    (hIdeal.trans hIdeal2).trans
      (tuned_of_mult_eq_one
        ((stepTwoLoopFull T h.valid hinv A).proj
          (stepTwoLoopFull T h.valid hinv A).length ≫
          (MaxContactStep.coverTriple T h.valid).structMap)
        hftI
        ((stepTwoLoopFull T h.valid hinv A).ideal (stepTwoLoopFull T h.valid hinv A).length)
        (MaxContactStep.coverTriple T h.valid).mult hS1)
  have hOrd22 : ∀ x : ↥(stepTwoCallTriple T h.valid hinv A hft).scheme,
      orderAt (stepTwoCallTriple T h.valid hinv A hft).ideal x
        ≤ (((stepTwoCallTriple T h.valid hinv A hft).mult : ℕ) : ℕ∞) :=
    (MarkedTriple.orderBounded_iff _).1 hOB
  have hord : ∀ x : ↥((stepTwoLoopFull T h.valid hinv A).obj
      (stepTwoLoopFull T h.valid hinv A).length),
      orderAt ((stepTwoLoopFull T h.valid hinv A).ideal
        (stepTwoLoopFull T h.valid hinv A).length) x
        ≤ (((MaxContactStep.coverTriple T h.valid).mult : ℕ) : ℕ∞) :=
    CallStep.orderAt_ideal_top_le hstar (MaxContactStep.coverTriple T h.valid) hSV hSO
      (stepTwoLoopFull T h.valid hinv A)
  have key := isAdmissibleHypersurface_tuned hstar (MaxContactStep.coverTriple T h.valid).base
    ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
      (MaxContactStep.coverTriple T h.valid).structMap)
    ((stepTwoLoopFull T h.valid hinv A).ideal (stepTwoLoopFull T h.valid hinv A).length)
    (MaxContactStep.coverTriple T h.valid).mult hSm hord
    (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
      (MaxContactStep.coverContact T h.valid)) hAdm0
  have hAdm22 : IsAdmissibleHypersurface (stepTwoCallTriple T h.valid hinv A hft).base
      (stepTwoCallTriple T h.valid hinv A hft).structMap
      (stepTwoCallTriple T h.valid hinv A hft).ideal
      (stepTwoCallTriple T h.valid hinv A hft).mult
      (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)) :=
    isAdmissibleHypersurface_transfer_of_eq
      ((stepTwoLoopFull T h.valid hinv A).proj (stepTwoLoopFull T h.valid hinv A).length ≫
        (MaxContactStep.coverTriple T h.valid).structMap)
      (stepTwoCallTriple T h.valid hinv A hft).structMap hftI hftT hpeq
      (hIdeal.trans hIdeal2).symm rfl hmu key
  have hNoe : ∀ t, t ≤ (A 0 (stepTwoCallTriple T h.valid hinv A hft)).length →
      IsLocallyNoetherian ((BlowupData.ofSeq
        (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).obj t) := fun t ht =>
    isLocallyNoetherian_callSeq_obj hstar (MaxContactStep.coverTriple T h.valid) hSV
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length hV'
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)) t ht
  have hb0 : (stepTwoCallTriple T h.valid hinv A hft).boundary.get ⟨0, hjlen⟩
      = MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid) :=
    get_zero_of_eq_cons _ _ _ hbd hjlen
  have hi' : i ≤ (MarkedBlowupData.ofMarkedSeq
      (A 0 (stepTwoCallTriple T h.valid hinv A hft))).length := by
    rw [MarkedBlowupData.ofMarkedSeq_length]
    exact le_of_lt hi
  have hK0 : D 0 = (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
      (MaxContactStep.coverContact T h.valid)).comap
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)).isoZero.hom :=
    hD0.trans (congrArg (fun J => J.comap
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)).isoZero.hom) hb0)
  have hKstep : ∀ t < (A 0 (stepTwoCallTriple T h.valid hinv A hft)).length,
      D (t + 1) = strictTransform ((A 0 (stepTwoCallTriple T h.valid hinv A hft)).blowupMap t)
          ((A 0 (stepTwoCallTriple T h.valid hinv A hft)).center t) (D t)
        ∨ D (t + 1) = (D t).comap
          ((A 0 (stepTwoCallTriple T h.valid hinv A hft)).blowupMap t) := by
    intro t htlen
    by_cases hbc : b = true ∧ t = 0
    · obtain ⟨hbt, ht0⟩ := hbc
      subst ht0
      exact Or.inr (hbtrue hbt).2.2
    · exact Or.inl (hDsucc t htlen hbc)
  have hNsub : (↑((A 0 (stepTwoCallTriple T h.valid hinv A hft)).ideal i).support :
        Set ↥((A 0 (stepTwoCallTriple T h.valid hinv A hft)).obj i))
      ⊆ ↑(D i).support := by
    intro x hx
    have h1 := support_subset_transport hstar (stepTwoCallTriple T h.valid hinv A hft) hV'
      hOrd22 hm22
      (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)) hAdm22
      (MarkedBlowupData.ofMarkedSeq (A 0 (stepTwoCallTriple T h.valid hinv A hft))) i hi'
      (locallyOfFiniteType_proj_comp hstar (stepTwoCallTriple T h.valid hinv A hft) hV'
        (MarkedBlowupData.ofMarkedSeq (A 0 (stepTwoCallTriple T h.valid hinv A hft))) i hi')
      (smooth_proj_comp hstar (stepTwoCallTriple T h.valid hinv A hft) hV'
        (MarkedBlowupData.ofMarkedSeq (A 0 (stepTwoCallTriple T h.valid hinv A hft))) i hi')
      hcz2 hx
    exact BlowupData.support_transport_subset_support
      (MarkedBlowupData.ofMarkedSeq (A 0 (stepTwoCallTriple T h.valid hinv A hft))).toBlowupData
      hNoe
      (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)) D hK0 hKstep i hi' h1
  have hctrl : (BlowupData.ofSeq
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).ctrlIdeal
      ((stepTwoLoopFull T h.valid hinv A).ideal (stepTwoLoopFull T h.valid hinv A).length)
      (MaxContactStep.coverTriple T h.valid).mult i
      = (A 0 (stepTwoCallTriple T h.valid hinv A hft)).ideal i :=
    ctrlIdeal_eq_of_eq (A 0 (stepTwoCallTriple T h.valid hinv A hft))
      ((stepTwoLoopFull T h.valid hinv A).ideal (stepTwoLoopFull T h.valid hinv A).length)
      (MaxContactStep.coverTriple T h.valid).mult hI22.symm (hS1.trans hm22.symm) i (le_of_lt hi)
  have hctrlR : (remarkedSeq (MaxContactStep.coverTriple T h.valid)
        (stepTwoLoopFull T h.valid hinv A) hft
        [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid)]
        (MaxContactStep.coverTriple T h.valid).boundary.length
        (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).ctrlIdeal
      ((stepTwoLoopFull T h.valid hinv A).ideal (stepTwoLoopFull T h.valid hinv A).length)
      (MaxContactStep.coverTriple T h.valid).mult i
      = (A 0 (stepTwoCallTriple T h.valid hinv A hft)).ideal i := hctrl
  have hidR : (remarkedSeq (MaxContactStep.coverTriple T h.valid)
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).ideal i
      = (A 0 (stepTwoCallTriple T h.valid hinv A hft)).ideal i :=
    (MarkedBlowupData.ctrlIdeal_eq_ideal
      (remarkedSeq (MaxContactStep.coverTriple T h.valid)
        (stepTwoLoopFull T h.valid hinv A) hft
        [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid)]
        (MaxContactStep.coverTriple T h.valid).boundary.length
        (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk) i (le_of_lt hi)).symm.trans hctrlR
  have hid : ((remarkedSeq (MaxContactStep.coverTriple T h.valid)
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).stage i).ideal
      = (A 0 (stepTwoCallTriple T h.valid hinv A hft)).ideal i :=
    (MarkedBlowupData.stage_ideal
      (remarkedSeq (MaxContactStep.coverTriple T h.valid)
        (stepTwoLoopFull T h.valid hinv A) hft
        [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid)]
        (MaxContactStep.coverTriple T h.valid).boundary.length
        (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk) i).trans hidR
  have hceR : (remarkedSeq (MaxContactStep.coverTriple T h.valid)
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).center i
      = (A 0 (stepTwoCallTriple T h.valid hinv A hft)).center i :=
    BlowupData.ofSeq_center (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq i
  have hce : ((remarkedSeq (MaxContactStep.coverTriple T h.valid)
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).stage i).center
      = (A 0 (stepTwoCallTriple T h.valid hinv A hft)).center i :=
    (MarkedBlowupData.stage_center
      (remarkedSeq (MaxContactStep.coverTriple T h.valid)
        (stepTwoLoopFull T h.valid hinv A) hft
        [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid)]
        (MaxContactStep.coverTriple T h.valid).boundary.length
        (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk) i).trans hceR
  have hprojR : (remarkedSeq (MaxContactStep.coverTriple T h.valid)
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).proj i
      = (A 0 (stepTwoCallTriple T h.valid hinv A hft)).structMap i :=
    BlowupData.ofSeq_proj (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq i
  have hstm : ((remarkedSeq (MaxContactStep.coverTriple T h.valid)
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).stage i).structMap
      = MarkedBlowupSeq.stageMap (A 0 (stepTwoCallTriple T h.valid hinv A hft)) i :=
    ((MarkedBlowupData.stage_structMap
      (remarkedSeq (MaxContactStep.coverTriple T h.valid)
        (stepTwoLoopFull T h.valid hinv A) hft
        [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid)]
        (MaxContactStep.coverTriple T h.valid).boundary.length
        (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk) i).trans
      (congrArg (fun f => f ≫ ((stepTwoLoopFull T h.valid hinv A).proj
        (stepTwoLoopFull T h.valid hinv A).length ≫
        (MaxContactStep.coverTriple T h.valid).structMap)) hprojR)).trans
      ((congrArg (fun g => (A 0 (stepTwoCallTriple T h.valid hinv A hft)).structMap i ≫ g)
            hpeq).trans
        (MarkedBlowupSeq.stageMap_eq (A 0 (stepTwoCallTriple T h.valid hinv A hft)) i).symm)
  have hAb : (A 0 (stepTwoCallTriple T h.valid hinv A hft)).boundary i
      = (BlowupData.ofSeq (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).bdry
          (stepTwoCallTriple T h.valid hinv A hft).boundary i :=
    (MarkedBlowupData.ofMarkedSeq_bdry (A 0 (stepTwoCallTriple T h.valid hinv A hft)) i
      (le_of_lt hi)).symm
  have hAb2 : (BlowupData.ofSeq
        (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).bdry
        (stepTwoCallTriple T h.valid hinv A hft).boundary i
      = (BlowupData.ofSeq (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).bdry
          (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
            (MaxContactStep.coverContact T h.valid)
            :: List.drop (MaxContactStep.coverTriple T h.valid).boundary.length
              ((stepTwoLoopFull T h.valid hinv A).boundary
                (stepTwoLoopFull T h.valid hinv A).length)) i :=
    congrArg (fun E => (BlowupData.ofSeq
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).bdry E i) hbd
  have hAb3 : (BlowupData.ofSeq
        (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).bdry
        (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid)
          :: List.drop (MaxContactStep.coverTriple T h.valid).boundary.length
            ((stepTwoLoopFull T h.valid hinv A).boundary
              (stepTwoLoopFull T h.valid hinv A).length)) i
      = (BlowupData.ofSeq
          (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).transport i
          (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
            (MaxContactStep.coverContact T h.valid))
        :: (BlowupData.ofSeq (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).bdry
            (List.drop (MaxContactStep.coverTriple T h.valid).boundary.length
              ((stepTwoLoopFull T h.valid hinv A).boundary
                (stepTwoLoopFull T h.valid hinv A).length)) i :=
    BlowupData.bdry_cons _ _ _ i
  have hAb4 : (BlowupData.ofSeq
        (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).bdry
        (List.drop (MaxContactStep.coverTriple T h.valid).boundary.length
          ((stepTwoLoopFull T h.valid hinv A).boundary
            (stepTwoLoopFull T h.valid hinv A).length)) i
      = List.map ((BlowupData.ofSeq
            (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).transport i)
          (List.drop (MaxContactStep.coverTriple T h.valid).boundary.length
            ((stepTwoLoopFull T h.valid hinv A).boundary
              (stepTwoLoopFull T h.valid hinv A).length))
        ++ (BlowupData.ofSeq
            (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).bdry [] i :=
    BlowupData.bdry_eq_map_transport_append _ _ i
  have hAfull : (A 0 (stepTwoCallTriple T h.valid hinv A hft)).boundary i
      = (BlowupData.ofSeq
          (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).transport i
          (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
            (MaxContactStep.coverContact T h.valid))
        :: (List.map ((BlowupData.ofSeq
              (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).transport i)
            (List.drop (MaxContactStep.coverTriple T h.valid).boundary.length
              ((stepTwoLoopFull T h.valid hinv A).boundary
                (stepTwoLoopFull T h.valid hinv A).length))
          ++ (BlowupData.ofSeq
              (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).bdry [] i) :=
    (hAb.trans hAb2).trans (hAb3.trans (congrArg (fun l =>
      (BlowupData.ofSeq (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).transport i
        (MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid)) :: l) hAb4))
  have hRb : (remarkedSeq (MaxContactStep.coverTriple T h.valid)
      (stepTwoLoopFull T h.valid hinv A) hft
      [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
        (MaxContactStep.coverContact T h.valid)]
      (MaxContactStep.coverTriple T h.valid).boundary.length
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).boundary i
      = List.map ((BlowupData.ofSeq
            (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).transport i)
          ((stepTwoLoopFull T h.valid hinv A).boundary
            (stepTwoLoopFull T h.valid hinv A).length)
        ++ (BlowupData.ofSeq
            (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq).bdry [] i :=
    (MarkedBlowupData.bdry_eq_boundary
      (remarkedSeq (MaxContactStep.coverTriple T h.valid)
        (stepTwoLoopFull T h.valid hinv A) hft
        [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
          (MaxContactStep.coverContact T h.valid)]
        (MaxContactStep.coverTriple T h.valid).boundary.length
        (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk) i (le_of_lt hi)).symm.trans
      (BlowupData.bdry_eq_map_transport_append
        (BlowupData.ofSeq (A 0 (stepTwoCallTriple T h.valid hinv A hft)).toBlowupSeq)
        ((stepTwoLoopFull T h.valid hinv A).boundary
          (stepTwoLoopFull T h.valid hinv A).length) i)
  have hOther : MarkedBlowupSeq.otherBoundaryLocus
      (A 0 (stepTwoCallTriple T h.valid hinv A hft)) 0 i
      ⊆ ((remarkedSeq (MaxContactStep.coverTriple T h.valid)
          (stepTwoLoopFull T h.valid hinv A) hft
          [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
            (MaxContactStep.coverContact T h.valid)]
          (MaxContactStep.coverTriple T h.valid).boundary.length
          (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).stage i).memberLocus := by
    intro x hx
    obtain ⟨idx, hidx, hxs⟩ :=
      (MarkedBlowupSeq.mem_otherBoundaryLocus_iff
        (A 0 (stepTwoCallTriple T h.valid hinv A hft)) 0 i x).1 hx
    have hmem := get_mem_tail _ _ _ hAfull idx hidx
    have hmem2 : ((A 0 (stepTwoCallTriple T h.valid hinv A hft)).boundary i).get idx
        ∈ (remarkedSeq (MaxContactStep.coverTriple T h.valid)
            (stepTwoLoopFull T h.valid hinv A) hft
            [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
              (MaxContactStep.coverContact T h.valid)]
            (MaxContactStep.coverTriple T h.valid).boundary.length
            (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).boundary i := by
      rw [hRb]
      rcases List.mem_append.1 hmem with h1 | h2
      · obtain ⟨y, hy, hfy⟩ := List.mem_map.1 h1
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨y, List.mem_of_mem_drop hy, hfy⟩))
      · exact List.mem_append.2 (Or.inr h2)
    exact mem_memberLocus_of_boundary_mem _ i _ hmem2 x hxs
  have hmain : OrderCert ((A 0 (stepTwoCallTriple T h.valid hinv A hft)).obj i)
      (MarkedBlowupSeq.stageMap (A 0 (stepTwoCallTriple T h.valid hinv A hft)) i)
      ((A 0 (stepTwoCallTriple T h.valid hinv A hft)).ideal i) 1
      ((remarkedSeq (MaxContactStep.coverTriple T h.valid)
          (stepTwoLoopFull T h.valid hinv A) hft
          [MaxContactBody.finalTracked (stepTwoLoopFull T h.valid hinv A)
            (MaxContactStep.coverContact T h.valid)]
          (MaxContactStep.coverTriple T h.valid).boundary.length
          (A 0 (stepTwoCallTriple T h.valid hinv A hft)) hmk).stage i).memberLocus
      ((A 0 (stepTwoCallTriple T h.valid hinv A hft)).center i) := by
    refine orderCert_of_shape (hopen (stepTwoCallTriple T h.valid hinv A hft).base) _ _ _ _ (D i)
      (hDsm i (le_of_lt hi)) hNsub (hDc i hi) ?_
    by_cases hbc : b = true ∧ i = 0
    · left
      obtain ⟨hbt, hi0⟩ := hbc
      subst hi0
      exact (hbtrue hbt).2.1
    · right
      obtain ⟨J, hJnz, hJl, hJc⟩ := hJsh i hi hbc
      refine ⟨J, hJnz, ?_, ?_⟩
      · intro x hxm
        exact hJl x (fun hc => hxm (hOther hc))
      · exact princCert_mono_memory (Set.preimage_mono hOther)
          (princCert_mult_congr hm22 hJc)
  exact orderCert_congr hstm.symm hid.symm hce.symm hmain

theorem orderCert_coverSeq_of_mult_one (hstar : StarFacts.{u})
    (hopen : ∀ (k : Type u) [Field k], OpenImmersionInputs k)
    (hinv : IsoInvariance.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → Principalization.{u})
    (B : Principalization.{u}) (hspec : ∀ j : ℕ, IsDivisorRedSpec P j (A j) B)
    (T : MarkedTriple.{u}) (h : MaxContactFunctor.Hyp P T) (hmult : T.mult = 1) (t : ℕ)
    (ht : t <
      (MaxContactStep.coverSeq T h.valid hinv (MaxContactFunctor.lowerFamily A T)).length) :
    OrderCert
      ((MaxContactStep.coverSeq T h.valid hinv
        (MaxContactFunctor.lowerFamily A T)).toMarkedSeq.obj t)
      ((MaxContactStep.coverSeq T h.valid hinv
          (MaxContactFunctor.lowerFamily A T)).toMarkedSeq.structMap t ≫
        (MaxContactStep.coverTriple T h.valid).structMap)
      ((MaxContactStep.coverSeq T h.valid hinv
        (MaxContactFunctor.lowerFamily A T)).toMarkedSeq.ideal t) 1
      ((MaxContactStep.coverSeq T h.valid hinv
        (MaxContactFunctor.lowerFamily A T)).toMarkedSeq.boundaryLocus t)
      ((MaxContactStep.coverSeq T h.valid hinv
        (MaxContactFunctor.lowerFamily A T)).toMarkedSeq.center t) :=
  orderCert_coverSeq hstar hinv P hmono A B hspec T h
    (stepTwoCallCert hstar hopen hinv P hmono A B hspec T h hmult) hmult t ht

end MaxContactStepTwo

end Hironaka

end
