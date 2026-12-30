import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.GenericTrace
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.HenselLifting
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.HeckeOperatorTraces
open ArtinGalois.Fam ArtinGalois.Fam.F8t_gen
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem lim_part (h62 : SimplePointLifting) (hBc : UnobstructedFieldExtensionCharZero) (hTr : TraceAtFieldPoint) (hLift : P_Lift) (hH : ArtinGalois.Fam.F8t_cl.ConvergentSequencesHensel)
    (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (h : H) (y0 : bT D c →+* Ql B.p) (hU0 : C.IsUnobstructed₂ D.β y0)
    (hy0 : ∀ t : bT D c, (∀ᶠ n in NatHyperfilter₂, t.at n = 0) → y0 t = 0)
    (f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hf : IsLim y0 f)
    (hocc : ∀ᶠ n in NatHyperfilter₂, C.OccursInDegree D.β ((f n).comp (prT D c n))) :
    ∃ (hh : ℕ) (q : Ql B.p), 0 < hh ∧ C.hdim y0 D.β = hh ∧
      (∃ a : Matrix (Fin hh) (Fin hh) (Ql B.p), TrFam C D.β y0 (C.hY y0 h D.β) hh a ∧ a.trace = q) ∧
      (∀ᶠ n in NatHyperfilter₂, C.hdim ((f n).comp (prT D c n)) D.β = hh) ∧
      ∀ z : ℕ → Ql B.p, (∀ᶠ n in NatHyperfilter₂, C.TrOn ((f n).comp (prT D c n)) h (z n)) → Tendsto z NatHyperfilter₂ (𝓝 q) := by
  classical
  let Φ : bT D c →+* ArtinGaloisProofs.F8t_cl.Cv B.p := ArtinGaloisProofs.F8t_cl.ToConvergentSeqHom f y0 hf
  let lim : ArtinGaloisProofs.F8t_cl.Cv B.p →+* Ql B.p := ArtinGaloisProofs.F8t_cl.convergentSeqLimit
  let 𝔯 : Ideal (ArtinGaloisProofs.F8t_cl.Cv B.p) := RingHom.ker lim
  have : 𝔯.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun q => ⟨ArtinGaloisProofs.F8t_cl.convergentSeqConst q, ArtinGaloisProofs.F8t_cl.convergentSeqLimit_cst q⟩)
  let ι : Ql B.p →+* 𝔯.ResidueField := (algebraMap (ArtinGaloisProofs.F8t_cl.Cv B.p) 𝔯.ResidueField).comp ArtinGaloisProofs.F8t_cl.convergentSeqConst
  have hres : ∀ a : ArtinGaloisProofs.F8t_cl.Cv B.p, algebraMap (ArtinGaloisProofs.F8t_cl.Cv B.p) 𝔯.ResidueField a = ι (lim a) := by
    intro a
    show _ = algebraMap _ _ (ArtinGaloisProofs.F8t_cl.convergentSeqConst (lim a))
    rw [← sub_eq_zero, ← map_sub, Ideal.algebraMap_residueField_eq_zero]
    show ArtinGaloisProofs.F8t_cl.convergentSeqLimit (a - ArtinGaloisProofs.F8t_cl.convergentSeqConst (lim a)) = 0
    rw [map_sub, ArtinGaloisProofs.F8t_cl.convergentSeqLimit_cst, sub_self]
  have hιs : Function.Surjective ι := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.algebraMap_residueField_surjective 𝔯 z
    exact ⟨_, (hres a).symm⟩
  let ιE : Ql B.p ≃+* 𝔯.ResidueField := RingEquiv.ofBijective ι ⟨ι.injective, hιs⟩
  have hyι : (algebraMap (ArtinGaloisProofs.F8t_cl.Cv B.p) 𝔯.ResidueField).comp Φ = ι.comp y0 := by
    ext t
    show algebraMap _ _ (Φ t) = ι (y0 t)
    rw [hres]
    exact congrArg ι (ArtinGaloisProofs.F8t_cl.convergentSeqLimit_toConvergentSeqHom f y0 hf t)
  have hU : C.IsUnobstructed₂ D.β ((algebraMap (ArtinGaloisProofs.F8t_cl.Cv B.p) 𝔯.ResidueField).comp Φ) := by
    rw [hyι]
    exact ((hBc B D c H C _ _ ι y0 D.β).1).2 hU0
  let lA : (∀ n, LevelWeightDiamondAlgebra D c n) →+* ArtinGaloisProofs.F8t_cl.Cv B.p := show (∀ n, LevelWeightDiamondAlgebra D c n) →+* _ from Φ.comp (levelwiseAlgebraMap D c)
  obtain ⟨A', _, _, _, ρ, g, hh, a, hρ, hg, H1⟩ := hLift B D c H C hC h62 D.β rfl (ArtinGaloisProofs.F8t_cl.Cv B.p)
    (Φ.comp (levelwiseAlgebraMap D c)) Φ rfl (fun n => LevelWeightDiamondAlgebra D c n) lA (fun n => C.opH n h D.β) 𝔯 hU
  have H3 : ∀ (L : Type) [Field L] (Y : A' →+* L) (y : bT D c →+* L),
      (Y.comp (algebraMap _ A')).comp Φ = y → Y g ≠ 0 → C.OccursInDegree D.β y →
      C.hdim y D.β = hh ∧ TrFam C D.β y (C.hY y h D.β) hh (a.map Y) := by
    rintro L _ Y y rfl hY hO
    have e := opH_read_at_point_eq_hY C ((Y.comp (algebraMap _ A')).comp Φ) ((Y.comp (algebraMap _ A')).comp lA)
      (fun s => rfl) h D.β
    have := H1 L Y hY hO (by rw [e]; exact chain_any C _ (fun n i => C.opH n h i) (fun n => C.opHc n h) D.β)
    rw [e] at this
    exact this
  obtain ⟨σ, hσ, hconv⟩ := hH B.p (ArtinGaloisProofs.F8t_cl.Cv B.p) ArtinGaloisProofs.F8t_cl.convergentSeqEval ArtinGaloisProofs.F8t_cl.convergentSeqLimit
    ArtinGaloisProofs.F8t_cl.convergentSeqLimit_tendsto (fun a h => Subtype.ext (funext h)) (fun s l h => ⟨⟨s, l, h⟩, fun _ => rfl⟩) 𝔯 rfl A' ρ hρ
  let Yi : A' →+* Ql B.p := ιE.symm.toRingHom.comp ρ
  have eYi : (Yi.comp (algebraMap _ A')).comp Φ = y0 := by
    ext t
    show ιE.symm (ρ (algebraMap _ A' (Φ t))) = y0 t
    rw [← RingHom.comp_apply ρ, hρ, hres]
    show ιE.symm (ιE (lim (Φ t))) = y0 t
    rw [RingEquiv.symm_apply_apply]
    exact ArtinGaloisProofs.F8t_cl.convergentSeqLimit_toConvergentSeqHom f y0 hf t
  have hconv' : ∀ a', Tendsto (fun n => σ n a') NatHyperfilter₂ (𝓝 (Yi a')) := by
    intro a'
    have h1 := hconv a' (ArtinGaloisProofs.F8t_cl.convergentSeqConst (Yi a')) (by
      show ρ a' = ι (Yi a')
      exact (ιE.apply_symm_apply (ρ a')).symm)
    rwa [ArtinGaloisProofs.F8t_cl.convergentSeqLimit_cst] at h1
  have hgi : Yi g ≠ 0 := by
    show ιE.symm (ρ g) ≠ 0
    exact (map_ne_zero ιE.symm).2 hg
  obtain ⟨hd0, htf0⟩ := H3 (Ql B.p) Yi y0 eYi hgi hU0.1.2.1
  have hpos : 0 < hh := by
    rw [← hd0]
    exact ArtinGaloisProofs.F8t_gen.cohomologyDim_pos_of_null_of_occurs C D.β y0 hy0 hU0.1.2.1
  have hlev : ∀ᶠ n in NatHyperfilter₂, C.hdim ((f n).comp (prT D c n)) D.β = hh ∧
      TrFam C D.β ((f n).comp (prT D c n)) (C.hY ((f n).comp (prT D c n)) h D.β) hh (a.map (σ n)) := by
    filter_upwards [hσ, hocc, (hconv' g).eventually_ne hgi] with n h1 h2 h3
    refine H3 (Ql B.p) (σ n) _ ?_ h3 h2
    rw [h1]
    rfl
  refine ⟨hh, Yi a.trace, hpos, hd0, ⟨a.map Yi, htf0, (ArtinGaloisProofs.F8t_gen.trace_hom Yi a).symm⟩,
    hlev.mono fun n hn => hn.1, fun z hz => ?_⟩
  refine (hconv' a.trace).congr' ?_
  filter_upwards [hlev, hz] with n h1 h2
  obtain ⟨a', ha', htr⟩ := trFam_of_trOn C _ h (z n) h2
  let y := (f n).comp (prT D c n)
  have hCh := chain_any C y (fun n i => C.opH n h i) (fun n => C.opHc n h) D.β
  have hBd := bd_any C y (fun n i => C.opH n h i) (fun n => C.opHc n h) D.β
  have := (hTr B D c H C hC D.β (Ql B.p) y _ hCh hBd).1 _ hh a' (a.map (σ n)) rfl h1.1.symm ha' h1.2
  rw [← htr, this, ArtinGaloisProofs.F8t_gen.trace_hom]

end ArtinGaloisProofs.HeckeOperatorTraces
