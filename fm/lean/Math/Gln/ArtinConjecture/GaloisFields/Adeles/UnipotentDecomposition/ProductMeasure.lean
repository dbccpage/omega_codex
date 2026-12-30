import Gln.ArtinConjecture.GaloisFields.Adeles.UnipotentDecomposition.SemidirectCoordinates
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Matrix MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.UnipotentMeasureDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGalois.AutomorphicHeckeAnalysis.UnipotentMeasureInputs
open ArtinGaloisProofs.DiagonalConjugationMeasure

variable {k : Fld} [NumberField k] [IsCMField k] {N r : ℕ}

instance iBA : BorelSpace (RamanujanSelberg.Ad k) := ⟨rfl⟩
instance iSA : SecondCountableTopology (RamanujanSelberg.Ad k) := inferInstanceAs (SecondCountableTopology (ArtinGalois.UGrp.A k))
instance iLA : LocallyCompactSpace (RamanujanSelberg.Ad k) := inferInstanceAs (LocallyCompactSpace (ArtinGalois.UGrp.A k))
instance iTA : T2Space (RamanujanSelberg.Ad k) := inferInstanceAs (T2Space (ArtinGalois.UGrp.A k))
instance iSG : SecondCountableTopology (RamanujanSelberg.G k r) := ArtinGaloisProofs.a12_unimod.scG
instance iSU : SecondCountableTopology (AdelicUpperUnipotent k r) := TopologicalSpace.Subtype.secondCountableTopology _
instance iLU : LocallyCompactSpace (AdelicUpperUnipotent k r) := ArtinGaloisProofs.a12_unimod.lcU

theorem continuous_blockDiagonalMatrix : Continuous fun x : RamanujanSelberg.G k r × RamanujanSelberg.G k r => dgM N r x.1 x.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [dgM, of_apply]
  split_ifs
  · exact (Units.continuous_val.matrix_elem _ _).comp continuous_fst
  · exact (Units.continuous_val.matrix_elem _ _).comp continuous_snd
  · exact continuous_const
  · exact continuous_const

theorem yPm_cont : Continuous fun c : UnipotentPosition N r → RamanujanSelberg.Ad k => yP N r c :=
  continuous_pi fun i => continuous_pi fun j => continuous_positionMatrix_apply i j

theorem Psi_cont (hr : 2 * r < N) : Continuous (Psi (k := k) hr) := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · have : (fun z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k) => ((yU N r z.2 * dg N r (z.1.1 : RamanujanSelberg.G k r) z.1.2 : RamanujanSelberg.G k N) :
        Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))) = fun z => yP N r z.2 * dgM N r (z.1.1 : RamanujanSelberg.G k r) z.1.2 := by
      funext z; rw [Units.val_mul, coe_yU_eq_yP, coe_blockDiagonal hr]
    rw [Function.comp_def, this]
    exact (yPm_cont.comp continuous_snd).matrix_mul (continuous_blockDiagonalMatrix.comp (Continuous.prodMk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  · have : (fun z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k) => ((((yU N r z.2 * dg N r (z.1.1 : RamanujanSelberg.G k r) z.1.2)⁻¹ : RamanujanSelberg.G k N)) :
        Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))) = fun z => dgM N r ((z.1.1 : RamanujanSelberg.G k r)⁻¹) ((z.1.2 : RamanujanSelberg.G k r)⁻¹) * (yP N r z.2).adjugate := by
      funext z; rw [_root_.mul_inv_rev, Units.val_mul, blockDiagonalElement_inv hr, coe_blockDiagonal hr, coe_yU_inv_eq_adjugate]
    rw [this]
    exact (continuous_blockDiagonalMatrix.comp (Continuous.prodMk
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).inv
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).inv)).matrix_mul
      (yPm_cont.comp continuous_snd).matrix_adjugate

theorem blk_cont (e : Fin r → Fin N) (f : AdelicUpperUnipotent k N → RamanujanSelberg.G k r)
    (hf : ∀ u, ((f u : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) = of fun i j => (u : RamanujanSelberg.G k N).val (e i) (e j))
    (hf' : ∀ u, (((f u)⁻¹ : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) = of fun i j => ((u : RamanujanSelberg.G k N)⁻¹).val (e i) (e j)) :
    Continuous f := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simp only [Function.comp_def, hf]
    exact continuous_pi fun i => continuous_pi fun j =>
      (Units.continuous_val.matrix_elem _ _).comp continuous_subtype_val
  · simp only [hf']
    exact continuous_pi fun i => continuous_pi fun j =>
      ((Units.continuous_val.comp continuous_inv).matrix_elem _ _).comp continuous_subtype_val

theorem b1_cont (hr : 2 * r < N) : Continuous (b1 (k := k) hr) :=
  Continuous.subtype_mk (blk_cont (e1 hr) (fun u => (b1 hr u : RamanujanSelberg.G k r)) (fun _ => rfl) (fun _ => rfl)) _

theorem b3_cont (hr : 2 * r < N) : Continuous (b3 (k := k) hr) :=
  Continuous.subtype_mk (blk_cont (e3 hr) (fun u => (b3 hr u : RamanujanSelberg.G k r)) (fun _ => rfl) (fun _ => rfl)) _

theorem continuous_Pinv (hr : 2 * r < N) : Continuous (SemidirectCoordinates₂ (k := k) hr) := by
  refine Continuous.prodMk (Continuous.prodMk (b1_cont hr) (b3_cont hr)) (continuous_pi fun p => ?_)
  refine (continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp ?_)
  exact (Units.continuous_val.comp continuous_subtype_val).matrix_mul (continuous_blockDiagonalMatrix.comp (Continuous.prodMk
    (continuous_subtype_val.comp (b1_cont hr)).inv (continuous_subtype_val.comp (b3_cont hr)).inv))

def eYf (N r : ℕ) : QL.InertMiddleCoordinates N r ⊕ QL.OffBlockIndex N r → UnipotentPosition N r := Sum.elim
    (fun q => ⟨q.1, q.2.1, by have h1 : q.1.1.val < q.1.2.val := q.2.1; have := q.2.2.1; omega,
      by have h1 : q.1.1.val < q.1.2.val := q.2.1; have := q.2.2.2; omega⟩)
    (fun q => ⟨q.1, q.2.1, by have := q.2.2.1; omega, by have := q.2.2.2.1; omega⟩)

theorem eYf_bij (N r : ℕ) : Function.Bijective (eYf N r) := by
  constructor
  · rintro (a | a) (b | b) h <;> have e := congrArg Subtype.val h <;> simp only [eYf, Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (Subtype.ext e)
    · exact absurd (e ▸ ⟨a.2.2.1, a.2.2.2⟩ : r ≤ b.1.1.val ∧ b.1.2.val < N - r) b.2.2.2.2
    · exact absurd (e ▸ ⟨b.2.2.1, b.2.2.2⟩ : r ≤ a.1.1.val ∧ a.1.2.val < N - r) a.2.2.2.2
    · exact congrArg Sum.inr (Subtype.ext e)
  · intro p
    by_cases h : r ≤ p.1.1.val ∧ p.1.2.val < N - r
    · exact ⟨Sum.inl ⟨p.1, p.2.1, h.1, h.2⟩, rfl⟩
    · exact ⟨Sum.inr ⟨p.1, p.2.1, by have := p.2.2.1; omega, by have := p.2.2.2; omega, h⟩, rfl⟩

def sumPositionEquiv (N r : ℕ) : QL.InertMiddleCoordinates N r ⊕ QL.OffBlockIndex N r ≃ UnipotentPosition N r := Equiv.ofBijective _ (eYf_bij N r)

def CoordinateReindexEquiv₂ (N r : ℕ) : YCo k N r ≃ᵐ (UnipotentPosition N r → RamanujanSelberg.Ad k) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : QL.InertMiddleCoordinates N r ⊕ QL.OffBlockIndex N r => RamanujanSelberg.Ad k)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : UnipotentPosition N r => RamanujanSelberg.Ad k) (sumPositionEquiv N r))

theorem Te_eq_toPositionCoords (c : YCo k N r) : CoordinateReindexEquiv₂ N r c = toPositionCoords c := by
  funext p
  obtain ⟨q, rfl⟩ := (sumPositionEquiv N r).surjective p
  simp only [CoordinateReindexEquiv₂, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rcases q with q | q
  · simp only [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, toPositionCoords, sumPositionEquiv]
    simp
    split
    · rfl
    · rename_i h; exact absurd ⟨q.2.2.1, q.2.2.2⟩ h
  · simp only [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, toPositionCoords, sumPositionEquiv]
    simp
    split
    · rename_i h; exact absurd h q.2.2.2.2
    · rfl

theorem Te_symm_apply (c : UnipotentPosition N r → RamanujanSelberg.Ad k) : (CoordinateReindexEquiv₂ (k := k) N r).symm c = ofPositionCoords c := by
  rw [MeasurableEquiv.symm_apply_eq, Te_eq_toPositionCoords, toPositionCoords_ofPositionCoords]

theorem measurePreserving_Te (μ' : Measure (RamanujanSelberg.Ad k)) [SigmaFinite μ'] :
    MeasurePreserving (CoordinateReindexEquiv₂ (k := k) N r) ((Measure.pi fun _ => μ').prod (Measure.pi fun _ => μ')) (Measure.pi fun _ => μ') :=
  (measurePreserving_piCongrLeft (fun _ : UnipotentPosition N r => μ') (sumPositionEquiv N r)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : QL.InertMiddleCoordinates N r ⊕ QL.OffBlockIndex N r => μ'))

theorem measurePreserving_blockDiagonal_conj (μ' : Measure (RamanujanSelberg.Ad k)) [SigmaFinite μ'] [μ'.IsAddLeftInvariant] {x₁ x₃ : RamanujanSelberg.G k r}
    (h₁ : x₁ ∈ AdelicUpperUnipotent k r) (h₃ : x₃ ∈ AdelicUpperUnipotent k r) :
    MeasurePreserving (LF N r (dgM N r x₁ x₃) (dgM N r x₁⁻¹ x₃⁻¹)) (Measure.pi fun _ => μ') (Measure.pi fun _ => μ') := by
  have hmeas : Measurable (LF N r (dgM N r x₁ x₃) (dgM N r x₁⁻¹ x₃⁻¹)) := by
    refine measurable_pi_iff.2 fun p => ?_
    simp only [LF]
    exact Finset.measurable_sum _ fun q _ => (continuous_const.mul continuous_id).measurable.comp (measurable_pi_apply q)
  refine shear_rank μ' (fun p : QL.OffBlockIndex N r => p.1.1.val + (N - p.1.2.val)) _ hmeas ?_
  intro p b b' h
  rw [← sub_eq_zero]
  have hd : ∀ q : QL.OffBlockIndex N r, dgM N r x₁⁻¹ x₃⁻¹ p.1.1 q.1.1 *
      dgM N r x₁ x₃ q.1.2 p.1.2 * (b q - b' q) = if q = p then b p - b' p else 0 := fun q => by
    split_ifs with e
    · subst e
      rw [(blockDiagonalMatrix_diag_and_support (inv_mem h₁) (inv_mem h₃) _).1, (blockDiagonalMatrix_diag_and_support h₁ h₃ _).1, one_mul, one_mul]
    · by_contra h0
      have a1 : q.1.1 = p.1.1 ∨ p.1.1 < q.1.1 := by
        rcases eq_or_ne p.1.1 q.1.1 with u | u
        · exact Or.inl u.symm
        · exact Or.inr ((blockDiagonalMatrix_diag_and_support (inv_mem h₁) (inv_mem h₃) _).2 _ u (fun z => h0 (by rw [z]; ring))).1
      have a2 : q.1.2 = p.1.2 ∨ q.1.2 < p.1.2 := by
        rcases eq_or_ne q.1.2 p.1.2 with u | u
        · exact Or.inl u
        · exact Or.inr ((blockDiagonalMatrix_diag_and_support h₁ h₃ _).2 _ u (fun z => h0 (by rw [z]; ring))).1
      have : p.1.1.val + (N - p.1.2.val) < q.1.1.val + (N - q.1.2.val) := by
        rcases a1 with u | u <;> rcases a2 with v | v
        · exact absurd (Subtype.ext (Prod.ext u v)) e
        all_goals (first | (have := congrArg Fin.val u; omega) | (have := congrArg Fin.val v; omega) | omega)
      exact h0 (by rw [h q this, sub_self, mul_zero])
  have : ∑ q : QL.OffBlockIndex N r, dgM N r x₁⁻¹ x₃⁻¹ p.1.1 q.1.1 *
      dgM N r x₁ x₃ q.1.2 p.1.2 * (b q - b' q) = b p - b' p := by
    rw [Finset.sum_congr rfl fun q _ => hd q, Finset.sum_ite_eq' Finset.univ p, if_pos (Finset.mem_univ _)]
  simp only [mul_sub, Finset.sum_sub_distrib] at this
  simp only [LF]
  linear_combination this

theorem adj_mp (hr : 2 * r < N) (μ' : Measure (RamanujanSelberg.Ad k)) [SigmaFinite μ'] [μ'.IsAddLeftInvariant] (a : AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) :
    MeasurePreserving (Adj (N := N) a) (Measure.pi fun _ => μ') (Measure.pi fun _ => μ') := by
  have h := measurePreserving_blockDiagonal_conj (N := N) μ' (inv_mem a.1.2) (inv_mem a.2.2)
  simp only [inv_inv] at h
  have e : Adj (N := N) a = CoordinateReindexEquiv₂ N r ∘ Prod.map id (LF N r (dgM N r ((a.1 : RamanujanSelberg.G k r)⁻¹) ((a.2 : RamanujanSelberg.G k r)⁻¹))
      (dgM N r (a.1 : RamanujanSelberg.G k r) a.2)) ∘ (CoordinateReindexEquiv₂ N r).symm := by
    funext c
    simp only [Function.comp_apply, Te_symm_apply, Te_eq_toPositionCoords, Prod.map]
    exact adj_eq hr a c
  rw [e]
  exact (measurePreserving_Te μ').comp (((MeasurePreserving.id _).prod h).comp (measurePreserving_Te μ').symm)

def SemidirectMeasurableEquiv (hr : 2 * r < N) : ((AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k)) ≃ᵐ AdelicUpperUnipotent k N where
  toFun := Psi hr
  invFun := SemidirectCoordinates₂ hr
  left_inv := Pinv_Psi_eq_self hr
  right_inv := Psi_Pinv_eq_self hr
  measurable_toFun := (Psi_cont hr).measurable
  measurable_invFun := (continuous_Pinv hr).measurable

instance sigmaCompactSpace_adelicUnipotent : SigmaCompactSpace (AdelicUpperUnipotent k r) := sigmaCompactSpace_of_locallyCompact_secondCountable
instance sigmaCompactSpace_adeles : SigmaCompactSpace (RamanujanSelberg.Ad k) := sigmaCompactSpace_of_locallyCompact_secondCountable

variable (g : GlobalChoices k)

def lam (N r : ℕ) : Measure ((AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k)) :=
  (((g.Z r).μU).prod (g.Z r).μU).prod (Measure.pi fun _ => g.μ)

def nu (hr : 2 * r < N) : Measure (AdelicUpperUnipotent k N) := (lam g N r).map (SemidirectMeasurableEquiv hr)

theorem measurePreserving_semidirectMeasurableEquiv (hr : 2 * r < N) : MeasurePreserving (SemidirectMeasurableEquiv hr) (lam g N r) (nu g hr) :=
  (SemidirectMeasurableEquiv hr).measurable.measurePreserving _

theorem nu_left (hr : 2 * r < N) : (nu g hr).IsMulLeftInvariant := by
  haveI := (g.Z r).hU
  haveI := g.hμ.1
  haveI : SigmaFinite (g.Z r).μU := inferInstance
  haveI : SigmaFinite g.μ := inferInstance
  haveI : SFinite (g.Z r).μU := instSFiniteOfSigmaFinite
  haveI : SFinite (((g.Z r).μU).prod (g.Z r).μU) := Measure.prod.instSFinite
  haveI : SigmaFinite (Measure.pi fun _ : UnipotentPosition N r => g.μ) := Measure.pi.sigmaFinite _
  haveI : SFinite (Measure.pi fun _ : UnipotentPosition N r => g.μ) := instSFiniteOfSigmaFinite
  refine ⟨fun g0 => ?_⟩
  obtain ⟨⟨a, w⟩, rfl⟩ : ∃ z, Psi hr z = g0 := ⟨SemidirectCoordinates₂ hr g0, Psi_Pinv_eq_self hr g0⟩
  have hL : MeasurePreserving (fun z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k) => (a * z.1, mulC w (Adj a z.2)))
      (lam g N r) (lam g N r) :=
    ((measurePreserving_mul_left (g.Z r).μU a.1).prod (measurePreserving_mul_left (g.Z r).μU a.2)).prod
      ((mulC_mp g.μ w).comp (adj_mp hr g.μ a))
  have e : (fun u => Psi hr (a, w) * u) ∘ SemidirectMeasurableEquiv hr =
      SemidirectMeasurableEquiv hr ∘ (fun z : (AdelicUpperUnipotent k r × AdelicUpperUnipotent k r) × (UnipotentPosition N r → RamanujanSelberg.Ad k) => (a * z.1, mulC w (Adj a z.2))) :=
    funext fun z => Psi_mul hr a z.1 w z.2
  rw [nu, Measure.map_map (measurable_const_mul _) (SemidirectMeasurableEquiv hr).measurable, e,
    ← Measure.map_map (SemidirectMeasurableEquiv hr).measurable hL.measurable, hL.map_eq]

theorem sigmaFinite_semidirectMeasure (hr : 2 * r < N) : SigmaFinite (nu g hr) := by
  haveI := (g.Z r).hU
  haveI := g.hμ.1
  haveI : SigmaFinite (g.Z r).μU := inferInstance
  haveI : SigmaFinite g.μ := inferInstance
  haveI : SigmaFinite (lam g N r) := by unfold lam; infer_instance
  exact (SemidirectMeasurableEquiv hr).measurableEmbedding.sigmaFinite_map

theorem nu_eq (hr : 2 * r < N) : nu g hr = nu g hr (g.Z N).DU • (g.Z N).μU := by
  haveI := (g.Z N).hU
  haveI := nu_left g hr
  haveI := sigmaFinite_semidirectMeasure g hr
  have := measure_eq_div_smul (nu g hr) (g.Z N).μU (s := (g.Z N).DU) (by rw [(g.Z N).one]; exact one_ne_zero)
    (by rw [(g.Z N).one]; exact ENNReal.one_ne_top)
  rwa [(g.Z N).one, div_one] at this

end ArtinGaloisProofs.UnipotentMeasureDecomposition
