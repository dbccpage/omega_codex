import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.FiniteVolumeStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.SlabMeasure
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FlickerPeriods.FixedAdeles
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology Set MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.SmoothPeriodConvolution
open ArtinGaloisProofs.HeckeCharacterRestriction

theorem norm_ringEquivRealOfIsReal {K : Type} [Field K] [NumberField K] {v : InfinitePlace K} (h : v.IsReal) (x : v.Completion) :
    ‖InfinitePlace.Completion.ringEquivRealOfIsReal h x‖ = ‖x‖ :=
  (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal h).norm_map_of_map_zero (map_zero _) x

theorem norm_ringEquivComplexOfIsComplex {K : Type} [Field K] [NumberField K] {v : InfinitePlace K} (h : v.IsComplex) (x : v.Completion) :
    ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex h x‖ = ‖x‖ :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) x

theorem emb_of_inj {X Y : Type} [TopologicalSpace X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hc : Continuous f)
    (hi : Function.Injective f) : MeasurableEmbedding f := by
  have hcl : ∀ A, IsClosed A → MeasurableSet (f '' A) := fun A hA => by
    rw [← inter_univ A, ← iUnion_compactCovering X, inter_iUnion, image_iUnion]
    exact .iUnion fun i => (((isCompact_compactCovering X i).inter_left hA).image hc).measurableSet
  have hu : MeasurableSet (f '' univ) := hcl _ isClosed_univ
  have hco : ∀ A, MeasurableSet (f '' A) → MeasurableSet (f '' Aᶜ) := fun A h => by
    rw [compl_eq_univ_sdiff, image_sdiff hi]; exact hu.diff h
  refine ⟨hi, hc.measurable, fun A hA => ?_⟩
  induction A, hA using MeasurableSet.induction_on_open with
  | isOpen U hU => simpa using hco _ (hcl _ hU.isClosed_compl)
  | compl t _ ih => exact hco t ih
  | iUnion g _ _ ih => rw [image_iUnion]; exact .iUnion ih

theorem map_cont {A B : Type} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B] {n : ℕ}
    (f : A →+* B) (hf : Continuous f) : Continuous (Matrix.GeneralLinearGroup.map (n := Fin n) f) :=
  Continuous.units_map (f.mapMatrix (m := Fin n) : Matrix (Fin n) (Fin n) A →* Matrix (Fin n) (Fin n) B)
    (continuous_id.matrix_map hf)

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) {n : ℕ}

def jj (k : DworkFamily.St.Fld) [NumberField k] (n : ℕ) : RamanujanSelberg.G (TotallyRealSubfield₂ k) n →* RamanujanSelberg.G k n :=
  Matrix.GeneralLinearGroup.map (adMap (F := TotallyRealSubfield₂ k) (K := k))

theorem continuous_jj₄ : Continuous (jj k n) := map_cont _ adMap_cont

theorem jj_injective₂ : Function.Injective (jj k n) := fun x y h =>
  Units.ext (Matrix.ext fun i j => adMap_inj (congrArg (fun g : RamanujanSelberg.G k n => g.val i j) h))

include hc in
theorem bar_jj_eq_self (x : RamanujanSelberg.G (TotallyRealSubfield₂ k) n) : ArtinGalois.AutomorphicHeckeAnalysis.Cd.bar c (jj k n x) = jj k n x :=
  Units.ext (Matrix.ext fun i j => c_adMap c hc (x.val i j))

include hc in
theorem exists_jj_eq_of_bar_eq_self {h : RamanujanSelberg.G k n} (hh : ArtinGalois.AutomorphicHeckeAnalysis.Cd.bar c h = h) : ∃ x, jj k n x = h := by
  have f1 : ∀ i j, ∃ a, adMap (F := TotallyRealSubfield₂ k) a = h.val i j := fun i j =>
    fix_range c hc (congrArg (fun g : RamanujanSelberg.G k n => g.val i j) hh)
  have hh' : ArtinGalois.AutomorphicHeckeAnalysis.Cd.bar c h⁻¹ = h⁻¹ := by
    show Matrix.GeneralLinearGroup.map c.toRingHom h⁻¹ = h⁻¹
    rw [map_inv]
    exact congrArg (·⁻¹) hh
  have f2 : ∀ i j, ∃ a, adMap (F := TotallyRealSubfield₂ k) a = (h⁻¹).val i j := fun i j =>
    fix_range c hc (congrArg (fun g : RamanujanSelberg.G k n => g.val i j) hh')
  choose A hA using f1
  choose B hB using f2
  let φ := (adMap (F := TotallyRealSubfield₂ k) (K := k)).mapMatrix (m := Fin n)
  have hφ : Function.Injective φ := fun P Q e =>
    Matrix.ext fun i j => adMap_inj (congrArg (fun M : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad k) => M i j) e)
  have ea : φ (Matrix.of A) = h.val := Matrix.ext hA
  have eb : φ (Matrix.of B) = (h⁻¹).val := Matrix.ext hB
  exact ⟨⟨Matrix.of A, Matrix.of B, hφ (by rw [map_mul, ea, eb, map_one, Units.mul_inv]),
    hφ (by rw [map_mul, ea, eb, map_one, Units.inv_mul])⟩, Units.ext ea⟩

theorem log_abs_splitCentre_eq (hn : 0 < n) (e : RamanujanSelberg.G (TotallyRealSubfield₂ k) n ≃ₜ* RamanujanSelberg.GK (TotallyRealSubfield₂ k) n) (he : RamanujanSelberg.IsAdelicModelComparison e) (t : ℝ) :
    Real.log (ArtinGalois.SliceCentralCharacter.ab (jj k n (e.symm (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t))))) =
      t * (2 * n * Fintype.card (InfinitePlace k) : ℝ) := by
  obtain ⟨x, hx⟩ : ∃ x, x = e.symm (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) := ⟨_, rfl⟩
  rw [← hx]
  have hex : e x = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) := by rw [hx]; exact e.apply_symm_apply _
  obtain ⟨hR, hC, hF⟩ := he x
  rw [hex] at hF
  have hfin : ∀ w, ArtinGalois.SliceCentralCharacter.localAbsDet (jj k n x) w = 1 := fun w => by
    have h1 : x.val.map (RingHom.snd (InfiniteAdeleRing (TotallyRealSubfield₂ k)) (AutomorphicRepresentationsGL.FiniteAdeles₄ (TotallyRealSubfield₂ k))) = 1 := by
      have := congrArg Units.val hF.symm
      simp only [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, map_one, Units.val_one] at this
      exact this
    have h2 : (ArtinGalois.AutomorphicAnalyticInputs.cpt w (jj k n x)).val = 1 := by
      refine Matrix.ext fun i j => ?_
      show (finAd ((x.val i j).2)) w = _
      rw [show (x.val i j).2 = (1 : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ (TotallyRealSubfield₂ k))) i j from
        congrFun (congrFun h1 i) j]
      rcases eq_or_ne i j with rfl | hij
      · simp only [Matrix.one_apply_eq, map_one]; rfl
      · simp only [Matrix.one_apply_ne hij, map_zero]; rfl
    unfold ArtinGalois.SliceCentralCharacter.localAbsDet
    rw [h2, Matrix.det_one, norm_one]
  have hinf : ∀ u : InfinitePlace k, ‖(ArtinGalois.SliceCentralCharacter.cI u (jj k n x)).det‖ = Real.exp t ^ n := fun u => by
    let ψ : RamanujanSelberg.Ad (TotallyRealSubfield₂ k) →+* ℂ :=
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex u)).toRingHom.comp
        ((infMap (F := TotallyRealSubfield₂ k) u).comp ((Pi.evalRingHom (fun v : InfinitePlace (TotallyRealSubfield₂ k) => v.Completion)
          (u.comap (algebraMap (TotallyRealSubfield₂ k) k))).comp (RingHom.fst (InfiniteAdeleRing (TotallyRealSubfield₂ k)) (AutomorphicRepresentationsGL.FiniteAdeles₄ (TotallyRealSubfield₂ k)))))
    rw [show ArtinGalois.SliceCentralCharacter.cI u (jj k n x) = x.val.map ψ from rfl, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change ‖InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex u)
      (infMap (F := TotallyRealSubfield₂ k) u (x.val.det.1 (u.comap (algebraMap (TotallyRealSubfield₂ k) k))))‖ = _
    rw [norm_ringEquivComplexOfIsComplex, infMap_norm]
    generalize u.comap (algebraMap (TotallyRealSubfield₂ k) k) = v
    rcases v.isReal_or_isComplex with h | h
    · have h1 := congrArg (fun g : GL (Fin n) ℝ => g.val.det) (hR ⟨v, h⟩)
      rw [hex] at h1
      rw [← norm_ringEquivRealOfIsReal h]
      simp only [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, Matrix.GeneralLinearGroup.scalar] at h1
      erw [← RingHom.map_det] at h1
      simp at h1
      erw [← h1]
      simp
    · have h1 := congrArg (fun g : GL (Fin n) ℂ => g.val.det) (hC ⟨v, h⟩)
      rw [hex] at h1
      rw [← norm_ringEquivComplexOfIsComplex h]
      simp only [AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI, Matrix.GeneralLinearGroup.scalar] at h1
      erw [← RingHom.map_det] at h1
      simp at h1
      erw [← h1]
      simp [Complex.norm_exp]
  unfold ArtinGalois.SliceCentralCharacter.ab
  simp only [hfin, hinf, finprod_one, one_mul, Finset.prod_const, Finset.card_univ]
  rw [Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem finPer : ArtinGalois.AutomorphicHeckeAnalysis.PeriodDomainFiniteVolume.FinPer := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodDomainFiniteVolume.FinPer
  intro k _ _ c hc n hn
  letI : MeasurableSpace (RamanujanSelberg.G k n) := borel _
  haveI : BorelSpace (RamanujanSelberg.G k n) := ⟨rfl⟩
  intro μ D hfc hsupp hinv hD
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ek, -⟩ := RamanujanSelberg.exists_adelicModelComparison k n
  haveI : T2Space (RamanujanSelberg.G k n) := ek.toHomeomorph.symm.t2Space
  haveI : SecondCountableTopology (RamanujanSelberg.G k n) := ek.toHomeomorph.secondCountableTopology
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison (TotallyRealSubfield₂ k) n
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 * n * Fintype.card (InfinitePlace k) := ⟨_, rfl⟩
  have a0 : 0 < a := by
    have : 0 < Fintype.card (InfinitePlace k) := Fintype.card_pos
    rw [ha]; positivity
  obtain ⟨L, hLd⟩ : ∃ L : RamanujanSelberg.G (TotallyRealSubfield₂ k) n → ℝ, L = fun x => Real.log (ArtinGalois.SliceCentralCharacter.ab (jj k n x)) := ⟨_, rfl⟩
  have L_mul : ∀ x y, L (x * y) = L x + L y := fun x y => by
    subst hLd
    simp only [map_mul, ArtinGaloisProofs.PeterssonFiniteVolume₂.ab_mul hn]
    exact Real.log_mul (ArtinGaloisProofs.PeterssonFiniteVolume₂.ab_pos hn _).ne' (ArtinGaloisProofs.PeterssonFiniteVolume₂.ab_pos hn _).ne'
  obtain ⟨s, hs⟩ : ∃ s : ℝ → RamanujanSelberg.G (TotallyRealSubfield₂ k) n, s = fun t => e.symm (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) := ⟨_, rfl⟩
  have L_s : ∀ t, L (s t) = t * a := fun t => by subst hLd hs ha; exact log_abs_splitCentre_eq hn e he t
  have s_cen : ∀ t x, s t * x = x * s t := fun t x => by
    subst hs
    apply e.injective
    simp only [map_mul, ContinuousMulEquiv.apply_symm_apply]
    exact AutomorphicRepresentationsGL.adelicScalar_comm _ _
  have s_add : ∀ t u, s (t + u) = s t * s u := fun t u => by
    subst hs
    show e.symm _ = e.symm _ * e.symm _
    rw [← map_mul, AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.adelicScalar_mul]
  have L_cont : Continuous L := by
    subst hLd
    exact ((ArtinGaloisProofs.PeterssonFiniteVolume₂.ab_cont hn).comp continuous_jj₄).log fun _ => (ArtinGaloisProofs.PeterssonFiniteVolume₂.ab_pos hn _).ne'
  have s_cont : Continuous s := by
    subst hs
    exact e.symm.continuous.comp (AutomorphicRepresentationsGL.continuous_adelicScalar.comp AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : AutomorphicRepresentationsGL.G1 (TotallyRealSubfield₂ k) (Fin n) → RamanujanSelberg.G k n,
      ρ = fun g => jj k n (e.symm g.1 * s (-L (e.symm g.1) / a)) := ⟨_, rfl⟩
  have ρ_cont : Continuous ρ := by
    subst hρ
    have h1 : Continuous fun g : AutomorphicRepresentationsGL.G1 (TotallyRealSubfield₂ k) (Fin n) => e.symm g.1 :=
      e.symm.continuous.comp continuous_subtype_val
    exact continuous_jj₄.comp (h1.mul (s_cont.comp ((L_cont.comp h1).neg.div_const a)))
  have ρ_mul : ∀ g h, ρ (g * h) = ρ g * ρ h := fun g h => by
    subst hρ
    simp only [Subgroup.coe_mul, map_mul, L_mul]
    rw [neg_add, add_div, s_add, map_mul]
    simp only [← map_mul]
    congr 1
    rw [map_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (s _) (e.symm h.1), s_cen _ (e.symm h.1)]
    simp only [mul_assoc]
  have ρ_H1 : ∀ g, ρ g ∈ ArtinGalois.AutomorphicHeckeAnalysis.Cd.H1 c n := fun g => by
    subst hρ
    refine ⟨bar_jj_eq_self c hc _, ?_⟩
    have h0 : L (e.symm g.1 * s (-L (e.symm g.1) / a)) = 0 := by
      rw [L_mul, L_s, div_mul_cancel₀ _ a0.ne', add_neg_cancel]
    subst hLd
    exact Real.eq_one_of_pos_of_log_eq_zero (ArtinGaloisProofs.PeterssonFiniteVolume₂.ab_pos hn _) h0
  have pj_s : ∀ x t, AutomorphicRepresentationsGL.pj (e (x * s t)) = AutomorphicRepresentationsGL.pj (e x) := fun x t => by
    subst hs
    simp only [map_mul, ContinuousMulEquiv.apply_symm_apply, AutomorphicRepresentationsGL.normOneProj_mul]
    have : AutomorphicRepresentationsGL.pj (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA (TotallyRealSubfield₂ k) (Fin n)) = 1 := Subtype.ext (by
      show AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (-AutomorphicRepresentationsGL.tG _)) * _ = _
      rw [AutomorphicRepresentationsGL.tG_scA_aI, ← AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add, neg_add_cancel, AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]
      rfl)
    rw [this, mul_one]
  have ρ_inj : Function.Injective ρ := fun g h eq => by
    subst hρ
    have := congrArg (fun x => AutomorphicRepresentationsGL.pj (e x)) (jj_injective₂ eq)
    simp only [pj_s, ContinuousMulEquiv.apply_symm_apply, AutomorphicRepresentationsGL.normOneProj_coe] at this
    exact this
  have ρ_surj : ∀ h ∈ ArtinGalois.AutomorphicHeckeAnalysis.Cd.H1 c n, ∃ g, ρ g = h := fun h hh => by
    obtain ⟨x, rfl⟩ := exists_jj_eq_of_bar_eq_self c hc hh.1
    have hLx : L x = 0 := by subst hLd; show Real.log _ = 0; rw [hh.2, Real.log_one]
    refine ⟨AutomorphicRepresentationsGL.pj (e x), ?_⟩
    subst hρ
    have ex : e.symm (AutomorphicRepresentationsGL.pj (e x)).1 = s (-AutomorphicRepresentationsGL.tG (e x)) * x := by
      subst hs
      apply e.injective
      simp only [map_mul, ContinuousMulEquiv.apply_symm_apply]
      rfl
    simp only [ex, L_mul, hLx, L_s, add_zero]
    congr 1
    rw [neg_div, mul_div_cancel_right₀ _ a0.ne', neg_neg, s_cen _ x, mul_assoc, ← s_add, neg_add_cancel]
    subst hs
    simp only [AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one, map_one, mul_one]
  have hΓ : ∀ γ : AutomorphicRepresentationsGL.Γ1 (TotallyRealSubfield₂ k) (Fin n), ρ γ.1 ∈ ArtinGalois.AutomorphicHeckeAnalysis.Cd.Γr c n := fun γ => by
    obtain ⟨δ, hδ⟩ := AutomorphicRepresentationsGL.mem_Γ1.1 γ.2
    have e1 : e.symm γ.1.1 = Matrix.GeneralLinearGroup.map (algebraMap (TotallyRealSubfield₂ k) (RamanujanSelberg.Ad (TotallyRealSubfield₂ k))) δ := by
      rw [← hδ, ← (RamanujanSelberg.isoB (TotallyRealSubfield₂ k) n e he).1 δ, ContinuousMulEquiv.symm_apply_apply]
    have e2 : jj k n (e.symm γ.1.1) = Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k))
        (Matrix.GeneralLinearGroup.map (algebraMap (TotallyRealSubfield₂ k) k) δ) := by
      rw [e1]
      exact Units.ext (Matrix.ext fun i j => adMap_alg (F := TotallyRealSubfield₂ k) (K := k) (δ.val i j))
    have L0 : L (e.symm γ.1.1) = 0 := by
      subst hLd
      show Real.log _ = 0
      rw [e2, ArtinGaloisProofs.PeterssonFiniteVolume₂.absDet_rational_eq_one hn ⟨_, _, rfl⟩, Real.log_one]
    refine ⟨?_, bar_jj_eq_self c hc _ |> fun h => by subst hρ; exact h⟩
    subst hρ
    simp only [L0, neg_zero, zero_div]
    refine ⟨_, (e2.symm.trans (congrArg (jj k n) ?_))⟩
    subst hs
    simp only [AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one, map_one, mul_one]
  have hemb : MeasurableEmbedding ρ := emb_of_inj ρ_cont ρ_inj
  let ν : Measure (AutomorphicRepresentationsGL.G1 (TotallyRealSubfield₂ k) (Fin n)) := μ.comap ρ
  have hν : ∀ A, ν A = μ (ρ '' A) := fun A => hemb.comap_apply μ A
  haveI : IsFiniteMeasureOnCompacts ν := ⟨fun C hC => by rw [hν]; exact (hC.image ρ_cont).measure_lt_top⟩
  have hmul : ∀ h ∈ ArtinGalois.AutomorphicHeckeAnalysis.Cd.H1 c n, ∀ A : Set (RamanujanSelberg.G k n), MeasurableSet A → μ ((h * ·) ⁻¹' A) = μ A :=
    fun h hh A hA => by
      conv_rhs => rw [← hinv h hh, Measure.map_apply (measurable_const_mul h) hA]
  haveI : ν.IsMulLeftInvariant := (forall_measure_preimage_mul_iff ν).1 fun g A hA => by
    rw [hν, hν]
    have : ρ '' ((g * ·) ⁻¹' A) = (ρ g * ·) ⁻¹' (ρ '' A) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨g * x, hx, ρ_mul g x⟩
      · rintro ⟨z, hz, hzy⟩
        refine ⟨g⁻¹ * z, ?_, mul_left_cancel (a := ρ g) ?_⟩
        · show g * (g⁻¹ * z) ∈ A
          rwa [mul_inv_cancel_left]
        · rw [← ρ_mul, mul_inv_cancel_left]; exact hzy
    rw [this, hmul _ (ρ_H1 g) _ (hemb.measurableSet_image' hA)]
  obtain ⟨D1, D1m, hD1⟩ := RankinSelbergTheory.L2.exists_fd (AutomorphicRepresentationsGL.Γ1 (TotallyRealSubfield₂ k) (Fin n))
  let ν0 : Measure (AutomorphicRepresentationsGL.G1 (TotallyRealSubfield₂ k) (Fin n)) := Measure.haar
  have f0 : ν0 D1 < ⊤ := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField (TotallyRealSubfield₂ k) n ν0 D1 inferInstance (hD1 ν0)).1
  have fν : ν D1 < ⊤ := by
    rw [Measure.isMulLeftInvariant_eq_smul ν ν0, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top f0
  rw [hν] at fν
  have hΓH : ∀ γ ∈ ArtinGalois.AutomorphicHeckeAnalysis.Cd.Γr c n, γ ∈ ArtinGalois.AutomorphicHeckeAnalysis.Cd.H1 c n := fun γ hγ =>
    ⟨hγ.2, ArtinGaloisProofs.PeterssonFiniteVolume₂.absDet_rational_eq_one hn ⟨γ, hγ.1⟩⟩
  haveI : Countable (ArtinGalois.AutomorphicHeckeAnalysis.Cd.Γr c n) :=
    haveI := ArtinGaloisProofs.PeterssonFiniteVolume₂.countable_rationalGL k n
    Function.Injective.countable (f := fun γ : ArtinGalois.AutomorphicHeckeAnalysis.Cd.Γr c n => (⟨γ.1, γ.2.1⟩ : ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k n))
      fun a b h => Subtype.ext (congrArg (fun z : ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k n => z.1) h)
  haveI : SMulInvariantMeasure (ArtinGalois.AutomorphicHeckeAnalysis.Cd.Γr c n) (RamanujanSelberg.G k n) μ :=
    ⟨fun γ A hA => hmul γ.1 (hΓH _ γ.2) A hA⟩
  have key : μ (D ∩ ArtinGalois.AutomorphicHeckeAnalysis.Cd.H1 c n) ≤ μ (ρ '' D1) := by
    rw [hD.measure_eq_tsum (ρ '' D1)]
    refine le_trans (measure_mono fun x hx => ?_) (measure_iUnion_le _)
    obtain ⟨g, rfl⟩ := ρ_surj x hx.2
    obtain ⟨g1, hg1, -⟩ := SimpleTraceFormula.Soft.strict _ _ hD1 g
    refine mem_iUnion.2 ⟨(⟨ρ g1.1, hΓ g1⟩ : ArtinGalois.AutomorphicHeckeAnalysis.Cd.Γr c n)⁻¹, ⟨ρ (g1.1 * g), ⟨_, hg1, rfl⟩, ?_⟩, hx.1⟩
    show (ρ g1.1)⁻¹ * ρ (g1.1 * g) = ρ g
    rw [ρ_mul, inv_mul_cancel_left]
  calc μ D = μ (D ∩ ArtinGalois.AutomorphicHeckeAnalysis.Cd.H1 c n) := (measure_inter_conull hsupp).symm
    _ ≤ _ := key
    _ < ⊤ := fν

end ArtinGaloisProofs.SmoothPeriodConvolution
