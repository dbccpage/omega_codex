import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.ResidueField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.HodgeTateLatticeBase.Main

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]


structure gaussFieldModel (p : ℕ) [Fact p.Prime] (d : ℕ) where
  Ga : GaussField (completedMaxUnramified p) d
  Cl : CompletedAlgClosure p Ga.H
  PadicComplexEmbeddingPart : EquivariantPadicComplexEmbedding Cl Ga.iK
  reg : ∀ x : Ga.H, IsAlgebraic Ga.iK.fieldRange x → x ∈ Ga.iK.fieldRange

section Lem

variable {d : ℕ} (P : gaussFieldModel p d)

theorem isometry_gaussPoint_io : Isometry P.PadicComplexEmbeddingPart.io :=
  AddMonoidHomClass.isometry_of_norm P.PadicComplexEmbeddingPart.io P.PadicComplexEmbeddingPart.io_norm

theorem continuous_gaussPoint_io : Continuous P.PadicComplexEmbeddingPart.io := (isometry_gaussPoint_io P).continuous

theorem injective_gaussPoint_io : Function.Injective P.PadicComplexEmbeddingPart.io := (isometry_gaussPoint_io P).injective

theorem iH_isom : Isometry P.Cl.iH :=
  AddMonoidHomClass.isometry_of_norm P.Cl.iH P.Cl.iH_norm

def gaussPointHomogeneousCoords : Fin (d + 1) → P.Cl.F.Cp := Fin.cons 1 fun i => P.Cl.iH (P.Ga.ta i)

def embeddedPadicComplex : Subfield P.Cl.F.Cp := P.PadicComplexEmbeddingPart.io.fieldRange

def embeddedBaseField : Subfield P.Cl.F.Cp := (completedMaxUnramified p).map P.PadicComplexEmbeddingPart.io

def gaussAffineCoord : Fin (d + 0) → P.Cl.F.Cp := fun i => P.Cl.iH (P.Ga.ta i)

def gaussPointClosedField : Subfield P.Cl.F.Cp :=
  (Subfield.closure ((embeddedPadicComplex P : Set P.Cl.F.Cp) ∪ Set.range (gaussPointHomogeneousCoords P))).topologicalClosure

theorem embeddedPadicComplex_closed : IsClosed (embeddedPadicComplex P : Set P.Cl.F.Cp) := by
  have : (embeddedPadicComplex P : Set P.Cl.F.Cp) = Set.range P.PadicComplexEmbeddingPart.io := by
    ext x; simp [embeddedPadicComplex]
  rw [this]
  exact (isometry_gaussPoint_io P).isClosedEmbedding.isClosed_range

theorem embeddedBaseField_le_C : embeddedBaseField P ≤ embeddedPadicComplex P := by
  rintro x ⟨y, -, rfl⟩
  exact ⟨y, rfl⟩

theorem embeddedBaseField_eq (x : completedMaxUnramified p) : P.PadicComplexEmbeddingPart.io (x : ℂ_[p]) = P.Cl.iH (P.Ga.iK x) := P.PadicComplexEmbeddingPart.embeddingCompletedMaxUnramified x

end Lem

section Lem2

variable {d : ℕ} (P : gaussFieldModel p d)

theorem isAlgebraic_subfield_mono {F : Type*} [Field F] {K L : Subfield F} (h : K ≤ L) {y : F}
    (hy : IsAlgebraic K y) : IsAlgebraic L y := by
  obtain ⟨q, hq0, hq⟩ := hy
  refine ⟨q.map (Subfield.inclusion h),
    (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hq
  exact hq

instance embeddedPadicComplex_ac : IsAlgClosed (embeddedPadicComplex P) :=
  IsAlgClosed.of_ringEquiv ℂ_[p] (embeddedPadicComplex P) (P.PadicComplexEmbeddingPart.io.rangeRestrictFieldEquiv)

theorem embeddedPadicComplex_alg {y : P.Cl.F.Cp} (hy : IsAlgebraic (embeddedPadicComplex P) y) : y ∈ embeddedPadicComplex P := by
  have hi := minpoly.irreducible hy.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible (embeddedPadicComplex P) hi
  obtain ⟨z, hz⟩ := minpoly.mem_range_of_degree_eq_one (embeddedPadicComplex P) y h1
  rw [← hz]
  exact z.2

end Lem2

section Lem3

variable {d : ℕ} (P : gaussFieldModel p d)

theorem gaussModel_continuous_smul (σ : P.Cl.F.G) : Continuous fun x : P.Cl.F.Cp => σ • x :=
  (AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom P.Cl.F.Cp σ)
    (fun x => P.Cl.isom σ x)).continuous

def closedFixedSubfield (σ : P.Cl.F.G) : Subfield P.Cl.F.Cp where
  carrier := {x | σ • x = x}
  zero_mem' := smul_zero σ
  one_mem' := smul_one σ
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_add, ha, hb]
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_mul', ha, hb]
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_neg, ha]
  inv_mem' := fun a ha => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_inv'', ha]

theorem closedFixedSubfield_closed (σ : P.Cl.F.G) : IsClosed (closedFixedSubfield P σ : Set P.Cl.F.Cp) :=
  isClosed_eq (gaussModel_continuous_smul P σ) continuous_id

theorem gaussPointClosedField_le (T : Subfield P.Cl.F.Cp) (hT : IsClosed (T : Set P.Cl.F.Cp))
    (hC : ∀ x ∈ embeddedPadicComplex P, x ∈ T) (hta : ∀ j, gaussPointHomogeneousCoords P j ∈ T) : gaussPointClosedField P ≤ T :=
  Subfield.topologicalClosure_minimal _
    (Subfield.closure_le.2 (Set.union_subset hC (Set.range_subset_iff.2 hta))) hT

theorem norm_gauss_ta_eq_one (i : Fin d) : ‖P.Ga.ta i‖ = 1 := by
  have h := P.Ga.mono (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]
  have hb : ∀ I, ‖(MvPolynomial.X i : MvPolynomial (Fin d) (completedMaxUnramified p)).coeff I‖ ≤ 1 := fun I => by
    rw [CompatibilityTheory.MvPolynomial.coeff_X]; split_ifs <;> simp
  refine le_antisymm (ciSup_le hb) ?_
  have := le_ciSup ⟨1, Set.forall_mem_range.2 hb⟩ (Finsupp.single i 1)
  simpa using this

theorem gaussPointHomogeneousCoords_norm (j : Fin (d + 1)) : ‖gaussPointHomogeneousCoords P j‖ = 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [gaussPointHomogeneousCoords]
  · simp only [gaussPointHomogeneousCoords, Fin.cons_succ]
    rw [P.Cl.iH_norm, norm_gauss_ta_eq_one]

theorem gaussPointHomogeneousCoords_fix (σ : P.Cl.F.G) (j : Fin (d + 1)) : σ • gaussPointHomogeneousCoords P j = gaussPointHomogeneousCoords P j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [gaussPointHomogeneousCoords]
  · simp only [gaussPointHomogeneousCoords, Fin.cons_succ]
    exact P.Cl.fixH σ _

theorem iH_eval_mem_subfield (T : Subfield P.Cl.F.Cp) (hK : ∀ k : completedMaxUnramified p, P.PadicComplexEmbeddingPart.io (k : ℂ_[p]) ∈ T)
    (hy : ∀ i, P.Cl.iH (P.Ga.ta i) ∈ T) (Q : MvPolynomial (Fin d) (completedMaxUnramified p)) :
    P.Cl.iH (MvPolynomial.eval₂ P.Ga.iK P.Ga.ta Q) ∈ T := by
  rw [MvPolynomial.eval₂_comp_left]
  refine MvPolynomial.eval₂_mem (fun I _ => ?_) (fun i => hy i)
  rw [RingHom.comp_apply, ← embeddedBaseField_eq]
  exact hK _

theorem iH_mem_of_isClosed (T : Subfield P.Cl.F.Cp) (hT : IsClosed (T : Set P.Cl.F.Cp))
    (hK : ∀ k : completedMaxUnramified p, P.PadicComplexEmbeddingPart.io (k : ℂ_[p]) ∈ T)
    (hy : ∀ i, P.Cl.iH (P.Ga.ta i) ∈ T) (h : P.Ga.H) : P.Cl.iH h ∈ T := by
  refine hT.closure_subset_iff.2 (fun x hx => hx) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨Q1, Q2, hQ2, hQ⟩ := P.Ga.dense h ε hε
  refine ⟨P.Cl.iH (MvPolynomial.eval₂ P.Ga.iK P.Ga.ta Q1 / MvPolynomial.eval₂ P.Ga.iK P.Ga.ta Q2),
    ?_, ?_⟩
  · rw [map_div₀]
    exact div_mem (iH_eval_mem_subfield P T hK hy Q1) (iH_eval_mem_subfield P T hK hy Q2)
  · rw [dist_eq_norm, ← map_sub, P.Cl.iH_norm]
    exact hQ

theorem iH_le_F : P.Cl.iH.fieldRange ≤ gaussPointClosedField P := by
  rintro x ⟨h, rfl⟩
  refine iH_mem_of_isClosed P _ (Subfield.isClosed_topologicalClosure _) (fun k => ?_) (fun i => ?_) h
  · exact Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl ⟨k, rfl⟩))
  · refine Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨i.succ, ?_⟩))
    simp [gaussPointHomogeneousCoords]

theorem fix_gaussPointClosedField_of_fix_padicComplex (σ : P.Cl.F.G) (hσ : ∀ x ∈ embeddedPadicComplex P, σ • x = x) :
    ∀ x ∈ gaussPointClosedField P, σ • x = x :=
  fun x hx => gaussPointClosedField_le P (closedFixedSubfield P σ) (closedFixedSubfield_closed P σ) hσ (gaussPointHomogeneousCoords_fix P σ) hx

theorem res_smul_eq_of_fix_gaussPointClosedField (σ : P.Cl.F.G) (hσ : ∀ x ∈ gaussPointClosedField P, σ • x = x) (z : ℂ_[p]) :
    P.PadicComplexEmbeddingPart.res σ • z = z := by
  apply injective_gaussPoint_io P
  rw [← P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant]
  exact hσ _ (Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl ⟨z, rfl⟩)))

theorem isAlgebraic_embeddedBaseField_io {y : ℂ_[p]} (hy : IsAlgebraic (completedMaxUnramified p) y) :
    IsAlgebraic (embeddedBaseField P) (P.PadicComplexEmbeddingPart.io y) := by
  obtain ⟨q, hq0, hq⟩ := hy
  let φ : completedMaxUnramified p →+* embeddedBaseField P :=
    (P.PadicComplexEmbeddingPart.io.comp (completedMaxUnramified p).subtype).codRestrict _ (fun k => ⟨k, k.2, rfl⟩)
  have hφ : Function.Injective φ := fun a b h =>
    Subtype.ext (injective_gaussPoint_io P (congrArg Subtype.val h))
  refine ⟨q.map φ, (Polynomial.map_ne_zero_iff hφ).2 hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hq
  have : (algebraMap (embeddedBaseField P) P.Cl.F.Cp).comp φ =
      P.PadicComplexEmbeddingPart.io.comp (algebraMap (completedMaxUnramified p) ℂ_[p]) := by ext; rfl
  rw [this, ← Polynomial.hom_eval₂, hq, map_zero]

end Lem3

section Lem4

variable {d : ℕ} (P : gaussFieldModel p d)

theorem mem_topologicalClosure_of_approx {T : Subfield P.Cl.F.Cp} {x : P.Cl.F.Cp}
    (h : ∀ ε : ℝ, 0 < ε → ∃ z ∈ T, ‖x - z‖ < ε) : x ∈ T.topologicalClosure :=
  Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨z, hz, hxz⟩ := h ε hε
    exact ⟨z, hz, by rw [dist_eq_norm]; exact hxz⟩

theorem exists_approx_of_mem_topologicalClosure {T : Subfield P.Cl.F.Cp} {x : P.Cl.F.Cp} (hx : x ∈ T.topologicalClosure)
    (ε : ℝ) (hε : 0 < ε) : ∃ z ∈ T, ‖x - z‖ < ε := by
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 hx ε hε
  exact ⟨z, hz, by rw [← dist_eq_norm]; exact hxz⟩

def baseFieldEquivImage : completedMaxUnramified p ≃+* embeddedBaseField P :=
  RingEquiv.ofBijective ((P.PadicComplexEmbeddingPart.io.comp (completedMaxUnramified p).subtype).codRestrict (embeddedBaseField P)
    (fun k => Subfield.mem_map.2 ⟨k, k.2, rfl⟩))
    ⟨fun a b h => Subtype.ext (injective_gaussPoint_io P (congrArg Subtype.val h)),
     fun ⟨_, k, hk, rfl⟩ => ⟨⟨k, hk⟩, rfl⟩⟩

theorem baseFieldEquivImage_apply (k : completedMaxUnramified p) : (baseFieldEquivImage P k : P.Cl.F.Cp) = P.PadicComplexEmbeddingPart.io k := rfl

def imageToGaussFieldRange : embeddedBaseField P →+* P.Ga.iK.fieldRange :=
  (P.Ga.iK.rangeRestrictFieldEquiv : completedMaxUnramified p →+* P.Ga.iK.fieldRange).comp
    ((baseFieldEquivImage P).symm : embeddedBaseField P →+* completedMaxUnramified p)

theorem imageToGaussFieldRange_spec (k : embeddedBaseField P) : P.Cl.iH (imageToGaussFieldRange P k) = k := by
  obtain ⟨k0, rfl⟩ := (baseFieldEquivImage P).surjective k
  simp only [imageToGaussFieldRange, RingHom.coe_comp, Function.comp_apply, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  rw [baseFieldEquivImage_apply, P.PadicComplexEmbeddingPart.embeddingCompletedMaxUnramified]
  rfl

theorem imageToGaussFieldRange_inj : Function.Injective (imageToGaussFieldRange P) := fun a b h => by
  rw [← imageToGaussFieldRange_spec P a, ← imageToGaussFieldRange_spec P b, h] |> fun h' => Subtype.ext h'

theorem mem_embeddedBaseField_of_isAlgebraic (x : P.Cl.F.Cp) (hx : x ∈ P.Cl.iH.fieldRange)
    (hal : IsAlgebraic (embeddedBaseField P) x) : x ∈ embeddedBaseField P := by
  obtain ⟨h, rfl⟩ := hx
  obtain ⟨q, hq0, hq⟩ := hal
  have hh : IsAlgebraic P.Ga.iK.fieldRange h := by
    refine ⟨q.map (imageToGaussFieldRange P), (Polynomial.map_ne_zero_iff (imageToGaussFieldRange_inj P)).2 hq0, ?_⟩
    apply (iH_isom P).injective
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    rw [Polynomial.aeval_def] at hq
    have : (P.Cl.iH.comp (algebraMap P.Ga.iK.fieldRange P.Ga.H)).comp (imageToGaussFieldRange P) =
        algebraMap (embeddedBaseField P) P.Cl.F.Cp := by
      ext k; exact imageToGaussFieldRange_spec P k
    rw [this]
    exact hq
  obtain ⟨k, rfl⟩ := (RingHom.mem_fieldRange).1 (P.reg h hh)
  rw [← P.PadicComplexEmbeddingPart.embeddingCompletedMaxUnramified]
  exact ⟨k, k.2, rfl⟩

theorem gaussPointClosedField_le_alg : gaussPointClosedField P ≤ (Subfield.closure ((P.Cl.iH.fieldRange : Set P.Cl.F.Cp) ∪
    {w | IsAlgebraic (embeddedBaseField P) w})).topologicalClosure := by
  refine gaussPointClosedField_le P _ (Subfield.isClosed_topologicalClosure _) ?_ ?_
  · rintro x ⟨z, rfl⟩
    refine mem_topologicalClosure_of_approx P fun ε hε => ?_
    obtain ⟨y, hy, hzy⟩ := completedMaxUnramified_dense z ε hε
    exact ⟨P.PadicComplexEmbeddingPart.io y, Subfield.subset_closure (Or.inr (isAlgebraic_embeddedBaseField_io P hy)),
      by rw [← map_sub, P.PadicComplexEmbeddingPart.io_norm]; exact hzy⟩
  · intro j
    refine Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl ?_))
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [gaussPointHomogeneousCoords, Fin.cons_zero]; exact one_mem _
    · simp only [gaussPointHomogeneousCoords, Fin.cons_succ]; exact ⟨_, rfl⟩

theorem gaussPointClosedField_le_y : gaussPointClosedField P ≤ (Subfield.closure ((embeddedPadicComplex P : Set P.Cl.F.Cp) ∪
    Set.range (gaussAffineCoord P))).topologicalClosure := by
  refine gaussPointClosedField_le P _ (Subfield.isClosed_topologicalClosure _)
    (fun x hx => Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hx))) ?_
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [gaussPointHomogeneousCoords, Fin.cons_zero]; exact one_mem _
  · refine Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨i, ?_⟩))
    simp [gaussPointHomogeneousCoords, gaussAffineCoord]

end Lem4

section Lem5

variable {d : ℕ} (P : gaussFieldModel p d)

theorem gaussAffineCoord_norm (i : Fin (d + 0)) : ‖gaussAffineCoord P i‖ = 1 := by
  show ‖P.Cl.iH (P.Ga.ta i)‖ = 1
  rw [P.Cl.iH_norm, norm_gauss_ta_eq_one]

theorem bddAbove_range_norm_coeff {R : Type*} [NormedCommRing R] {n : ℕ} (Q : MvPolynomial (Fin n) R) :
    BddAbove (Set.range fun I => ‖Q.coeff I‖) := by
  refine (((Q.support.finite_toSet.image fun I => ‖Q.coeff I‖).union
    (Set.finite_singleton 0)).bddAbove).mono ?_
  rintro _ ⟨I, rfl⟩
  by_cases hI : I ∈ Q.support
  · exact Or.inl ⟨I, hI, rfl⟩
  · right
    simp [MvPolynomial.notMem_support_iff.1 hI]

theorem norm_eval_gaussAffineCoord_le (R : MvPolynomial (Fin (d + 0)) P.Cl.F.Cp) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ I, ‖R.coeff I‖ ≤ r) : ‖MvPolynomial.eval (gaussAffineCoord P) R‖ ≤ r := by
  rw [MvPolynomial.eval_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun I _ => ?_
  rw [norm_mul, norm_prod]
  simp only [norm_pow, gaussAffineCoord_norm, one_pow, Finset.prod_const_one, mul_one]
  exact h I

theorem norm_eval_gaussAffineCoord_eq_iSup (Q : MvPolynomial (Fin (d + 0)) P.Cl.F.Cp) (hQ : ∀ I, Q.coeff I ∈ embeddedPadicComplex P) :
    ‖MvPolynomial.eval (gaussAffineCoord P) Q‖ = ⨆ I, ‖Q.coeff I‖ := by
  have hbdd := bddAbove_range_norm_coeff Q
  apply le_antisymm
  · exact norm_eval_gaussAffineCoord_le P Q (Real.iSup_nonneg fun _ => norm_nonneg _) fun I => le_ciSup hbdd I
  by_cases hQ0 : Q = 0
  · subst hQ0
    simp
  obtain ⟨I0, hI0, hmax⟩ := Q.support.exists_max_image (fun I => ‖Q.coeff I‖)
    (Finset.nonempty_iff_ne_empty.2 (fun h => hQ0 (MvPolynomial.support_eq_empty.1 h)))
  have hsup : (⨆ I, ‖Q.coeff I‖) = ‖Q.coeff I0‖ := by
    refine le_antisymm (ciSup_le fun I => ?_) (le_ciSup hbdd I0)
    by_cases hI : I ∈ Q.support
    · exact hmax I hI
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hI, norm_zero]
      exact norm_nonneg _
  rw [hsup]
  have hlam : Q.coeff I0 ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 hI0
  have hlpos : 0 < ‖Q.coeff I0‖ := norm_pos_iff.2 hlam
  have hlamC : (Q.coeff I0)⁻¹ ∈ embeddedPadicComplex P := inv_mem (hQ I0)
  choose z hz using fun I => (RingHom.mem_fieldRange).1 (mul_mem hlamC (hQ I))
  have hz1 : ∀ I, ‖z I‖ ≤ 1 := fun I => by
    rw [← P.PadicComplexEmbeddingPart.io_norm, hz, norm_mul, norm_inv, inv_mul_le_iff₀ hlpos, mul_one]
    by_cases hI : I ∈ Q.support
    · exact hmax I hI
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hI, norm_zero]; exact norm_nonneg _
  choose b hbK hb using fun I => exists_completedMaxUnramified_norm_sub_lt_one (z I) (hz1 I)
  let B0 : MvPolynomial (Fin d) (completedMaxUnramified p) :=
    ∑ I ∈ Q.support, MvPolynomial.monomial I ⟨b I, hbK I⟩
  have hB0 : ∀ I, B0.coeff I = if I ∈ Q.support then ⟨b I, hbK I⟩ else 0 := fun I => by
    simp only [B0, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  let Bc : MvPolynomial (Fin (d + 0)) P.Cl.F.Cp := B0.map (P.PadicComplexEmbeddingPart.io.comp (completedMaxUnramified p).subtype)
  have hBc : MvPolynomial.eval (gaussAffineCoord P) Bc = P.Cl.iH (MvPolynomial.eval₂ P.Ga.iK P.Ga.ta B0) := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval₂_comp_left]
    congr 1
    ext k
    exact P.PadicComplexEmbeddingPart.embeddingCompletedMaxUnramified k
  have hz0 : ‖z I0‖ = 1 := by
    rw [← P.PadicComplexEmbeddingPart.io_norm, hz, norm_mul, norm_inv, inv_mul_cancel₀ hlpos.ne']
  have hb0 : ‖b I0‖ = 1 := by
    have h1 : ‖b I0 - z I0‖ < ‖z I0‖ := by rw [hz0, norm_sub_rev]; exact hb I0
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne'
    rw [add_sub_cancel, max_eq_left h1.le] at this
    rw [this, hz0]
  have hBge : 1 ≤ ‖MvPolynomial.eval (gaussAffineCoord P) Bc‖ := by
    rw [hBc, P.Cl.iH_norm, P.Ga.mono]
    refine le_trans ?_ (le_ciSup (bddAbove_range_norm_coeff B0) I0)
    rw [hB0, if_pos hI0, norm_coe_completedMaxUnramified]
    exact hb0.ge
  set r := Q.support.sup' (Finset.nonempty_iff_ne_empty.2
    (fun h => hQ0 (MvPolynomial.support_eq_empty.1 h))) (fun I => ‖z I - b I‖) with hr
  have hr1 : r < 1 := (Finset.sup'_lt_iff _).2 fun I _ => hb I
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (Finset.le_sup' (fun I => ‖z I - b I‖) hI0)
  have hdiff : ‖MvPolynomial.eval (gaussAffineCoord P) (MvPolynomial.C (Q.coeff I0)⁻¹ * Q - Bc)‖ ≤ r := by
    refine norm_eval_gaussAffineCoord_le P _ hr0 fun I => ?_
    rw [CompatibilityTheory.MvPolynomial.coeff_sub, CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_map, hB0]
    by_cases hI : I ∈ Q.support
    · rw [if_pos hI, ← hz]
      simp only [RingHom.coe_comp, Function.comp_apply, Subfield.coe_subtype]
      rw [← map_sub, P.PadicComplexEmbeddingPart.io_norm]
      exact Finset.le_sup' (fun I => ‖z I - b I‖) hI
    · rw [if_neg hI, CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hI, mul_zero, map_zero, sub_zero, norm_zero]
      exact hr0
  have hQ' : MvPolynomial.eval (gaussAffineCoord P) (MvPolynomial.C (Q.coeff I0)⁻¹ * Q) =
      (Q.coeff I0)⁻¹ * MvPolynomial.eval (gaussAffineCoord P) Q := by
    rw [map_mul, MvPolynomial.eval_C]
  by_contra hlt
  push Not at hlt
  have h1 : ‖MvPolynomial.eval (gaussAffineCoord P) (MvPolynomial.C (Q.coeff I0)⁻¹ * Q)‖ < 1 := by
    rw [hQ', norm_mul, norm_inv, inv_mul_lt_iff₀ hlpos, mul_one]
    exact hlt
  have h2 : MvPolynomial.eval (gaussAffineCoord P) Bc =
      MvPolynomial.eval (gaussAffineCoord P) (MvPolynomial.C (Q.coeff I0)⁻¹ * Q) -
        MvPolynomial.eval (gaussAffineCoord P) (MvPolynomial.C (Q.coeff I0)⁻¹ * Q - Bc) := by
    rw [map_sub, sub_sub_cancel]
  have h3 : ∀ u v : P.Cl.F.Cp, ‖u - v‖ ≤ max ‖u‖ ‖v‖ := fun u v => by
    have := IsUltrametricDist.norm_add_le_max u (-v)
    rwa [← sub_eq_add_neg, norm_neg] at this
  have h4 := h3 (MvPolynomial.eval (gaussAffineCoord P) (MvPolynomial.C (Q.coeff I0)⁻¹ * Q))
    (MvPolynomial.eval (gaussAffineCoord P) (MvPolynomial.C (Q.coeff I0)⁻¹ * Q - Bc))
  rw [← h2] at h4
  linarith [max_lt h1 (hdiff.trans_lt hr1), hBge, h4]

end Lem5

section Lem6

variable {d : ℕ} (P : gaussFieldModel p d)

theorem norm_sum_mul_gaussPoint_eq_iSup (a : Fin (d + 1) → P.Cl.F.Cp) (ha : ∀ j, a j ∈ embeddedPadicComplex P) :
    ‖∑ j, a j * gaussPointHomogeneousCoords P j‖ = ⨆ j, ‖a j‖ := by
  have hbdd : BddAbove (Set.range fun j => ‖a j‖) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (Real.iSup_nonneg fun _ => norm_nonneg _) fun j _ => ?_
    rw [norm_mul, gaussPointHomogeneousCoords_norm, mul_one]
    exact le_ciSup hbdd j
  · let L : MvPolynomial (Fin (d + 0)) P.Cl.F.Cp :=
      MvPolynomial.C (a 0) + ∑ i : Fin d, MvPolynomial.C (a i.succ) * MvPolynomial.X i
    have hev : MvPolynomial.eval (gaussAffineCoord P) L = ∑ j, a j * gaussPointHomogeneousCoords P j := by
      rw [Fin.sum_univ_succ]
      simp [L, gaussPointHomogeneousCoords, gaussAffineCoord]
    have hcoef : ∀ I, L.coeff I ∈ embeddedPadicComplex P := fun I => by
      simp only [L, MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C, MvPolynomial.coeff_X]
      refine add_mem ?_ (sum_mem fun i _ => mul_mem (ha _) ?_)
      · split_ifs
        · exact ha 0
        · exact zero_mem _
      · split_ifs
        · exact one_mem _
        · exact zero_mem _
    rw [← hev, norm_eval_gaussAffineCoord_eq_iSup P L hcoef]
    refine ciSup_le fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · refine le_trans (le_of_eq ?_) (le_ciSup (bddAbove_range_norm_coeff L) 0)
      simp [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · refine le_trans (le_of_eq ?_) (le_ciSup (bddAbove_range_norm_coeff L) (Finsupp.single i 1))
      have hs : ∀ k : Fin d, (Finsupp.single k 1 = Finsupp.single i 1) ↔ k = i :=
        fun k => Finsupp.single_left_inj one_ne_zero
      simp [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        MvPolynomial.coeff_C, hs]
      rw [if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, zero_add]

def finiteExtTotallyRamified : Prop :=
  ∀ E : IntermediateField (embeddedBaseField P) P.Cl.F.Cp, FiniteDimensional (embeddedBaseField P) E →
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧
      (∃ π ∈ embeddedBaseField P, ‖π‖ = ‖vp‖ ^ Module.finrank (embeddedBaseField P) E) ∧
      (∀ x ∈ embeddedBaseField P, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank (embeddedBaseField P) E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank (embeddedBaseField P) E) → P.Cl.F.Cp, (∀ i, a i ∈ embeddedBaseField P) ∧
        z = ∑ i, a i * vp ^ (i : ℕ))

def finiteGaloisGroupsFromGroup : Prop :=
  ∀ (L : IntermediateField (embeddedBaseField P) P.Cl.F.Cp), FiniteDimensional (embeddedBaseField P) L →
    IsGalois (embeddedBaseField P) L →
    ∀ e : L ≃ₐ[embeddedBaseField P] L, ∃ σ : P.Cl.F.G, ∀ y : L, σ • (y : P.Cl.F.Cp) = (e y : P.Cl.F.Cp)

end Lem6

section Lem7

variable {d : ℕ} (P : gaussFieldModel p d)

def gaussAlgClCompositum : Subfield P.Cl.F.Cp :=
  Subfield.closure ((P.Cl.iH.fieldRange : Set P.Cl.F.Cp) ∪
    Set.range fun a : PadicAlgCl p => P.PadicComplexEmbeddingPart.io (a : ℂ_[p]))

theorem gaussAlgClCompositum_alg (x : P.Cl.F.Cp) (hx : x ∈ gaussAlgClCompositum P) : IsAlgebraic P.Cl.iH.fieldRange x := by
  have hle : gaussAlgClCompositum P ≤ (algebraicClosure P.Cl.iH.fieldRange P.Cl.F.Cp).toSubfield := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · intro y hy
      exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨y, hy⟩ : P.Cl.iH.fieldRange))
    · rintro _ ⟨a, rfl⟩
      refine mem_algebraicClosure_iff.2 ?_
      obtain ⟨q, hq0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a
      let φ : ℚ_[p] →+* P.Cl.iH.fieldRange :=
        (P.PadicComplexEmbeddingPart.io.comp (algebraMap ℚ_[p] ℂ_[p])).codRestrict _ (fun r => by
          rw [RingHom.comp_apply]
          have := P.PadicComplexEmbeddingPart.embeddingCompletedMaxUnramified ⟨_, algebraMap_mem_completedMaxUnramified r⟩
          rw [this]
          exact ⟨_, rfl⟩)
      refine ⟨q.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hq0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have : (algebraMap P.Cl.iH.fieldRange P.Cl.F.Cp).comp φ =
          P.PadicComplexEmbeddingPart.io.comp (algebraMap ℚ_[p] ℂ_[p]) := by ext; rfl
      rw [this, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, PadicComplex.coe_eq,
        Polynomial.aeval_algebraMap_apply, hq, map_zero, map_zero]
  exact mem_algebraicClosure_iff.1 (hle hx)

theorem gaussPointClosedField_le_M : gaussPointClosedField P ≤ (gaussAlgClCompositum P).topologicalClosure := by
  refine gaussPointClosedField_le P _ (Subfield.isClosed_topologicalClosure _) ?_ ?_
  · rintro x ⟨z, rfl⟩
    refine mem_topologicalClosure_of_approx P fun ε hε => ?_
    obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt z hε
    refine ⟨P.PadicComplexEmbeddingPart.io (a : ℂ_[p]), Subfield.subset_closure (Or.inr ⟨a, rfl⟩), ?_⟩
    rw [← map_sub, P.PadicComplexEmbeddingPart.io_norm, ← dist_eq_norm]
    exact ha
  · intro j
    refine Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl ?_))
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [gaussPointHomogeneousCoords, Fin.cons_zero]; exact one_mem _
    · simp only [gaussPointHomogeneousCoords, Fin.cons_succ]; exact ⟨_, rfl⟩

theorem gaussAlgClCompositum_le_F : gaussAlgClCompositum P ≤ gaussPointClosedField P :=
  Subfield.closure_le.2 (Set.union_subset (fun x hx => iH_le_F P hx)
    (by rintro _ ⟨a, rfl⟩
        exact Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))))

theorem galois_exists_smul_eq_algEquiv_gaussPointClosedField (L : IntermediateField (gaussPointClosedField P) P.Cl.F.Cp)
    (hL : FiniteDimensional (gaussPointClosedField P) L) (hG : IsGalois (gaussPointClosedField P) L)
    (e : L ≃ₐ[gaussPointClosedField P] L) : ∃ σ : P.Cl.F.G, (∀ x ∈ gaussPointClosedField P, σ • x = x) ∧
      ∀ y : L, σ • (y : P.Cl.F.Cp) = (e y : P.Cl.F.Cp) := by
  have hF : ((gaussPointClosedField P : Subfield P.Cl.F.Cp) : Set P.Cl.F.Cp) = closure (gaussAlgClCompositum P : Set P.Cl.F.Cp) :=
    le_antisymm (gaussPointClosedField_le_M P) (Subfield.topologicalClosure_minimal _ (gaussAlgClCompositum_le_F P)
      (Subfield.isClosed_topologicalClosure _))
  obtain ⟨σ, hσM, hσe⟩ := P.Cl.galM (gaussAlgClCompositum P) (fun x hx => Subfield.subset_closure (Or.inl hx))
    (gaussAlgClCompositum_alg P) (gaussPointClosedField P) hF L hL hG e
  refine ⟨σ, fun x hx => ?_, hσe⟩
  have : (gaussAlgClCompositum P).topologicalClosure ≤ closedFixedSubfield P σ :=
    Subfield.topologicalClosure_minimal _ (fun y hy => hσM y hy) (closedFixedSubfield_closed P σ)
  exact this (gaussPointClosedField_le_M P hx)

def embeddedResidueFieldAlgClosed : Prop :=
  ∀ P0 : Polynomial (embeddedBaseField P), P0.Monic → 0 < P0.natDegree →
    (∀ i, ‖(P0.coeff i : P.Cl.F.Cp)‖ ≤ 1) →
    ∃ x ∈ embeddedBaseField P, ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P0‖ < 1

end Lem7

section Mk

variable {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}


def gaussBaseOfModel (P : gaussFieldModel p d) (hT : finiteExtTotallyRamified P) (hG : finiteGaloisGroupsFromGroup P) (hR : embeddedResidueFieldAlgClosed P)
    (hHT : isHodgeTateDatum p d e act c up) (N : ℕ) :
    W4Base p P.Cl.F.Cp P.Cl.F.G where
  norm_p := by
    rw [← map_natCast P.PadicComplexEmbeddingPart.io p, P.PadicComplexEmbeddingPart.io_norm]
    exact (rankOneBaseCp p).norm_p
  isom := P.Cl.isom
  G_compact := P.Cl.compact
  orbit_cont := P.Cl.orbit_cont
  ι := P.PadicComplexEmbeddingPart.io.comp (rankOneBaseCp p).ι
  ι_cont := (continuous_gaussPoint_io P).comp (rankOneBaseCp p).ι_cont
  C := embeddedPadicComplex P
  C_closed := embeddedPadicComplex_closed P
  C_stable := by
    rintro σ x ⟨y, rfl⟩
    rw [P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant]
    exact ⟨_, rfl⟩
  F' := gaussPointClosedField P
  F'_closed := Subfield.isClosed_topologicalClosure _
  C_le_F' := fun x hx => Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl hx))
  F'_stable := fun σ x hx => gaussPointClosedField_le P ((gaussPointClosedField P).comap (MulSemiringAction.toRingHom _ _ σ))
    ((Subfield.isClosed_topologicalClosure _).preimage (gaussModel_continuous_smul P σ))
    (fun y hy => by
      obtain ⟨z, rfl⟩ := hy
      show σ • P.PadicComplexEmbeddingPart.io z ∈ gaussPointClosedField P
      rw [P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant]
      exact Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩)))
    (fun j => by
      show σ • gaussPointHomogeneousCoords P j ∈ gaussPointClosedField P
      rw [gaussPointHomogeneousCoords_fix]
      exact Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))) hx
  dense_alg := fun x ε hε => by
    obtain ⟨y, hy, hxy⟩ := P.Cl.dense_alg x ε hε
    exact ⟨y, isAlgebraic_subfield_mono (iH_le_F P) hy, hxy⟩
  galois := fun L hL hG e => galois_exists_smul_eq_algEquiv_gaussPointClosedField P L hL hG e
  chi := (inertiaCyclotomicChar p).comp P.PadicComplexEmbeddingPart.res
  chi_cont := (inertiaCyclotomicChar_cont (p := p)).comp P.PadicComplexEmbeddingPart.res_cont
  chi_cyc := fun n ζ hζ σ => by
    have hpn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
    have hal : IsAlgebraic (embeddedPadicComplex P) ζ :=
      ⟨Polynomial.X ^ (p ^ n) - 1, Polynomial.X_pow_sub_C_ne_zero hpn 1, by simp [hζ]⟩
    obtain ⟨z, rfl⟩ := (RingHom.mem_fieldRange).1 (embeddedPadicComplex_alg P hal)
    have hz : z ^ (p ^ n) = 1 := injective_gaussPoint_io P (by rw [map_pow, map_one, hζ])
    rw [P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant, inertiaCyclotomicChar_cyc n z hz, map_pow]
    rfl
  chi_eq_one_of_fixes := fun σ hσ => inertiaCyclotomicChar_triv _ (res_smul_eq_of_fix_gaussPointClosedField P σ hσ)
  h := d + 1 + e
  act := act.comp P.PadicComplexEmbeddingPart.res
  act_lat := fun σ => hHT.1 (P.PadicComplexEmbeddingPart.res σ)
  act_cont := fun a => (hHT.2.1 a).comp P.PadicComplexEmbeddingPart.res_cont
  act_eq_self_of_fixes := fun σ hσ a => by
    have h1 : P.PadicComplexEmbeddingPart.res σ = 1 := AbsoluteGrothendieck.MultivariableSenOperator.Base.padicInertia_eq_one_of_smul_eq _ (res_smul_eq_of_fix_gaussPointClosedField P σ hσ)
    show act (P.PadicComplexEmbeddingPart.res σ) a = a
    rw [h1, map_one]
    rfl
  d := d
  e := e
  c := fun j => (P.PadicComplexEmbeddingPart.io : ℂ_[p] →+ P.Cl.F.Cp).comp (c j)
  c_cont := fun j => (continuous_gaussPoint_io P).comp (hHT.2.2.1 j)
  c_mem := fun j a => ⟨c j a, rfl⟩
  c_inj := fun a ha => hHT.2.2.2.2.1 a fun j => injective_gaussPoint_io P (by simpa using ha j)
  c_equiv := fun σ j a => by
    show P.PadicComplexEmbeddingPart.io (c j (act (P.PadicComplexEmbeddingPart.res σ) a)) = P.PadicComplexEmbeddingPart.io ((rankOneBaseCp p).ι
      ((inertiaCyclotomicChar p (P.PadicComplexEmbeddingPart.res σ) : ℤ_[p]ˣ) : ℤ_[p])) * σ • P.PadicComplexEmbeddingPart.io (c j a)
    rw [hHT.2.2.2.2.2.1, map_mul, P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant]
  up := fun l => (P.PadicComplexEmbeddingPart.io : ℂ_[p] →+ P.Cl.F.Cp).comp (up l)
  up_cont := fun l => (continuous_gaussPoint_io P).comp (hHT.2.2.2.1 l)
  up_mem := fun l a => ⟨up l a, rfl⟩
  up_equiv := fun σ l a => by
    show P.PadicComplexEmbeddingPart.io (up l (act (P.PadicComplexEmbeddingPart.res σ) a)) = σ • P.PadicComplexEmbeddingPart.io (up l a)
    rw [hHT.2.2.2.2.2.2.1, P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant]
  ta := gaussPointHomogeneousCoords P
  K' := embeddedBaseField P
  K'_closed := by
    rw [embeddedBaseField, Subfield.coe_map]
    exact (isometry_gaussPoint_io P).isClosedEmbedding.isClosedMap _ (completedMaxUnramified_closed p)
  K'_le_C := embeddedBaseField_le_C P
  K'_fix := by
    rintro σ x ⟨k, hk, rfl⟩
    show σ • P.PadicComplexEmbeddingPart.io k = P.PadicComplexEmbeddingPart.io k
    rw [show P.PadicComplexEmbeddingPart.io k = P.Cl.iH (P.Ga.iK ⟨k, hk⟩) from P.PadicComplexEmbeddingPart.embeddingCompletedMaxUnramified ⟨k, hk⟩]
    exact P.Cl.fixH σ _
  K'_discrete := by
    obtain ⟨π, hπ, h0, h1, h2⟩ := discrete_of (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).K0_discrete
    refine ⟨P.PadicComplexEmbeddingPart.io π, ⟨π, hπ, rfl⟩, by rwa [P.PadicComplexEmbeddingPart.io_norm], by rwa [P.PadicComplexEmbeddingPart.io_norm], ?_⟩
    rintro x ⟨k, hk, rfl⟩ hx
    obtain ⟨n, hn⟩ := h2 k hk (fun h => hx (by simp [h]))
    exact ⟨n, by rw [P.PadicComplexEmbeddingPart.io_norm, P.PadicComplexEmbeddingPart.io_norm, hn]⟩
  vr := 1
  vr' := fun _ => (p : P.Cl.F.Cp) ^ N
  varrho_mem := one_mem _
  vr'_mem := fun _ => pow_mem (natCast_mem _ p) N
  baseElementNeZero := one_ne_zero
  vr'_ne := fun _ => pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  K'_res := hR
  KPrimeExtensionsTotallyRamified := hT
  C_alg := fun y hy => embeddedPadicComplex_alg P (isAlgebraic_subfield_mono (embeddedBaseField_le_C P) hy)
  C_dense := by
    rintro x ⟨z, rfl⟩ ε hε
    obtain ⟨y, hy, hzy⟩ := completedMaxUnramified_dense z ε hε
    exact ⟨P.PadicComplexEmbeddingPart.io y, isAlgebraic_embeddedBaseField_io P hy, by rw [← map_sub, P.PadicComplexEmbeddingPart.io_norm]; exact hzy⟩
  C_algClosed := fun Q hQ => IsAlgClosed.exists_root Q (by
    intro h0; rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hQ)] at h0
    exact absurd h0 (by exact_mod_cast hQ.ne'))
  h_eq := rfl
  ht_indep := by
    intro lc lu hc hu hl
    choose l0 hl0 using fun j => (RingHom.mem_fieldRange).1 (hc j)
    choose m0 hm0 using fun l => (RingHom.mem_fieldRange).1 (hu l)
    have key : ∀ a, ∑ j, l0 j * c j a + ∑ l, m0 l * up l a = 0 := fun a => by
      apply injective_gaussPoint_io P
      rw [map_zero, map_add, map_sum, map_sum]
      simp only [map_mul, hl0, hm0]
      exact hl a
    obtain ⟨h1, h2⟩ := hHT.2.2.2.2.2.2.2 l0 m0 key
    exact ⟨funext fun j => by rw [← hl0 j, h1]; simp, funext fun l => by rw [← hm0 l, h2]; simp⟩
  galK := hG
  m2 := 0
  y := gaussAffineCoord P
  y_ne := fun i h => by
    have := norm_gauss_ta_eq_one P i
    rw [← P.Cl.iH_norm] at this
    change P.Cl.iH (P.Ga.ta i) = 0 at h
    rw [h, norm_zero] at this
    exact zero_ne_one this
  y_z := fun i => Subfield.subset_closure (Or.inr ⟨i.succ, by simp [gaussPointHomogeneousCoords, gaussAffineCoord]⟩)
  pointCoordAlgebraic := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [gaussPointHomogeneousCoords, Fin.cons_zero]
      exact isAlgebraic_one
    · have hm : gaussPointHomogeneousCoords P i.succ ∈ Subfield.closure ((embeddedBaseField P : Set P.Cl.F.Cp) ∪
          Set.range fun i : Fin d => gaussAffineCoord P (Fin.castAdd 0 i)) :=
        Subfield.subset_closure (Or.inr ⟨i, by simp [gaussPointHomogeneousCoords, gaussAffineCoord]⟩)
      exact isAlgebraic_algebraMap (⟨_, hm⟩ : Subfield.closure _)
  y_gauss := fun i => i.elim0
  y_indep := fun n hn _ => funext fun i => hn i (by
    show ‖P.Cl.iH (P.Ga.ta i)‖ = 1
    rw [P.Cl.iH_norm, norm_gauss_ta_eq_one])
  y_monomial := fun Q hQ => by
    simp only [gaussAffineCoord_norm, one_pow, Finset.prod_const_one, mul_one]
    exact norm_eval_gaussAffineCoord_eq_iSup P Q fun I => embeddedBaseField_le_C P (hQ I)
  y_monomialC := fun Q hQ => by
    simp only [gaussAffineCoord_norm, one_pow, Finset.prod_const_one, mul_one]
    exact norm_eval_gaussAffineCoord_eq_iSup P Q hQ
  Ph0 := P.Cl.iH.fieldRange
  Ph0_closed := by
    have : (P.Cl.iH.fieldRange : Set P.Cl.F.Cp) = Set.range P.Cl.iH := by ext x; simp
    rw [this]
    exact (iH_isom P).isClosedEmbedding.isClosed_range
  Ph0_gen := Subfield.closure_le.2 (Set.union_subset
    (by rintro x ⟨k, hk, rfl⟩; exact ⟨P.Ga.iK ⟨k, hk⟩, (P.PadicComplexEmbeddingPart.embeddingCompletedMaxUnramified ⟨k, hk⟩).symm⟩)
    (by rintro x ⟨i, rfl⟩; exact ⟨_, rfl⟩))
  Ph0_dense := by
    rintro x ⟨h, rfl⟩ ε hε
    obtain ⟨Q1, Q2, hQ2, hQ⟩ := P.Ga.dense h ε hε
    have hK : ∀ k : completedMaxUnramified p, P.PadicComplexEmbeddingPart.io (k : ℂ_[p]) ∈ Subfield.closure ((embeddedBaseField P : Set P.Cl.F.Cp) ∪
        Set.range (gaussAffineCoord P)) := fun k => Subfield.subset_closure (Or.inl ⟨k, k.2, rfl⟩)
    have hy : ∀ i, P.Cl.iH (P.Ga.ta i) ∈ Subfield.closure ((embeddedBaseField P : Set P.Cl.F.Cp) ∪
        Set.range (gaussAffineCoord P)) := fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
    refine ⟨P.Cl.iH (MvPolynomial.eval₂ P.Ga.iK P.Ga.ta Q1 / MvPolynomial.eval₂ P.Ga.iK P.Ga.ta Q2),
      ?_, ?_⟩
    · rw [map_div₀]
      exact div_mem (iH_eval_mem_subfield P _ hK hy Q1) (iH_eval_mem_subfield P _ hK hy Q2)
    · rw [← map_sub, P.Cl.iH_norm]
      exact hQ
  H' := P.Cl.iH.fieldRange
  Hgen := ∅
  HgenIsAlgebraic := fun x hx => absurd hx (Finset.notMem_empty x)
  H'_eq := by rw [Finset.coe_empty, Set.union_empty, Subfield.closure_eq]
  H'_reg := fun x hx hal => mem_embeddedBaseField_of_isAlgebraic P x hx hal
  H'_fix := by rintro σ x ⟨y, rfl⟩; exact P.Cl.fixH σ y
  H'_le_F' := iH_le_F P
  F'_dense := fun x hx ε hε => exists_approx_of_mem_topologicalClosure P (gaussPointClosedField_le_alg P hx) ε hε
  F'_fin := ⟨{1}, fun x hx => by
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx; rw [hx]; exact one_mem _, fun x hx =>
    ⟨fun _ => x, fun _ _ ε hε => exists_approx_of_mem_topologicalClosure P (gaussPointClosedField_le_y P hx) ε hε, by simp⟩⟩
  pointCoordMem := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [gaussPointHomogeneousCoords, Fin.cons_zero]; exact one_mem _
    · simp only [gaussPointHomogeneousCoords, Fin.cons_succ]; exact ⟨_, rfl⟩
  auxiliary_zero_case := rfl
  tau_linearIndependent := fun a ha h0 => by
    have h1 := norm_sum_mul_gaussPoint_eq_iSup P a fun j => embeddedBaseField_le_C P (ha j)
    rw [h0, norm_zero] at h1
    funext j
    have h2 : ‖a j‖ ≤ ⨆ j, ‖a j‖ := le_ciSup (Set.finite_range fun j => ‖a j‖).bddAbove j
    rw [← h1] at h2
    exact norm_le_zero_iff.1 h2

end Mk

section Over

variable {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
  {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}

def gaussBaseLiesOver (P : gaussFieldModel p d) (hT : finiteExtTotallyRamified P) (hG : finiteGaloisGroupsFromGroup P) (hR : embeddedResidueFieldAlgClosed P) (hHT : isHodgeTateDatum p d e act c up) (N : ℕ) :
    baseLyingOverHodgeTateDatum d e act c up (gaussBaseOfModel P hT hG hR hHT N) where
  io := P.PadicComplexEmbeddingPart.io
  io_norm := P.PadicComplexEmbeddingPart.io_norm
  memIffMemRangeEmbedding := fun y => RingHom.mem_fieldRange
  res := P.PadicComplexEmbeddingPart.res
  res_cont := P.PadicComplexEmbeddingPart.res_cont
  res_onto := P.PadicComplexEmbeddingPart.res_onto
  io_equiv := P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant
  chi_eq := fun σ => rfl
  ι_eq := fun a => rfl
  hd := rfl
  he := rfl
  hh := rfl
  act_eq := fun σ a => rfl
  c_eq := fun j a => rfl
  up_eq := fun l a => rfl
  smul_parameter_eq := fun σ j => gaussPointHomogeneousCoords_fix P σ j
  De_of := fun σ hσ => fix_gaussPointClosedField_of_fix_padicComplex P σ hσ

theorem norm_gaussBaseOfModel_ta (P : gaussFieldModel p d) (hT : finiteExtTotallyRamified P) (hG : finiteGaloisGroupsFromGroup P) (hR : embeddedResidueFieldAlgClosed P) (hHT : isHodgeTateDatum p d e act c up) (N : ℕ)
    (j : Fin (d + 1)) : ‖(gaussBaseOfModel P hT hG hR hHT N).ta j‖ = 1 := gaussPointHomogeneousCoords_norm P j

theorem gaussBaseOfModel_taAreMonomialVariables (P : gaussFieldModel p d) (hT : finiteExtTotallyRamified P) (hG : finiteGaloisGroupsFromGroup P) (hR : embeddedResidueFieldAlgClosed P) (hHT : isHodgeTateDatum p d e act c up) (N : ℕ) :
    (gaussBaseOfModel P hT hG hR hHT N).taAreMonomialVariables := fun i => by
  show gaussAffineCoord P (Fin.castAdd 0 i) = gaussPointHomogeneousCoords P i.succ
  simp only [gaussPointHomogeneousCoords, gaussAffineCoord]
  rfl

theorem norm_gaussBaseOfModel_be (P : gaussFieldModel p d) (hT : finiteExtTotallyRamified P) (hG : finiteGaloisGroupsFromGroup P) (hR : embeddedResidueFieldAlgClosed P)
    (hHT : isHodgeTateDatum p d e act c up) (N : ℕ)
    (a : padicRationalSpace p (d + 1 + e)) : ‖(gaussBaseOfModel P hT hG hR hHT N).be a‖ = ⨆ j, ‖c j a‖ := by
  have := norm_sum_mul_gaussPoint_eq_iSup P (fun j => P.PadicComplexEmbeddingPart.io (c j a)) fun j => ⟨c j a, rfl⟩
  simp only [P.PadicComplexEmbeddingPart.io_norm] at this
  exact this

def coordinateNormBounds (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∃ M : ℝ, 0 ≤ M ∧
    ∀ a : padicRationalSpace p (d + 1 + e), m * ‖a‖ ≤ (⨆ j, ‖c j a‖) ∧ ∀ l, ‖up l a‖ ≤ M * ‖a‖

theorem exists_gaussBase_dominated (P : gaussFieldModel p d) (hT : finiteExtTotallyRamified P) (hG : finiteGaloisGroupsFromGroup P) (hR : embeddedResidueFieldAlgClosed P)
    (hHT : isHodgeTateDatum p d e act c up) (hB : coordinateNormBounds c up) :
    ∃ N : ℕ, (gaussBaseOfModel P hT hG hR hHT N).sDom := by
  obtain ⟨m, hm, M, -, hb⟩ := hB
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / m) hp1
  refine ⟨N, fun a l => ?_⟩
  have hpos : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (by linarith) N
  have hnp : ‖(p : P.Cl.F.Cp)‖ = (p : ℝ)⁻¹ := (gaussBaseOfModel P hT hG hR hHT N).norm_p
  have e1 : ‖(gaussBaseOfModel P hT hG hR hHT N).vr' l‖ = ((p : ℝ) ^ N)⁻¹ := by
    change ‖(p : P.Cl.F.Cp) ^ N‖ = _
    rw [norm_pow, hnp, inv_pow]
  have e2 : ‖(gaussBaseOfModel P hT hG hR hHT N).up l a‖ = ‖up l a‖ := P.PadicComplexEmbeddingPart.io_norm _
  have e3 : ‖(gaussBaseOfModel P hT hG hR hHT N).vr‖ = 1 := norm_one
  rw [e1, e2, e3, one_mul, norm_gaussBaseOfModel_be P hT hG hR hHT N a, inv_mul_le_iff₀ hpos]
  have h2 : M ≤ (p : ℝ) ^ N * m := by
    rw [div_lt_iff₀ hm] at hN
    linarith
  calc ‖up l a‖ ≤ M * ‖a‖ := (hb a).2 l
    _ ≤ ((p : ℝ) ^ N * m) * ‖a‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg a)
    _ = (p : ℝ) ^ N * (m * ‖a‖) := mul_assoc _ _ _
    _ ≤ (p : ℝ) ^ N * (⨆ j, ‖c j a‖) := mul_le_mul_of_nonneg_left ((hb a).1) hpos.le

theorem gaussBaseOfModel_gnorm_eq (P : gaussFieldModel p d) (hT : finiteExtTotallyRamified P) (hG : finiteGaloisGroupsFromGroup P) (hR : embeddedResidueFieldAlgClosed P)
    (hHT : isHodgeTateDatum p d e act c up) (N : ℕ) (hN : (gaussBaseOfModel P hT hG hR hHT N).sDom)
    (a : padicRationalSpace p (gaussBaseOfModel P hT hG hR hHT N).h) :
    (gaussBaseOfModel P hT hG hR hHT N).gnorm a = ‖(gaussBaseOfModel P hT hG hR hHT N).be a‖ := by
  have hvr : ‖(gaussBaseOfModel P hT hG hR hHT N).vr‖ = 1 := norm_one
  have h0 : (gaussBaseOfModel P hT hG hR hHT N).rad 0 * ‖(gaussBaseOfModel P hT hG hR hHT N).lin a 0‖ =
      ‖(gaussBaseOfModel P hT hG hR hHT N).be a‖ := by
    simp only [W4Base.rad, W4Base.lin, Fin.cons_zero]
    rw [hvr, one_mul]
  have key : ∀ i, (gaussBaseOfModel P hT hG hR hHT N).rad i * ‖(gaussBaseOfModel P hT hG hR hHT N).lin a i‖ ≤
      ‖(gaussBaseOfModel P hT hG hR hHT N).be a‖ := by
    intro i
    refine Fin.cases h0.le (fun l => ?_) i
    simp only [W4Base.rad, W4Base.lin, Fin.cons_succ]
    have := hN a l
    rwa [hvr, one_mul] at this
  unfold W4Base.gnorm
  refine le_antisymm (ciSup_le key) ?_
  rw [← h0]
  exact le_ciSup (Set.finite_range fun i => (gaussBaseOfModel P hT hG hR hHT N).rad i *
    ‖(gaussBaseOfModel P hT hG hR hHT N).lin a i‖).bddAbove 0

theorem gaussBaseOfModel_W4Norm (P : gaussFieldModel p d) (hT : finiteExtTotallyRamified P) (hG : finiteGaloisGroupsFromGroup P) (hR : embeddedResidueFieldAlgClosed P)
    (hHT : isHodgeTateDatum p d e act c up) (hB : coordinateNormBounds c up)
    (hNo : SupAvoidsOmegaTimesPowersOfP p d e c) (N : ℕ) (hN : (gaussBaseOfModel P hT hG hR hHT N).sDom) :
    W4Norm (gaussBaseOfModel P hT hG hR hHT N) where
  pos := by
    intro a ha h0
    rw [gaussBaseOfModel_gnorm_eq P hT hG hR hHT N hN, norm_gaussBaseOfModel_be P hT hG hR hHT N a] at h0
    refine ha (hHT.2.2.2.2.1 a fun j => norm_le_zero_iff.1 ?_)
    have h3 : ‖c j a‖ ≤ ⨆ j, ‖c j a‖ := le_ciSup (Set.finite_range fun j => ‖c j a‖).bddAbove j
    rw [h0] at h3
    exact h3
  ne_expConvergenceRadius := by
    intro a h
    rw [gaussBaseOfModel_gnorm_eq P hT hG hR hHT N hN, norm_gaussBaseOfModel_be P hT hG hR hHT N a] at h
    exact hNo a 0 (by rw [zpow_zero, mul_one]; exact h)
  T_sub := by
    obtain ⟨m, hm, M, -, hb⟩ := hB
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt (1 / m) hp1
    refine ⟨n0, fun a ha => ?_⟩
    have ha' : (⨆ j, ‖c j a‖) < expConvergenceRadius p := by
      have h1 : (gaussBaseOfModel P hT hG hR hHT N).gnorm a < expConvergenceRadius p := ha
      rwa [gaussBaseOfModel_gnorm_eq P hT hG hR hHT N hN, norm_gaussBaseOfModel_be P hT hG hR hHT N a] at h1
    have h1 : m * ‖a‖ < 1 := ((hb a).1).trans_lt (ha'.trans_le AbsoluteGrothendieck.LeafBundles.LeafBundleExample.expConvergenceRadius_le_one₂)
    have h2 : ‖a‖ < 1 / m := by
      rw [lt_div_iff₀ hm]
      linarith
    show ∀ i, ‖a i‖ ≤ (p : ℝ) ^ n0
    intro i
    exact (norm_le_pi_norm a i).trans (h2.trans hn0).le

end Over

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
