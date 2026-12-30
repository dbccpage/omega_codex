import Gln.ArtinConjecture.GaloisFields.TraceFormula.UnipotentQuotient.Coordinates
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut ArtinGalois.AutomorphicHeckeAnalysis.UnipotentQuotientCoordinates
variable {k : Fld} [NumberField k] [IsCMField k]
abbrev UnipotentSectionCoordinates (g : GlobalChoices k) (N : ℕ) : Type := (QL.InertMiddleCoordinates N 0 → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N 0 → RamanujanSelberg.Ad k)

lemma chi_mul' {N : ℕ} (Z : Fix k N) (x y : RamanujanSelberg.G k N) (hx : IsUpperUnitriangular₇ x.val) (hy : IsUpperUnitriangular₇ y.val) :
    Z.χ (x * y) = Z.χ x * Z.χ y := by
  unfold Fix.χ
  have : (∑ i, ∑ j, if i.val + 1 = j.val then (x * y).val i j else 0) =
      (∑ i, ∑ j, if i.val + 1 = j.val then x.val i j else 0) + (∑ i, ∑ j, if i.val + 1 = j.val then y.val i j else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [Units.val_mul]; exact mul_superdiagonal_eq_add hx hy i j h
    · simp
  rw [this, AddChar.map_add_eq_mul]
  simp

lemma rationalUnipotent_le_unipotent (g : GlobalChoices k) (N : ℕ) : ConjFixedRationalUnipotent g N ≤ ConjFixedAdelicUnipotent g N := fun x hx => ⟨hx.1.1, hx.2⟩

lemma bar_UP (g : GlobalChoices k) {N : ℕ} (φ : ConjFixedAdelicUnipotent g N) : g.bar φ.1 = φ.1 := φ.2.2

lemma unitriangular_of_UP (g : GlobalChoices k) {N : ℕ} (φ : ConjFixedAdelicUnipotent g N) : IsUpperUnitriangular₇ φ.1.val := (mem_adelicUnipotent_iff_isUpperUnitriangular φ.1).1 φ.2.1

lemma chi_UP (g : GlobalChoices k) {N : ℕ} (φ : ConjFixedAdelicUnipotent g N) : (g.Z N).χ φ.1 = 1 := by
  unfold Fix.χ
  rw [g.hψ.1 N]
  have hb := bar_UP g φ
  have hS : g.c (∑ i, ∑ j, if i.val + 1 = j.val then φ.1.val i j else 0) =
      ∑ i, ∑ j, if i.val + 1 = j.val then φ.1.val i j else 0 := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have := congrArg (fun M : RamanujanSelberg.G k N => M.val i j) hb
      simpa [GlobalChoices.bar] using this
    · simp
  rw [g.hψ.2 _ hS]; simp

lemma coord_mul (g : GlobalChoices k) {N : ℕ} {e : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N ≃ᵐ AdelicUpperUnipotent k N} (he : IsCoord g N e) (φ' : ConjFixedAdelicUnipotent g N)
    (p : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N) : e (φ' * p.1, p.2) = ⟨φ'.1, (Subgroup.mem_inf.1 φ'.2).1⟩ * e p := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, he, he, Subgroup.coe_mul, mul_assoc]

lemma fOne_coord (g : GlobalChoices k) {N : ℕ} {e : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N ≃ᵐ AdelicUpperUnipotent k N} (he : IsCoord g N e) (Φ : RamanujanSelberg.G k N → ℂ)
    (p : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N) : fOne g Φ (e p) = Φ (g.act 1 (uH g N 0 p.2)) * ((g.Z N).χ (uH g N 0 p.2))⁻¹ := by
  have hu : IsUpperUnitriangular₇ (uH g N 0 p.2).val := by
    have h1 : uH g N 0 p.2 = p.1.1⁻¹ * (e p).1 := by rw [he, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [h1]; exact (mem_adelicUnipotent_iff_isUpperUnitriangular _).1 (Subgroup.mul_mem _ (Subgroup.inv_mem _ p.1.2.1) (e p).2)
  unfold fOne
  rw [he, act_one_conjFixed_mul g _ _ (bar_UP g p.1), chi_mul' _ _ _ (unitriangular_of_UP g p.1) hu, chi_UP, one_mul]


lemma un_one_eq_one {N : ℕ} : GlobalChoices.un (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = 1 := by
  unfold GlobalChoices.un; rw [dif_pos isUnit_one]; apply Units.ext; simp

lemma un_map_s0G_zero (N : ℕ) : GlobalChoices.un ((blockSwapMatrix N 0).map (algebraMap k (RamanujanSelberg.Ad k))) = 1 := by
  have : (blockSwapMatrix N 0).map (algebraMap k (RamanujanSelberg.Ad k)) = 1 := by
    ext i j
    have hi : ¬ N - 0 ≤ i.val := by omega
    simp only [Matrix.map_apply, blockSwapMatrix, Matrix.of_apply, Nat.not_lt_zero, if_false, hi, Matrix.one_apply]
    split_ifs <;> simp
  rw [this, un_one_eq_one]

lemma unitOfMatrix_rankZeroBlock_eq_one (N : ℕ) (a : RamanujanSelberg.G k 0) : GlobalChoices.un (of fun i j : Fin N => if h : i.val < 0 ∧ j.val < 0 then a.val ⟨i, h.1⟩ ⟨j, h.2⟩
    else if i = j then (1 : RamanujanSelberg.Ad k) else 0) = 1 := by
  have : (of fun i j : Fin N => if h : i.val < 0 ∧ j.val < 0 then a.val ⟨i, h.1⟩ ⟨j, h.2⟩
    else if i = j then (1 : RamanujanSelberg.Ad k) else 0) = 1 := by ext i j; simp [Matrix.one_apply]
  rw [this, un_one_eq_one]

lemma absDet_one_rank_zero : ab (1 : RamanujanSelberg.G k 0) = 1 := by
  simp [ab, localAbsDet, cI, Matrix.det_isEmpty]

lemma H_zero (g : GlobalChoices k) (N : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) : g.H N 0 Φ ab 1 =
    ∫ b, Φ (g.act 1 (uH g N 0 b)) * ((g.Z N).χ (uH g N 0 b))⁻¹ ∂(μY g N 0) := by
  unfold GlobalChoices.H
  rw [absDet_one_rank_zero]; simp only [Complex.ofReal_one, Complex.one_cpow, one_mul]
  congr 1; funext b
  simp only [un_map_s0G_zero, unitOfMatrix_rankZeroBlock_eq_one, one_mul]
  rfl

def toP (g : GlobalChoices k) {N : ℕ} (γ : (ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N)) : (ConjFixedRationalUnipotent g N).subgroupOf (ConjFixedAdelicUnipotent g N) :=
  ⟨⟨γ.1.1, rationalUnipotent_le_unipotent g N (Subgroup.mem_subgroupOf.1 γ.2)⟩, Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 γ.2)⟩

lemma toConjFixedUnipotent_injective (g : GlobalChoices k) {N : ℕ} : Function.Injective (toP g (N := N)) := by
  intro a b h
  have := congrArg (fun x : (ConjFixedRationalUnipotent g N).subgroupOf (ConjFixedAdelicUnipotent g N) => ((x : ConjFixedAdelicUnipotent g N) : RamanujanSelberg.G k N)) h
  exact Subtype.ext (Subtype.ext this)

lemma toConjFixedUnipotent_inv (g : GlobalChoices k) {N : ℕ} (γ : (ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N)) : toP g γ⁻¹ = (toP g γ)⁻¹ :=
  Subtype.ext (Subtype.ext rfl)

lemma symm_smul (g : GlobalChoices k) {N : ℕ} {e : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N ≃ᵐ AdelicUpperUnipotent k N} (he : IsCoord g N e)
    (γ : (ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N)) (x : AdelicUpperUnipotent k N) :
    e.symm (γ • x) = (toP g γ • (e.symm x).1, (e.symm x).2) := by
  apply e.injective
  rw [MeasurableEquiv.apply_symm_apply, Subgroup.smul_def, smul_eq_mul, Subgroup.smul_def, smul_eq_mul,
    coord_mul g he, MeasurableEquiv.apply_symm_apply]
  rfl

lemma fd_coord (g : GlobalChoices k) {N : ℕ} {e : ConjFixedAdelicUnipotent g N × UnipotentSectionCoordinates g N ≃ᵐ AdelicUpperUnipotent k N} (he : IsCoord g N e) (ν : Measure (ConjFixedAdelicUnipotent g N))
    (D : Set (ConjFixedAdelicUnipotent g N)) [SigmaFinite ν] [SigmaFinite (μY g N 0)]
    (hD : IsFundamentalDomain ((ConjFixedRationalUnipotent g N).subgroupOf (ConjFixedAdelicUnipotent g N)) D ν) (hμ : (g.Z N).μU = (ν.prod (μY g N 0)).map e) :
    IsFundamentalDomain ((ConjFixedRationalUnipotent g N).subgroupOf (AdelicUpperUnipotent k N)) (e.symm ⁻¹' (D ×ˢ Set.univ)) (g.Z N).μU := by
  have hmp : MeasurePreserving e.symm (g.Z N).μU (ν.prod (μY g N 0)) :=
    ⟨e.symm.measurable, by rw [hμ, MeasurableEquiv.map_symm_map]⟩
  have hpre : ∀ S, (g.Z N).μU (e.symm ⁻¹' S) = ν.prod (μY g N 0) S := by
    intro S; rw [hμ, MeasurableEquiv.map_apply]; congr 1; ext p; simp
  refine ⟨?_, ?_, ?_⟩
  · exact (hD.nullMeasurableSet.prod nullMeasurableSet_univ).preimage hmp.quasiMeasurePreserving
  · have h1 : ∀ᵐ p ∂(ν.prod (μY g N 0)), ∃ γ : (ConjFixedRationalUnipotent g N).subgroupOf (ConjFixedAdelicUnipotent g N), γ • p.1 ∈ D :=
      Measure.quasiMeasurePreserving_fst.ae hD.ae_covers
    filter_upwards [hmp.quasiMeasurePreserving.ae h1] with x hx
    obtain ⟨γ, hγ⟩ := hx
    refine ⟨⟨⟨γ.1.1, (Subgroup.mem_inf.1 γ.1.2).1⟩, Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.1 γ.2)⟩, ?_⟩
    show e.symm _ ∈ D ×ˢ Set.univ
    rw [symm_smul g he]; exact ⟨hγ, trivial⟩
  · intro γ γ' hne
    change (g.Z N).μU ((γ • e.symm ⁻¹' (D ×ˢ Set.univ)) ∩ (γ' • e.symm ⁻¹' (D ×ˢ Set.univ))) = 0
    refine measure_mono_null (t := e.symm ⁻¹' ((toP g γ • D ∩ toP g γ' • D) ×ˢ Set.univ)) ?_ ?_
    · rintro x ⟨hx, hx'⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem] at hx hx'
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true] at hx hx' ⊢
      rw [symm_smul g he, toConjFixedUnipotent_inv] at hx hx'
      exact ⟨Set.mem_smul_set_iff_inv_smul_mem.2 hx, Set.mem_smul_set_iff_inv_smul_mem.2 hx'⟩
    · rw [hpre, Measure.prod_prod]
      have : ν (toP g γ • D ∩ toP g γ' • D) = 0 := hD.aedisjoint (fun h => hne (toConjFixedUnipotent_injective g h))
      rw [this, zero_mul]

theorem unipotentFundamentalDomainIntegral_holds : UnipotentFundamentalDomainIntegral := by
  intro k _ _ g N e ν D hc he hH
  obtain ⟨hν, hY, hD, hD1, hμ⟩ := hH
  have := hν; have := hY
  refine ⟨e.symm ⁻¹' (D ×ˢ Set.univ), fd_coord g he ν D hD hμ, fun Φ _ => ?_⟩
  rw [hμ, setIntegral_map_equiv]
  have hpre : e ⁻¹' (e.symm ⁻¹' (D ×ˢ Set.univ)) = D ×ˢ Set.univ := by ext p; simp
  rw [hpre, ← Measure.prod_restrict, Measure.restrict_univ]
  simp_rw [fOne_coord g he Φ]
  refine (integral_fun_snd (μ := ν.restrict D) (ν := μY g N 0)
    (fun b => Φ (g.act 1 (uH g N 0 b)) * ((g.Z N).χ (uH g N 0 b))⁻¹)).trans ?_
  rw [H_zero]
  simp only [Measure.real, Measure.restrict_apply_univ, hD1, ENNReal.toReal_one, one_smul]

end ArtinGaloisProofs.OrbitalDecomposition
