import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FlowProjection
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.HomotopyOperator
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.Convolution
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.BottomRowHeight
section
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FiniteAlgebraHoms
theorem exists_algHoms_prod_eq_zero (R : Type) [CommRing R] [Algebra ℂ R] [FiniteDimensional ℂ R] :
    ∃ (T : Type) (_ : Fintype T) (φ : T → R →ₐ[ℂ] ℂ), ∀ x : T → R, (∀ i, φ i (x i) = 0) → ∏ i, x i = 0 := by
  classical
  have hA : IsArtinianRing R := IsArtinianRing.of_finite ℂ R
  have hfin : Finite (MaximalSpectrum R) := inferInstance
  have := Fintype.ofFinite (MaximalSpectrum R)
  obtain ⟨e, he⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  have ex : ∀ m : MaximalSpectrum R, ∃ f : R →ₐ[ℂ] ℂ, ∀ x, f x = 0 → x ∈ m.asIdeal := by
    intro m
    have := m.isMaximal
    let _ : Field (R ⧸ m.asIdeal) := Ideal.Quotient.field _
    have hb : Function.Bijective (algebraMap ℂ (R ⧸ m.asIdeal)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let E := AlgEquiv.ofBijective (Algebra.ofId ℂ (R ⧸ m.asIdeal)) hb
    refine ⟨(E.symm : _ →ₐ[ℂ] ℂ).comp (Ideal.Quotient.mkₐ ℂ m.asIdeal), fun x hx => ?_⟩
    have : Ideal.Quotient.mk m.asIdeal x = 0 := by
      have h2 : E.symm (Ideal.Quotient.mk m.asIdeal x) = 0 := hx
      simpa using h2
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  choose f hf using ex
  refine ⟨MaximalSpectrum R × Fin e, inferInstance, fun p => f p.1, fun x hx => ?_⟩
  have hy : ∀ i : Fin e, (∏ m : MaximalSpectrum R, x (m, i)) ∈ Ideal.jacobson (⊥ : Ideal R) := by
    intro i
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro I ⟨-, hI⟩
    have : (⟨I, hI.isPrime⟩ : PrimeSpectrum R) = ⟨I, hI.isPrime⟩ := rfl
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨I, hI⟩ : MaximalSpectrum R)))
      (hf _ _ (hx (⟨I, hI⟩, i)))
  have h1 := Ideal.prod_mem_prod (s := (Finset.univ : Finset (Fin e))) (I := fun _ => Ideal.jacobson (⊥ : Ideal R))
    (x := fun i => ∏ m : MaximalSpectrum R, x (m, i)) fun i _ => hy i
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, he] at h1
  rw [Fintype.prod_prod_type_right]
  simpa using h1
theorem ring_homs (R : Type) [CommRing R] [Algebra ℂ R] (n : ℕ) (S : Fin n → Set R)
    (hp : ∀ s : Fin n → R, (∀ j, s j ∈ S j) → ∏ j, s j = 0)
    (hf : ∀ j, FiniteDimensional ℂ (R ⧸ Ideal.span (S j))) :
    ∃ (k : ℕ) (φ : Fin k → R →ₐ[ℂ] ℂ) (j : Fin k → Fin n), (∀ l, ∀ s ∈ S (j l), φ l s = 0) ∧
      ∀ x : Fin k → R, (∀ l, φ l (x l) = 0) → ∏ l, x l = 0 := by
  classical
  choose T fT φ hφ using fun j => exists_algHoms_prod_eq_zero (R ⧸ Ideal.span (S j))
  let e := Fintype.equivFin (Σ j, T j)
  refine ⟨_, fun l => (φ (e.symm l).1 (e.symm l).2).comp (Ideal.Quotient.mkₐ ℂ _), fun l => (e.symm l).1, ?_, ?_⟩
  · intro l s hs
    have : Ideal.Quotient.mk (Ideal.span (S (e.symm l).1)) s = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hs)
    show φ _ _ (Ideal.Quotient.mk _ s) = 0
    rw [this, map_zero]
  · intro x hx
    have h1 : ∀ t : Σ j, T j, φ t.1 t.2 (Ideal.Quotient.mk _ (x (e t))) = 0 := fun t => by
      have key : ∀ u : Σ j, T j, u = t → φ u.1 u.2 (Ideal.Quotient.mkₐ ℂ _ (x (e t))) = 0 →
          φ t.1 t.2 (Ideal.Quotient.mk _ (x (e t))) = 0 := by
        rintro u rfl h; exact h
      exact key _ (e.symm_apply_apply t) (hx (e t))
    rw [← Equiv.prod_comp e x, Fintype.prod_sigma]
    have h2 : ∀ j, (∏ i, x (e ⟨j, i⟩)) ∈ Ideal.span (S j) := fun j => by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_prod]
      exact hφ j _ fun i => h1 ⟨j, i⟩
    have h3 := Ideal.prod_mem_prod (s := Finset.univ) (I := fun j => Ideal.span (S j)) (x := fun j => ∏ i, x (e ⟨j, i⟩)) fun j _ => h2 j
    rw [Ideal.prod_span] at h3
    have h4 : Ideal.span (∏ j ∈ Finset.univ, S j) ≤ ⊥ := Ideal.span_le.2 fun a ha => by
      obtain ⟨g, hg, rfl⟩ := Set.mem_finsetProd _ _ _ |>.1 ha
      exact hp g fun j => hg (Finset.mem_univ j)
    simpa using h4 h3
theorem grp_homs {G Z W : Type} [CommGroup G] [AddCommGroup W] [Module ℂ W] (ι : Z → G) (ρ : G →* Module.End ℂ W)
    (n : ℕ) (c : Fin n → Z → ℂ) (X : Finset G)
    (h1 : ∀ g, ∃ x ∈ X, ∃ z h, ρ h = 1 ∧ g = ι z * x * h)
    (h2 : ∀ zs : Fin n → Z, (List.ofFn fun j => ρ (ι (zs j)) - algebraMap ℂ _ (c j (zs j))).prod = 0) :
    ∃ (k : ℕ) (ψ : Fin k → G →* ℂˣ) (j : Fin k → Fin n), (∀ l h, ρ h = 1 → ψ l h = 1) ∧
      (∀ l z, (ψ l (ι z) : ℂ) = c (j l) z) ∧ ∀ (g : Fin k → G) (q : Fin k → ℂ),
        (List.ofFn fun l => q l • ρ (g l) + ρ (g l)⁻¹ -
          algebraMap ℂ _ (((ψ l (g l))⁻¹ : ℂˣ).val + q l * (ψ l (g l)).val)).prod = 0 := by
  classical
  let L : MonoidAlgebra ℂ G →ₐ[ℂ] Module.End ℂ W := MonoidAlgebra.lift ℂ _ G ρ
  let I0 : Ideal (MonoidAlgebra ℂ G) := RingHom.ker L
  let inj : (MonoidAlgebra ℂ G ⧸ I0) →ₐ[ℂ] Module.End ℂ W := Ideal.kerLiftAlg L
  have injI : Function.Injective inj := Ideal.kerLiftAlg_injective L
  let e : G →* (MonoidAlgebra ℂ G ⧸ I0) := (Ideal.Quotient.mk I0 : _ →* _).comp (MonoidAlgebra.of ℂ G)
  have ie : ∀ g, inj (e g) = ρ g := fun g => by
    show L (MonoidAlgebra.of ℂ G g) = ρ g
    simp [L]
  have e1 : ∀ h, ρ h = 1 → e h = 1 := fun h hh => injI (by rw [ie, hh, map_one])
  let S : Fin n → Set (MonoidAlgebra ℂ G ⧸ I0) := fun j => {r | ∃ z, r = e (ι z) - algebraMap ℂ _ (c j z)}
  have hp : ∀ s : Fin n → (MonoidAlgebra ℂ G ⧸ I0), (∀ j, s j ∈ S j) → ∏ j, s j = 0 := fun s hs => by
    choose z hz using hs
    apply injI
    rw [← List.prod_ofFn, map_list_prod, List.map_ofFn, map_zero, ← h2 z]
    congr 2
    funext j
    simp only [Function.comp_apply]
    rw [hz j, map_sub, ie, AlgHom.commutes]
  have hf : ∀ j, FiniteDimensional ℂ ((MonoidAlgebra ℂ G ⧸ I0) ⧸ Ideal.span (S j)) := fun j => by
    let mk2 := Ideal.Quotient.mkₐ ℂ (Ideal.span (S j))
    let f : MonoidAlgebra ℂ G →ₗ[ℂ] ((MonoidAlgebra ℂ G ⧸ I0) ⧸ Ideal.span (S j)) :=
      (mk2.comp (Ideal.Quotient.mkₐ ℂ I0)).toLinearMap
    have fs : Function.Surjective f := (Ideal.Quotient.mkₐ_surjective ℂ _).comp (Ideal.Quotient.mkₐ_surjective ℂ _)
    let Y : Finset ((MonoidAlgebra ℂ G ⧸ I0) ⧸ Ideal.span (S j)) := X.image fun x => mk2 (e x)
    have hY : ∀ g, f (MonoidAlgebra.of ℂ G g) ∈ Submodule.span ℂ (Y : Set _) := fun g => by
      obtain ⟨x, hx, z, h, hh, rfl⟩ := h1 g
      have a1 : mk2 (e (ι z)) = mk2 (algebraMap ℂ (MonoidAlgebra ℂ G ⧸ I0) (c j z)) := by
        have : mk2 (e (ι z) - algebraMap ℂ (MonoidAlgebra ℂ G ⧸ I0) (c j z)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨z, rfl⟩)
        rw [map_sub, sub_eq_zero] at this
        exact this
      have a2 : f (MonoidAlgebra.of ℂ G (ι z * x * h)) = c j z • mk2 (e x) := by
        show mk2 (e (ι z * x * h)) = _
        rw [map_mul e, map_mul e, e1 h hh, mul_one, map_mul, a1, ← map_mul, ← Algebra.smul_def, map_smul]
      rw [a2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by
        simp only [Y, Finset.coe_image]; exact ⟨x, hx, rfl⟩))
    refine Module.finite_def.2 ⟨Y, eq_top_iff.2 fun y _ => ?_⟩
    obtain ⟨a, rfl⟩ := fs y
    induction a using MonoidAlgebra.induction_on with
    | of g => exact hY g
    | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
    | smul r a ha => rw [map_smul]; exact Submodule.smul_mem _ _ (ha trivial)
  obtain ⟨k, φ, j, a1, a2⟩ := ring_homs _ n S hp hf
  let ψ : Fin k → G →* ℂˣ := fun l => MonoidHom.toHomUnits (((φ l : _ →ₐ[ℂ] ℂ) : _ →* ℂ).comp e)
  have ψv : ∀ l g, (ψ l g : ℂ) = φ l (e g) := fun l g => rfl
  refine ⟨k, ψ, j, fun l h hh => Units.ext (by rw [ψv, e1 h hh, map_one]; rfl), fun l z => ?_, fun g q => ?_⟩
  · have := a1 l _ ⟨z, rfl⟩
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at this
    rw [ψv, this]; rfl
  · let x : Fin k → (MonoidAlgebra ℂ G ⧸ I0) := fun l => q l • e (g l) + e (g l)⁻¹ -
      algebraMap ℂ _ (((ψ l (g l))⁻¹ : ℂˣ).val + q l * (ψ l (g l)).val)
    have b1 : ∏ l, x l = 0 := a2 x fun l => by
      have : φ l (e (g l)⁻¹) = ((ψ l (g l))⁻¹ : ℂˣ).val := by rw [← map_inv, ψv]
      simp only [x, map_sub, map_add, map_smul, AlgHom.commutes, this, ← ψv]
      simp [add_comm]
    have b2 := congrArg inj b1
    rw [← List.prod_ofFn, map_list_prod, List.map_ofFn, map_zero] at b2
    rw [← b2]
    congr 2
    funext l
    simp only [Function.comp_apply, x, map_sub, map_add, map_smul, ie, AlgHom.commutes]
end FiniteAlgebraHoms
end LocallySymmetricDeRham
end
end
section
open NumberField Matrix Module Filter
open AdelicSymplecticBasics (Pl Fv toV)
open TwistedTraceFormula.C TwistedTraceFormula.C.MinorNorms
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace RightConvolutionHeight
section loc
variable {K : Type} [Field K] [NumberField K]
def firstBasisColumn (K : Type) [Field K] : Matrix (Fin 2) (Fin 1) K := columnMatrix₄ fun _ => Pi.single 0 1

theorem firstBasisColumn_nonzero : HasNonzeroMaximalMinor (firstBasisColumn K) := ⟨fun _ => 0, by simp [firstBasisColumn, columnMatrix₄]⟩

theorem col_mul {R : Type} [CommRing R] (φ : K →+* R) (M : Matrix (Fin 2) (Fin 2) R) (h : M 1 0 = 0) :
    M * (firstBasisColumn K).map φ = M 0 0 • (firstBasisColumn K).map φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, firstBasisColumn, columnMatrix₄, h]

theorem grm_smul_eq_norm_sq_mul {𝕜 : Type} [RCLike 𝕜] (c : 𝕜) (A : Matrix (Fin 2) (Fin 1) 𝕜) : auxiliaryConstruction₅ (c • A) = ‖c‖ ^ 2 * auxiliaryConstruction₅ A := by
  simp only [auxiliaryConstruction₅, Nat.factorial_one, Nat.cast_one, div_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [mul_pow]

theorem minorNorm_smul_column {F : Type} [NormedField F] (c : F) (A : Matrix (Fin 2) (Fin 1) F) : muF (c • A) = ‖c‖ * muF A := by
  simp only [muF]
  rw [Real.mul_iSup_of_nonneg (norm_nonneg c)]
  refine iSup_congr fun s => ?_
  simp

theorem basisDegree_triangular_inv_mul [IsEmpty (AutomorphicRepresentationsGL.RP K)] (t x : AutomorphicRepresentationsGL.GA K (Fin 2)) (h1 : ∀ w, (t.1.2 w).val 1 0 = 0) (h2 : t.2.val 1 0 = 0) :
    degB (t⁻¹ * x) (firstBasisColumn K) = degB x (firstBasisColumn K) - ∑ w, Real.log (‖(t.1.2 w).val 0 0‖ ^ 2) -
      ∑ᶠ v : Pl K, Real.log ‖AutomorphicRepresentationsGL.ev v (t.2.val 0 0)‖ := by
  have eC : ∀ w, Real.log (nuC w ((t⁻¹ * x).1.2 w) (firstBasisColumn K)) =
      Real.log (‖(t.1.2 w).val 0 0‖ ^ 2) + Real.log (nuC w (x.1.2 w) (firstBasisColumn K)) := fun w => by
    have e : (((t⁻¹ * x).1.2 w)⁻¹).val * (firstBasisColumn K).map (AutomorphicRepresentationsGL.coE w) =
        (t.1.2 w).val 0 0 • (((x.1.2 w)⁻¹).val * (firstBasisColumn K).map (AutomorphicRepresentationsGL.coE w)) := by
      have : ((t⁻¹ * x).1.2 w)⁻¹ = (x.1.2 w)⁻¹ * t.1.2 w := by
        show ((t.1.2 w)⁻¹ * x.1.2 w)⁻¹ = _
        simp
      rw [this, Units.val_mul, Matrix.mul_assoc, col_mul _ _ (h1 w), Matrix.mul_smul]
    have p1 := gramDet_inv_mul_pos ((t⁻¹ * x).1.2 w) _ (nz_map (AutomorphicRepresentationsGL.coE w) firstBasisColumn_nonzero)
    have p2 := gramDet_inv_mul_pos (x.1.2 w) _ (nz_map (AutomorphicRepresentationsGL.coE w) firstBasisColumn_nonzero)
    rw [e, grm_smul_eq_norm_sq_mul] at p1
    rw [nuC_eq_gramDet, nuC_eq_gramDet, e, grm_smul_eq_norm_sq_mul, Real.log_mul (fun h => by simp [h] at p1) p2.ne']
  have eF : ∀ v : Pl K, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (t⁻¹ * x).2) (firstBasisColumn K)) -
      Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) (firstBasisColumn K)) = Real.log ‖AutomorphicRepresentationsGL.ev v (t.2.val 0 0)‖ := fun v => by
    set g := GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2
    have e : ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (t⁻¹ * x).2)⁻¹).val * (firstBasisColumn K).map (toV v) =
        AutomorphicRepresentationsGL.ev v (t.2.val 0 0) • ((g⁻¹).val * (firstBasisColumn K).map (toV v)) := by
      have : (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (t⁻¹ * x).2)⁻¹ = g⁻¹ * GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) t.2 := by
        show (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) ((t.2)⁻¹ * x.2))⁻¹ = _
        simp [g]
      rw [this, Units.val_mul, Matrix.mul_assoc, col_mul _ _ (by simp [h2]), Matrix.mul_smul]
      simp
    have p1 := maxMinorNorm_inv_mul_pos (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (t⁻¹ * x).2) _ (nz_map (toV v) firstBasisColumn_nonzero)
    have p2 := maxMinorNorm_inv_mul_pos g _ (nz_map (toV v) firstBasisColumn_nonzero)
    rw [e, minorNorm_smul_column] at p1
    rw [nuF_eq_maxMinorNorm, nuF_eq_maxMinorNorm, e, minorNorm_smul_column, Real.log_mul (fun h => by simp [h] at p1) p2.ne']
    ring
  have s1 := finite_support_log_nuF (t⁻¹ * x).2 (firstBasisColumn K) firstBasisColumn_nonzero
  have s2 := finite_support_log_nuF x.2 (firstBasisColumn K) firstBasisColumn_nonzero
  simp only [degB, Finset.univ_eq_empty, Finset.sum_empty, eC, Finset.sum_add_distrib, ← funext eF, finsum_sub_distrib s1 s2]
  ring

theorem deg_line (x : AutomorphicRepresentationsGL.GA K (Fin 2)) : deg x (Submodule.span K {Pi.single 0 1}) = degB x (firstBasisColumn K) := by
  refine ((deg1 K 2 x).1 _ 1 (fun _ => Pi.single 0 1) ?_ ?_).symm
  · exact linearIndependent_unique_iff.2 (by simp)
  · rw [Set.range_const]

theorem ht_tri [IsEmpty (AutomorphicRepresentationsGL.RP K)] (t : AutomorphicRepresentationsGL.GA K (Fin 2)) (h1 : ∀ w, (t.1.2 w).val 1 0 = 0) (h2 : t.2.val 1 0 = 0) (x : AutomorphicRepresentationsGL.GA K (Fin 2)) :
    2 * deg (t⁻¹ * x) (Submodule.span K {Pi.single 0 1}) - deg (t⁻¹ * x) ⊤ =
      2 * deg x (Submodule.span K {Pi.single 0 1}) - deg x ⊤ - (2 * ∑ w, Real.log (‖(t.1.2 w).val 0 0‖ ^ 2) +
      2 * ∑ᶠ v : Pl K, Real.log ‖AutomorphicRepresentationsGL.ev v (t.2.val 0 0)‖ + Real.log (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet t⁻¹))) := by
  rw [deg_line, deg_line, basisDegree_triangular_inv_mul t x h1 h2, (deg1 K 2 _).2.2.2.2.2, (deg1 K 2 _).2.2.2.2.2, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.ideleNorm_mul₃,
    Real.log_mul (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne' (AutomorphicRepresentationsGL.ideleNorm_pos₂ _).ne']
  ring
end loc
end RightConvolutionHeight
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoDatum
section defs
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)
def leftFlowVectorField (Z : S.g) (x : G) : ι → ℝ := FlowProjection.proj S (S.r x⁻¹ * Z.1 * S.r x)
def ioL (Z : S.g) (c : Frm G Gf ι) : Frm G Gf ι := fun x => contr (leftFlowVectorField S Z x.1) *ᵥ c x
def weightedLeftIntegral (Z : S.g) (w : Gf → ℝ → ℝ) (R : Gf → ℝ) (c : Frm G Gf ι) : Frm G Gf ι :=
  fun x => ∫ s in (0 : ℝ)..R x.2, (w x.2 s : ℂ) • c (S.ex Z s * x.1, x.2)
def EqK (c : Frm G Gf ι) : Prop := ∀ k ∈ S.K, ∀ x : G × Gf, complexify₂ (Lam (S.adp k)) *ᵥ c (x.1 * k, x.2) = c x
def formLeftTranslation (g : G × Gf) : Module.End ℂ (Frm G Gf ι) := LinearMap.funLeft ℂ _ (g * ·)
def Near (b : G × Gf → ℝ) (c c' : Frm G Gf ι) : Prop := ∃ T, ∀ x, T < b x → c x = c' x
def Lip (b : G × Gf → ℝ) : Prop := ∀ Q : Set (G × Gf), IsCompact Q → ∃ C, ∀ x, ∀ q ∈ Q, |b (x * q) - b x| ≤ C
def ClN (b : G × Gf → ℝ) (c : Frm G Gf ι) : Prop := Near b (dExt S c) 0
def IsExactNearCusp (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (b : G × Gf → ℝ) (c : Frm G Gf ι) : Prop :=
  ∃ γ, Form S Γ L γ ∧ Near b c (dExt S γ)
def IsLeftExpInvariant {V : Type} (n : Submodule ℝ A) (c : G × Gf → V) : Prop :=
  ∀ Z : S.g, Z.1 ∈ n → ∀ s (x : G × Gf), c (S.ex Z s * x.1, x.2) = c x
def IsKilledByContractions (n : Submodule ℝ A) (q : ℕ) (c : Frm G Gf ι) : Prop := ∀ l : List S.g, (∀ Z ∈ l, Z.1 ∈ n) → l.length = q →
  ∀ x : G × Gf, (l.map fun Z => contr (leftFlowVectorField S Z x.1)).prod *ᵥ c x = 0
structure IsPeriodicAbelianSubspace (Γ' : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (n : Submodule ℝ A) : Prop where
  comm : ∀ Z Z' : S.g, Z.1 ∈ n → Z'.1 ∈ n → Z.1 * Z'.1 = Z'.1 * Z.1 ∧ ∀ s, S.r (S.ex Z s) * Z'.1 = Z'.1 * S.r (S.ex Z s) ∧
    S.ex (Z + Z') s = S.ex Z s * S.ex Z' s ∧ ∀ t, S.ex Z s * S.ex Z' t = S.ex Z' t * S.ex Z s ∧ S.ex (t • Z) s = S.ex Z (t * s)
  cen : ∀ γ ∈ Γ', ∀ Z : S.g, Z.1 ∈ n → S.r γ.1 * Z.1 = Z.1 * S.r γ.1 ∧ ∀ s, γ.1 * S.ex Z s = S.ex Z s * γ.1
  per : ∃ (r : ℕ) (Y : Fin r → S.g) (m : Gf → ℝ), (∀ j, (Y j).1 ∈ n) ∧
    (∀ Z : S.g, Z.1 ∈ n → ∃ a : Fin r → ℝ, Z = ∑ j, a j • Y j) ∧ (∀ y, 0 < m y) ∧ (∀ γ ∈ Γ', ∀ y, m (γ.2 * y) = m y) ∧
    (∀ u ∈ L.K, ∀ y, m (y * u) = m y) ∧
    ∀ y j, ∃ u : L.K, L.χ u = 1 ∧ (S.ex (Y j) (m y), y * u * y⁻¹) ∈ Γ'
structure Sec (Γ Γ' : Subgroup (G × Gf)) (n : Submodule ℝ A) {T : Type} (σ : T → G × Gf) : Prop where
  le : Γ' ≤ Γ
  mem : ∀ t, σ t ∈ Γ
  perm : ∀ γ ∈ Γ, ∃ π : T ≃ T, ∀ t, σ t * γ * (σ (π t))⁻¹ ∈ Γ'
  ad : ∀ t (Z : S.g), Z.1 ∈ n → ∃ Z' : S.g, Z'.1 ∈ n ∧ S.r (σ t).1 * Z.1 = Z'.1 * S.r (σ t).1 ∧
    ∀ s, (σ t).1 * S.ex Z s = S.ex Z' s * (σ t).1
structure Part (N : Subgroup (G × Gf)) (Kf : Subgroup Gf) {T : Type} (σ : T → G × Gf) (f : G × Gf → ℝ) : Prop where
  sm : ∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)
  right : ∀ k ∈ S.K, ∀ u ∈ Kf, ∀ x : G × Gf, f (x.1 * k, x.2 * u) = f x
  left : ∀ γ ∈ N, ∀ x, f (γ * x) = f x
  fin : ∀ x : G × Gf, ∃ W ∈ 𝓝 x.1, {t | ∃ w ∈ W, f (σ t * (w, x.2)) ≠ 0}.Finite
  sum : ∀ x, ∑ᶠ t, f (σ t * x) = 1
structure AveragingHomotopy (Γ' : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (n : Submodule ℝ A) (P h : Frm G Gf ι → Frm G Gf ι) : Prop where
  form : ∀ c, Form S Γ' L c → Form S Γ' L (P c) ∧ Form S Γ' L (h c)
  add : ∀ c c', Form S Γ' L c → Form S Γ' L c' → P (c + c') = P c + P c' ∧ h (c + c') = h c + h c'
  eq : ∀ c, Form S Γ' L c → dExt S (h c) + h (dExt S c) = P c - c
  loc : ∀ c, Form S Γ' L c → ∀ O : Set (G × Gf), IsLeftExpInvariant S n (· ∈ O) → (∀ x ∈ O, c x = 0) → ∀ x ∈ O, P c x = 0 ∧ h c x = 0
  inv : ∀ c, Form S Γ' L c → IsLeftExpInvariant S n c → IsLeftExpInvariant S n (P c) ∧ IsLeftExpInvariant S n (h c)
  low : ∀ c q, Form S Γ' L c → (IsKilledByContractions S n q c → IsKilledByContractions S n q (P c)) ∧ (IsKilledByContractions S n (q + 1) c → IsKilledByContractions S n q (h c))
end defs
def LeftFlowCartanFormula : Prop := AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ (Z : S.g) (c : Frm G Gf ι), IsSmoothForm₂ S c →
  (EqK S c → IsSmoothForm₂ S (ioL S Z c) ∧ EqK S (ioL S Z c) ∧ ∀ s (x : G × Gf), HasDerivAt (fun s => c (S.ex Z s * x.1, x.2))
    ((dExt S (ioL S Z c) + ioL S Z (dExt S c)) (S.ex Z s * x.1, x.2)) s) ∧
  ∀ w R, (∀ y, Continuous (w y)) → IsSmoothForm₂ S (weightedLeftIntegral S Z w R c) ∧ ∀ X, dRight S X (weightedLeftIntegral S Z w R c) = weightedLeftIntegral S Z w R (dRight S X c)
def PeriodAverageHomotopy : Prop := Calc → LeftFlowCartanFormula → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ Γ' (L : ArithmeticGroupCohomology.Level ℂ Gf) n, IsPeriodicAbelianSubspace S Γ' L n →
  ∃ P h, AveragingHomotopy S Γ' L n P h ∧ ∀ c, Form S Γ' L c → IsLeftExpInvariant S n (P c)
def CuspClosedFormCohomologousInvariant : Prop := Calc → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ Γ Γ' (L : ArithmeticGroupCohomology.Level ℂ Gf) n (T : Type) (σ : T → G × Gf)
  f b P h, Sec S Γ Γ' n σ → Part S Γ' L.K σ f → IsLeftExpInvariant S n f → AveragingHomotopy S Γ' L n P h → (∀ c, Form S Γ' L c → IsLeftExpInvariant S n (P c)) →
  Lip b → IsLeftExpInvariant S n b → (∀ γ ∈ Γ, ∀ x, b (γ * x) = b x) →
  ∀ c, Form S Γ L c → ClN S b c → ∃ c', Form S Γ L c' ∧ ClN S b c' ∧ IsLeftExpInvariant S n c' ∧ IsExactNearCusp S Γ L b (c - c')
def Cut : Prop := Calc → AllSym fun G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S => ∀ Γ (L : ArithmeticGroupCohomology.Level ℂ Gf) Kf (C : Cusps S Γ Kf 1),
  L.K ≤ Kf → OpenLev L → ∀ c, Form S Γ L c → IsExactNearCusp S (Γ ⊓ (C.par 0).P.comap (MonoidHom.fst G Gf)) L (C.b 0) c →
  ∃ γ, Form S Γ L γ ∧ HasCompactSupportMod Γ (c - dExt S γ)
section gl
variable (R : Type) [CommRing R]
def CentralUnipotentSubgroup : Subgroup (GL (Fin 2) R) where
  carrier := {g | g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    have hu : IsUnit (a.val 1 1) := by
      have := (Matrix.isUnit_iff_isUnit_det _).1 a.isUnit
      rw [Matrix.det_fin_two, h1, h2, mul_zero, sub_zero] at this
      exact isUnit_of_mul_isUnit_left this
    have e := fun i j => congrFun (congrFun a.inv_mul i) j
    have e1 := e 1 0
    have e2 := e 0 0
    have e3 := e 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, mul_zero, add_zero, Matrix.one_apply_eq] at e1 e2 e3
    have e4 : (a⁻¹).val 1 0 = 0 := hu.mul_left_eq_zero.1 (by simpa using e1)
    refine ⟨e4, hu.mul_right_cancel ?_⟩
    rw [e4, zero_mul, zero_add] at e3
    rw [e2, e3]
def UnitriangularSubgroup₂ : Subgroup (GL (Fin 2) R) where
  carrier := {g | g.val 1 0 = 0 ∧ g.val 0 0 = 1 ∧ g.val 1 1 = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨h1, h2, h5⟩ ⟨h3, h4, h6⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4, h5, h6]
  inv_mem' := by
    rintro a ⟨h1, h2, h3⟩
    have e := fun i j => congrFun (congrFun a.inv_mul i) j
    have e1 := e 1 0
    have e2 := e 0 0
    have e3 := e 1 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, mul_zero, add_zero, mul_one, Matrix.one_apply_eq] at e1 e2 e3
    have e4 : (a⁻¹).val 1 0 = 0 := by simpa using e1
    rw [e4, zero_mul, zero_add] at e3
    exact ⟨e4, e2, e3⟩
def dgM : R →* Matrix (Fin 2) (Fin 2) R where
  toFun s := Matrix.diagonal ![s, 1]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp
def dgU : Rˣ →* GL (Fin 2) R := Units.map (dgM R)
end gl
variable (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E]
abbrev ArchimedeanTimesFiniteGL2 : Type := GiTwo E × GLTwoFiniteAdelic E
def aH : AutomorphicRepresentationsGL.IdeleGroup₃ E →* ArchimedeanTimesFiniteGL2 E where
  toFun s := (fun i : AutomorphicRepresentationsGL.CP E => dgU ℂ (s.1.2 i), (e0 E (1 + 1)).symm (dgU _ s.2))
  map_one' := Prod.ext (funext fun i => map_one (dgU ℂ)) (by simp)
  map_mul' a b := Prod.ext (funext fun i => map_mul (dgU ℂ) _ _) (by simp)
def AdelicUnipotentSubgroup : Subgroup (ArchimedeanTimesFiniteGL2 E) := (Subgroup.pi Set.univ fun _ => UnitriangularSubgroup₂ ℂ).prod ((UnitriangularSubgroup₂ (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comap (e0 E (1 + 1)).toMulEquiv.toMonoidHom)
def nLie : Submodule ℝ (AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) where
  carrier := {Z | ∀ i, Z i 0 0 = 0 ∧ Z i 1 0 = 0 ∧ Z i 1 1 = 0}
  zero_mem' i := by simp
  add_mem' ha hb i := by simp [ha i, hb i]
  smul_mem' c a ha i := by simp [ha i]
variable {E} [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] (u : GLTwoHarmonicDatum E) (C : Cusps u.S u.Γ (KfTwo E) 1)
def RationalBorelSubgroup₂ : Subgroup (ArchimedeanTimesFiniteGL2 E) := u.Γ ⊓ (C.par 0).P.comap (MonoidHom.fst _ _)
def RationalCentralUnipotent : Subgroup (ArchimedeanTimesFiniteGL2 E) := u.Γ ⊓ (Subgroup.pi Set.univ fun _ => CentralUnipotentSubgroup ℂ).comap (MonoidHom.fst _ _)
def RationalBorelAdelicUnipotent : Subgroup (ArchimedeanTimesFiniteGL2 E) := RationalBorelSubgroup₂ u C ⊔ AdelicUnipotentSubgroup E
def sg (t : Eˣ) : ArchimedeanTimesFiniteGL2 E := aH E (AutomorphicRepresentationsGL.principalIdele₂ E t)
def ForAllCuspData (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] (u : GLTwoHarmonicDatum E),
    Cusps u.S u.Γ (KfTwo E) 1 → Prop) : Prop := AllTwo fun E _ _ _ _ u => ∀ C, u.IsCuspGL2 C → P E u C
def HeightUnderBorel : Prop := ForAllCuspData fun E _ _ _ _ u C => (∀ n ∈ AdelicUnipotentSubgroup E, ∀ x, C.b 0 (n * x) = C.b 0 x) ∧
  ∀ s, ∃ c₀ : ℝ, ∀ x, C.b 0 (aH E s * x) = C.b 0 x + c₀
def NEx : Prop := ForAllCuspData fun E _ _ _ _ u C => Sec u.S (RationalBorelSubgroup₂ u C) (RationalCentralUnipotent u) (nLie E) (sg (E := E)) ∧
  (∀ Z : u.S.g, Z.1 ∈ nLie E → ∀ s, (u.S.ex Z s, 1) ∈ AdelicUnipotentSubgroup E) ∧ ∀ J, IsLev J → IsPeriodicAbelianSubspace u.S (RationalCentralUnipotent u) (levelWithCentre J) (nLie E) ∧
    (OpenLev (levelWithCentre (E := E) J) ∧ (levelWithCentre (E := E) J).K ≤ KfTwo E) ∧
    ∀ c, Form u.S (RationalBorelSubgroup₂ u C) (levelWithCentre J) c → IsLeftExpInvariant u.S (nLie E) c → Form u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J) c
def UnipotentPartitionOfUnity : Prop := AllTwo fun E _ _ _ _ u => ∃ f, Part u.S (RationalCentralUnipotent u ⊔ AdelicUnipotentSubgroup E) (KfTwo E) (sg (E := E)) f
def chI (m m' : AutomorphicRepresentationsGL.CP E → ℤ) (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : ℂ := ∏ i, (z i).val ^ m i * star (z i).val ^ m' i
def Arch : Prop := Calc → GeodesicActionProperties → HeightUnderBorel → ForAllCuspData fun E _ _ _ _ u C => ∃ (n : ℕ) (m m' : Fin n → AutomorphicRepresentationsGL.CP E → ℤ), ∀ (L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)),
  (∀ s c, Form u.S (RationalBorelAdelicUnipotent u C) L c → Form u.S (RationalBorelAdelicUnipotent u C) L (formLeftTranslation (aH E s) c)) → ∀ (z : Fin n → AutomorphicRepresentationsGL.CP E → ℂˣ) c,
  Form u.S (RationalBorelAdelicUnipotent u C) L c → ClN u.S (C.b 0) c → IsExactNearCusp u.S (RationalBorelAdelicUnipotent u C) L (C.b 0)
    ((List.ofFn fun j => formLeftTranslation (aH E ((1, z j), 1)) - algebraMap ℂ _ (chI (m j) (m' j) (z j))).prod c)
def TorusHeckeOnInvariantForms : Prop := ForAllCuspData fun E _ _ _ _ u C => ∀ J, IsLev J →
  (∀ s c, Form u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J) c → Form u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J) (formLeftTranslation (aH E s) c)) ∧ (∀ t, sg t ∈ RationalBorelAdelicUnipotent u C) ∧
  (∃ U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ, IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) ∧
    (∀ s ∈ U, ∀ c, Form u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J) c → formLeftTranslation (aH E (1, s)) c = c) ∧
    ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → ∀ x : (Fv E v)ˣ, ‖x.val‖ = 1 → (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x).2 ∈ U) ∧
  ∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → heckeT v ∈ (levelWithCentre J).hecke ∧ ∀ c, Form u.S (RationalBorelAdelicUnipotent u C) (levelWithCentre J) c →
    heckeAction₂ (heckeT v) c = (SymplecticTransfer.qv v : ℂ) • formLeftTranslation (aH E (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (SymplecticTransfer.unif v))) c + formLeftTranslation (aH E (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (SymplecticTransfer.unif v))⁻¹) c
def FiniteAlgebraicHeckeCharacters : Prop := UnitaryTraceFormula.AllK fun E _ _ => ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (ρ : AutomorphicRepresentationsGL.IdeleGroup₃ E →* Module.End ℂ W)
  (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) (n : ℕ) (m m' : Fin n → AutomorphicRepresentationsGL.CP E → ℤ), IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) → (∀ t, ρ (AutomorphicRepresentationsGL.principalIdele₂ E t) = 1) →
  (∀ s ∈ U, ρ (1, s) = 1) →
  (∀ z : Fin n → AutomorphicRepresentationsGL.CP E → ℂˣ, (List.ofFn fun j => ρ ((1, z j), 1) - algebraMap ℂ _ (chI (m j) (m' j) (z j))).prod = 0) →
  ∃ (k : ℕ) (χ : Fin k → AutomorphicRepresentationsGL.Hecke E), (∀ j, IsAlgebraicHeckeChar (χ j) ∧ (∀ s ∈ U, (χ j).χ (1, s) = 1) ∧ ∀ v x, (χ j).loc v x = (χ j).χ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x)) ∧
    ∀ (g : Fin k → AutomorphicRepresentationsGL.IdeleGroup₃ E) (q : Fin k → ℂ),
      (List.ofFn fun j => q j • ρ (g j) + ρ (g j)⁻¹ - algebraMap ℂ _ (((χ j).χ (g j) : ℂ) + q j / (χ j).χ (g j))).prod = 0
end GLTwoDatum
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoDatum
namespace IdeleClassRepresentatives
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem rpE : IsEmpty (AutomorphicRepresentationsGL.RP E) :=
  ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))⟩
theorem continuous_infinityTypeCharacter (m m' : AutomorphicRepresentationsGL.CP E → ℤ) : Continuous (chI m m') := by
  unfold chI
  refine continuous_finsetProd _ fun i _ => ?_
  have c1 : Continuous fun z : AutomorphicRepresentationsGL.CP E → ℂˣ => (z i).val := Units.continuous_val.comp (continuous_apply i)
  have n1 : ∀ z : AutomorphicRepresentationsGL.CP E → ℂˣ, (z i).val ≠ 0 := fun z => (z i).ne_zero
  exact (c1.zpow₀ _ fun z => Or.inl (n1 z)).mul ((continuous_star.comp c1).zpow₀ _ fun z => Or.inl (star_ne_zero.2 (n1 z)))
theorem infinityTypeCharacter_mulSingle (m m' : AutomorphicRepresentationsGL.CP E → ℤ) (i) (z : ℂˣ) : chI m m' (Pi.mulSingle i z) = z.val ^ m i * star z.val ^ m' i := by
  unfold chI
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.mulSingle_eq_of_ne hb]
  · simp
theorem split (x : AutomorphicRepresentationsGL.IdeleGroup₃ E) : x = ((1, x.1.2), 1) * (1, x.2) := by
  have := rpE (E := E)
  refine Prod.ext (Prod.ext (funext fun w => (this.false w).elim) ?_) ?_ <;> simp
theorem cont_of (ψ : AutomorphicRepresentationsGL.IdeleGroup₃ E →* ℂˣ) (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) (hU : IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ)) (m m' : AutomorphicRepresentationsGL.CP E → ℤ)
    (h1 : ∀ s ∈ U, ψ (1, s) = 1) (h2 : ∀ z, (ψ ((1, z), 1) : ℂ) = chI m m' z) : Continuous ψ := by
  let f : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ →* ℂˣ := ψ.comp (MonoidHom.inr _ _)
  have hf : Continuous f := continuous_of_continuousAt_one f (by
    refine ContinuousAt.congr (f := fun _ => (1 : ℂˣ)) continuousAt_const ?_
    filter_upwards [hU.mem_nhds U.one_mem] with s hs
    rw [show f s = ψ (1, s) from rfl, h1 s hs])
  refine Units.isEmbedding_val₀.continuous_iff.2 ?_
  have e : (fun x : AutomorphicRepresentationsGL.IdeleGroup₃ E => (ψ x : ℂ)) = fun x => chI m m' x.1.2 * (f x.2 : ℂ) := by
    funext x
    conv_lhs => rw [split x, map_mul, Units.val_mul, h2]
    rfl
  show Continuous fun x : AutomorphicRepresentationsGL.IdeleGroup₃ E => (ψ x : ℂ)
  rw [e]
  exact ((continuous_infinityTypeCharacter m m').comp (continuous_snd.comp continuous_fst)).mul (Units.continuous_val.comp (hf.comp continuous_snd))
theorem reps (U : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) (hU : IsOpen (U : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ)) : ∃ X : Finset (AutomorphicRepresentationsGL.IdeleGroup₃ E), ∀ g, ∃ x ∈ X,
    ∃ (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (t : Eˣ) (u : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ), u ∈ U ∧ g = ((1, z), 1) * x * (AutomorphicRepresentationsGL.principalIdele₂ E t * (1, u)) := by
  classical
  have rp := rpE (E := E)
  let V : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ := U ⊔ ((MonoidHom.snd _ _).comp (AutomorphicRepresentationsGL.principalIdele₂ E)).range
  have hV : IsOpen (V : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) := Subgroup.isOpen_mono (le_sup_left) hU
  let Z : Subgroup (AutomorphicRepresentationsGL.IdeleGroup₃ E) := V.comap (MonoidHom.snd _ _)
  have hZ : IsOpen (Z : Set (AutomorphicRepresentationsGL.IdeleGroup₃ E)) := hV.preimage continuous_snd
  have hp : (WeilDeligneTheory.principalIdele₄ E).range ≤ Z := by
    rintro _ ⟨t, rfl⟩
    exact (le_sup_right : _ ≤ V) ⟨t, rfl⟩
  have fi := ClassFieldsTheory.B.fin_idx (K := E) (Z := Z) hZ hp
  have : Finite (AutomorphicRepresentationsGL.IdeleGroup₃ E ⧸ Z) := Subgroup.finiteIndex_iff_finite_quotient.1 fi
  have := Fintype.ofFinite (AutomorphicRepresentationsGL.IdeleGroup₃ E ⧸ Z)
  refine ⟨Finset.univ.image fun q : AutomorphicRepresentationsGL.IdeleGroup₃ E ⧸ Z => q.out, fun g => ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Z g
  refine ⟨_, Finset.mem_image.2 ⟨(g : AutomorphicRepresentationsGL.IdeleGroup₃ E ⧸ Z), Finset.mem_univ _, rfl⟩, ?_⟩
  have hw : ((h : AutomorphicRepresentationsGL.IdeleGroup₃ E)⁻¹).2 ∈ V := Z.inv_mem h.2
  obtain ⟨u, hu, r, ⟨t, rfl⟩, e⟩ := Subgroup.mem_sup.1 hw
  refine ⟨((h : AutomorphicRepresentationsGL.IdeleGroup₃ E)⁻¹).1.2 * ((AutomorphicRepresentationsGL.principalIdele₂ E t).1.2)⁻¹, t, u, hu, ?_⟩
  rw [hh]
  have : (h : AutomorphicRepresentationsGL.IdeleGroup₃ E)⁻¹ = ((1, ((h : AutomorphicRepresentationsGL.IdeleGroup₃ E)⁻¹).1.2 * ((AutomorphicRepresentationsGL.principalIdele₂ E t).1.2)⁻¹), 1) * (AutomorphicRepresentationsGL.principalIdele₂ E t * (1, u)) := by
    refine Prod.ext (Prod.ext (funext fun w => (rp.false w).elim) ?_) ?_
    · simp
    · simp only [Prod.snd_mul, one_mul]
      rw [← e, mul_comm]; rfl
  calc g = (g * (h : AutomorphicRepresentationsGL.IdeleGroup₃ E)) * (h : AutomorphicRepresentationsGL.IdeleGroup₃ E)⁻¹ := by simp
    _ = (g * (h : AutomorphicRepresentationsGL.IdeleGroup₃ E)) * (((1, ((h : AutomorphicRepresentationsGL.IdeleGroup₃ E)⁻¹).1.2 * ((AutomorphicRepresentationsGL.principalIdele₂ E t).1.2)⁻¹), 1) * (AutomorphicRepresentationsGL.principalIdele₂ E t * (1, u))) := by rw [← this]
    _ = _ := by rw [← mul_assoc, mul_comm (g * (h : AutomorphicRepresentationsGL.IdeleGroup₃ E))]
end IdeleClassRepresentatives
theorem IdeleClassRepresentatives.finiteAlgebraicHeckeCharacters_holds : FiniteAlgebraicHeckeCharacters := by
  intro E _ _ W _ _ ρ U n m m' hU h1 h2 h3
  obtain ⟨X, hX⟩ := IdeleClassRepresentatives.reps (E := E) U hU
  obtain ⟨k, ψ, j, a1, a2, a3⟩ := FiniteAlgebraHoms.grp_homs (Z := AutomorphicRepresentationsGL.CP E → ℂˣ) (fun z => ((1, z), 1)) ρ n (fun j => chI (m j) (m' j)) X
    (fun g => by
      obtain ⟨x, hx, z, t, u, hu, e⟩ := hX g
      exact ⟨x, hx, z, _, by rw [map_mul, h1, h2 u hu, one_mul], e⟩) h3
  have u1 : ∀ l, ∀ s ∈ U, ψ l (1, s) = 1 := fun l s hs => a1 l _ (h2 s hs)
  have c1 : ∀ l, Continuous (ψ l) := fun l => IdeleClassRepresentatives.cont_of _ U hU _ _ (u1 l) (a2 l)
  let χ : Fin k → AutomorphicRepresentationsGL.Hecke E := fun l => ⟨(ψ l)⁻¹, (c1 l).inv, fun t => by
    rw [MonoidHom.inv_apply, a1 l _ (h1 t), inv_one]⟩
  have χv : ∀ l x, (χ l).χ x = (ψ l x)⁻¹ := fun l x => rfl
  refine ⟨k, χ, fun l => ⟨⟨-m (j l), -m' (j l), fun i z => ?_⟩, fun s hs => ?_, fun v x => AutomorphicRepresentationsGL.Hecke.loc_apply _ _ _⟩, fun g q => ?_⟩
  · rw [χv, Units.val_inv_eq_inv_val, a2, IdeleClassRepresentatives.infinityTypeCharacter_mulSingle]
    simp only [Pi.neg_apply, zpow_neg, mul_inv]
  · rw [χv, u1 l s hs, inv_one]
  · rw [← a3 g q]
    congr 2
    funext l
    rw [χv, Units.val_inv_eq_inv_val]
    congr 2
    rw [div_inv_eq_mul]
end GLTwoDatum
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LineAverageCartanFormula
open GLTwoDatum
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
  {S : Sym G A ι κ}
variable (Gf) in
abbrev LeftFlowCartanFormulaFor (S : Sym G A ι κ) : Prop := ∀ (Z : S.g) (c : Frm G Gf ι), IsSmoothForm₂ S c →
  (EqK S c → IsSmoothForm₂ S (ioL S Z c) ∧ EqK S (ioL S Z c) ∧ ∀ s (x : G × Gf), HasDerivAt (fun s => c (S.ex Z s * x.1, x.2))
    ((dExt S (ioL S Z c) + ioL S Z (dExt S c)) (S.ex Z s * x.1, x.2)) s) ∧
  ∀ w R, (∀ y, Continuous (w y)) → IsSmoothForm₂ S (weightedLeftIntegral S Z w R c) ∧ ∀ X, dRight S X (weightedLeftIntegral S Z w R c) = weightedLeftIntegral S Z w R (dRight S X c)
theorem real_coe_smul_eq (r : ℝ) (v : Finset ι → ℂ) : (r : ℂ) • v = r • v := by funext P; simp
def mvL (M : Matrix (Finset ι) (Finset ι) ℂ) : (Finset ι → ℂ) →L[ℝ] (Finset ι → ℂ) :=
  LinearMap.toContinuousLinearMap ((Matrix.mulVecLin M).restrictScalars ℝ)
theorem cnt_w {w : ℝ → ℝ} {g : ℝ → Finset ι → ℂ} (hw : Continuous w) (hg : Continuous g) :
    Continuous fun s => (w s : ℂ) • g s := (Complex.continuous_ofReal.comp hw).smul hg
theorem mv_int (M : Matrix (Finset ι) (Finset ι) ℂ) {w : ℝ → ℝ} {g : ℝ → Finset ι → ℂ} (hw : Continuous w)
    (hg : Continuous g) (a b : ℝ) :
    M *ᵥ ∫ s in a..b, (w s : ℂ) • g s = ∫ s in a..b, (w s : ℂ) • (M *ᵥ g s) := by
  have h := (mvL M).intervalIntegral_comp_comm (μ := volume) (a := a) (b := b) (f := fun s => (w s : ℂ) • g s)
    ((cnt_w hw hg).intervalIntegrable _ _)
  refine Eq.trans h.symm (intervalIntegral.integral_congr fun s _ => ?_)
  exact Matrix.mulVec_smul _ _ _
variable {Z : S.g} {c c' : Frm G Gf ι} {w : Gf → ℝ → ℝ} {R : Gf → ℝ}
theorem cnt_c (hs : IsSmoothForm₂ S c) (Z : S.g) (x : G × Gf) : Continuous fun s => c (S.ex Z s * x.1, x.2) :=
  ((hs x.2).cont).comp ((S.toLG.ex_cont Z).mul continuous_const)
theorem isSmoothForm_dRight (hs : IsSmoothForm₂ S c) (X : S.g) : IsSmoothForm₂ S (dRight S X c) := fun y => (hs y).smooth_rightLieDerivative X
theorem weightedLeftIntegral_apply (x : G × Gf) : weightedLeftIntegral S Z w R c x = ∫ s in (0 : ℝ)..R x.2, (w x.2 s : ℂ) • c (S.ex Z s * x.1, x.2) := rfl
theorem mulVec_weightedLeftIntegral (hs : IsSmoothForm₂ S c) (hw : ∀ y, Continuous (w y)) (M : Matrix (Finset ι) (Finset ι) ℂ) (x : G × Gf) :
    M *ᵥ weightedLeftIntegral S Z w R c x = ∫ s in (0 : ℝ)..R x.2, (w x.2 s : ℂ) • (M *ᵥ c (S.ex Z s * x.1, x.2)) :=
  mv_int M (hw x.2) (cnt_c hs Z x) _ _
theorem eqK_weightedLeftIntegral (hs : IsSmoothForm₂ S c) (hw : ∀ y, Continuous (w y)) (hk : EqK S c) : EqK S (weightedLeftIntegral S Z w R c) := by
  intro k hk' x
  have e := mulVec_weightedLeftIntegral (Z := Z) (R := R) hs hw (complexify₂ (Lam (S.adp k))) (x.1 * k, x.2)
  refine e.trans (intervalIntegral.integral_congr fun s _ => ?_)
  have := hk k hk' (S.ex Z s * x.1, x.2)
  simp only [mul_assoc] at this
  simp only [this]
structure DescendingWeightsLengths (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (w : Gf → ℝ → ℝ) (R : Gf → ℝ) : Prop where
  cont : ∀ y, Continuous (w y)
  wG : ∀ γ ∈ Γ, ∀ y, w (γ.2 * y) = w y
  wK : ∀ u ∈ L.K, ∀ y, w (y * u) = w y
  rG : ∀ γ ∈ Γ, ∀ y, R (γ.2 * y) = R y
  rK : ∀ u ∈ L.K, ∀ y, R (y * u) = R y
variable {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf}
theorem weightedLeftIntegral_invariant (hW : DescendingWeightsLengths Γ L w R) (descentField1 : ∀ γ ∈ Γ, ∀ s, γ.1 * S.ex Z s = S.ex Z s * γ.1)
    (hi : ∀ γ ∈ Γ, ∀ x, c (γ * x) = c x) (γ) (hγ : γ ∈ Γ) (x) : weightedLeftIntegral S Z w R c (γ * x) = weightedLeftIntegral S Z w R c x := by
  simp only [weightedLeftIntegral_apply, Prod.fst_mul, Prod.snd_mul, hW.rG γ hγ, hW.wG γ hγ]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have e : γ * (S.ex Z s * x.1, x.2) = (S.ex Z s * (γ.1 * x.1), γ.2 * x.2) :=
    Prod.ext (by simp [← mul_assoc, descentField1 γ hγ s]) rfl
  simp only [← e, hi γ hγ]
theorem weightedLeftIntegral_level (hW : DescendingWeightsLengths Γ L w R) (hl : ∀ (u : L.K) (x : G × Gf), c (x.1, x.2 * u) = (L.χ u : ℂ) • c x)
    (u : L.K) (x : G × Gf) : weightedLeftIntegral S Z w R c (x.1, x.2 * u) = (L.χ u : ℂ) • weightedLeftIntegral S Z w R c x := by
  simp only [weightedLeftIntegral_apply, hW.rK _ u.2, hW.wK _ u.2]
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have := hl u (S.ex Z s * x.1, x.2)
  simp only at this
  simp only [this, smul_comm (L.χ u : ℂ)]
theorem form_weightedLeftIntegral (hL : LeftFlowCartanFormulaFor Gf S) (hW : DescendingWeightsLengths Γ L w R) (descentField1 : ∀ γ ∈ Γ, ∀ s, γ.1 * S.ex Z s = S.ex Z s * γ.1)
    (hc : Form S Γ L c) : Form S Γ L (weightedLeftIntegral S Z w R c) :=
  ⟨⟨eqK_weightedLeftIntegral hc.2 hW.cont hc.1.eqK, weightedLeftIntegral_invariant hW descentField1 hc.1.inv, weightedLeftIntegral_level hW hc.1.lev⟩,
    ((hL Z c hc.2).2 w R hW.cont).1⟩
theorem weightedLeftIntegral_add (hs : IsSmoothForm₂ S c) (hs' : IsSmoothForm₂ S c') (hw : ∀ y, Continuous (w y)) :
    weightedLeftIntegral S Z w R (c + c') = weightedLeftIntegral S Z w R c + weightedLeftIntegral S Z w R c' := by
  funext x
  simp only [Pi.add_apply, weightedLeftIntegral_apply, smul_add]
  exact intervalIntegral.integral_add ((cnt_w (hw x.2) (cnt_c hs Z x)).intervalIntegrable _ _)
    ((cnt_w (hw x.2) (cnt_c hs' Z x)).intervalIntegrable _ _)
theorem dExt_weightedLeftIntegral (hL : LeftFlowCartanFormulaFor Gf S) (hs : IsSmoothForm₂ S c) (hw : ∀ y, Continuous (w y)) :
    dExt S (weightedLeftIntegral S Z w R c) = weightedLeftIntegral S Z w R (dExt S c) := by
  have e : ∀ i, dRight S (S.Y i) (weightedLeftIntegral S Z w R c) = weightedLeftIntegral S Z w R (dRight S (S.Y i) c) := fun i =>
    ((hL Z c hs).2 w R hw).2 (S.Y i)
  funext x
  simp only [dExt, e, weightedLeftIntegral_apply]
  have e2 := fun i => mv_int (eps ℂ i) (hw x.2) (cnt_c (isSmoothForm_dRight hs (S.Y i)) Z x) 0 (R x.2)
  simp only [e2]
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (cnt_w (hw x.2) (by
      have h1 := (cnt_c (isSmoothForm_dRight hs (S.Y i)) Z x)
      exact (mvL (eps ℂ i)).continuous.comp h1)).intervalIntegrable _ _]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [Finset.smul_sum]
theorem eq_sub_of_add_neg_eq_zero_sub {V : Type} [AddCommGroup V] {X Y a : V} (h : X + -Y = 0 - a) : X = Y - a := by
  rw [← sub_eq_zero]
  have e : X - (Y - a) = X + -Y - (0 - a) := by abel
  rw [e, h, sub_self]
theorem ibp {g g' : ℝ → Finset ι → ℂ} {m : ℝ} (hm : 0 < m) (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g') :
    ∫ s in (0 : ℝ)..m, ((1 - s / m : ℝ) : ℂ) • g' s = (∫ s in (0 : ℝ)..m, ((m⁻¹ : ℝ) : ℂ) • g s) - g 0 := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun s => (hg s).continuousAt
  have cw : Continuous fun s : ℝ => 1 - s / m := by fun_prop
  have hd : ∀ s, HasDerivAt (fun s => (1 - s / m) • g s) ((1 - s / m) • g' s + (-m⁻¹) • g s) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s / m) (-m⁻¹) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id s).mul_const m⁻¹).const_sub 1
    exact h1.fun_smul (hg s)
  have c1 : Continuous fun s => (1 - s / m) • g' s := cw.smul hg'
  have c2 : Continuous fun s => (-m⁻¹) • g s := cg.const_smul (-m⁻¹)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := m) (fun s _ => hd s)
    ((c1.add c2).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)] at e
  simp only [real_coe_smul_eq]
  simp only [sub_self, zero_div, sub_zero, zero_smul, one_smul, div_self hm.ne'] at e
  have e3 : ∫ s in (0 : ℝ)..m, (-m⁻¹) • g s = -∫ s in (0 : ℝ)..m, m⁻¹ • g s := by
    simp only [neg_smul, intervalIntegral.integral_neg]
  rw [e3] at e
  exact eq_sub_of_add_neg_eq_zero_sub e
end LineAverageCartanFormula
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LineAverageCartanFormula
open GLTwoDatum
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
  {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {n : Submodule ℝ A}
  {Y Z : S.g} {m : Gf → ℝ} {c c' : Frm G Gf ι} {w : Gf → ℝ → ℝ} {R : Gf → ℝ}
structure Dir (S : Sym G A ι κ) (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (n : Submodule ℝ A) (Y : S.g) (m : Gf → ℝ) : Prop where
  dat : IsPeriodicAbelianSubspace S Γ L n
  mem : Y.1 ∈ n
  pos : ∀ y, 0 < m y
  mG : ∀ γ ∈ Γ, ∀ y, m (γ.2 * y) = m y
  mK : ∀ u ∈ L.K, ∀ y, m (y * u) = m y
  per : ∀ y, ∃ u : L.K, L.χ u = 1 ∧ (S.ex Y (m y), y * u * y⁻¹) ∈ Γ
def wtP (m : Gf → ℝ) : Gf → ℝ → ℝ := fun y _ => (m y)⁻¹
def wtH (m : Gf → ℝ) : Gf → ℝ → ℝ := fun y s => 1 - s / m y
variable (S) in
def opP (Y : S.g) (m : Gf → ℝ) (c : Frm G Gf ι) : Frm G Gf ι := weightedLeftIntegral S Y (wtP m) m c
variable (S) in
def opH (Y : S.g) (m : Gf → ℝ) (c : Frm G Gf ι) : Frm G Gf ι := weightedLeftIntegral S Y (wtH m) m (ioL S Y c)
theorem wOk_wtP_of_dir (d : Dir S Γ L n Y m) : DescendingWeightsLengths Γ L (wtP m) m :=
  ⟨fun y => continuous_const, fun γ h y => by funext s; simp only [wtP, d.mG γ h],
    fun u h y => by funext s; simp only [wtP, d.mK u h], d.mG, d.mK⟩
theorem wOk_wtH_of_dir (d : Dir S Γ L n Y m) : DescendingWeightsLengths Γ L (wtH m) m :=
  ⟨fun y => continuous_const.sub (continuous_id.div_const _), fun γ h y => by funext s; simp only [wtH, d.mG γ h],
    fun u h y => by funext s; simp only [wtH, d.mK u h], d.mG, d.mK⟩
theorem leftFlowVectorField_mul_of_commute (Z : S.g) {g : G} (h : S.r g * Z.1 = Z.1 * S.r g) (x : G) : leftFlowVectorField S Z (g * x) = leftFlowVectorField S Z x := by
  have e : S.r (g * x)⁻¹ * Z.1 * S.r (g * x) = S.r x⁻¹ * Z.1 * S.r x := by
    simp only [_root_.mul_inv_rev, map_mul, mul_assoc]
    rw [← mul_assoc Z.1, ← h, mul_assoc (S.r g), ← mul_assoc (S.r g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
  simp only [leftFlowVectorField, e]
theorem leftContraction_apply (x : G × Gf) : ioL S Z c x = contr (leftFlowVectorField S Z x.1) *ᵥ c x := rfl
theorem leftContraction_add : ioL S Z (c + c') = ioL S Z c + ioL S Z c' := by
  funext x; simp only [leftContraction_apply, Pi.add_apply, Matrix.mulVec_add]
theorem form_leftContraction (hL : LeftFlowCartanFormulaFor Gf S) (descentField1 : ∀ γ ∈ Γ, S.r γ.1 * Z.1 = Z.1 * S.r γ.1) (hc : Form S Γ L c) :
    Form S Γ L (ioL S Z c) := by
  obtain ⟨a, b, -⟩ := (hL Z c hc.2).1 hc.1.eqK
  refine ⟨⟨b, fun γ hγ x => ?_, fun u x => ?_⟩, a⟩
  · simp only [leftContraction_apply, Prod.fst_mul, leftFlowVectorField_mul_of_commute Z (descentField1 γ hγ), hc.1.inv γ hγ]
  · simp only [leftContraction_apply, hc.1.lev u x, Matrix.mulVec_smul]
theorem Dir.rc (d : Dir S Γ L n Y m) : ∀ γ ∈ Γ, S.r γ.1 * Y.1 = Y.1 * S.r γ.1 := fun γ h => (d.dat.cen γ h Y d.mem).1
theorem Dir.ec (d : Dir S Γ L n Y m) : ∀ γ ∈ Γ, ∀ s, γ.1 * S.ex Y s = S.ex Y s * γ.1 := fun γ h => (d.dat.cen γ h Y d.mem).2
theorem form_periodAverage (hL : LeftFlowCartanFormulaFor Gf S) (d : Dir S Γ L n Y m) (hc : Form S Γ L c) : Form S Γ L (opP S Y m c) :=
  form_weightedLeftIntegral hL (wOk_wtP_of_dir d) d.ec hc
theorem form_homotopyOperator (hL : LeftFlowCartanFormulaFor Gf S) (d : Dir S Γ L n Y m) (hc : Form S Γ L c) : Form S Γ L (opH S Y m c) :=
  form_weightedLeftIntegral hL (wOk_wtH_of_dir d) d.ec (form_leftContraction hL d.rc hc)
theorem weightedLeftIntegral_eq_zero_on {O : Set (G × Gf)} (hO : IsLeftExpInvariant S n (· ∈ O)) (hY : Y.1 ∈ n) (h0 : ∀ x ∈ O, c x = 0) (x) (hx : x ∈ O) :
    weightedLeftIntegral S Y w R c x = 0 := by
  have e : ∀ s, c (S.ex Y s * x.1, x.2) = 0 := fun s => h0 _ (cast (hO Y hY s x).symm hx)
  simp only [weightedLeftIntegral_apply, e, smul_zero, intervalIntegral.integral_zero]
def IsInvariantAlongDirection {V : Type} (Z : S.g) (c : G × Gf → V) : Prop := ∀ s (x : G × Gf), c (S.ex Z s * x.1, x.2) = c x
theorem inZ_weightedLeftIntegral (hcm : ∀ s t, S.ex Y s * S.ex Z t = S.ex Z t * S.ex Y s) (h : IsInvariantAlongDirection Z c) : IsInvariantAlongDirection Z (weightedLeftIntegral S Y w R c) := by
  intro t x
  simp only [weightedLeftIntegral_apply]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have := h t (S.ex Y s * x.1, x.2)
  simp only [← mul_assoc, hcm s t]
  simp only [← mul_assoc] at this
  simp only [this]
theorem isInvariantAlongDirection_leftContraction (hr : ∀ t, S.r (S.ex Z t) * Y.1 = Y.1 * S.r (S.ex Z t)) (h : IsInvariantAlongDirection Z c) : IsInvariantAlongDirection Z (ioL S Y c) := by
  intro t x
  simp only [leftContraction_apply, leftFlowVectorField_mul_of_commute Y (hr t), h t x]
theorem cm_r (hN : IsPeriodicAbelianSubspace S Γ L n) (hZ : Z.1 ∈ n) (hY : Y.1 ∈ n) (s : ℝ) : S.r (S.ex Z s) * Y.1 = Y.1 * S.r (S.ex Z s) :=
  ((hN.comm Z Y hZ hY).2 s).1
theorem cm_ex (hN : IsPeriodicAbelianSubspace S Γ L n) (hZ : Z.1 ∈ n) (hY : Y.1 ∈ n) (s t : ℝ) : S.ex Z s * S.ex Y t = S.ex Y t * S.ex Z s :=
  (((hN.comm Z Y hZ hY).2 s).2.2 t).1
theorem vq_weightedLeftIntegral {q : ℕ} (hN : IsPeriodicAbelianSubspace S Γ L n) (hY : Y.1 ∈ n) (hs : IsSmoothForm₂ S c) (hw : ∀ y, Continuous (w y)) (h : IsKilledByContractions S n q c) :
    IsKilledByContractions S n q (weightedLeftIntegral S Y w R c) := by
  intro l hl hq x
  have e : ∀ s, (l.map fun Z => contr (leftFlowVectorField S Z x.1)).prod *ᵥ c (S.ex Y s * x.1, x.2) = 0 := fun s => by
    have h1 := h l hl hq (S.ex Y s * x.1, x.2)
    have h2 : (l.map fun Z => contr (leftFlowVectorField S Z (S.ex Y s * x.1))) = l.map fun Z => contr (leftFlowVectorField S Z x.1) :=
      List.map_congr_left fun Z hZ => by rw [leftFlowVectorField_mul_of_commute Z (cm_r hN hY (hl Z hZ) s)]
    simpa only [h2] using h1
  rw [mulVec_weightedLeftIntegral hs hw]
  simp only [e, smul_zero, intervalIntegral.integral_zero]
theorem leftContraction_mem_filtration {q : ℕ} (hY : Y.1 ∈ n) (h : IsKilledByContractions S n (q + 1) c) : IsKilledByContractions S n q (ioL S Y c) := by
  intro l hl hq x
  have h1 := h (l ++ [Y]) (fun Z hZ => by
    rcases List.mem_append.1 hZ with a | a
    · exact hl Z a
    · rw [List.mem_singleton.1 a]; exact hY) (by simp [hq]) x
  simpa [leftContraction_apply, Matrix.mulVec_mulVec, List.prod_append] using h1
theorem homotopyOperator_formula (hL : LeftFlowCartanFormulaFor Gf S) (hD : ∀ c, Form S Γ L c → Form S Γ L (dExt S c)) (d : Dir S Γ L n Y m) (hc : Form S Γ L c) :
    dExt S (opH S Y m c) + opH S Y m (dExt S c) = opP S Y m c - c := by
  have hc' := hD c hc
  have hI := form_leftContraction (Z := Y) hL d.rc hc
  have hI' := form_leftContraction (Z := Y) hL d.rc hc'
  have hdI := hD _ hI
  have hw := (wOk_wtH_of_dir d).cont
  rw [opH, opH, dExt_weightedLeftIntegral hL hI.2 hw, ← weightedLeftIntegral_add hdI.2 hI'.2 hw]
  funext x
  have hg := ((hL Y c hc.2).1 hc.1.eqK).2.2
  have hcont := cnt_c (c := dExt S (ioL S Y c) + ioL S Y (dExt S c)) (fun y => (hdI.2 y).add (hI'.2 y)) Y x
  have h1 := ibp (d.pos x.2) (fun s => hg s x) hcont
  have e0 : c (S.ex Y 0 * x.1, x.2) = c x := by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero]
  rw [e0] at h1
  exact h1
theorem per_g (d : Dir S Γ L n Y m) (hc : Form S Γ L c) (x : G × Gf) :
    Function.Periodic (fun s => c (S.ex Y s * x.1, x.2)) (m x.2) := by
  intro s
  show c (S.ex Y (s + m x.2) * x.1, x.2) = c (S.ex Y s * x.1, x.2)
  have e : S.ex Y (s + m x.2) = S.ex Y (m x.2) * S.ex Y s := by rw [add_comm, LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_add]
  rw [e, mul_assoc]
  generalize S.ex Y s * x.1 = a
  obtain ⟨u, hu, hg⟩ := d.per x.2
  have h1 := hc.1.inv _ hg (a, x.2 * ((u⁻¹ : L.K) : Gf))
  have e1 : ((S.ex Y (m x.2), x.2 * u * x.2⁻¹) * (a, x.2 * ((u⁻¹ : L.K) : Gf))) = (S.ex Y (m x.2) * a, x.2) :=
    Prod.ext rfl (by simp [mul_assoc])
  have h2 := hc.1.lev u⁻¹ (a, x.2)
  rw [e1] at h1
  rw [h1]
  simp only at h2
  rw [h2, map_inv, hu]
  simp
theorem isInvariantAlongDirection_periodAverage (d : Dir S Γ L n Y m) (hc : Form S Γ L c) : IsInvariantAlongDirection Y (opP S Y m c) := by
  intro t x
  simp only [opP, weightedLeftIntegral_apply, wtP]
  have e : ∀ s, c (S.ex Y s * (S.ex Y t * x.1), x.2) = (fun s => c (S.ex Y s * x.1, x.2)) (s + t) := fun s => by
    simp only [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_add, mul_assoc]
  simp only [e, intervalIntegral.integral_smul]
  congr 1
  rw [intervalIntegral.integral_comp_add_right (fun s => c (S.ex Y s * x.1, x.2)) t, zero_add, add_comm (m x.2)]
  have h1 := (per_g d hc x).intervalIntegral_add_eq t 0
  rwa [zero_add] at h1
theorem hty_opP_opH_of_dir (hL : LeftFlowCartanFormulaFor Gf S) (hD : ∀ c, Form S Γ L c → Form S Γ L (dExt S c)) (d : Dir S Γ L n Y m) :
    AveragingHomotopy S Γ L n (opP S Y m) (opH S Y m) where
  form c hc := ⟨form_periodAverage hL d hc, form_homotopyOperator hL d hc⟩
  add c c' hc hc' := ⟨weightedLeftIntegral_add hc.2 hc'.2 (wOk_wtP_of_dir d).cont, by
    rw [opH, leftContraction_add]
    exact weightedLeftIntegral_add (form_leftContraction hL d.rc hc).2 (form_leftContraction hL d.rc hc').2 (wOk_wtH_of_dir d).cont⟩
  eq c hc := homotopyOperator_formula hL hD d hc
  loc c hc O hO h0 x hx := ⟨weightedLeftIntegral_eq_zero_on hO d.mem h0 x hx, weightedLeftIntegral_eq_zero_on hO d.mem (fun x hx => by
    simp only [leftContraction_apply, h0 x hx, Matrix.mulVec_zero]) x hx⟩
  inv c hc h := ⟨fun Z hZ => inZ_weightedLeftIntegral (cm_ex d.dat d.mem hZ) (h Z hZ), fun Z hZ =>
    inZ_weightedLeftIntegral (cm_ex d.dat d.mem hZ) (isInvariantAlongDirection_leftContraction (cm_r d.dat hZ d.mem) (h Z hZ))⟩
  low c q hc := ⟨vq_weightedLeftIntegral d.dat d.mem hc.2 (wOk_wtP_of_dir d).cont, fun h =>
    vq_weightedLeftIntegral d.dat d.mem (form_leftContraction hL d.rc hc).2 (wOk_wtH_of_dir d).cont (leftContraction_mem_filtration d.mem h)⟩
end LineAverageCartanFormula
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LineAverageCartanFormula
open GLTwoDatum
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
  {S : Sym G A ι κ} {Γ : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {n : Submodule ℝ A}
  {P P' h h' : Frm G Gf ι → Frm G Gf ι} {c c' : Frm G Gf ι}
theorem form_zero : Form S Γ L (0 : Frm G Gf ι) :=
  ⟨⟨fun k _ x => by simp, fun _ _ _ => rfl, fun u x => by simp⟩, fun y => smooth_const_lieGroup 0⟩
theorem dExt_zero : dExt S (0 : Frm G Gf ι) = 0 := by
  funext x; simp [dExt, dRight]
theorem formHomotopy_id : AveragingHomotopy S Γ L n id (fun _ => 0) where
  form c hc := ⟨hc, form_zero⟩
  add c c' _ _ := ⟨rfl, by simp⟩
  eq c hc := by simp [dExt_zero]
  loc c hc O hO h0 x hx := ⟨h0 x hx, rfl⟩
  inv c hc hi := ⟨hi, fun Z hZ s x => rfl⟩
  low c q hc := ⟨id, fun _ l hl hq x => by simp⟩
structure FormCalculusRules (S : Sym G A ι κ) (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) : Prop where
  lin : ∀ c c' (s : ℂ), Form S Γ L c → Form S Γ L c' → Form S Γ L (s • c + c') ∧ dExt S (s • c + c') = s • dExt S c + dExt S c'
  dd : ∀ c, Form S Γ L c → Form S Γ L (dExt S c) ∧ dExt S (dExt S c) = 0
theorem FormCalculusRules.add (C : FormCalculusRules S Γ L) (hc : Form S Γ L c) (hc' : Form S Γ L c') :
    Form S Γ L (c + c') ∧ dExt S (c + c') = dExt S c + dExt S c' := by
  simpa using C.lin c c' 1 hc hc'
theorem FormCalculusRules.sub (C : FormCalculusRules S Γ L) (hc : Form S Γ L c) (hc' : Form S Γ L c') :
    dExt S (c' - c) = dExt S c' - dExt S c := by
  have := (C.lin c c' (-1) hc hc').2
  have e : (-1 : ℂ) • c + c' = c' - c := by rw [neg_one_smul]; abel
  rw [e] at this
  rw [this, neg_one_smul]; abel
theorem formHomotopy_map_zero (H : AveragingHomotopy S Γ L n P h) : h 0 = 0 := by
  have := (H.add 0 0 form_zero form_zero).2
  rw [add_zero] at this
  exact left_eq_add.1 this
theorem dExt_comm_of_hty (C : FormCalculusRules S Γ L) (H : AveragingHomotopy S Γ L n P h) (hc : Form S Γ L c) : dExt S (P c) = P (dExt S c) := by
  have hd := C.dd c hc
  have f1 := H.form c hc
  have f2 := H.form _ hd.1
  have e1 := H.eq c hc
  have e2 := H.eq _ hd.1
  rw [hd.2, formHomotopy_map_zero H, add_zero] at e2
  have e3 := congrArg (dExt S) e1
  rw [(C.add (C.dd _ f1.2).1 f2.2).2, (C.dd _ f1.2).2, zero_add, e2, C.sub hc f1.1] at e3
  exact (sub_left_injective e3).symm
theorem formHomotopy_comp (C : FormCalculusRules S Γ L) (H : AveragingHomotopy S Γ L n P h) (H' : AveragingHomotopy S Γ L n P' h') :
    AveragingHomotopy S Γ L n (P ∘ P') (fun c => h' c + h (P' c)) where
  form c hc := ⟨(H.form _ (H'.form c hc).1).1, (C.add (H'.form c hc).2 (H.form _ (H'.form c hc).1).2).1⟩
  add c c' hc hc' := by
    have a := H'.add c c' hc hc'
    have b := H.add _ _ (H'.form c hc).1 (H'.form c' hc').1
    refine ⟨by simp only [Function.comp_apply, a.1, b.1], ?_⟩
    simp only [a.1, a.2, b.2]; abel
  eq c hc := by
    have f := H'.form c hc
    have g := H.form _ f.1
    have e1 := H'.eq c hc
    have e2 := H.eq _ f.1
    simp only [Function.comp_apply]
    rw [(C.add f.2 g.2).2, ← dExt_comm_of_hty C H' hc]
    calc _ = (dExt S (h' c) + h' (dExt S c)) + (dExt S (h (P' c)) + h (dExt S (P' c))) := by abel
      _ = _ := by rw [e1, e2]; abel
  loc c hc O hO h0 x hx := by
    have a := H'.loc c hc O hO h0
    have b := H.loc _ (H'.form c hc).1 O hO (fun x hx => (a x hx).1) x hx
    exact ⟨b.1, by simp only [Pi.add_apply, (a x hx).2, b.2, add_zero]⟩
  inv c hc hi := by
    have a := H'.inv c hc hi
    have b := H.inv _ (H'.form c hc).1 a.1
    exact ⟨b.1, fun Z hZ s x => by simp only [Pi.add_apply, a.2 Z hZ s x, b.2 Z hZ s x]⟩
  low c q hc := by
    have f := (H'.form c hc).1
    refine ⟨fun v => (H.low _ q f).1 ((H'.low c q hc).1 v), fun v l hl hq x => ?_⟩
    have a := (H'.low c q hc).2 v l hl hq x
    have b := (H.low _ q f).2 ((H'.low c (q + 1) hc).1 v) l hl hq x
    simp only [Pi.add_apply, Matrix.mulVec_add, a, b, add_zero]
theorem exists_formHomotopy_invariant_list (hL : LeftFlowCartanFormulaFor Gf S) (C : FormCalculusRules S Γ L) {m : Gf → ℝ} (l : List S.g) (hl : ∀ Y ∈ l, Dir S Γ L n Y m)
    (hN : IsPeriodicAbelianSubspace S Γ L n) :
    ∃ P h, AveragingHomotopy S Γ L n P h ∧ ∀ c, Form S Γ L c → ∀ Y ∈ l, IsInvariantAlongDirection Y (P c) := by
  induction l with
  | nil => exact ⟨id, fun _ => 0, formHomotopy_id, by simp⟩
  | cons Y l ih =>
    obtain ⟨P', h', H', hi⟩ := ih fun Z hZ => hl Z (List.mem_cons_of_mem _ hZ)
    have d := hl Y List.mem_cons_self
    have hD := fun c hc => (C.dd c hc).1
    refine ⟨_, _, formHomotopy_comp C (hty_opP_opH_of_dir hL hD d) H', fun c hc Z hZ => ?_⟩
    have f := (H'.form c hc).1
    rcases List.mem_cons.1 hZ with rfl | hZ'
    · exact isInvariantAlongDirection_periodAverage d f
    · exact inZ_weightedLeftIntegral (cm_ex hN d.mem (hl Z hZ).mem) (hi c hc Z hZ')
theorem isInvariantAlongDirection_sum (hN : IsPeriodicAbelianSubspace S Γ L n) {r : ℕ} {Y : Fin r → S.g} (hY : ∀ j, (Y j).1 ∈ n) {c : Frm G Gf ι}
    (hi : ∀ j, IsInvariantAlongDirection (Y j) c) (a : Fin r → ℝ) (T : Finset (Fin r)) :
    (∑ j ∈ T, a j • Y j).1 ∈ n ∧ IsInvariantAlongDirection (∑ j ∈ T, a j • Y j) c := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨n.zero_mem, fun s x => by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_z]⟩
  | insert j T hj ih =>
    rw [Finset.sum_insert hj]
    have h1 : (a j • Y j).1 ∈ n := n.smul_mem _ (hY j)
    refine ⟨n.add_mem h1 ih.1, fun s x => ?_⟩
    have e1 := ((hN.comm _ _ h1 ih.1).2 s).2.1
    have e2 := (((hN.comm _ _ (hY j) (hY j)).2 s).2.2 (a j)).2
    rw [e1, e2, mul_assoc]
    exact (hi j _ (_, x.2)).trans (ih.2 s x)
end LineAverageCartanFormula
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace LineAverageCartanFormula
open FlowPullbackHomotopy
open GLTwoDatum
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A]
  [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf]
  {S : Sym G A ι κ}
def psL (Z : S.g) (z : ℝ × RealCoordinateSpace ι) : RealCoordinateSpace ι := S.act (S.r (S.ex Z z.1)) z.2
theorem leftFlow_pt (Z : S.g) (s : ℝ) (x : G) : psL Z (s, S.pt x) = S.pt (S.ex Z s * x) := (S.pt_mul _ _).symm
theorem leftFlow_zero (Z : S.g) {y} (hy : y ∈ S.U) : psL Z (0, y) = y := by
  simp only [psL, LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero]; exact S.act_one y hy
theorem contDiffAt_leftFlow (Z : S.g) (t : ℝ) {y} (hy : y ∈ S.U) : ContDiffAt ℝ ∞ (psL Z) (t, y) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  have cE : ContDiff ℝ ∞ (NormedSpace.exp : A → A) :=
    contDiff_iff_contDiffAt.2 fun a => (NormedSpace.exp_analytic a).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun p : A × (ι → ℝ) => S.act p.1 p.2) (S.r (S.ex Z t), y) :=
    (S.actionSmooth _ y hy).of_le le_top
  have h2 : ContDiff ℝ ∞ fun z : ℝ × RealCoordinateSpace ι => (NormedSpace.exp (z.1 • Z.1), z.2) := by
    refine ContDiff.prodMk (ContDiff.comp (g := NormedSpace.exp) cE ?_) contDiff_snd
    fun_prop
  have h1' : ContDiffAt ℝ ∞ (fun p : A × (ι → ℝ) => S.act p.1 p.2) (NormedSpace.exp (t • Z.1), y) := by
    rw [← S.r_ex]; exact h1
  have h3 := ContDiffAt.comp (g := fun p : A × (ι → ℝ) => S.act p.1 p.2) (t, y) h1' h2.contDiffAt
  refine h3.congr_of_eventuallyEq (.of_forall fun z => ?_)
  simp [psL, S.r_ex]
theorem flL (Z : S.g) : Fl (psL Z) S.U :=
  ⟨S.U_open, fun t y hy => contDiffAt_leftFlow Z t hy, fun t y hy => S.act_mem _ y hy⟩
def lieElementOfCartanPart (y : ι → ℝ) : S.g := ∑ i, y i • S.Y i
theorem lieElementOfCartanPart_val (y : ι → ℝ) : (lieElementOfCartanPart (S := S) y).1 = noncompactCombination S y := by
  simp [lieElementOfCartanPart, noncompactCombination]
theorem jacobian_leftFlow (Z : S.g) (s : ℝ) (x : G) :
    (aM (psL Z) (s, S.pt x))ᵀ * S.D x = S.D (S.ex Z s * x) := by
  refine FlowProjection.mat_ext fun y => ?_
  set W : S.g := lieElementOfCartanPart y
  have hp : FlowProjection.proj S W.1 = y := by rw [lieElementOfCartanPart_val, FlowProjection.proj_vecY]
  have cur1 := pt_curve (S := S) x W.2 (γ := fun t => x * S.ex W t) (s := 0)
    (by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero]) (cR (L := S.toLG) W x)
  have cur2 := pt_curve (S := S) (S.ex Z s * x) W.2 (γ := fun t => S.ex Z s * x * S.ex W t) (s := 0)
    (by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero]) (cR (L := S.toLG) W _)
  have h0 := (contDiffAt_leftFlow Z s (S.pt_mem x)).differentiableAt (by simp)
  have cur3 := h0.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) s).prodMk cur1)
    (by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero])
  have e3 : (psL Z ∘ fun t => (s, S.pt (x * S.ex W t))) = fun t => S.pt (S.ex Z s * x * S.ex W t) := funext fun t => by
    simp only [Function.comp_def]; rw [leftFlow_pt, mul_assoc]
  rw [e3] at cur3
  have h4 := cur3.unique cur2
  rw [hp] at h4
  rw [← Matrix.mulVec_mulVec, ← h4]
  exact (fd_aM _ _).symm
theorem aM_zero (Z : S.g) {y} (hy : y ∈ S.U) : aM (psL Z) (0, y) = 1 := by
  obtain ⟨x, rfl⟩ := S.trans y hy
  change aM (psL Z) (0, S.pt x) = 1
  have h := jacobian_leftFlow Z 0 x
  rw [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero, one_mul] at h
  have u : IsUnit (S.D x).det := Ne.isUnit (S.D_det x)
  have h1 : (aM (psL Z) (0, S.pt x))ᵀ = 1 := by
    have := congrArg (· * (S.D x)⁻¹) h
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u] using this
  simpa using congrArg Matrix.transpose h1
theorem conj_mem_lieAlgebra₃ (Z : S.g) (x : G) : S.r x⁻¹ * Z.1 * S.r x ∈ S.g := S.toLG.ad x Z.1 Z.2
theorem qv_psL_zero_eq_mulVec (Z : S.g) (x : G) : timeDerivative (psL Z) (0, S.pt x) = S.D x *ᵥ leftFlowVectorField S Z x := by
  have h0 := (contDiffAt_leftFlow Z 0 (S.pt_mem x)).differentiableAt (by simp)
  refine fd_line h0 ?_
  have hd : HasDerivAt (fun t => S.r (S.ex Z t * x)) (S.r x * (S.r x⁻¹ * Z.1 * S.r x)) 0 := by
    have e : S.r x * (S.r x⁻¹ * Z.1 * S.r x) = Z.1 * S.r x := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [e]; exact cL (L := S.toLG) Z x
  have cur := pt_curve (S := S) x (conj_mem_lieAlgebra₃ Z x) (γ := fun t => S.ex Z t * x) (s := 0)
    (by simp [LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_zero]) hd
  have e : (fun s : ℝ => psL Z ((0, S.pt x) + s • ((1 : ℝ), (0 : RealCoordinateSpace ι)))) = fun s => S.pt (S.ex Z s * x) := funext fun s => by
    have := leftFlow_pt Z s x
    simpa using this
  rw [e]; exact cur
theorem pullback_leftFlow_apply (Z : S.g) (s : ℝ) (x : G) {β : RealCoordinateSpace ι → ComplexExteriorVector ι} :
    opL (S.N x) (FlowPullbackForm (psL Z) β (s, S.pt x)) = opL (S.N (S.ex Z s * x)) (β (S.pt (S.ex Z s * x))) := by
  have eM : S.N x * Lam (aM (psL Z) (s, S.pt x)) = S.N (S.ex Z s * x) := by
    simp only [Sym.N]
    rw [← Lam_mul, ← jacobian_leftFlow Z s x, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [FlowPullbackHomotopy.FlowPullbackForm, ← exteriorOperator_mul, eM, leftFlow_pt]
theorem HT_zero (Z : S.g) (x : G) {β : RealCoordinateSpace ι → ComplexExteriorVector ι} :
    HomotopyIntegrand₂ (psL Z) β (0, S.pt x) = opL (UnitaryBaseChange.EulerPoincareKernelHomotopy.io (S.D x *ᵥ leftFlowVectorField S Z x)) (β (S.pt x)) := by
  rw [HomotopyIntegrand₂, aM_zero Z (S.pt_mem x), Lam_one, one_mul, leftFlow_zero Z (S.pt_mem x), qv_psL_zero_eq_mulVec]
variable {cy : G → ComplexExteriorVector ι} {β : RealCoordinateSpace ι → ComplexExteriorVector ι}
theorem contr_leftFlowVectorField_eq (Z : S.g) (hc : ∀ x, cy x = opL (S.N x) (β (S.pt x))) (x : G) :
    contr (leftFlowVectorField S Z x) *ᵥ cy x = opL (S.N x) (HomotopyIntegrand₂ (psL Z) β (0, S.pt x)) := by
  rw [contr_op, hc, HT_zero, ← exteriorOperator_mul, ← exteriorOperator_mul]
  have := io_mul_Lam (S.D x)ᵀ (leftFlowVectorField S Z x)
  rw [Matrix.transpose_transpose] at this
  exact congrArg (fun M => opL M (β (S.pt x))) this
theorem smooth_flowContraction_zero (Z : S.g) (hα : SmU S.U β) : SmU S.U fun y => HomotopyIntegrand₂ (psL Z) β (0, y) := fun y hy => by
  have h1 := contDiffAt_homotopyIntegrand (Ψ := psL Z) (α := β) (z := (0, y)) (contDiffAt_leftFlow Z 0 hy) (hα _ ((flL Z).mem 0 y hy))
  exact ContDiffAt.comp (g := HomotopyIntegrand₂ (psL Z) β) (f := fun y => ((0 : ℝ), y)) y h1 (contDiffAt_const.prodMk contDiffAt_id)
theorem chart_form_equivariant (hc : ∀ x, cy x = opL (S.N x) (β (S.pt x))) {k} (hk : k ∈ S.K) (x : G) :
    complexify₂ (Lam (S.adp k)) *ᵥ cy (x * k) = cy x := by
  rw [hc, hc x, S.pt_R hk, S.N_R hk, ← exteriorOperator_apply, ← exteriorOperator_mul, ← mul_assoc, ← Lam_mul, S.adjointP_orthogonal' hk, Lam_one, one_mul]
theorem hasDerivAt_cartan_formula {c : Frm G Gf ι} {y' : Gf} {α : RealCoordinateSpace ι → ComplexExteriorVector ι} (Z : S.g) (hα : SmU S.U α)
    (hc : ∀ x, c (x, y') = opL (S.N x) (α (S.pt x))) (x : G) :
    HasDerivAt (fun s => c (S.ex Z s * x, y'))
      ((dExt S (ioL S Z c) + ioL S Z (dExt S c)) (x, y')) 0 := by
  have hdc : ∀ x, dExt S c (x, y') = opL (S.N x) (dfl α (S.pt x)) := fun x =>
    chart_d (cy := fun x => c (x, y')) hα hc x
  have h1 := chart_d (cy := fun x => ioL S Z c (x, y')) (α := fun y => HomotopyIntegrand₂ (psL Z) α (0, y)) (smooth_flowContraction_zero Z hα)
    (fun x => contr_leftFlowVectorField_eq Z hc x) x
  have h2 : ioL S Z (dExt S c) (x, y') = opL (S.N x) (HomotopyIntegrand₂ (psL Z) (dfl α) (0, S.pt x)) := contr_leftFlowVectorField_eq Z hdc x
  have h3 := ht_d (t := 0) (flL Z) hα (S.pt_mem x)
  have e : (dExt S (ioL S Z c) + ioL S Z (dExt S c)) (x, y') = opL (S.N x) (fderiv ℝ (FlowPullbackForm (psL Z) α) (0, S.pt x) (1, 0)) := by
    rw [← h3, map_add, ← h1, ← h2]; rfl
  rw [e]
  have d0 := (contDiffAt_pullbackForm (Ψ := psL Z) (α := α) (z := (0, S.pt x)) (contDiffAt_leftFlow Z 0 (S.pt_mem x))
    (hα _ ((flL Z).mem 0 _ (S.pt_mem x)))).differentiableAt (by simp)
  have d1 := d0.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (S.pt x))) (by simp)
  have d2 := (opL (S.N x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d1
  refine d2.congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp only [Function.comp_def, id]
  rw [pullback_leftFlow_apply, hc]
theorem cartan_formula_left_flow {c : Frm G Gf ι} (hs : IsSmoothForm₂ S c) (hk : EqK S c) (Z : S.g) :
    IsSmoothForm₂ S (ioL S Z c) ∧ EqK S (ioL S Z c) ∧ ∀ s (x : G × Gf), HasDerivAt (fun s => c (S.ex Z s * x.1, x.2))
      ((dExt S (ioL S Z c) + ioL S Z (dExt S c)) (S.ex Z s * x.1, x.2)) s := by
  have ch : ∀ y', ∃ α, SmU S.U α ∧ ∀ x, c (x, y') = opL (S.N x) (α (S.pt x)) := fun y' =>
    exists_chart (cy := fun x => c (x, y')) (hs y') (fun k hk' x => hk k hk' (x, y'))
  choose α hα hc using ch
  have eI : ∀ y', ∀ x, ioL S Z c (x, y') = opL (S.N x) (HomotopyIntegrand₂ (psL Z) (α y') (0, S.pt x)) := fun y' x =>
    contr_leftFlowVectorField_eq Z (hc y') x
  refine ⟨fun y' => ?_, fun k hk' x => ?_, fun s x => ?_⟩
  · rw [funext (eI y')]
    exact smooth_opL_N (β := fun y => HomotopyIntegrand₂ (psL Z) (α y') (0, y)) (smooth_flowContraction_zero Z (hα y'))
  · exact chart_form_equivariant (cy := fun g => ioL S Z c (g, x.2)) (β := fun y => HomotopyIntegrand₂ (psL Z) (α x.2) (0, y)) (eI x.2) hk' x.1
  · have h0 := hasDerivAt_cartan_formula (c := c) Z (hα x.2) (hc x.2) (S.ex Z s * x.1)
    have h1 := HasDerivAt.comp_sub_const (f := fun u => c (S.ex Z u * (S.ex Z s * x.1), x.2)) s s
      (by rw [sub_self]; exact h0)
    refine h1.congr_of_eventuallyEq (.of_forall fun t => ?_)
    show c (S.ex Z t * x.1, x.2) = c (S.ex Z (t - s) * (S.ex Z s * x.1), x.2)
    rw [← mul_assoc, ← LocalHarmonicAnalysis.IntertwinerWhittakerLemmas.LG.ex_add, sub_add_cancel]
end LineAverageCartanFormula
end LocallySymmetricDeRham
end
end
section
open Matrix Filter Topology MeasureTheory
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoDatum
theorem leftFlowCartanFormula_holds : LeftFlowCartanFormula := by
  intro G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hGf Z c hs
  refine ⟨fun hk => LineAverageCartanFormula.cartan_formula_left_flow hs hk Z, fun w R hw => ⟨fun y => ?_, fun X => ?_⟩⟩
  · exact LineAverageCartanFormula.smooth_integral_leftFlow (φ := fun x => c (x, y)) (hs y) Z (w y) (hw y) (R y)
  · funext x
    exact LineAverageCartanFormula.rightDeriv_integral_leftFlow (φ := fun g => c (g, x.2)) (hs x.2) Z X (w x.2) (hw x.2) (R x.2) x.1
theorem periodAverageHomotopy_holds : PeriodAverageHomotopy := by
  intro hC hL G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hGf Γ L n hN
  have CS : LineAverageCartanFormula.FormCalculusRules S Γ L := ⟨fun c c' s h h' => ⟨((hC G A ι κ Gf S hGf Γ L).1 c c' s h h').1,
      ((hC G A ι κ Gf S hGf Γ L).1 c c' s h h').2.1⟩,
    fun c h => ⟨((hC G A ι κ Gf S hGf Γ L).2.1 c h).1, ((hC G A ι κ Gf S hGf Γ L).2.1 c h).2.2.1⟩⟩
  have LS : LineAverageCartanFormula.LeftFlowCartanFormulaFor Gf S := hL G A ι κ Gf S hGf
  obtain ⟨r, Y, m, hY, hsp, hp, hmG, hmK, hper⟩ := hN.per
  have hd : ∀ Z ∈ (List.finRange r).map Y, LineAverageCartanFormula.Dir S Γ L n Z m := fun Z hZ => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hZ
    exact ⟨hN, hY j, hp, hmG, hmK, fun y => hper y j⟩
  obtain ⟨P, h, H, hi⟩ := LineAverageCartanFormula.exists_formHomotopy_invariant_list LS CS _ hd hN
  refine ⟨P, h, H, fun c hc Z hZ => ?_⟩
  obtain ⟨a, rfl⟩ := hsp Z hZ
  exact (LineAverageCartanFormula.isInvariantAlongDirection_sum hN hY (fun j => hi c hc (Y j) (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)) a Finset.univ).2
end GLTwoDatum
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace GLTwoDatum
theorem cut_holds : Cut := by
  intro _ G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ Γ L Kf C hK _ c hc ⟨γ₀, hγ₀, T, hT⟩
  exact RightConvolutionHeight.cut_main C hK hγ₀ hc hT

namespace TorusWeightDeterminant
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]

theorem auxiliary_map_trivial_case (i : AutomorphicRepresentationsGL.CP E) : UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E 1) i = i := Subtype.ext (by
  show InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1
  rw [AutomorphicRepresentationsGL.coE, InfinitePlace.mk_embedding])

theorem swap_zero_eq_id (i : AutomorphicRepresentationsGL.CP E) : UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E 1) i = MonoidHom.id _ := by
  unfold UnitaryBaseChange.MatrixLatticeDatum.sw
  rw [if_pos]
  show AutomorphicRepresentationsGL.coE i = AutomorphicRepresentationsGL.coE (UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E 1) i)
  rw [auxiliary_map_trivial_case]

theorem eH_fst_apply (x : AutomorphicRepresentationsGL.GA E (Fin 2)) (w : AutomorphicRepresentationsGL.CP E) : (UnitaryTraceFormula.eH E 1 x).1 w = x.1.2 w := by
  refine (UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_apply (A0 E 1) 1 x.1 w).trans ?_
  show (1 : GL (Fin (1 + 1)) ℂ) * UnitaryBaseChange.MatrixLatticeDatum.sw (A0 E 1) w (x.1.2 (UnitaryBaseChange.MatrixLatticeDatum.wI (A0 E 1) w)) * (1 : GL (Fin (1 + 1)) ℂ)⁻¹ = _
  rw [one_mul, inv_one, mul_one, swap_zero_eq_id, auxiliary_map_trivial_case]
  rfl

theorem fst_symm (y : ArchimedeanTimesFiniteGL2 E) (w : AutomorphicRepresentationsGL.CP E) : ((UnitaryTraceFormula.eH E 1).symm y).1.2 w = y.1 w := by
  rw [← eH_fst_apply]
  simp

theorem snd_symm (y : ArchimedeanTimesFiniteGL2 E) : ((UnitaryTraceFormula.eH E 1).symm y).2 = e0 E (1 + 1) y.2 := rfl

theorem empty_case : IsEmpty (AutomorphicRepresentationsGL.RP E) :=
  ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)) w.2⟩

theorem diag_inv_apply_one_zero {R : Type} [CommRing R] (s : Rˣ) : ((dgU R s)⁻¹).val 1 0 = 0 := by
  rw [← map_inv]
  show Matrix.diagonal ![(s⁻¹).val, 1] 1 0 = 0
  simp

theorem det_eq_one_of_mem_unitriangularSubgroup {R : Type} [CommRing R] {a : GL (Fin 2) R} (h : a ∈ UnitriangularSubgroup₂ R) : Matrix.GeneralLinearGroup.det a = 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine Units.ext ?_
  show a.val.det = 1
  rw [Matrix.det_fin_two, h1, h2, h3]
  simp

end TorusWeightDeterminant
open TorusWeightDeterminant in
theorem htB_holds : HeightUnderBorel := by
  intro E _ _ _ _ u C hC
  obtain ⟨c, hc⟩ := hC.ht
  have : IsEmpty (AutomorphicRepresentationsGL.RP E) := empty_case
  have key : ∀ (t : AutomorphicRepresentationsGL.GA E (Fin 2)), (∀ w, (t.1.2 w).val 1 0 = 0) → t.2.val 1 0 = 0 → ∀ x,
      C.b 0 (UnitaryTraceFormula.eH E 1 t⁻¹ * x) = C.b 0 x - (2 * ∑ w, Real.log (‖(t.1.2 w).val 0 0‖ ^ 2) +
      2 * ∑ᶠ v : Pl E, Real.log ‖AutomorphicRepresentationsGL.ev v (t.2.val 0 0)‖ + Real.log (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet t⁻¹))) := by
    intro t h1 h2 x
    obtain ⟨X, rfl⟩ : ∃ X, UnitaryTraceFormula.eH E 1 X = x := ⟨(UnitaryTraceFormula.eH E 1).symm x, by simp⟩
    rw [← map_mul]
    have a := hc (t⁻¹ * X)
    have b := hc X
    have d := RightConvolutionHeight.ht_tri t h1 h2 X
    show C.b 0 (u.d.g.e (t⁻¹ * X)) = C.b 0 (u.d.g.e X) - _
    rw [a, b]
    linarith
  refine ⟨fun n hn x => ?_, fun s => ?_⟩
  · set y := (UnitaryTraceFormula.eH E 1).symm n with hy
    have hn1 : ∀ w, n.1 w ∈ UnitriangularSubgroup₂ ℂ := fun w => ((Subgroup.mem_pi _).1 (Subgroup.mem_prod.1 hn).1) w (Set.mem_univ _)
    have hn2 : e0 E (1 + 1) n.2 ∈ UnitriangularSubgroup₂ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := (Subgroup.mem_prod.1 hn).2
    have ty1 : ∀ w, (y⁻¹).1.2 w ∈ UnitriangularSubgroup₂ ℂ := fun w => by
      show (y.1.2 w)⁻¹ ∈ _
      rw [hy, fst_symm]
      exact inv_mem (hn1 w)
    have ty2 : (y⁻¹).2 ∈ UnitriangularSubgroup₂ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := inv_mem (show y.2 ∈ UnitriangularSubgroup₂ (AutomorphicRepresentationsGL.FiniteAdeles₄ E) from hn2)
    have h := key y⁻¹ (fun w => (ty1 w).1) ty2.1 x
    have e : UnitaryTraceFormula.eH E 1 y = n := by simp [hy]
    rw [inv_inv, e] at h
    have hd : AutomorphicRepresentationsGL.adelicDet y = 1 := by
      refine Prod.ext (Prod.ext (funext fun w => isEmptyElim w) (funext fun w => ?_)) ?_
      · show Matrix.GeneralLinearGroup.det (y.1.2 w) = 1
        rw [hy, fst_symm]
        exact det_eq_one_of_mem_unitriangularSubgroup (hn1 w)
      · exact det_eq_one_of_mem_unitriangularSubgroup hn2
    rw [h]
    have a1 : ∀ w, ((y⁻¹).1.2 w).val 0 0 = 1 := fun w => (ty1 w).2.1
    have a2 : (y⁻¹).2.val 0 0 = 1 := ty2.2.1
    simp only [a1, a2, hd, map_one, norm_one, one_pow, Real.log_one, AutomorphicRepresentationsGL.ideleNorm_one₂, Finset.sum_const_zero, finsum_zero,
      mul_zero, add_zero, sub_zero]
  · set y := (UnitaryTraceFormula.eH E 1).symm (aH E s) with hy
    have h1 : ∀ w, ((y⁻¹).1.2 w).val 1 0 = 0 := fun w => by
      show ((y.1.2 w)⁻¹).val 1 0 = 0
      rw [hy, fst_symm]
      exact diag_inv_apply_one_zero _
    have h2 : (y⁻¹).2.val 1 0 = 0 := by
      show ((y.2)⁻¹).val 1 0 = 0
      have : y.2 = dgU _ s.2 := by
        rw [hy, snd_symm]
        simp [aH]
      rw [this]
      exact diag_inv_apply_one_zero _
    obtain ⟨D, hD⟩ : ∃ D, ∀ x, C.b 0 (UnitaryTraceFormula.eH E 1 y⁻¹⁻¹ * x) = C.b 0 x - D := ⟨_, key y⁻¹ h1 h2⟩
    have e : UnitaryTraceFormula.eH E 1 y = aH E s := by simp [hy]
    refine ⟨-D, fun x => ?_⟩
    have h := hD x
    rw [inv_inv, e] at h
    rw [h]
    ring
end GLTwoDatum
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BottomRowHeight
open GLTwoDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
def dl (y : GLTwoFiniteAdelic E) : Pl E → ℝ := fun w => lv (ArithmeticGroupCohomology.localComponentGL w (e0 E (1 + 1) y))
theorem cmp_val (w : Pl E) (A : GL (Fin (1 + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (i j) : (ArithmeticGroupCohomology.localComponentGL w A).val i j = AutomorphicRepresentationsGL.ev w (A.val i j) := rfl
theorem integralGLSubgroup_le (w : Pl E) : SymplecticTransfer.IntegralGLSubgroup w (Fin 2) ≤ BottomRowRightStabilizer := by
  refine (Subgroup.closure_le _).2 ?_
  rintro k ⟨h1, h2⟩ A
  exact logHeight_mul_integral A k h1 h2
theorem dl_mul_of_mem_level (y u : GLTwoFiniteAdelic E) (hu : u ∈ KfTwo E) : dl (y * u) = dl y := by
  funext w
  have h : projPGLTwo E u ∈ ArithmeticGroupCohomology.prodSubgroupPGL fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := hu
  obtain ⟨g, hg, e⟩ := h
  have hc : g⁻¹ * e0 E (1 + 1) u ∈ Subgroup.center (GL (Fin (1 + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := QuotientGroup.eq.1 e
  obtain ⟨s, hs⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hc
  have hw : ArithmeticGroupCohomology.localComponentGL w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := (Subgroup.mem_iInf.1 hg w)
  have e2 : e0 E (1 + 1) u = g * (g⁻¹ * e0 E (1 + 1) u) := by group
  simp only [dl]
  rw [map_mul, e2, map_mul, map_mul, ← mul_assoc]
  rw [lv_mul_scalar _ _ (AutomorphicRepresentationsGL.ev w s) ?_]
  · exact integralGLSubgroup_le w hw _
  · ext i j
    rw [cmp_val, ← hs]
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply]
theorem dl_central_unipotent_mul (c y : GLTwoFiniteAdelic E) (h : (e0 E (1 + 1) c).val 1 0 = 0) (h' : (e0 E (1 + 1) c).val 0 0 = (e0 E (1 + 1) c).val 1 1) :
    dl (c * y) = dl y := by
  funext w
  simp only [dl]
  rw [map_mul, map_mul]
  refine logHeight_mul_of_diag_eq _ _ ?_ ?_
  · rw [cmp_val, h, map_zero]
  · rw [cmp_val, cmp_val, h']
theorem sg2 (t : Eˣ) (i j) : (e0 E (1 + 1) (sg t).2).val i j = (Matrix.diagonal ![algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) t.val, 1]) i j := by
  have : e0 E (1 + 1) (sg t).2 = dgU _ (AutomorphicRepresentationsGL.principalIdele₂ E t).2 := (e0 E (1 + 1)).apply_symm_apply _
  rw [this]
  rfl
theorem dl_sg_mul_eq_add_log_norm (t : Eˣ) (y : GLTwoFiniteAdelic E) : dl ((sg t).2 * y) = dl y + fun w => Real.log ‖toV w t.val‖ := by
  funext w
  simp only [dl, Pi.add_apply]
  rw [map_mul, map_mul, logHeight_upperTriangular_mul]
  · rw [cmp_val, cmp_val, sg2, sg2]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, norm_one, Real.log_one]
    rw [AutomorphicRepresentationsGL.ev_alg]
    ring
  · rw [cmp_val, sg2]; simp
theorem dl_mul_of_mem_NH (c : ArchimedeanTimesFiniteGL2 E) (hc : c ∈ AdelicUnipotentSubgroup E) (y : GLTwoFiniteAdelic E) : dl (c.2 * y) = dl y := by
  obtain ⟨-, ⟨h1, h2, h3⟩⟩ := hc
  exact dl_central_unipotent_mul _ _ h1 (by rw [show (e0 E (1 + 1) c.2).val 0 0 = _ from h2, show (e0 E (1 + 1) c.2).val 1 1 = _ from h3])
end BottomRowHeight
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator ContDiff
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BottomRowHeight
open GLTwoDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
def lam (x : GiTwo E) : AutomorphicRepresentationsGL.CP E → ℝ := fun i => lc (x i)
def lt (t : Eˣ) : AutomorphicRepresentationsGL.CP E → ℝ := fun i => Real.log (Complex.normSq (AutomorphicRepresentationsGL.coE i t.val)) / 2
theorem lam_eq (c x : GiTwo E) (h : ∀ i, (c i).val 1 0 = 0 ∧ (c i).val 0 0 = (c i).val 1 1) : lam (c * x) = lam x :=
  funext fun i => lc_eq _ _ (h i).1 (h i).2
theorem lc_diagonal_mul (B A : GL (Fin 2) ℂ) (z : ℂ) (h : B.val = Matrix.diagonal ![z, 1]) :
    lc (B * A) = lc A + Real.log (Complex.normSq z) / 2 := by
  rw [lc_up _ _ (by rw [h]; simp), h]
  simp
  ring
theorem sg1 (t : Eˣ) (i) : ((sg t).1 i).val = Matrix.diagonal ![AutomorphicRepresentationsGL.coE i t.val, 1] := rfl
theorem lambda_apply_formula (t : Eˣ) (x : GiTwo E) : lam ((sg t).1 * x) = lam x + lt t := by
  funext i
  exact lc_diagonal_mul _ _ _ (sg1 t i)
theorem lam_K (u : GLTwoHarmonicDatum E) (x : GiTwo E) (k) (hk : k ∈ u.S.K) : lam (x * k) = lam x :=
  funext fun i => lc_k _ _ ((u.K k).1 hk i)
theorem nq : ContDiff ℝ ∞ Complex.normSq := by
  have : (Complex.normSq : ℂ → ℝ) = fun z : ℂ => z.re * z.re + z.im * z.im := funext Complex.normSq_apply
  rw [this]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
theorem en (i : AutomorphicRepresentationsGL.CP E) (a b) : ContDiff ℝ ∞ fun M : AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ => M i a b := by
  let L : (AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i a b, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff
theorem sm_toLG_lam (u : GLTwoHarmonicDatum E) : IsLocallySmoothRestriction u.S.toLG (lam (E := E)) := by
  refine IsLocallySmoothRestriction.pi fun i => ?_
  have c1 : ContDiff ℝ ∞ fun M : AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ =>
      Complex.normSq (M i 0 0 * M i 1 1 - M i 0 1 * M i 1 0) :=
    nq.comp (((en i 0 0).mul (en i 1 1)).sub ((en i 0 1).mul (en i 1 0)))
  have c2 : ContDiff ℝ ∞ fun M : AutomorphicRepresentationsGL.CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ =>
      Complex.normSq (M i 1 0) + Complex.normSq (M i 1 1) := (nq.comp (en i 1 0)).add (nq.comp (en i 1 1))
  have s1 := (smooth_r₂ (L := u.S.toLG)).comp c1
  have s2 := (smooth_r₂ (L := u.S.toLG)).comp c2
  have e1 : ∀ x : GiTwo E, Complex.normSq (u.S.toLG.r x i 0 0 * u.S.toLG.r x i 1 1 - u.S.toLG.r x i 0 1 * u.S.toLG.r x i 1 0) =
      Complex.normSq (x i).val.det := fun x => by
    rw [Matrix.det_fin_two]
    simp only [show u.S.toLG.r x i = (x i).val from u.r x i]
  have e2 : ∀ x : GiTwo E, Complex.normSq (u.S.toLG.r x i 1 0) + Complex.normSq (u.S.toLG.r x i 1 1) = q2 (x i) := fun x => by
    simp only [show u.S.toLG.r x i = (x i).val from u.r x i, q2]
  have l1 := s1.comp_at (f := Real.log) fun x => by
    filter_upwards [isOpen_ne.mem_nhds (by rw [e1]; exact normSq_det_ne_zero₂ (x i))] with v hv using Real.contDiffAt_log.2 hv
  have l2 := s2.comp_at (f := Real.log) fun x => by
    filter_upwards [isOpen_ne.mem_nhds (by rw [e2]; exact (q2_pos (x i)).ne')] with v hv using Real.contDiffAt_log.2 hv
  have l3 := (l1.comp (f := fun r : ℝ => r / 2) (contDiff_id.div_const 2)).sub l2
  show IsLocallySmoothRestriction u.S.toLG fun x : GiTwo E => Real.log (Complex.normSq (x i).val.det) / 2 - Real.log (q2 (x i))
  simpa only [e1, e2] using l3
theorem central_unipotent_entries_of_mem (u : GLTwoHarmonicDatum E) (γ : ArchimedeanTimesFiniteGL2 E) (h : γ ∈ RationalCentralUnipotent u) : (∀ i, (γ.1 i).val 1 0 = 0 ∧ (γ.1 i).val 0 0 = (γ.1 i).val 1 1) ∧
    (e0 E (1 + 1) γ.2).val 1 0 = 0 ∧ (e0 E (1 + 1) γ.2).val 0 0 = (e0 E (1 + 1) γ.2).val 1 1 := by
  obtain ⟨⟨x, hx, rfl⟩, hZ⟩ := h
  have hZ' : ∀ i, ((u.d.g.e.toMulEquiv.toMonoidHom x).1 i) ∈ CentralUnipotentSubgroup ℂ := fun i => hZ i trivial
  refine ⟨fun i => hZ' i, ?_⟩
  obtain ⟨b, k, e⟩ := (UnitaryTraceFormula.MatrixAlgebraLatticeDatum.mem_G x).1 hx
  have e' : u.d.g.e.toMulEquiv.toMonoidHom x = (fun i => (A0 E 1).gl i b * Matrix.GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k, UnitaryBaseChange.rat b) := e
  rw [e'] at hZ' ⊢
  obtain ⟨i⟩ : Nonempty (AutomorphicRepresentationsGL.CP E) := ⟨⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩⟩
  have hi := hZ' i
  have hs : (Matrix.GeneralLinearGroup.scalar (Fin (1 + 1)) (Units.mk0 (2 : ℂ) two_ne_zero) ^ k) =
      Matrix.GeneralLinearGroup.scalar (Fin (1 + 1)) ((Units.mk0 (2 : ℂ) two_ne_zero) ^ k) := (map_zpow _ _ _).symm
  simp only [hs] at hi
  obtain ⟨h1, h2⟩ := hi
  set c := (Units.mk0 (2 : ℂ) two_ne_zero) ^ k with hc
  have vv : ∀ p q, (((A0 E 1).gl i b * Matrix.GeneralLinearGroup.scalar (Fin (1 + 1)) c).val p q) = AutomorphicRepresentationsGL.coE i (b.val p q) * c.val := fun p q => by
    simp [Units.val_mul, UnitaryBaseChange.Arc.gl, A0, Matrix.GeneralLinearGroup.scalar]
  rw [vv] at h1
  rw [vv, vv] at h2
  have c0 : c.val ≠ 0 := c.ne_zero
  have b10 : b.val 1 0 = 0 := by
    have := (mul_eq_zero.1 h1).resolve_right c0
    simpa using this
  have b00 : b.val 0 0 = b.val 1 1 := (AutomorphicRepresentationsGL.coE i).injective (mul_right_cancel₀ c0 h2)
  have ev : ∀ p q, (e0 E (1 + 1) (UnitaryBaseChange.rat b)).val p q = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (b.val p q) := fun p q => by
    rw [UnitaryTraceFormula.MatrixAlgebraLatticeDatum.e0_rat]; rfl
  simp only [ev, b10, b00, map_zero, and_self]
end BottomRowHeight
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator ContDiff
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace BottomRowHeight
open GLTwoDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)]
def logNormAtPlaces (t : Eˣ) : Pl E → ℝ := fun w => Real.log ‖toV w t.val‖
theorem tv0 (w : Pl E) (t : Eˣ) : ‖toV w t.val‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero _).2 t.ne_zero)
theorem ord_mul (a b : Eˣ) : logNormAtPlaces (a * b) = logNormAtPlaces a + logNormAtPlaces b := by
  funext w
  simp only [logNormAtPlaces, Pi.add_apply, Units.val_mul, map_mul, norm_mul]
  exact Real.log_mul (tv0 w a) (tv0 w b)
theorem ci0 (i : AutomorphicRepresentationsGL.CP E) (t : Eˣ) : Complex.normSq (AutomorphicRepresentationsGL.coE i t.val) ≠ 0 :=
  (Complex.normSq_pos.2 ((map_ne_zero _).2 t.ne_zero)).ne'
theorem lt_mul (a b : Eˣ) : lt (a * b) = lt a + lt b := by
  funext i
  simp only [lt, Pi.add_apply, Units.val_mul, map_mul]
  rw [Real.log_mul (ci0 i a) (ci0 i b)]
  ring
theorem lt_norm (i : AutomorphicRepresentationsGL.CP E) (t : Eˣ) : lt t i = Real.log ‖AutomorphicRepresentationsGL.coE i t.val‖ := by
  have n0 : ‖AutomorphicRepresentationsGL.coE i t.val‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero _).2 t.ne_zero)
  rw [lt, Complex.normSq_eq_norm_sq, Real.log_pow]
  push_cast
  ring
theorem prop (B : Set (AutomorphicRepresentationsGL.CP E → ℝ)) (hB : IsCompact B) : {t : Eˣ | logNormAtPlaces t = 0 ∧ ∃ b ∈ B, b - lt t ∈ B}.Finite := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hB.isBounded
  have fin := SymplecticTransfer.finite_bdd (F := E) ∅ (Real.exp (R + R))
  refine (fin.preimage (Units.val_injective.injOn)).subset ?_
  rintro t ⟨ho, b, hb, hb'⟩
  have nb : ‖lt t‖ ≤ R + R := by
    have e : lt t = b - (b - lt t) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simpa using hR hb
    · simpa using hR hb'
  refine ⟨fun w => ?_, fun v hv => by simp at hv, fun v _ => ?_⟩
  · let i : AutomorphicRepresentationsGL.CP E := ⟨w, IsTotallyComplex.isComplex w⟩
    have e1 : lt t i ≤ R + R := (le_abs_self _).trans ((norm_le_pi_norm (lt t) i).trans nb)
    rw [lt_norm] at e1
    have e2 : ‖AutomorphicRepresentationsGL.coE i t.val‖ = w t.val := InfinitePlace.norm_embedding_eq w _
    rw [e2] at e1
    rw [← e2] at e1 ⊢
    have p : 0 < ‖AutomorphicRepresentationsGL.coE i t.val‖ := norm_pos_iff.2 ((map_ne_zero _).2 t.ne_zero)
    exact (Real.log_le_iff_le_exp p).1 e1
  · have : Real.log ‖toV v t.val‖ = 0 := congrFun ho v
    exact (Real.eq_one_of_pos_of_log_eq_zero (lt_of_le_of_ne (norm_nonneg _) (tv0 v t).symm) this).le
def LeftInvarianceSubgroup : Subgroup (ArchimedeanTimesFiniteGL2 E) where
  carrier := {γ | (∀ x, lam (γ.1 * x) = lam x) ∧ ∀ y, dl (γ.2 * y) = dl y}
  one_mem' := by simp
  mul_mem' {a b} ha hb := ⟨fun x => by rw [Prod.fst_mul, mul_assoc, ha.1, hb.1],
    fun y => by rw [Prod.snd_mul, mul_assoc, ha.2, hb.2]⟩
  inv_mem' {a} ha := ⟨fun x => by simpa using (ha.1 (a⁻¹.1 * x)).symm, fun y => by simpa using (ha.2 (a⁻¹.2 * y)).symm⟩
theorem le_St (u : GLTwoHarmonicDatum E) : RationalCentralUnipotent u ⊔ AdelicUnipotentSubgroup E ≤ LeftInvarianceSubgroup := by
  refine sup_le (fun γ h => ?_) (fun γ h => ⟨fun x => ?_, dl_mul_of_mem_NH γ h⟩)
  · obtain ⟨a, b, c⟩ := central_unipotent_entries_of_mem u γ h
    exact ⟨fun x => lam_eq _ _ a, fun y => dl_central_unipotent_mul _ _ b c⟩
  · refine lam_eq _ _ fun i => ?_
    obtain ⟨h1, h2, h3⟩ := h.1 i trivial
    exact ⟨h1, h2.trans h3.symm⟩
theorem main (u : GLTwoHarmonicDatum E) : ∃ f, Part u.S (RationalCentralUnipotent u ⊔ AdelicUnipotentSubgroup E) (KfTwo E) (sg (E := E)) f := by
  have : Countable Eˣ := Units.val_injective.countable
  obtain ⟨h, C, hc, hf, hs⟩ := core (T := Eˣ) lt logNormAtPlaces lt_mul ord_mul prop
  have e1 : ∀ (t : Eˣ) (x : ArchimedeanTimesFiniteGL2 E), lam (sg t * x).1 = lam x.1 + lt t := fun t x => lambda_apply_formula t x.1
  have e2 : ∀ (t : Eˣ) (x : ArchimedeanTimesFiniteGL2 E), dl (sg t * x).2 = dl x.2 + logNormAtPlaces t := fun t x => dl_sg_mul_eq_add_log_norm t x.2
  refine ⟨fun x => if dl x.2 ∈ C then h (lam x.1) else 0, fun y => ?_, fun k hk v hv x => ?_, fun γ hγ x => ?_, fun x => ?_, fun x => ?_⟩
  · by_cases hy : dl y ∈ C
    · simpa only [hy, if_true] using (sm_toLG_lam u).comp hc
    · simpa only [hy, if_false] using smooth_const_lieGroup (L := u.S.toLG) (0 : ℝ)
  · simp only [lam_K u _ k hk, dl_mul_of_mem_level _ v hv]
  · have := le_St u hγ
    simp only [Prod.fst_mul, Prod.snd_mul, this.1, this.2]
  · obtain ⟨W, hW, fW⟩ := hf (lam x.1) (dl x.2)
    refine ⟨lam ⁻¹' W, (sm_toLG_lam u).cont.continuousAt.preimage_mem_nhds hW, fW.subset ?_⟩
    rintro t ⟨w, hw, e⟩
    have e3 := e1 t (w, x.2)
    have e4 := e2 t (w, x.2)
    simp only [e3, e4] at e
    by_cases m : dl x.2 + logNormAtPlaces t ∈ C
    · rw [if_pos m] at e
      exact ⟨m, lam w, hw, e⟩
    · rw [if_neg m] at e
      exact (e rfl).elim
  · rw [← hs (lam x.1) (dl x.2)]
    exact finsum_congr fun t => by simp only [e1, e2]
end BottomRowHeight
namespace GLTwoDatum
theorem partN_holds : UnipotentPartitionOfUnity := by
  intro E _ _ _ _ u
  exact BottomRowHeight.main u
end GLTwoDatum
end LocallySymmetricDeRham
end
end
