import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.ArchimedeanFactor
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Matrix MeasureTheory
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

variable {k : Fld} [NumberField k] [IsCMField k]

def zT (T : Finset (InfinitePlace k)) (z : (RamanujanSelberg.Ad k)ˣ) : (RamanujanSelberg.Ad k)ˣ where
  val := mkA (fun w => if w ∈ T then z.val.1 w else 1) 1
  inv := mkA (fun w => if w ∈ T then z⁻¹.val.1 w else 1) 1
  val_inv := by
    refine Prod.ext (funext fun w => ?_) (mul_one _)
    show (if w ∈ T then z.val.1 w else 1) * (if w ∈ T then z⁻¹.val.1 w else 1) = 1
    split_ifs
    · exact congrArg (fun t : RamanujanSelberg.Ad k => t.1 w) z.val_inv
    · exact mul_one 1
  inv_val := by
    refine Prod.ext (funext fun w => ?_) (mul_one _)
    show (if w ∈ T then z⁻¹.val.1 w else 1) * (if w ∈ T then z.val.1 w else 1) = 1
    split_ifs
    · exact congrArg (fun t : RamanujanSelberg.Ad k => t.1 w) z.inv_val
    · exact mul_one 1

theorem zT_val_eq_mkA (T : Finset (InfinitePlace k)) (z : (RamanujanSelberg.Ad k)ˣ) :
    (zT T z).val = mkA (fun w => if w ∈ T then z.val.1 w else 1) 1 := rfl

theorem dia_zT_singleton_eq_jC {N : ℕ} (w : InfinitePlace k) (z : (RamanujanSelberg.Ad k)ˣ) (u : ℂˣ) (hu : u.val = evI w z.val) :
    (RamanujanSelberg.blockScalarDiagonal N (zT {w} z) : GL (Fin N) (RamanujanSelberg.Ad k)) = ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ (r := N) w (RamanujanSelberg.blockScalarDiagonal N u : GL (Fin N) ℂ) := by
  ext i j
  simp [ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂, RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb, scalar_val_eq_matrix_scalar, Matrix.one_apply, zT_val_eq_mkA]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, if_true]
    refine Prod.ext (funext fun w' => ?_) ?_
    · show (if w' = w then z.val.1 w' else 1) =
        1 + (Pi.single w ((ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm u.val) w' -
          Pi.single w ((ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm 1) w')
      by_cases hw : w' = w
      · subst hw
        rw [hu, if_pos rfl, Pi.single_eq_same, Pi.single_eq_same, map_one, add_sub_cancel]
        exact (RingEquiv.symm_apply_apply (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w')) (z.val.1 w')).symm
      · simp [hw]
    · show (1 : FiniteAdeleRing (𝓞 k) k) = 1 + (0 - 0)
      simp
  · simp [hij]

theorem zT_empty_eq_one (z : (RamanujanSelberg.Ad k)ˣ) : zT ∅ z = 1 := by
  refine Units.ext (Prod.ext (funext fun w => ?_) rfl)
  show (if w ∈ (∅ : Finset (InfinitePlace k)) then z.val.1 w else 1) = 1
  simp

theorem zT_insert_eq_mul (w : InfinitePlace k) (T : Finset (InfinitePlace k)) (z : (RamanujanSelberg.Ad k)ˣ) (hw : w ∉ T) :
    zT (insert w T) z = zT T z * zT {w} z := by
  refine Units.ext (Prod.ext (funext fun w' => ?_) (mul_one (1 : FiniteAdeleRing (𝓞 k) k)).symm)
  show (if w' ∈ insert w T then z.val.1 w' else 1) =
    (if w' ∈ T then z.val.1 w' else 1) * (if w' ∈ ({w} : Finset (InfinitePlace k)) then z.val.1 w' else 1)
  by_cases h : w' = w
  · subst h; simp [hw]
  · simp [h]

theorem zT_univ_eq_zInf (z : (RamanujanSelberg.Ad k)ˣ) : zT Finset.univ z = zInf z := by
  refine Units.ext (Prod.ext (funext fun w => ?_) rfl)
  show (if w ∈ (Finset.univ : Finset (InfinitePlace k)) then z.val.1 w else 1) = z.val.1 w
  simp

def CentralCharacterFactorAt (f : RamanujanSelberg.Form k) (z : (RamanujanSelberg.Ad k)ˣ) (w : InfinitePlace k) : ℂ :=
  Complex.exp (Complex.log (evI w z.val) * (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f w.embedding).sum +
    star (Complex.log (evI w z.val)) * (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f (NumberField.ComplexEmbedding.conjugate w.embedding)).sum)

theorem apply_scalarGL_mul_eq_prod_centralCharacterFactorAt (hC : ArtinGalois.BaseChangeLemmaOfInputs.CenInf) (f : RamanujanSelberg.Form k) (hsph : ArtinGalois.Aut.Sph f.φ) (z : (RamanujanSelberg.Ad k)ˣ)
    (T : Finset (InfinitePlace k)) : ∀ g, f.φ (RamanujanSelberg.blockScalarDiagonal f.n (zT T z) * g) = (∏ w ∈ T, CentralCharacterFactorAt f z w) * f.φ g := by
  induction T using Finset.induction_on with
  | empty => intro g; rw [zT_empty_eq_one, scalarGL_one₃, one_mul, Finset.prod_empty, one_mul]
  | insert w T hw ih =>
    intro g
    rw [zT_insert_eq_mul w T z hw, scalarGL_mul₄, mul_assoc, ih, Finset.prod_insert hw, scalar_comm_generalLinear]
    have hu : (Units.mk0 (Complex.exp (Complex.log (evI w z.val))) (Complex.exp_ne_zero _) : ℂˣ).val = evI w z.val :=
      Complex.exp_log (evalInfinite_unit_ne_zero w z)
    rw [dia_zT_singleton_eq_jC w z _ hu, hC k f hsph w (Complex.log (evI w z.val)) g]
    unfold CentralCharacterFactorAt
    ring

theorem infinitesimalCharacter_eq_of_hasWeight (hCD : ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat) (f : RamanujanSelberg.Form k) (hsph : ArtinGalois.Aut.Sph f.φ) (l : (k →+* ℂ) → Multiset ℤ)
    (hwt : HasWeight l f) (τ : k →+* ℂ) : ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ = (l τ).map (fun m : ℤ => (m : ℂ)) := by
  have hex : ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ ((l τ).map (fun m : ℤ => (m : ℂ))) :=
    ⟨f.φ, Submodule.subset_span ⟨hsph, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, hwt τ⟩
  unfold ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter
  rw [dif_pos ⟨_, hex⟩]
  exact ((hCD k f hsph).2.1 τ).unique (Classical.choose_spec (⟨_, hex⟩ : ∃ l, ArtinGalois.AutomorphicAnalyticInputs.HasFormInfinitesimalCharacter f τ l)) hex

theorem omega_inf (hC : ArtinGalois.BaseChangeLemmaOfInputs.CenInf) (hCD : ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat) (f : RamanujanSelberg.Form k) (hsph : ArtinGalois.Aut.Sph f.φ)
    (l : (k →+* ℂ) → Multiset ℤ) (hwt : HasWeight l f)
    (hconj : ∀ τ : k →+* ℂ, l ((starRingEnd ℂ).comp τ) = (l τ).map Neg.neg) {ω : (RamanujanSelberg.Ad k)ˣ → ℂ} (hω : HasCentralCharacter₂ f ω)
    (z : (RamanujanSelberg.Ad k)ˣ) : ω (zInf z) = ∏ w : InfinitePlace k, Complex.exp ((Complex.log (evI w z.val) -
      conj (Complex.log (evI w z.val))) * ((l w.embedding).map (fun a : ℤ => (a : ℂ))).sum) := by
  obtain ⟨g0, hg0⟩ := exists_phi_ne f
  have h1 := apply_scalarGL_mul_eq_prod_centralCharacterFactorAt hC f hsph z Finset.univ g0
  rw [zT_univ_eq_zInf, hω] at h1
  rw [mul_right_cancel₀ hg0 h1]
  refine Finset.prod_congr rfl fun w _ => ?_
  unfold CentralCharacterFactorAt
  have hc : NumberField.ComplexEmbedding.conjugate w.embedding = (starRingEnd ℂ).comp w.embedding := rfl
  rw [infinitesimalCharacter_eq_of_hasWeight hCD f hsph l hwt, infinitesimalCharacter_eq_of_hasWeight hCD f hsph l hwt, hc, hconj, Multiset.map_map]
  congr 1
  have : ((l w.embedding).map ((fun m : ℤ => (m : ℂ)) ∘ Neg.neg)).sum = -((l w.embedding).map (fun m : ℤ => (m : ℂ))).sum := by
    rw [← Multiset.sum_map_neg]
    congr 1
    exact Multiset.map_congr rfl fun m _ => by simp
  rw [this, Complex.star_def]
  ring

theorem archCen : ArtinGalois.AutomorphicHeckeAnalysis.ArchCen := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ArchCen ForallGlobalChoices ForallTwistData
  intro hT hC k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hTw S i t ht f hf ω hω z s hs
  rw [arch_act g S.arch z s hs, omega_inf hC hT.conductorInfCharCompat₂ f hf.1.2.2.1 Tw.l hf.2.1 Tw.conj hω z]

end ArtinGaloisProofs.SystemCentralCharacter
