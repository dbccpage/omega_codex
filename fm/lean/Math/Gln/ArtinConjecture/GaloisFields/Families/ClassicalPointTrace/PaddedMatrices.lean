import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.SphericalForms
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8t_cl
open ArtinGalois.Fam ArtinGalois.Fam.F8t_cl ArtinGalois.Fam.F8_trace
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
set_option genInjectivity false
set_option genSizeOf false
set_option maxHeartbeats 800000

theorem hasLim_algebraMap_of_tendsto {p : ℕ} [Fact p.Prime] {a : ℕ → Ql p} {l : Ql p} (h : Tendsto a NatHyperfilter₂ (𝓝 l)) :
    ArtinSoluble.Ultra.HasLim (fun n => algebraMap (Ql p) ℂ_[p] (a n)) (cstQ p l) := by
  show ArtinSoluble.Ultra.HasLim _ (algebraMap ℂ_[p] (ArtinSoluble.Ultra ℂ_[p]) (algebraMap (Ql p) ℂ_[p] l))
  rw [ArtinSoluble.Ultra.hasLim_const_iff, tendsto_iff_norm_sub_tendsto_zero]
  have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 h)
  refine h2.congr fun n => ?_
  rw [← map_sub]
  exact (PadicComplex.norm_extends p (a n - l)).symm

theorem hasLim_matrix_mul {p : ℕ} [Fact p.Prime] {ι κ μ : Type} [Fintype κ] (P : ℕ → Matrix ι κ ℂ_[p])
    (Q : ℕ → Matrix κ μ ℂ_[p]) (P' : Matrix ι κ (PadicComplexUltrapower p)) (Q' : Matrix κ μ (PadicComplexUltrapower p))
    (hP : ∀ i j, ArtinSoluble.Ultra.HasLim (fun n => P n i j) (P' i j)) (hQ : ∀ i j, ArtinSoluble.Ultra.HasLim (fun n => Q n i j) (Q' i j)) :
    ∀ i j, ArtinSoluble.Ultra.HasLim (fun n => (P n * Q n) i j) ((P' * Q') i j) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact ArtinSoluble.Ultra.HasLim.sum _ fun k _ => (hP i k).mul (hQ k j)

variable {B : Base} {D : Datum B} {c : Coef B}

def paddedEntry {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (Sbr D c n)) (a b : ℕ) : PB D c :=
  fun n => if h : a < rk' n ∧ b < rk n then M n ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

theorem breveMatrixFamilyImage_apply {A : Type} [CommRing A] (l : PB D c →+* A) {rk rk' : ℕ → ℕ} (a b : ℕ)
    (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (Sbr D c n)) (i : Fin b) (j : Fin a) :
    breveMatrixFamilyImage l a b M i j = l (paddedEntry M i j) := rfl

theorem sum_paddedEntry_mul {rk rk' rk'' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk'' n)) (Fin (rk' n)) (Sbr D c n))
    (N : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (Sbr D c n)) (R : ℕ) (n : ℕ) (hn : rk' n = R) (a b : ℕ) :
    ∑ k : Fin R, paddedEntry M a k n * paddedEntry N k b n = paddedEntry (fun n => M n * N n) a b n := by
  subst hn
  simp only [paddedEntry]
  by_cases h : a < rk'' n ∧ b < rk n
  · rw [dif_pos h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dif_pos ⟨h.1, k.2⟩, dif_pos ⟨k.2, h.2⟩]
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases not_and_or.1 h with h' | h'
    · rw [dif_neg (show ¬ (a < rk'' n ∧ k.val < rk' n) from fun hh => h' hh.1), zero_mul]
    · rw [dif_neg (show ¬ (k.val < rk' n ∧ b < rk n) from fun hh => h' hh.2), mul_zero]

theorem pad_coh {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) (n : ℕ)
    (fn : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (en : Sbr D c n →+* ℂ_[B.p])
    (hcoh : ∀ s, en (toBreveLevelRing D c n s) = algebraMap (Ql B.p) ℂ_[B.p] (fn (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s))) (a b : ℕ) :
    algebraMap (Ql B.p) ℂ_[B.p] (fn (ArtinGaloisProofs.f7_74.pad M a b n)) =
      en (paddedEntry (fun n => (M n).map (toBreveLevelRing D c n)) a b n) := by
  show algebraMap (Ql B.p) ℂ_[B.p] (fn (prT D c n (ArtinGaloisProofs.f7_74.pad M a b))) = _
  rw [ArtinGaloisProofs.f7_74.pad_at]
  simp only [paddedEntry]
  split_ifs with h
  · rw [Matrix.map_apply, hcoh]
  · simp

theorem hasLim_paddedEntry_matrixAtPoint [CanP] {H : Type} (C : Cx D c H) {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor C.loci φ0}
    (X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p) (y0 : bT D c →+* Ql B.p) (hyX : ptW 𝓕 X = (cstQ B.p).comp y0)
    (f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hf : IsLim y0 f) (en : ∀ n, Sbr D c n →+* ℂ_[B.p])
    (hcoh : ∀ᶠ n in NatHyperfilter₂, ∀ s, en n (toBreveLevelRing D c n s) = algebraMap (Ql B.p) ℂ_[B.p] (f n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)))
    {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))
    (a : Fin (rankAtPoint (ptW 𝓕 X) rk')) (b : Fin (rankAtPoint (ptW 𝓕 X) rk)) :
    ArtinSoluble.Ultra.HasLim (fun n => en n (paddedEntry (fun n => (M n).map (toBreveLevelRing D c n)) a b n)) (matrixFamilyAtPoint (ptW 𝓕 X) M a b) := by
  have hm : matrixFamilyAtPoint (ptW 𝓕 X) M a b = cstQ B.p (y0 (ArtinGaloisProofs.f7_74.pad M a b)) := by
    rw [ArtinGaloisProofs.f7_74.matY_apply]
    exact RingHom.congr_fun hyX _
  rw [hm]
  refine (hasLim_algebraMap_of_tendsto (hf (ArtinGaloisProofs.f7_74.pad M a b))).congr ?_
  filter_upwards [hcoh] with n hn
  exact pad_coh M n (f n) (en n) hn a b

theorem isMid_X [CanP] {H : Type} (C : Cx D c H) {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor C.loci φ0)
    (Λ : PB D c →+* SrW D c) (m : ℕ) (U : ∀ n, Matrix (Fin (C.rk n (m + 1))) (Fin (C.rk n (m + 1))) (Sbr D c n))
    (X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p) (y0 : bT D c →+* Ql B.p) (hyX : ptW 𝓕 X = (cstQ B.p).comp y0)
    (f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (hf : IsLim y0 f) (en : ∀ n, Sbr D c n →+* ℂ_[B.p])
    (hLA : ∀ s : PB D c, ArtinSoluble.Ultra.HasLim (fun n => en n (s n)) (X (𝓕.sW (Λ s))))
    (hcoh : ∀ᶠ n in NatHyperfilter₂, ∀ s, en n (toBreveLevelRing D c n s) = algebraMap (Ql B.p) ℂ_[B.p] (f n (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)))
    (hrk : ∀ᶠ n in NatHyperfilter₂, ∀ i, C.rk n i = rankAtPoint (ptW 𝓕 X) (fun n => C.rk n i))
    (hU : ∀ᶠ n in NatHyperfilter₂, ArtinGalois.FA.IsMid (extendedDifferential C.loci n m) (extendedDifferential C.loci n (m + 1)) (U n)) :
    ArtinGalois.FA.IsMid (matrixFamilyAtPoint (ptW 𝓕 X) fun n => C.d n m) (matrixFamilyAtPoint (ptW 𝓕 X) fun n => C.d n (m + 1)) (opAt 𝓕 Λ m U X) := by
  classical
  let u0 : ∀ n, Matrix (Fin (C.rk n m)) (Fin (C.rk n m)) (Sbr D c n) := fun n =>
    if h : ArtinGalois.FA.IsMid (extendedDifferential C.loci n m) (extendedDifferential C.loci n (m + 1)) (U n) then h.1.choose else 0
  let u2 : ∀ n, Matrix (Fin (C.rk n (m + 1 + 1))) (Fin (C.rk n (m + 1 + 1))) (Sbr D c n) := fun n =>
    if h : ArtinGalois.FA.IsMid (extendedDifferential C.loci n m) (extendedDifferential C.loci n (m + 1)) (U n) then h.2.choose else 0
  have hB : ∀ {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (Sbr D c n))
      (a : Fin (rankAtPoint (ptW 𝓕 X) rk')) (b : Fin (rankAtPoint (ptW 𝓕 X) rk)),
      ArtinSoluble.Ultra.HasLim (fun n => en n (paddedEntry M a b n)) (breveMatrixFamilyImage (X.comp (𝓕.sW.comp Λ)) _ _ M a b) :=
    fun M a b => hLA (paddedEntry M a b)
  have hD : ∀ {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))
      (a : Fin (rankAtPoint (ptW 𝓕 X) rk')) (b : Fin (rankAtPoint (ptW 𝓕 X) rk)),
      ArtinSoluble.Ultra.HasLim (fun n => en n (paddedEntry (fun n => (M n).map (toBreveLevelRing D c n)) a b n)) (matrixFamilyAtPoint (ptW 𝓕 X) M a b) :=
    fun M a b => hasLim_paddedEntry_matrixAtPoint C X y0 hyX f hf en hcoh M a b
  have hu0 : ∀ᶠ n in NatHyperfilter₂, U n * (C.d n m).map (toBreveLevelRing D c n) = (C.d n m).map (toBreveLevelRing D c n) * u0 n := by
    filter_upwards [hU] with n hn
    have h := hn.1.choose_spec
    have e1 : u0 n = hn.1.choose := dif_pos hn
    rw [e1]
    exact h
  have hu2 : ∀ᶠ n in NatHyperfilter₂, (C.d n (m + 1)).map (toBreveLevelRing D c n) * U n = u2 n * (C.d n (m + 1)).map (toBreveLevelRing D c n) := by
    filter_upwards [hU] with n hn
    have h := hn.2.choose_spec
    have e1 : u2 n = hn.2.choose := dif_pos hn
    rw [e1]
    exact h
  refine ⟨⟨breveMatrixFamilyImage (X.comp (𝓕.sW.comp Λ)) _ _ u0, ?_⟩, ⟨breveMatrixFamilyImage (X.comp (𝓕.sW.comp Λ)) _ _ u2, ?_⟩⟩
  · refine Matrix.ext fun i j => ?_
    erw [Matrix.mul_apply, Matrix.mul_apply]
    refine ArtinSoluble.Ultra.HasLim.unique (ArtinSoluble.Ultra.HasLim.sum _ fun k _ => (hB U i k).mul (hD _ k j)) ?_
    refine (ArtinSoluble.Ultra.HasLim.sum _ fun k _ => (hD _ i k).mul (hB u0 k j)).congr ?_
    filter_upwards [hu0, hrk] with n hn hr
    simp only [← map_mul, ← map_sum]
    congr 1
    erw [sum_paddedEntry_mul _ _ _ n (hr m), sum_paddedEntry_mul _ _ _ n (hr (m + 1))]
    simp only [paddedEntry]
    split_ifs with h1
    · exact congrFun (congrFun hn.symm _) _
    · rfl
  · refine Matrix.ext fun i j => ?_
    erw [Matrix.mul_apply, Matrix.mul_apply]
    refine ArtinSoluble.Ultra.HasLim.unique (ArtinSoluble.Ultra.HasLim.sum _ fun k _ => (hD _ i k).mul (hB U k j)) ?_
    refine (ArtinSoluble.Ultra.HasLim.sum _ fun k _ => (hB u2 i k).mul (hD _ k j)).congr ?_
    filter_upwards [hu2, hrk] with n hn hr
    simp only [← map_mul, ← map_sum]
    congr 1
    erw [sum_paddedEntry_mul _ _ _ n (hr (m + 1 + 1)), sum_paddedEntry_mul _ _ _ n (hr (m + 1))]
    simp only [paddedEntry]
    split_ifs with h1
    · exact congrFun (congrFun hn.symm _) _
    · rfl

end ArtinGaloisProofs.F8t_cl
