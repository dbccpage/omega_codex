import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.ShearStep
set_option autoImplicit false
open NumberField Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.WhittakerCoefficientInjective
open ArtinGalois.GlobalWhittakerIntegral ArtinGalois.F3G ArtinGaloisProofs.ColumnIntegralInduction

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def unU (M : Matrix (Fin n) (Fin n) K) (hM : M.BlockTriangular id) (hd : ∀ i, M i i = 1) : GL (Fin n) K :=
  Matrix.nonsingInvUnit M (by rw [Matrix.det_of_isUpperTriangular hM]; simp [hd])

theorem unitriangularGL_val₂ (M : Matrix (Fin n) (Fin n) K) (hM : M.BlockTriangular id) (hd : ∀ i, M i i = 1) :
    (unU M hM hd).val = M := rfl

theorem columnIntegral_rational_unitriangular_invariant (hL : AdelicIntegralLinearInvariance₂) (hb : AdelicQuotientIntegralBasics) {Ψ : AddChar (RamanujanSelberg.Ad K) Circle} (hΨ : IsAdeleClassAddChar Ψ) {φ : RamanujanSelberg.G K n → ℂ} (hφc : Continuous φ)
    (hφi : ∀ (γ : GL (Fin n) K) g, φ (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * g) = φ g)
    (m : ℕ) (hP : P Ψ φ m) (q : GL (Fin n) K) (hq : IsUpperUnitriangular₂ q) (h : RamanujanSelberg.G K n) :
    PartialWhittakerIntegral Ψ φ m (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) q * h) = PartialWhittakerIntegral Ψ φ m h := by
  let M1 : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => if b.val + m < n then q.val a b else if a = b then 1 else 0
  let M2 : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => if b.val + m < n then (if a = b then 1 else 0) else q.val a b
  have h1T : M1.BlockTriangular id := fun a b hab => by
    have hab' : b < a := hab
    show (if b.val + m < n then q.val a b else if a = b then 1 else 0) = 0
    split_ifs with h1 h2
    · exact hq.1 hab'
    · exact absurd h2 (ne_of_gt hab')
    · rfl
  have h1d : ∀ i, M1 i i = 1 := fun i => by
    show (if i.val + m < n then q.val i i else if i = i then 1 else 0) = 1
    split_ifs <;> simp_all [hq.2 i]
  have h2T : M2.BlockTriangular id := fun a b hab => by
    have hab' : b < a := hab
    show (if b.val + m < n then (if a = b then 1 else 0) else q.val a b) = 0
    split_ifs with h1 h2
    · exact absurd h2 (ne_of_gt hab')
    · rfl
    · exact hq.1 hab'
  have h2d : ∀ i, M2 i i = 1 := fun i => by
    show (if i.val + m < n then (if i = i then 1 else 0) else q.val i i) = 1
    split_ifs <;> simp_all [hq.2 i]
  set g1 := unU M1 h1T h1d
  set g2 := unU M2 h2T h2d
  have hq12 : q = g2 * g1 := by
    apply Units.ext
    ext a b
    rw [Units.val_mul, unitriangularGL_val₂, unitriangularGL_val₂, Matrix.mul_apply]
    by_cases hb : b.val + m < n
    · have e : ∀ c, M2 a c * M1 c b = if a = c then q.val c b else 0 := by
        intro c
        show (if c.val + m < n then (if a = c then 1 else 0) else q.val a c) *
          (if b.val + m < n then q.val c b else if c = b then 1 else 0) = _
        rw [if_pos hb]
        by_cases hc : c.val + m < n
        · rw [if_pos hc]; split_ifs <;> simp
        · have hbc : b < c := by rw [Fin.lt_def]; omega
          rw [if_neg hc, hq.1 hbc, mul_zero]
          by_cases hac : a = c
          · rw [if_pos hac]
          · rw [if_neg hac]
      rw [Finset.sum_congr rfl (fun c _ => e c), Finset.sum_ite_eq]
      simp
    · rw [Finset.sum_eq_single b]
      · show q.val a b = (if b.val + m < n then (if a = b then 1 else 0) else q.val a b) *
          (if b.val + m < n then q.val b b else if b = b then 1 else 0)
        rw [if_neg hb, if_neg hb, if_pos rfl, mul_one]
      · intro c _ hcb
        show (if c.val + m < n then (if a = c then 1 else 0) else q.val a c) *
          (if b.val + m < n then q.val c b else if c = b then 1 else 0) = 0
        rw [if_neg hb, if_neg hcb, mul_zero]
      · simp
  obtain ⟨-, -, he⟩ := hP
  rw [hq12, map_mul, mul_assoc]
  have hU2 : IsUpperUnitriangular₂ (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) g2) := by
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · rw [ArtinGaloisProofs.WhittakerNonvanishing.generalLinearGroup_map_val_apply₂, unitriangularGL_val₂, h2T hab, map_zero]
    · rw [ArtinGaloisProofs.WhittakerNonvanishing.generalLinearGroup_map_val_apply₂, unitriangularGL_val₂, h2d, map_one]
  have hid2 : ∀ a b : Fin n, b.val + m < n →
      (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) g2).val a b = if a = b then 1 else 0 := by
    intro a b hb
    rw [ArtinGaloisProofs.WhittakerNonvanishing.generalLinearGroup_map_val_apply₂, unitriangularGL_val₂]
    show algebraMap K (RamanujanSelberg.Ad K) (if b.val + m < n then (if a = b then 1 else 0) else q.val a b) = _
    rw [if_pos hb]; split_ifs <;> simp
  have hs2 : (Ψ (superdiagonalSum₄ (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) g2)) : ℂ) = 1 := by
    have : superdiagonalSum₄ (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) g2) = algebraMap K (RamanujanSelberg.Ad K) (superdiagonalSum₄ g2) := by
      simp only [superdiagonalSum₄, ArtinGaloisProofs.WhittakerNonvanishing.generalLinearGroup_map_val_apply₂, map_sum, apply_ite (algebraMap K (RamanujanSelberg.Ad K)), map_zero]
    rw [this, hΨ.2, Circle.coe_one]
  rw [he _ hU2 hid2, hs2, one_mul]
  refine ArtinGaloisProofs.WhittakerNonvanishing.partialWhittaker_rational_mul Ψ φ hΨ hφc hφi hL hb m g1 (fun a b ha => ?_) h
  show (if b.val + m < n then q.val a b else if a = b then 1 else 0) = (1 : Matrix (Fin n) (Fin n) K) a b
  rw [Matrix.one_apply]
  by_cases hb' : b.val + m < n
  · rw [if_pos hb']
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, hq.2]
    · rw [if_neg hab]
      have hba : b < a := lt_of_le_of_ne (by rw [Fin.le_def]; omega) (Ne.symm hab)
      exact hq.1 hba
  · rw [if_neg hb']

end ArtinGaloisProofs.WhittakerCoefficientInjective
