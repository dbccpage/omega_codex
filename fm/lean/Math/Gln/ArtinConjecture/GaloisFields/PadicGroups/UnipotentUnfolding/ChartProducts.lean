import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.TwoCharts
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.z6swap
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem cL_apply (q : (ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) × (Fin m → x.K)) (p : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1)) :
    cL m q p = if h : p.1.2.val = m then q.2 ⟨p.1.1.val, by have := Fin.lt_def.1 p.2; omega⟩
      else q.1 ⟨(⟨p.1.1.val, by have := Fin.lt_def.1 p.2; have := p.1.2.isLt; omega⟩,
        ⟨p.1.2.val, by have := p.1.2.isLt; omega⟩), Fin.lt_def.2 (Fin.lt_def.1 p.2)⟩ := by
  unfold cL eL; simp only [Equiv.coe_fn_mk]; split_ifs <;> rfl

theorem rightChart_apply (q : (ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) × (Fin m → x.K)) (p : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1)) :
    cR m q p = if h : p.1.1.val = 0 then q.2 ⟨p.1.2.val - 1, by have := p.1.2.isLt; omega⟩
      else q.1 ⟨(⟨p.1.1.val - 1, by have := Fin.lt_def.1 p.2; have := p.1.2.isLt; omega⟩,
        ⟨p.1.2.val - 1, by have := p.1.2.isLt; omega⟩), Fin.lt_def.2 (by have := Fin.lt_def.1 p.2; simp; omega)⟩ := by
  unfold cR eR; simp only [Equiv.coe_fn_mk]; split_ifs <;> rfl

theorem cL_add (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) (v : Fin m → x.K) : cL m (b, v) = cL m (0, v) + cL m (b, 0) := by
  funext p; simp only [cL, Pi.add_apply]; rcases eL m p with a | a <;> simp

theorem cR_eq_add_components (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) (v : Fin m → x.K) : cR m (b, v) = cR m (b, 0) + cR m (0, v) := by
  funext p; simp only [cR, Pi.add_apply]; rcases eR m p with a | a <;> simp

def lastColumnUnipotent₃ (v : Fin m → x.K) : x.G (m + 1) := uM (cL m (0, v))
def eN (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) : x.G (m + 1) := uM (cL m (b, 0))
def firstRowUnipotent₂ (v : Fin m → x.K) : x.G (m + 1) := uM (cR m (0, v))
def lowerRightUnipotentBlock (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) : x.G (m + 1) := uM (cR m (b, 0))

theorem uM_cL_eq_lastColumnUnipotent_mul_eN (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) (v : Fin m → x.K) : uM (cL m (b, v)) = lastColumnUnipotent₃ v * eN b := by
  rw [cL_add, uM_add_of_nM_mul_eq_zero]; · rfl
  refine Matrix.ext fun i j => ?_
  rw [mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  unfold ArtinGaloisProofs.SupercuspidalFixedPlace.nM
  simp only [of_apply]
  by_cases hk : k.val = m
  · rw [dif_neg (show ¬ k < j by rw [Fin.lt_def]; have := j.isLt; omega), mul_zero]
  · by_cases hik : i < k
    · rw [dif_pos hik, cL_apply, dif_neg hk]; simp
    · rw [dif_neg hik, zero_mul]

theorem uM_cR_eq_lowerRightBlock_mul_firstRowUnipotent (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) (v : Fin m → x.K) : uM (cR m (b, v)) = lowerRightUnipotentBlock b * firstRowUnipotent₂ v := by
  rw [cR_eq_add_components, uM_add_of_nM_mul_eq_zero]; · rfl
  refine Matrix.ext fun i j => ?_
  rw [mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  unfold ArtinGaloisProofs.SupercuspidalFixedPlace.nM
  simp only [of_apply]
  by_cases hk : k.val = 0
  · rw [dif_neg (show ¬ i < k by rw [Fin.lt_def]; omega), zero_mul]
  · by_cases hkj : k < j
    · rw [dif_pos hkj, rightChart_apply, dif_neg hk]; simp
    · rw [dif_neg hkj, mul_zero]

theorem uLg_val (v : Fin m → x.K) : (lastColumnUnipotent₃ v).val = ArtinGalois.LocalZetaUnfolding.uL (n := m + 1) v := by
  refine Matrix.ext fun i j => ?_
  simp only [lastColumnUnipotent₃, unipotentChart_val₂, Matrix.add_apply, ArtinGaloisProofs.SupercuspidalFixedPlace.nM, of_apply, ArtinGalois.LocalZetaUnfolding.uL, cL_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [one_apply_ne hij, zero_add, if_neg hij]
    by_cases l : i < j
    · rw [dif_pos l]
      by_cases hj : j.val = m
      · rw [dif_pos hj, dif_pos ⟨by omega, by have := Fin.lt_def.1 l; omega⟩]
      · rw [dif_neg hj, dif_neg (by omega)]; rfl
    · rw [dif_neg l, dif_neg]
      rintro ⟨h1, h2⟩
      exact l (Fin.lt_def.2 (by omega))

theorem uRg_val (v : Fin m → x.K) : (firstRowUnipotent₂ v).val = ArtinGalois.LocalZetaUnfolding.uR (n := m + 1) v := by
  refine Matrix.ext fun i j => ?_
  simp only [firstRowUnipotent₂, unipotentChart_val₂, Matrix.add_apply, ArtinGaloisProofs.SupercuspidalFixedPlace.nM, of_apply, ArtinGalois.LocalZetaUnfolding.uR, rightChart_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [one_apply_ne hij, zero_add, if_neg hij]
    by_cases l : i < j
    · rw [dif_pos l]
      by_cases hi : i.val = 0
      · rw [dif_pos hi, dif_pos ⟨hi, by have := Fin.lt_def.1 l; omega⟩]
      · rw [dif_neg hi, dif_neg (by omega)]; rfl
    · rw [dif_neg l, dif_neg]
      rintro ⟨h1, h2⟩
      exact l (Fin.lt_def.2 (by omega))

theorem unipotent_block_val (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) : (eN b).val = ArtinGalois.LocalZetaUnfolding.unip (cL m (b, 0)) := by
  rw [eN, ArtinGaloisProofs.IwasawaHaarMeasure.uM_eq_unipG]; rfl

theorem cL_last (b : ArtinGalois.EllipticWhittakerLocal.QL.Tri m → x.K) (p : ArtinGalois.LocalZetaUnfolding.UnipotentIndex (m + 1)) (h : p.1.2.val + 1 = m + 1) :
    cL m (b, 0) p = 0 := by
  rw [cL_apply, dif_pos (by omega)]; rfl

end ArtinGaloisProofs.z6swap
