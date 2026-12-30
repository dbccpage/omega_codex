import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.CocycleApproximation.LocalCohomologous
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.HassePrinciple

set_option autoImplicit false
open scoped Matrix Pointwise

noncomputable section
namespace ArtinGaloisProofs.CorestrictionAverage
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb DecompositionGroupAt)
open ArtinGalois.Data (PlaceOfAlgebraicClosure ccOf DecompositionGroupAt₂ IsSamePlace LieOverSamePlace IsContinuousOneCocycle Coh)

def IsContinuousAdditiveOn₃ {l : ℕ} (D : Subgroup AbsGaloisRat) (f : AbsGaloisRat → ZMod l) : Prop :=
  (∀ a ∈ D, ∀ b ∈ D, f (a * b) = f a + f b) ∧
    ∃ E : Fld, FiniteDimensional ℚ E ∧ ∀ a ∈ D, ∀ h ∈ D ⊓ Gal E, f (a * h) = f a

def Core : Prop := ∀ (K : Fld), FiniteDimensional ℚ K → ∀ (l : ℕ), l.Prime → (∀ z : Qb, z ^ l = 1 → z ∈ K) →
  ∀ (T : Finset PlaceOfAlgebraicClosure) (χ : PlaceOfAlgebraicClosure → AbsGaloisRat → ZMod l), (∀ w ∈ T, ∀ P, w = .inl P → P.IsMaximal) →
  (∀ w ∈ T, ∀ w' ∈ T, IsSamePlace K w w' → w = w') → (∀ w ∈ T, IsContinuousAdditiveOn₃ (DecompositionGroupAt₂ K w) (χ w)) →
  ∃ y, IsContinuousAdditiveOn₃ (Gal K) y ∧ ∀ w ∈ T, ∀ x ∈ DecompositionGroupAt₂ K w, y x = χ w x

lemma mem_decompositionGroup_act (K : Fld) (s : AbsGaloisRat) (v : PlaceOfAlgebraicClosure) (x : AbsGaloisRat) :
    x ∈ DecompositionGroupAt₂ K (act s v) ↔ s * x * s⁻¹ ∈ dp v ∧ x ∈ Gal K := by
  rw [decompositionGroup_eq_inf_gal, Subgroup.mem_inf, dp_act]

lemma continuousAdditiveOn_map_one {l : ℕ} {D : Subgroup AbsGaloisRat} {f : AbsGaloisRat → ZMod l} (h : IsContinuousAdditiveOn₃ D f) : f 1 = 0 := by
  have := h.1 1 D.one_mem 1 D.one_mem
  rw [mul_one] at this
  simpa using this

lemma continuousAdditiveOn_map_conj {l : ℕ} {D : Subgroup AbsGaloisRat} {f : AbsGaloisRat → ZMod l} (h : IsContinuousAdditiveOn₃ D f) {a x : AbsGaloisRat} (ha : a ∈ D) (hx : x ∈ D) :
    f (a⁻¹ * x * a) = f x := by
  have hi := D.inv_mem ha
  rw [h.1 _ (D.mul_mem hi hx) _ ha, h.1 _ hi _ hx]
  have e := h.1 _ hi _ ha
  rw [inv_mul_cancel, continuousAdditiveOn_map_one h] at e
  calc f a⁻¹ + f x + f a = f x + (f a⁻¹ + f a) := by ring
    _ = f x := by rw [← e, add_zero]

lemma continuousAdditiveOn_conj_cocycle_coord {l d : ℕ} (F K : Fld) (ρ : AbsGaloisRat → Matrix (Fin d) (Fin d) (ZMod l)) (hK : Gal K ≤ Gal F)
    (hK1 : ∀ x ∈ Gal K, ρ x = 1) (hKn : ∀ h ∈ Gal F, ∀ x ∈ Gal K, h * x * h⁻¹ ∈ Gal K)
    {s : AbsGaloisRat} (hs : s ∈ Gal F) (v : PlaceOfAlgebraicClosure) (cv : AbsGaloisRat → Fin d → ZMod l) (hcv : IsContinuousOneCocycle ρ (DecompositionGroupAt₂ F v) cv)
    (c : ZMod l) (i : Fin d) :
    IsContinuousAdditiveOn₃ (DecompositionGroupAt₂ K (act s v)) (fun x => (c • (ρ s⁻¹ *ᵥ cv (s * x * s⁻¹))) i) := by
  have memD : ∀ x ∈ DecompositionGroupAt₂ K (act s v), s * x * s⁻¹ ∈ DecompositionGroupAt₂ F v := fun x hx => by
    rw [mem_decompositionGroup_act] at hx
    rw [decompositionGroup_eq_inf_gal]
    exact ⟨hx.1, (Gal F).mul_mem ((Gal F).mul_mem hs (hK hx.2)) ((Gal F).inv_mem hs)⟩
  have rho1 : ∀ x ∈ DecompositionGroupAt₂ K (act s v), ρ (s * x * s⁻¹) = 1 := fun x hx => by
    rw [mem_decompositionGroup_act] at hx
    exact hK1 _ (hKn s hs x hx.2)
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · have e : s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group
    simp only
    rw [e, hcv.1 _ (memD a ha) _ (memD b hb), rho1 a ha, Matrix.one_mulVec, Matrix.mulVec_add, smul_add,
      Pi.add_apply]
  · obtain ⟨E, hE, hEc⟩ := hcv.2
    let U : Subgroup AbsGaloisRat := (Gal E).comap (MulAut.conj s).toMonoidHom
    obtain ⟨E', hE', hE'U⟩ := open_field U (conj_sub_open (@gal_open E hE) s)
    refine ⟨E', hE', fun a ha h hh => ?_⟩
    have hhU : h ∈ U := hE'U ▸ hh.2
    have e : s * (a * h) * s⁻¹ = (s * a * s⁻¹) * (s * h * s⁻¹) := by group
    have hh' : s * h * s⁻¹ ∈ Gal E := hhU
    simp only
    rw [e, hEc _ (memD a ha) _ ⟨memD h hh.1, hh'⟩]

end ArtinGaloisProofs.CorestrictionAverage
