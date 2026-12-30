import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.CentreConditions.InvertibleColumnBlock
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RegularTaylorPoint
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing
open ArtinAllFieldsProofs.RankOneLaplace

theorem val_sum_smul {G ι A σ : Type} [CommRing A] [Fintype σ] (b : σ → A) (F : σ → Form G ι A) (z : G → ι → A) :
    Form.val (∑ l, b l • F l) z = ∑ l, b l * Form.val (F l) z := by
  unfold Form.val
  rw [← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul_assoc]

theorem map_sum_smul {G ι A A' σ : Type} [CommRing A] [CommRing A'] [Fintype σ] (a : A →+* A') (b : σ → A) (F : σ → Form G ι A) :
    Form.map a (∑ l, b l • F l) = ∑ l, a (b l) • Form.map a (F l) := by
  ext x
  simp [Form.map, Finsupp.finsetSum_apply]

theorem map_map' {G ι A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A''] (a : A →+* A') (b : A' →+* A'') (F : Form G ι A) :
    Form.map b (Form.map a F) = Form.map (b.comp a) F := by
  ext x
  simp [Form.map]

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {u : B.PrimesAboveP F.K}

theorem lastForms_map {A A' : Type} [CommRing A] [CommRing A'] (fs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit A)
    (Pinv : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) A) (a : A →+* A') (i : Half u × Unit) :
    Form.map a (lastForms fs Pinv i) = lastForms (fun l => Form.map a (fs l)) (Pinv.map a) i := by
  simp only [lastForms]
  rw [map_sum_smul]
  rfl

theorem regular_comp {G ι Λ A A' : Type} [CommRing Λ] [CommRing A] [CommRing A'] [Fintype ι] [DecidableEq ι] [Group G]
    {f : Λ →+* A} {r : MatRep G ι Λ} {ε : G → Λ} (h : Regular f r ε) (a : A →+* A') (loc : ∀ x, IsUnit (a x) → IsUnit x)
    (sec : A' → A) (hs : ∀ y, a (sec y) = y) : Regular (a.comp f) r ε := by
  constructor
  · intro v hv i
    have key : ∀ g i', ((r g).map f *ᵥ (sec ∘ v) - sec ∘ v) i' ∈ nonunits A := by
      intro g i'
      rw [mem_nonunits_iff]
      intro hu
      have e : a (((r g).map f *ᵥ (sec ∘ v) - sec ∘ v) i') = ((r g).map (a.comp f) *ᵥ v - v) i' := by
        simp [Matrix.mulVec, dotProduct, map_sum, hs]
      exact mem_nonunits_iff.1 (hv g i') (e ▸ hu.map a)
    have hi := mem_nonunits_iff.1 (h.zero (sec ∘ v) key i)
    rw [mem_nonunits_iff]
    intro hu
    exact hi (loc _ (by simpa [hs] using hu))
  · intro v hv i
    have key : ∀ g i', ((sec ∘ v) ᵥ* (r g).map f - f (ε g) • (sec ∘ v)) i' ∈ nonunits A := by
      intro g i'
      rw [mem_nonunits_iff]
      intro hu
      have e : a (((sec ∘ v) ᵥ* (r g).map f - f (ε g) • (sec ∘ v)) i') = (v ᵥ* (r g).map (a.comp f) - (a.comp f) (ε g) • v) i' := by
        simp [Matrix.vecMul, dotProduct, map_sum, hs]
      exact mem_nonunits_iff.1 (hv g i') (e ▸ hu.map a)
    have hi := mem_nonunits_iff.1 (h.two (sec ∘ v) key i)
    rw [mem_nonunits_iff]
    intro hu
    exact hi (loc _ (by simpa [hs] using hu))

def top (i : Half u × Unit) : Fin (2 * hu u) :=
  ⟨hu u + i.1, by have h := i.1.2; show hu u + (i.1 : ℕ) < 2 * hu u; simp only [hu] at h ⊢; omega⟩

theorem top_injective : Function.Injective (top (u := u)) := by
  intro i k h
  have h' : (i.1 : ℕ) = k.1 := by simpa [top] using congrArg Fin.val h
  exact Prod.ext (Fin.ext h') (Subsingleton.elim _ _)

theorem isCond_lastForms {K Λ : Type} [Field K] [CommRing Λ] {f : Λ →+* K} {r : MatRep u.K.fixingSubgroup Unit Λ}
    {gs : Fin (2 * hu u) → Form u.K.fixingSubgroup Unit K} (h : IsCond f r gs)
    {Q : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) K} (hQ : IsUnit Q.det) : IsCond f r (lastForms gs Q) := by
  constructor
  · intro i v
    simp only [lastForms]
    rw [val_sum_smul]
    exact Finset.sum_eq_zero fun l _ => by rw [h.cycle l v, mul_zero]
  · obtain ⟨z0, hz0⟩ := h.indep
    set M0 : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) K := Matrix.of fun l k => Form.on f r (gs l) (z0 k) with hM0
    let L : Matrix (Half u × Unit) (Fin (2 * hu u)) K := Matrix.of fun i l => Q (top i) l
    let Pc : Matrix (Fin (2 * hu u)) (Half u × Unit) K := Matrix.of fun l k => Q⁻¹ l (top k)
    have hN : ∀ i k, Form.on f r (lastForms gs Q i) (z0 k) = (L * M0) i k := by
      intro i k
      simp only [Form.on, lastForms]
      rw [val_sum_smul]
      simp [L, hM0, Matrix.mul_apply, Form.on, top]
    have hLP : L * Pc = 1 := by
      ext i k
      have e : (L * Pc) i k = (Q * Q⁻¹) (top i) (top k) := by
        simp [L, Pc, Matrix.mul_apply]
      rw [e, Matrix.mul_nonsing_inv Q hQ, Matrix.one_apply, Matrix.one_apply]
      simp only [top_injective.eq_iff]
    have hW : (L * M0) * (M0⁻¹ * Pc) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc M0, Matrix.mul_nonsing_inv M0 hz0, Matrix.one_mul, hLP]
    obtain ⟨s, hs⟩ := exists_cols_isUnit (L * M0) (M0⁻¹ * Pc) hW
    refine ⟨fun k => z0 (s k), ?_⟩
    rw [← Matrix.isUnit_iff_isUnit_det]
    convert hs using 2
    funext i k
    exact hN i (s k)

end ArtinAllFieldsProofs.RegularTaylorPoint
