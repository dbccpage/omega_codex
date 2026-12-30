import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitLeftTranslation.Continuity
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LeftColumnCoordinates
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL
open ArtinGaloisProofs.a5y_fold (pR pI embedding_pR_eq_add_sigma_div_two embedding_pI_eq_sub_sigma_div realPart_add_delta_mul_imagPart pR_embedding_add_delta_mul pI_add_delta_mul)
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G)

section gen
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [AddGroup β] [MeasurableAdd₂ β] [MeasurableAdd β]

theorem shear_mp {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] [ν.IsAddLeftInvariant]
    {T : α → α} (hT : MeasurePreserving T μ μ) {h : α → β} (hh : Measurable h) :
    MeasurePreserving (fun p : α × β => (T p.1, h p.1 + p.2)) (μ.prod ν) (μ.prod ν) :=
  MeasurePreserving.skew_product (g := fun a b => h a + b) hT ((hh.comp measurable_fst).add measurable_snd)
    (Filter.Eventually.of_forall fun a => (measurePreserving_add_left ν (h a)).map_eq)

theorem shear_swap_mp {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] [ν.IsAddLeftInvariant]
    {T : α → α} (hT : MeasurePreserving T μ μ) {h : α → β} (hh : Measurable h) :
    MeasurePreserving (fun p : β × α => (h p.2 + p.1, T p.2)) (ν.prod μ) (ν.prod μ) :=
  (Measure.measurePreserving_swap.comp ((shear_mp (ν := ν) hT hh).comp Measure.measurePreserving_swap) :)

end gen

theorem fib_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {T : α → β → β} (hT : Measurable (Function.uncurry T))
    (h : ∀ a, MeasurePreserving (T a) ν ν) :
    MeasurePreserving (fun p : β × α => (T p.2 p.1, p.2)) (ν.prod μ) (ν.prod μ) := by
  have sk : MeasurePreserving (fun p : α × β => (id p.1, T p.1 p.2)) (μ.prod ν) (μ.prod ν) :=
    MeasurePreserving.skew_product (MeasurePreserving.id μ) hT (Filter.Eventually.of_forall fun a => (h a).map_eq)
  exact (Measure.measurePreserving_swap.comp (sk.comp Measure.measurePreserving_swap) :)

section
variable {n r j L : ℕ}

theorem pI_add_delta_mul_eq_add (x : Q.x.K) (c : Q.y.K) : pI Q (x + Q.δv * Q.e.f c) = pI Q x + c := by
  have hx := realPart_add_delta_mul_imagPart Q x
  calc pI Q (x + Q.δv * Q.e.f c) = pI Q (Q.e.f (pR Q x) + Q.δv * Q.e.f (pI Q x + c)) := by
        rw [map_add, mul_add, ← add_assoc, hx]
    _ = pI Q x + c := pI_add_delta_mul Q _ _

theorem iwasawaCorrectedCoordinates_eq_zero_add (hLr : L < r) (hjn : j < n) (hrj : r + 1 < j) (hL : n < j + r) (h2r : 2 * r < n)
    (X : Fin (j - 1 - r) × Fin r → Q.y.K) (yd : TYd n r (j - 1) → Q.y.K) (yk : TYk n r (j - 1) → Q.x.K)
    (cc : Fin L → Q.y.K) : iwasawaCorrectedCoordinates Q X yd yk cc = iwasawaCorrectedCoordinates Q X 0 yk cc + yd := by
  funext q
  have hq1 := q.2.1
  have hq2 := q.2.2
  simp only [Fin.lt_def] at hq1
  have ha : q.1.1.val + r < j - 1 := by omega
  simp only [iwasawaCorrectedCoordinates, Pi.add_apply]
  set a : Fin n := ⟨q.1.1.val + r, by omega⟩ with ha'
  set b : Fin n := ⟨q.1.2.val + r, by omega⟩ with hb'
  have h1 : r ≤ a.val := by simp [a]
  have h2 : a.val < j - 1 := by simp [a]; omega
  have hab : a.val < b.val := by simp [a, b]; omega
  rw [correctedSectionMatrix_apply Q X yd yk cc hLr hjn a b h1 h2, correctedSectionMatrix_apply Q X 0 yk cc hLr hjn a b h1 h2,
    Yf_apply_congr_outside_middle_rows Q hL h2r X yd 0 yk ⟨j, hjn⟩ b (by simp only; omega)]
  have hs : ∑ t, IwasawaCorrectionMatrix Q X cc yk a t * SectionSubLowerPart Q X yd yk t b = ∑ t, IwasawaCorrectionMatrix Q X cc yk a t * SectionSubLowerPart Q X 0 yk t b := by
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : r ≤ t.val ∧ t.val < j - 1
    · simp only [IwasawaCorrectionMatrix, of_apply]; rw [dif_neg (by omega), zero_mul, zero_mul]
    · rw [Yf_apply_congr_outside_middle_rows Q hL h2r X yd 0 yk t b ht]
  have hm : SectionSubLowerPart Q X yd yk a b = SectionSubLowerPart Q X 0 yk a b + Q.δv * Q.e.f (yd q) := by
    rw [Yf_apply_middle_rows Q X yd yk hrj a b h1 h2 hab, Yf_apply_middle_rows Q X 0 yk hrj a b h1 h2 hab]
    have hq : ∀ (x : ℕ) (hx : x < n - r) (y : ℕ) (hy : y < n - r) (h), x = q.1.1.val → y = q.1.2.val →
        yd ⟨(⟨x, hx⟩, ⟨y, hy⟩), h⟩ = yd q := by
      rintro x hx y hy h rfl rfl; rfl
    simp (disch := ((try simp only [Fin.val_mk, a, b]); omega)) only [hq]
    simp
  rw [hs, hm, show SectionSubLowerPart Q X 0 yk a b + Q.δv * Q.e.f (yd q) - Q.δv * Q.e.f (cX Q X cc ⟨a.val - r, by omega⟩) *
      SectionSubLowerPart Q X 0 yk ⟨j, hjn⟩ b - ∑ t, IwasawaCorrectionMatrix Q X cc yk a t * SectionSubLowerPart Q X 0 yk t b =
      (SectionSubLowerPart Q X 0 yk a b - Q.δv * Q.e.f (cX Q X cc ⟨a.val - r, by omega⟩) * SectionSubLowerPart Q X 0 yk ⟨j, hjn⟩ b -
        ∑ t, IwasawaCorrectionMatrix Q X cc yk a t * SectionSubLowerPart Q X 0 yk t b) + Q.δv * Q.e.f (yd q) by ring, pI_add_delta_mul_eq_add]

theorem zh_eq_zh_zero_add (z : Fin r × Fin (n - (j - 1) - 1) → Q.x.K) (yk : TYk n r (j - 1) → Q.x.K) (cc : Fin L → Q.y.K) :
    zh Q z yk cc = zh Q 0 yk cc + z := by
  funext q
  simp only [zh, Pi.add_apply, Pi.zero_apply, zero_add]
  ring

end
end ArtinGaloisProofs.LeftColumnCoordinates
