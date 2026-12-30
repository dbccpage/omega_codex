import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.RootsFieldCardinality

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (p l : ℕ) [hp : Fact p.Prime] (D : Datum K)

theorem exists_finset_image_rootsField [CharP D.Om p] (hl : l.Prime) (hpl : p ≠ l) (e1 : D.Om → RatFuncZModClosure p)
    (hE : IsConstantFieldEmbedding p D e1) (b : ℕ) :
    ∃ T : Finset (RatFuncZModClosure p), T.card = Qb l D b ∧ ∀ c ∈ T, ∃ z ∈ rootsField D.Om l b, e1 z = c := by
  classical
  have := finite_rootsField p l D hl hpl b
  let _ : Fintype (rootsField D.Om l b) := Fintype.ofFinite _
  have hk := HE.rootsField_mem_constants (p := p) (D := D) l hp.out hl hpl b
  refine ⟨Finset.univ.image (fun z : rootsField D.Om l b => e1 z), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_univ, ← Nat.card_eq_fintype_card]
    · rfl
    · intro a _ c _ h
      exact Subtype.ext (hE.1 (hk _ a.2) (hk _ c.2) h)
  · intro c hc
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨z, z.2, rfl⟩

theorem map_pow_card_eq_of_mem_rootsField [CharP D.Om p] (hl : l.Prime) (hpl : p ≠ l) (e1 : D.Om → RatFuncZModClosure p)
    (hE : IsConstantFieldEmbedding p D e1) (b : ℕ) (z : D.Om) (hz : z ∈ rootsField D.Om l b) :
    e1 z ^ Qb l D b = e1 z := by
  have := finite_rootsField p l D hl hpl b
  let _ : Fintype (rootsField D.Om l b) := Fintype.ofFinite _
  have hk := HE.rootsField_mem_constants (p := p) (D := D) l hp.out hl hpl b
  rw [← FrobeniusValueDerivation.e1_pow p D e1 hE (hk z hz)]
  congr 1
  have h1 := FiniteField.pow_card (⟨z, hz⟩ : rootsField D.Om l b)
  have h2 : Qb l D b = Fintype.card (rootsField D.Om l b) := by
    unfold Qb; rw [Nat.card_eq_fintype_card]
  rw [h2]
  exact congrArg Subtype.val h1

theorem exists_mem_rootsField_of_pow_card_eq [CharP D.Om p] (hl : l.Prime) (hpl : p ≠ l) (e1 : D.Om → RatFuncZModClosure p)
    (hE : IsConstantFieldEmbedding p D e1) (b : ℕ) (c : RatFuncZModClosure p) (hc : c ^ Qb l D b = c) :
    ∃ z ∈ rootsField D.Om l b, e1 z = c := by
  classical
  obtain ⟨T, hT, hTz⟩ := exists_finset_image_rootsField p l D hl hpl e1 hE b
  have hq : 1 < Qb l D b := by
    rw [card_rootsField_eq_pow p l D hl hpl b]
    exact Nat.one_lt_pow (abOf p l D b).ne_zero hp.out.one_lt
  have := mem_of_card_eq_of_pow_eq_self (Qb l D b) hq T hT (fun c' hc' => by
    obtain ⟨z, hz, rfl⟩ := hTz c' hc'
    exact map_pow_card_eq_of_mem_rootsField p l D hl hpl e1 hE b z hz) c hc
  exact hTz c this

theorem degree_residue_eq_zero_of_mem_level [CharP D.Om p] (hl : l.Prime) (hpl : p ≠ l) (e1 : D.Om → RatFuncZModClosure p)
    (hE : IsConstantFieldEmbedding p D e1) {b b' : ℕ} (m : ℕ) (hbb : b ≤ b') (x : RatFuncZModGaloisGroup p)
    (hx : x ∈ LevelConstantsFixingSubgroup p l D e1 m b') (a : ProfiniteInteger) (ha : CDegIs p x a) : a.1 (abOf p l D b) = 0 := by
  classical
  obtain ⟨T, hT, hTz⟩ := exists_finset_image_rootsField p l D hl hpl e1 hE b
  have hk := HE.rootsField_mem_constants (p := p) (D := D) l hp.out hl hpl b
  have hQ := card_rootsField_eq_pow p l D hl hpl b
  set n := abOf p l D b
  have hfix : ∀ c ∈ T, x c = c := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := hTz c hc
    have hzL : z ∈ LevelConstants p l D m b' :=
      ⟨(le_sup_right : rootsField D.Om l b' ≤ LevelCompositumField l D m b') (rootsField_mono₃ l D b b' hbb hz),
        hk z hz⟩
    exact (IntermediateField.mem_fixingSubgroup_iff _ x).1 hx _
      (IntermediateField.subset_adjoin _ _ ⟨z, hzL, rfl⟩)
  have hj : ∀ c ∈ T, c ^ (p ^ (a.1 n).val) = c := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := hTz c hc
    have hpow := map_pow_card_eq_of_mem_rootsField p l D hl hpl e1 hE b z hz
    rw [hQ] at hpow
    have hks : e1 z ∈ kSet (K := RatFunc (ZMod p)) p := ⟨n, n.pos, hpow⟩
    rw [← ha n _ hks hpow, hfix _ hc]
  have := eq_zero_of_card_frobenius_fixed (A := RatFuncZModClosure p) p n (a.1 n).val (ZMod.val_lt _) T (hT.trans hQ) hj
  exact (ZMod.val_eq_zero _).1 this

end G
end PadicSections
