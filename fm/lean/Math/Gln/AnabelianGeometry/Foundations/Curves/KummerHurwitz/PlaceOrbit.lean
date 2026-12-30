import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.Automorphism
import Gln.AnabelianGeometry.Foundations.Curves.KummerHurwitz.AutomorphismMovesPlaces
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

namespace PadicSections
namespace G

open B

section
variable {k F E : Type} [Field k] [Field F] [Algebra k F] [Field E] [Algebra F E] [Algebra k E]
  [IsScalarTower k F E]

theorem algEquiv_pow_apply_of_eigen (σ : E ≃ₐ[F] E) {c : k} {y : E} (hσ : σ y = algebraMap k E c * y) (n : ℕ) :
    (σ ^ n) y = algebraMap k E (c ^ n) * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AlgEquiv.mul_apply, hσ, map_mul, ih, pow_succ, map_mul,
      IsScalarTower.algebraMap_apply k F E c, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    ring

def PlaceComapAlgEquiv₃ (σ : E ≃ₐ[F] E) (W : HPlace k E) : HPlace k E :=
  ⟨W.1.comap (σ : E →+* E), fun c => by
    show σ (algebraMap k E c) ∈ W.1
    rw [IsScalarTower.algebraMap_apply k F E c, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
    exact W.2.1 c, fun h => by
    apply W.2.2
    rw [eq_top_iff]
    intro a _
    have : σ.symm a ∈ W.1.comap (σ : E →+* E) := by rw [h]; exact ValuationSubring.mem_top _
    simpa [ValuationSubring.mem_comap] using this⟩

theorem placeComapAlgEquiv₃_mem (σ : E ≃ₐ[F] E) (W : HPlace k E) (a : E) :
    a ∈ (PlaceComapAlgEquiv₃ σ W).1 ↔ σ a ∈ W.1 := Iff.rfl

theorem placeComapAlgEquiv₃_over (σ : E ≃ₐ[F] E) {W : HPlace k E} {V : HPlace k F} (h : FunctionFieldPlaceLiesOver W V) :
    FunctionFieldPlaceLiesOver (PlaceComapAlgEquiv₃ σ W) V := by
  unfold FunctionFieldPlaceLiesOver at *
  rw [← h]
  ext a
  simp only [ValuationSubring.mem_comap]
  exact Iff.of_eq (by rw [placeComapAlgEquiv₃_mem, AlgEquiv.commutes])

end

theorem exists_injective_placesOver_of_dvd {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field E]
    [Algebra F E] [Algebra k E] [IsScalarTower k F E] (hF : IsFunField k F) (hE : IsFunField k E) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) {f : F} (hf : ∀ b : F, b ^ l ≠ f) {y : E} (hy : y ^ l = algebraMap F E f)
    (hadj : IntermediateField.adjoin F {y} = ⊤) {D : HDiv k F} (hD : IsDivOf k F f D)
    (V : HPlace k F) (hdvd : (l : ℤ) ∣ D V) :
    ∃ P : Fin l → HPlace k E, Function.Injective P ∧ ∀ i, FunctionFieldPlaceLiesOver (P i) V := by
  obtain ⟨ze, hze⟩ := exists_isPrimitiveRoot_of_natCast_ne_zero₂ (k := k) hlk
  obtain ⟨σ, hσ⟩ := exists_algEquiv_apply_eq_rootOfUnity_mul₂ (k := k) hl hf hy hadj hze.pow_eq_one
  obtain ⟨W, hW⟩ := exists_place_liesOver₂ (E := E) V
  obtain ⟨m, hm⟩ := hdvd
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
  refine ⟨fun i => PlaceComapAlgEquiv₃ (σ ^ (i : ℕ)) W, ?_, fun i => placeComapAlgEquiv₃_over _ hW⟩
  have key : ∀ i j : ℕ, i < j → j < l →
      PlaceComapAlgEquiv₃ (σ ^ i) W ≠ PlaceComapAlgEquiv₃ (σ ^ j) W := by
    intro i j hij hjl heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have hd : 0 < d + 1 := Nat.succ_pos d
    have hc1 : ze ^ (d + 1) ≠ 1 := hze.pow_ne_one_of_pos_of_lt hd.ne' (by omega)
    apply not_stabilizes_of_apply_eq_const_mul hE hW ht hD hl.pos hm hy (σ ^ (d + 1)) hc1 (algEquiv_pow_apply_of_eigen σ hσ _)
    intro b
    have h1 : (σ ^ i).symm b ∈ (PlaceComapAlgEquiv₃ (σ ^ i) W).1 ↔
        (σ ^ i).symm b ∈ (PlaceComapAlgEquiv₃ (σ ^ (i + d + 1)) W).1 := by rw [heq]
    rw [placeComapAlgEquiv₃_mem, placeComapAlgEquiv₃_mem, AlgEquiv.apply_symm_apply,
      show i + d + 1 = (d + 1) + i by omega, pow_add, AlgEquiv.mul_apply,
      AlgEquiv.apply_symm_apply] at h1
    exact h1.symm
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (fun h : (i : ℕ) = j => hne (Fin.ext h)) with h | h
  · exact key i j h j.2 hij
  · exact key j i h i.2 hij.symm

end G
end PadicSections
