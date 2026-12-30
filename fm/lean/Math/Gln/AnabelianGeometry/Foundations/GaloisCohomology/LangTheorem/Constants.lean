import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LangTheorem.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteConstants.Main

noncomputable section

namespace PadicSections
namespace G
namespace LangAdjoinConstantField

open Classical in

theorem rootsMem {L : Type} [Field L] (Cf : Finset L) (q : ℕ) (hq : 1 < q) (hcard : Cf.card = q)
    (hC : ∀ c ∈ Cf, c ^ q = c) (y : L) (hy : y ^ q = y) : y ∈ Cf := by
  by_contra hn
  have hP : (Polynomial.X ^ q - Polynomial.X : Polynomial L) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hsub : insert y Cf ⊆ (Polynomial.X ^ q - Polynomial.X : Polynomial L).roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hy
    · exact hC z hz
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hn, hcard] at h1
  have h2 := (Multiset.toFinset_card_le _).trans
    (Polynomial.card_roots' (Polynomial.X ^ q - Polynomial.X : Polynomial L))
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq L hq] at h2
  omega

variable {K : Type} [Field K] {p : ℕ}

open Classical in
theorem commonExp (A : Finset (HE.Cl K)) (hA : ∀ y ∈ A, y ∈ HE.kSet (K := K) p) :
    ∃ N, 1 ≤ N ∧ ∀ y ∈ A, y ^ (p ^ N) = y := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | insert a A ha ih =>
    obtain ⟨N, hN, hN'⟩ := ih (fun y hy => hA y (Finset.mem_insert_of_mem hy))
    obtain ⟨n, hn, hna⟩ := hA a (Finset.mem_insert_self a A)
    refine ⟨n * N, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ScalingByConstants.iter hna N
    · rw [mul_comm]; exact ScalingByConstants.iter (hN' y hy) n

theorem fixAdj (S : Set (HE.Cl K)) (g : HE.GK K) (hg : ∀ x ∈ S, g x = x) :
    ∀ y ∈ IntermediateField.adjoin K S, g y = y := by
  intro y hy
  have hle : (IntermediateField.adjoin K S).toSubfield ≤
      RingHom.eqLocusField (g : HE.Cl K →+* HE.Cl K) (RingHom.id _) := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro z (⟨k, rfl⟩ | hz)
    · exact g.commutes k
    · exact hg z hz
  exact hle hy

open Classical in
theorem adjSub (F K' : Type) [Field F] [Fintype F] [Field K'] [Algebra F K']
    (t : Finset K') (ht : IntermediateField.adjoin F (t : Set K') = ⊤) (S : Finset (HE.Cl K')) :
    ∀ y ∈ IntermediateField.adjoin K' (S : Set (HE.Cl K')),
      y ∈ Subfield.closure ((S ∪ t.image (algebraMap K' (HE.Cl K')) ∪
        Finset.univ.image (fun a : F => algebraMap K' (HE.Cl K') (algebraMap F K' a)) :
          Finset (HE.Cl K')) : Set (HE.Cl K')) := by
  intro y hy
  have hle : (IntermediateField.adjoin K' (S : Set (HE.Cl K'))).toSubfield ≤ Subfield.closure
      ((S ∪ t.image (algebraMap K' (HE.Cl K')) ∪
        Finset.univ.image (fun a : F => algebraMap K' (HE.Cl K') (algebraMap F K' a)) :
          Finset (HE.Cl K')) : Set (HE.Cl K')) := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro z (⟨k, rfl⟩ | hz)
    · have hk : k ∈ (IntermediateField.adjoin F (t : Set K')).toSubfield := by
        rw [ht]; trivial
      rw [IntermediateField.adjoin_toSubfield] at hk
      have hm : algebraMap K' (HE.Cl K') k ∈ (Subfield.closure
          (Set.range (algebraMap F K') ∪ (t : Set K'))).map (algebraMap K' (HE.Cl K')) :=
        Subfield.mem_map.2 ⟨k, hk, rfl⟩
      rw [RingHom.map_field_closure] at hm
      refine Subfield.closure_mono ?_ hm
      rintro _ ⟨w, hw, rfl⟩
      rcases hw with ⟨a, rfl⟩ | hw
      · simp
      · rw [Finset.mem_coe] at hw
        simp [hw]
    · exact Subfield.subset_closure (by simp [hz])
  exact hle hy

end LangAdjoinConstantField

open LangAdjoinConstantField in
theorem adjoinConstantsFiniteField_holds : PadicSections.G.AdjoinConstantsFiniteField := by
  intro p _ F K' _ _ _ _ _ hK S
  classical
  haveI : Fintype F := Fintype.ofFinite F
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (HE.Cl K') p :=
    charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  obtain ⟨t, ht⟩ := hK.1
  have hfin := ConjugationAuxiliaryProofs.algebraicConstantsFinite_holds p (HE.Cl K') (S ∪ t.image (algebraMap K' (HE.Cl K')) ∪
        Finset.univ.image (fun a : F => algebraMap K' (HE.Cl K') (algebraMap F K' a)))
  set Cset : Set (HE.Cl K') := {y | y ∈ IntermediateField.adjoin K' (S : Set (HE.Cl K')) ∧
    y ∈ HE.kSet (K := K') p} with hCset
  have hCfin : Cset.Finite := hfin.subset (fun y hy => ⟨adjSub F K' t ht S y hy.1, hy.2⟩)
  obtain ⟨N, hN1, hN⟩ := commonExp (p := p) hCfin.toFinset (fun y hy => ((hCfin.mem_toFinset).1 hy).2)
  let Csub : Subfield (HE.Cl K') := (IntermediateField.adjoin K' (S : Set (HE.Cl K'))).toSubfield ⊓
    RingHom.eqLocusField (iterateFrobenius (HE.Cl K') p N) (RingHom.id _)
  have hmem : ∀ y, y ∈ Csub ↔ y ∈ Cset := by
    intro y
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, N, hN1, h2⟩
    · rintro hy
      exact ⟨hy.1, hN y ((hCfin.mem_toFinset).2 hy)⟩
  have hCsubfin : (Csub : Set (HE.Cl K')).Finite := hCfin.subset (fun y hy => (hmem y).1 hy)
  haveI : Fintype Csub := hCsubfin.fintype
  have : CharP Csub p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff (HE.Cl K') p x]
    constructor
    · intro h; simpa using congrArg Subtype.val h
    · intro h; exact Subtype.ext (by simpa using h)⟩
  obtain ⟨n, -, hcard⟩ := FiniteField.card Csub p
  have hpc : ∀ y ∈ Csub, y ^ (p ^ (n : ℕ)) = y := by
    intro y hy
    have := FiniteField.pow_card (⟨y, hy⟩ : Csub)
    rw [hcard] at this
    simpa using congrArg Subtype.val this
  refine ⟨n, n.pos, ?_, ?_⟩
  · intro y hy hya
    exact hpc y ((hmem y).2 ⟨hya, hy⟩)
  · intro g hg y hy
    have hq : 1 < p ^ (n : ℕ) := Nat.one_lt_pow n.ne_zero (Fact.out : p.Prime).one_lt
    have hin := rootsMem ((Finset.univ : Finset Csub).map (Function.Embedding.subtype _))
      (p ^ (n : ℕ)) hq (by rw [Finset.card_map, Finset.card_univ, hcard])
      (fun c hc => by
        obtain ⟨c', -, rfl⟩ := Finset.mem_map.1 hc
        exact hpc c' c'.2) y hy
    obtain ⟨c', -, hc'⟩ := Finset.mem_map.1 hin
    have hyC : y ∈ Csub := hc' ▸ c'.2
    exact fixAdj (S : Set (HE.Cl K')) g (fun x hx => hg x hx) y hyC.1

end G
end PadicSections
