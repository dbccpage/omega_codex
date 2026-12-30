import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightGroupNeighborhoods
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NebentypusWeightPart
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

def yE {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1) (g : GL (Fin D.N) (w.adicCompletion D.K)) :
    (h.choose.1.adicCompletionIntegers D.F)ˣ :=
  Classical.epsilon fun y : (h.choose.1.adicCompletionIntegers D.F)ˣ =>
    IsNorm (D := D) (lowerBlockDet D (D.N - 1) g) ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F)

def NebentypusLocalFactor {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1) (g : GL (Fin D.N) (w.adicCompletion D.K)) : WeightGroup D :=
  (QuotientGroup.mk (atv h.choose (yE h g)) : WeightGroup D) ^ (if Str D w then (1 : ℤ) else -1)

lemma eps_spec (hLN : LocNorm) {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1) {cc : ℕ} (hc : 1 ≤ cc)
    {g : GL (Fin D.N) (w.adicCompletion D.K)} (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hgi : g⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) :
    IsNorm (D := D) (g.val (iN D) (iN D)) (((yE h g) : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) := by
  obtain ⟨_, hex, _⟩ := hLN B D h.choose.1 w h.choose.2 h.choose_spec
  obtain ⟨y0, hy0⟩ := hex (toUnit _ (entry_val_one hc hg hgi))
  have := Classical.epsilon_spec (p := fun y : (h.choose.1.adicCompletionIntegers D.F)ˣ =>
    IsNorm (D := D) (lowerBlockDet D (D.N - 1) g) ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F))
    ⟨y0, by rw [lowerBlockDet_eq_last_diagonal_entry]; exact hy0⟩
  unfold yE
  rw [← lowerBlockDet_eq_last_diagonal_entry g]
  exact this

lemma arith1 {K : Type} [Field K] {a b c : K} (hb0 : b ≠ 0) (hc0 : c ≠ 0) :
    a * (b * c)⁻¹ - 1 = (a - b * c) * (b * c)⁻¹ := by
  field_simp

lemma arith2 {K : Type} [Field K] {a b c : K} (hb0 : b ≠ 0) (hc0 : c ≠ 0) :
    a * (b * c)⁻¹ * b * c = a := by
  field_simp

set_option maxHeartbeats 800000 in
lemma local_ratio (hLN : LocNorm) {w : RamanujanSelberg.Pl D.K} (h : ∃ v : D.P, PlaceLiesAbove w v.1) {cc : ℕ} (hc : 1 ≤ cc)
    {g g' : GL (Fin D.N) (w.adicCompletion D.K)}
    (hg : g ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hgi : g⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc)
    (hg' : g' ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hg'i : g'⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc)
    (hgg : g * g' ∈ BlockCongruenceSubgroup D w (D.N - 1) cc) (hggi : (g * g')⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc)
    (U : Subgroup (WeightGroup D)) (m : ℕ) (hm : m ≤ cc)
    (hmU : ∀ (x : (w.adicCompletionIntegers D.K)ˣ) (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) →
      (QuotientGroup.mk (atv h.choose y) : WeightGroup D) ∈ U) :
    NebentypusLocalFactor h (g * g') * (NebentypusLocalFactor h g * NebentypusLocalFactor h g')⁻¹ ∈ U := by
  obtain ⟨hE, hex, _⟩ := hLN B D h.choose.1 w h.choose.2 h.choose_spec
  have ha1 := entry_val_one hc hgg hggi
  have hb1 := entry_val_one hc hg hgi
  have hc1 := entry_val_one hc hg' hg'i
  have hb0 := ne_zero_of_v hb1
  have hc0 := ne_zero_of_v hc1
  have hz1 : Valued.v ((g * g').val (iN D) (iN D) * (g.val (iN D) (iN D) * g'.val (iN D) (iN D))⁻¹) = 1 := by
    rw [Valuation.map_mul, map_inv₀, Valuation.map_mul, ha1, hb1, hc1]; simp
  obtain ⟨z, hzv⟩ : ∃ z : (w.adicCompletionIntegers D.K)ˣ, ((z : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) =
      (g * g').val (iN D) (iN D) * (g.val (iN D) (iN D) * g'.val (iN D) (iN D))⁻¹ := ⟨toUnit _ hz1, rfl⟩
  have hz : Valued.v (((z : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(cc : ℤ)) := by
    rw [hzv, arith1 hb0 hc0, Valuation.map_mul, map_inv₀, Valuation.map_mul, hb1, hc1]
    simpa using entry_mul hg hg'
  obtain ⟨yz, hyz⟩ := hex z
  have hN := isNorm_mul (isNorm_mul hyz (eps_spec hLN h hc hg hgi)) (eps_spec hLN h hc hg' hg'i)
  have hzbc : ((z : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) * g.val (iN D) (iN D) *
      g'.val (iN D) (iN D) = (g * g').val (iN D) (iN D) := by
    rw [hzv]; exact arith2 hb0 hc0
  rw [hzbc] at hN
  have huniq := isNorm_unique hE hN (eps_spec hLN h hc hgg hggi)
  have hyeq : yE h (g * g') = yz * yE h g * yE h g' := by
    apply Units.ext; apply Subtype.ext
    rw [← huniq]; push_cast; rfl
  have hU := hmU z yz (hz.trans (by rw [WithZero.exp_le_exp]; omega)) hyz
  unfold NebentypusLocalFactor
  rw [hyeq]
  have hsplit : (QuotientGroup.mk (atv h.choose (yz * yE h g * yE h g')) : WeightGroup D) =
      QuotientGroup.mk (atv h.choose yz) * QuotientGroup.mk (atv h.choose (yE h g)) *
        QuotientGroup.mk (atv h.choose (yE h g')) := by
    simp only [atv, Pi.mulSingle_mul, QuotientGroup.mk_mul]
  rw [hsplit, mul_zpow, mul_zpow]
  have hgrp : ∀ (X Y Z : WeightGroup D) (s : ℤ), X ^ s * Y ^ s * Z ^ s * (Y ^ s * Z ^ s)⁻¹ = X ^ s := by
    intro X Y Z s; group
  rw [hgrp]
  exact U.zpow_mem hU _

lemma fp_ratio {α G : Type} [CommGroup G] (P : α → Prop) (hs : {a | P a}.Finite) (f g h : α → G) :
    (∏ᶠ (a) (_ : P a), f a) * ((∏ᶠ (a) (_ : P a), g a) * ∏ᶠ (a) (_ : P a), h a)⁻¹ =
      ∏ᶠ (a) (_ : P a), f a * (g a * h a)⁻¹ := by
  have e1 : (∏ᶠ (a) (_ : P a), f a * (g a * h a)⁻¹) =
      (∏ᶠ (a) (_ : P a), f a) * ∏ᶠ (a) (_ : P a), (g a * h a)⁻¹ :=
    finprod_mem_mul_distrib (s := {a | P a}) hs
  have e2 : (∏ᶠ (a) (_ : P a), (g a * h a)⁻¹) = (∏ᶠ (a) (_ : P a), g a * h a)⁻¹ :=
    finprod_mem_inv_distrib (s := {a | P a}) _ hs
  have e3 : (∏ᶠ (a) (_ : P a), g a * h a) = (∏ᶠ (a) (_ : P a), g a) * ∏ᶠ (a) (_ : P a), h a :=
    finprod_mem_mul_distrib (s := {a | P a}) hs
  rw [e1, e2, e3]

lemma fp_mem {α G : Type} [CommGroup G] (U : Subgroup G) (P : α → Prop) (f : α → G) (hf : ∀ a, P a → f a ∈ U) :
    (∏ᶠ (a) (_ : P a), f a) ∈ U :=
  finprod_mem_induction (s := {a | P a}) (fun x => x ∈ U) U.one_mem (fun _ _ => U.mul_mem) hf

end ArtinGaloisProofs.NebentypusWeightPart
