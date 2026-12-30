import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.PurePointDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ThinOperatorCompressionProduct.ThinHeckeCommutation
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂

section
variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {X : ArtinAllFields.Cx.Side p K} {S' : Set (ArtinSoluble.Z.K.Pl K)}
theorem null_zero' : (0 : Sh.Oper N R X S').Null := by
  obtain ⟨I, hI⟩ := Sh.Oper.exists_null (N := N) (R := R) X (S := S'); exact (hI 0).1 I.zero_mem
theorem null_add' {T T' : Sh.Oper N R X S'} (h : T.Null) (h' : T'.Null) : (T + T').Null := by
  obtain ⟨I, hI⟩ := Sh.Oper.exists_null (N := N) (R := R) X (S := S'); exact (hI _).1 (I.add_mem ((hI _).2 h) ((hI _).2 h'))
theorem null_neg' {T : Sh.Oper N R X S'} (h : T.Null) : (-T).Null := by
  obtain ⟨I, hI⟩ := Sh.Oper.exists_null (N := N) (R := R) X (S := S'); exact (hI _).1 (I.neg_mem ((hI _).2 h))
theorem null_mul_left' (A : Sh.Oper N R X S') {T : Sh.Oper N R X S'} (h : T.Null) : (A * T).Null := by
  obtain ⟨I, hI⟩ := Sh.Oper.exists_null (N := N) (R := R) X (S := S'); exact (hI _).1 (I.mul_mem_left A _ ((hI _).2 h))
theorem null_mul_right' (A : Sh.Oper N R X S') {T : Sh.Oper N R X S'} (h : T.Null) : (T * A).Null := by
  obtain ⟨I, hI⟩ := Sh.Oper.exists_null (N := N) (R := R) X (S := S'); exact (hI _).1 (I.mul_mem_right _ A ((hI _).2 h))
end

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {n : ℕ}
  {S : D.K.Lev} (𝔣 : Frame W n S) {𝔫 : Sh.Num D.K}

theorem hecke_comm_polys (Z : Set (𝔣.Ops 𝔫)) (hZ : ∀ T ∈ Z, 𝔣.IsLetter T) (v : D.K.Prime) (k : ℕ) {T : 𝔣.Ops 𝔫} (hT : T ∈ 𝔣.polys Z) :
    ∀ᶠ i : ArtinAllFields.Pat.StageIndex₂ in ArtinAllFields.Pat.StageUltrafilter₃, ((𝔫.hecke _ S _ v k * T - T * 𝔫.hecke _ S _ v k : 𝔣.Ops 𝔫) i).Null := by
  induction hT using Subring.closure_induction with
  | mem T h =>
    rcases h with h | (⟨v', k', rfl⟩ | ⟨a, rfl⟩)
    · filter_upwards [(hZ T h).comm v k] with i hi
      have := null_neg' hi
      rwa [← Pi.neg_apply, neg_sub] at this
    · refine Filter.Eventually.of_forall fun i => ?_
      simp only [Pi.sub_apply, Pi.mul_apply, Sh.Num.hecke]
      rw [(Sh.Oper.hecke_comm _ (Sh.Num.isLev 𝔫 S i.2) _ _ _ _).eq, sub_self]
      exact null_zero'
    · refine Filter.Eventually.of_forall fun i => ?_
      simp only [Pi.sub_apply, Pi.mul_apply, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
      exact null_zero'
  | zero => exact Filter.Eventually.of_forall fun i => by simpa using null_zero'
  | one => exact Filter.Eventually.of_forall fun i => by simpa using null_zero'
  | add a b _ _ ha hb =>
    filter_upwards [ha, hb] with i hi hj
    have := null_add' hi hj
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply] at this ⊢
    convert this using 1; noncomm_ring
  | neg a _ ha =>
    filter_upwards [ha] with i hi
    have := null_neg' hi
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply] at this ⊢
    convert this using 1; noncomm_ring
  | mul a b _ _ ha hb =>
    filter_upwards [ha, hb] with i hi hj
    have := null_add' (null_mul_right' (b i) hi) (null_mul_left' (a i) hj)
    simp only [Pi.sub_apply, Pi.mul_apply] at this ⊢
    convert this using 1; noncomm_ring
