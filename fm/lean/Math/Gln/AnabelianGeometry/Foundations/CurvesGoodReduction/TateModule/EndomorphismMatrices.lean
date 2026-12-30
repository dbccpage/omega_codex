import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TateModule.RootsOfUnity

namespace PadicSections
namespace V

open B Matrix

section Push

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem place_push_comp₄ (s t u : ConstantPreservingAut₃ K F) (h : ∀ f, u.σ f = s.σ (t.σ f)) (V : HPlace K F) :
    HPlace.push u V = HPlace.push s (HPlace.push t V) := by
  have key : ∀ x, u.σ.symm x = t.σ.symm (s.σ.symm x) := by
    intro x
    apply u.σ.injective
    rw [RingEquiv.apply_symm_apply, h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  apply Subtype.ext
  ext x
  change u.σ.symm x ∈ V.1 ↔ t.σ.symm (s.σ.symm x) ∈ V.1
  rw [key]

theorem place_push_eq_self_of_id (s : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = f) (V : HPlace K F) :
    HPlace.push s V = V := by
  have key : ∀ x, s.σ.symm x = x := by
    intro x
    apply s.σ.injective
    rw [RingEquiv.apply_symm_apply, h]
  apply Subtype.ext
  ext x
  change s.σ.symm x ∈ V.1 ↔ x ∈ V.1
  rw [key]

theorem divisor_push_comp₂ (s t u : ConstantPreservingAut₃ K F) (h : ∀ f, u.σ f = s.σ (t.σ f)) (D : HDiv K F) :
    HDiv.push u D = HDiv.push s (HDiv.push t D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext V
  exact place_push_comp₄ s t u h V

theorem divisor_push_eq_self_of_id (s : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = f) (D : HDiv K F) :
    HDiv.push s D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have e : HPlace.push s = id := funext fun V => place_push_eq_self_of_id s h V
  rw [e, Finsupp.mapDomain_id]

theorem picZero_push_comp (hd : PlaceDegreeAutInvariant.{0}) (s t u : ConstantPreservingAut₃ K F)
    (h : ∀ f, u.σ f = s.σ (t.σ f)) (x : PicardZero K F) :
    PicardZero.push hd u x = PicardZero.push hd s (PicardZero.push hd t x) := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact divisor_push_comp₂ s t u h D.1

theorem picZero_push_eq_self_of_id (hd : PlaceDegreeAutInvariant.{0}) (s : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = f)
    (x : PicardZero K F) : PicardZero.push hd s x = x := by
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    simp only [PicardZero.push, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    exact divisor_push_eq_self_of_id s h D.1

variable (p : ℕ)

theorem tateMod_push_comp (s t u : ConstantPreservingAut₃ K F) (h : ∀ f, u.σ f = s.σ (t.σ f))
    (x : TateMod K F p) : TateMod.push p u x = TateMod.push p s (TateMod.push p t x) :=
  Subtype.ext (funext fun n => picZero_push_comp _ s t u h (x.1 n))

theorem tate_id (s : ConstantPreservingAut₃ K F) (h : ∀ f, s.σ f = f) (x : TateMod K F p) :
    TateMod.push p s x = x :=
  Subtype.ext (funext fun n => picZero_push_eq_self_of_id _ s h (x.1 n))

theorem tateMod_push_apply (s : ConstantPreservingAut₃ K F) (x : TateMod K F p) (n : ℕ) :
    (TateMod.push p s x).1 n = PicardZero.push placeDegreeAutInvariant_holds s (x.1 n) := rfl

theorem tate_lev (s : ConstantPreservingAut₃ K F) (x : TateMod K F p) (n : ℕ) (hx : x.1 n = 0) :
    (TateMod.push p s x).1 n = 0 := by
  rw [tateMod_push_apply, hx, map_zero]

end Push

section Mat

variable {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} [Fact p.Prime] {ι : Type}
  [Fintype ι] [DecidableEq ι]

noncomputable def TateModLevelProj (n : ℕ) : TateMod K F p →+ PicardZero K F where
  toFun x := x.1 n
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def TateEndMatrix (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (T : TateMod K F p →+ TateMod K F p) :
    Matrix ι ι ℤ_[p] :=
  fun i j => φ (T (φ.symm (Pi.single j 1))) i

theorem tateBasis_conj_map_smul (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (hφ : IsTateBasis p φ)
    (T : TateMod K F p →+ TateMod K F p) (hT : ∀ x n, x.1 n = 0 → (T x).1 n = 0) (a : ℤ_[p])
    (v : ι → ℤ_[p]) : φ (T (φ.symm (a • v))) = a • φ (T (φ.symm v)) := by
  funext i
  apply padicInt_eq_of_forall_toZModPow_eq
  intro n
  have lev : ∀ w : ι → ℤ_[p], (∀ j, PadicInt.toZModPow n (w j) = 0) →
      ∀ j, PadicInt.toZModPow n (φ (T (φ.symm w)) j) = 0 := by
    intro w hw j
    have h1 : (φ.symm w).1 n = 0 :=
      (hφ _ n).2 (fun j => by rw [AddEquiv.apply_symm_apply]; exact (exists_eq_pow_mul_iff_toZModPow_eq_zero _ _).2 (hw j))
    exact (exists_eq_pow_mul_iff_toZModPow_eq_zero _ _).1 ((hφ _ n).1 (hT _ n h1) j)
  set c : ℕ := (PadicInt.toZModPow n a).val with hcdef
  have hc : PadicInt.toZModPow n (c : ℤ_[p]) = PadicInt.toZModPow n a := by
    rw [map_natCast, hcdef, ZMod.natCast_zmod_val]
  have split : a • v = (a - (c : ℤ_[p])) • v + c • v := by
    rw [sub_smul, Nat.cast_smul_eq_nsmul, sub_add_cancel]
  have hw : ∀ j, PadicInt.toZModPow n (((a - (c : ℤ_[p])) • v) j) = 0 := by
    intro j
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, hc, sub_self, zero_mul]
  rw [split, map_add φ.symm, map_add T, map_add φ, map_nsmul φ.symm, map_nsmul T, map_nsmul φ,
    Pi.add_apply, map_add, lev _ hw i, zero_add, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    nsmul_eq_mul, map_mul, map_mul, hc]

theorem tateEndMatrix_spec (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (hφ : IsTateBasis p φ)
    (T : TateMod K F p →+ TateMod K F p) (hT : ∀ x n, x.1 n = 0 → (T x).1 n = 0)
    (x : TateMod K F p) : φ (T x) = TateEndMatrix φ T *ᵥ φ x := by
  have hx : φ x = ∑ j, (φ x j) • (Pi.single j 1 : ι → ℤ_[p]) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← φ.symm_apply_apply x, hx]
  rw [map_sum φ.symm, map_sum T, map_sum φ]
  funext i
  simp only [Finset.sum_apply, tateBasis_conj_map_smul φ hφ T hT, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, TateEndMatrix]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem tateEndMatrix_comp (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (hφ : IsTateBasis p φ)
    (T₁ T₂ T₃ : TateMod K F p →+ TateMod K F p) (h₁ : ∀ x n, x.1 n = 0 → (T₁ x).1 n = 0)
    (h₂ : ∀ x n, x.1 n = 0 → (T₂ x).1 n = 0) (h : ∀ x, T₃ x = T₁ (T₂ x)) :
    TateEndMatrix φ T₃ = TateEndMatrix φ T₁ * TateEndMatrix φ T₂ := by
  ext i j
  have e : TateEndMatrix φ T₃ i j = ((TateEndMatrix φ T₁ * TateEndMatrix φ T₂) *ᵥ
      (Pi.single j 1 : ι → ℤ_[p])) i := by
    rw [← Matrix.mulVec_mulVec]
    simp only [TateEndMatrix]
    rw [h, tateEndMatrix_spec φ hφ T₁ h₁, tateEndMatrix_spec φ hφ T₂ h₂, AddEquiv.apply_symm_apply]
  rw [e]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem tateEndMatrix_id (φ : TateMod K F p ≃+ (ι → ℤ_[p])) (T : TateMod K F p →+ TateMod K F p)
    (h : ∀ x, T x = x) : TateEndMatrix φ T = 1 := by
  ext i j
  simp only [TateEndMatrix, h, AddEquiv.apply_symm_apply, Pi.single_apply, Matrix.one_apply]

end Mat

end V
end PadicSections
