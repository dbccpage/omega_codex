import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.Corank
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
import Mathlib.Algebra.DualNumber

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.TripleLevelChange

open ArtinSoluble ArtinSoluble.Iwasawa ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Fld Matrix

section crit

variable {A k m : Type} [CommRing A] [Field k] [Algebra A k] [Fintype m] [DecidableEq m]

theorem der_one {d : A → k} (hd : d ∈ Der (algebraMap A k) ∅) : d 1 = 0 := by
  have h := hd.2.1 1 1
  rw [mul_one, map_one, one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem det_crit {d : A → k} (hd : d ∈ Der (algebraMap A k) ∅) (B : Matrix m m A) {x : m → k}
    (hx : x ≠ 0) (hBx : mvec B x = 0) (hdim : ∀ y : m → k, mvec B y = 0 → ∃ c : k, y = c • x) :
    d B.det = 0 ↔ ∃ x', (B.map d) *ᵥ x = mvec B x' := by
  have hm : ∀ y : m → k, mvec B y = B.map (algebraMap A k) *ᵥ y := fun y => by
    ext i; simp [mvec, Matrix.mulVec, dotProduct, Algebra.smul_def]
  set Bk := B.map (algebraMap A k) with hBk
  simp only [hm] at hBx hdim ⊢
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hx
  simp only [Pi.zero_apply] at hi0
  let φ : A →+* DualNumber k :=
    { toFun := fun a => (TrivSqZeroExt.inl (algebraMap A k a) + TrivSqZeroExt.inr (d a) : DualNumber k)
      map_one' := by ext <;> simp [der_one hd]
      map_mul' := fun a b => by ext <;> simp [hd.2.1] <;> ring
      map_zero' := by
        have : d 0 = 0 := by
          have h := hd.1 0 0; rw [add_zero] at h; exact add_left_cancel (h.symm.trans (add_zero _).symm)
        ext <;> simp [this]
      map_add' := fun a b => by ext <;> simp [hd.1] }
  set N := B.map φ with hN
  let x1 : m → DualNumber k := fun i => TrivSqZeroExt.inl (x i)
  set v := (B.map d) *ᵥ x with hv
  have hNx : N *ᵥ x1 = (DualNumber.eps : DualNumber k) • fun i => (TrivSqZeroExt.inl (v i) : DualNumber k) := by
    funext i
    ext
    · have := congrFun hBx i
      simpa [N, x1, φ, Matrix.mulVec, dotProduct, Bk, TrivSqZeroExt.fst_sum] using this
    · simp [N, x1, φ, v, Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, mul_comm]
  have e1 : (N.updateCol i0 (N *ᵥ x1)).det = x1 i0 * N.det := by
    have : (N.updateCol i0 fun k => ∑ i, x1 i • N k i).det = x1 i0 • N.det := Matrix.det_updateCol_sum N i0 x1
    convert this using 3
    all_goals first
      | rfl
      | (funext k'; simp [Matrix.mulVec, dotProduct, mul_comm])
  rw [hNx, Matrix.det_updateCol_smul] at e1
  set M := Bk.updateCol i0 v with hM
  have e2 : M.det = x i0 * d B.det := by
    have h := congrArg TrivSqZeroExt.snd e1
    have f1 : (N.updateCol i0 fun i => (TrivSqZeroExt.inl (v i) : DualNumber k)).det.fst = M.det := by
      rw [← TrivSqZeroExt.fstHom_apply (S := k), AlgHom.map_det]
      congr 1
      ext a c
      rcases eq_or_ne c i0 with rfl | hc <;> simp [M, N, Bk, φ, *]
    have f2 : N.det = φ B.det := (RingHom.map_det φ B).symm
    rw [f2] at h
    simpa [f1, x1, φ] using h
  rw [show d B.det = 0 ↔ M.det = 0 from by rw [e2, mul_eq_zero, or_iff_right hi0]]
  constructor
  · intro h
    obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    set w' := Function.update w i0 0 with hw'
    have hsum : Bk *ᵥ w' + w i0 • v = 0 := by
      rw [← hMw]
      funext a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        Finset.sum_congr rfl fun c hc => show Bk a c * w' c = M a c * w c by
          simp [w', M, Finset.ne_of_mem_erase hc]]
      simp [w', M]; ring
    rcases eq_or_ne (w i0) 0 with h0 | h0
    · rw [h0, zero_smul, add_zero] at hsum
      obtain ⟨c, hc⟩ := hdim w' hsum
      have := congrFun hc i0
      simp [w', hi0] at this
      refine absurd ?_ hw
      rw [this, zero_smul] at hc
      funext a
      rcases eq_or_ne a i0 with rfl | ha
      · exact h0
      · simpa [w', ha] using congrFun hc a
    · refine ⟨-(w i0)⁻¹ • w', ?_⟩
      rw [Matrix.mulVec_smul, eq_neg_of_add_eq_zero_left hsum]
      simp [h0]
  · rintro ⟨x', hx'⟩
    refine Matrix.exists_mulVec_eq_zero_iff.1 ?_
    set w := x' - (x' i0 / x i0) • x with hw
    have hwz : w i0 = 0 := by simp [w, hi0]
    have hwv : Bk *ᵥ w = v := by simp [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hBx, hx']
    refine ⟨Function.update w i0 (-1), fun e => by simpa using congrFun e i0, ?_⟩
    funext a
    have h1 := congrFun hwv a
    simp only [Matrix.mulVec, dotProduct] at h1 ⊢
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at h1 ⊢
    rw [Finset.sum_congr rfl fun c hc => show M a c * Function.update w i0 (-1) c = Bk a c * w c by
      simp [M, Finset.ne_of_mem_erase hc]]
    simp [M, hwz] at h1 ⊢
    linear_combination h1

end crit

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {k : Type} [Field k]

theorem der_mem (j : S.Λ →+* k) (hp : (p : k) = 0) {σ : Type} [Fintype σ] (r : σ → k) (η : σ → F.G → ZMod p)
    (hη : ∀ i, η i ∈ S.homs (ZMod p)) :
    ((fun μ => ∑ i, r i * j (S.der ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor μ) (η i))) ∈ Der j ∅) ∧
      ∀ g, ∑ i, r i * j (S.der ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor (of ℤ_[p] (S.toCl g))) (η i)) =
        (∑ i, r i * (η i g).val) * j (of ℤ_[p] (S.toCl g)) := by
  have hj : ∀ a b : S.Λ, (p : S.Λ) ∣ a - b → j a = j b := fun a b ⟨c, e⟩ => by
    rw [← sub_eq_zero, ← map_sub, e, map_mul, map_natCast, hp, zero_mul]
  set T := (Pt.univ ℤ_[p] S.LevelClassGroup).taylor with hT
  refine ⟨⟨fun a c => ?_, fun a c => ?_, fun _ h => h.elim⟩, fun g => ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add]
    show r i * j (S.int _ _) = _
    rw [show S.int (T a + T c) _ = _ from moment_add_left (T a) (T c) (Lev.isFn_val (hη i)).continuous, map_add, mul_add]
    rfl
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hj _ _ (Lev.der_mul (T a) (T c) (hη i)), map_add, map_mul, map_mul,
      show aug S.Λ S.LevelClassGroup (T a) = a from Pt.aug_taylor _ a, show aug S.Λ S.LevelClassGroup (T c) = c from Pt.aug_taylor _ c]
    ring
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : T (of ℤ_[p] (S.toCl g)) = (of ℤ_[p] (S.toCl g) : S.Λ) • of S.Λ (S.toCl g) := by
      rw [Algebra.smul_def]
      show mapCoeff S.LevelClassGroup (Pt.univ ℤ_[p] S.LevelClassGroup) (prodEquiv ℤ_[p] S.LevelClassGroup S.LevelClassGroup (push ℤ_[p] _ (of ℤ_[p] (S.toCl g)))) = _
      rw [push_of, prodEquiv_of, map_mul, mapCoeff_of]
      congr 1
      simp [Pt.univ]
    obtain ⟨c, hc⟩ := Lev.isFn_val (hη i)
    have hg : (((η i (S.out (S.toCl g))).val : ℕ) : ℤ_[p]) = ((η i g).val : ℕ) := by
      have h1 := congrFun hc (S.out (S.toCl g))
      have h2 := congrFun hc g
      simp only [Function.comp_apply, Lev.toCl_out] at h1 h2
      exact h1.trans h2.symm
    rw [e, Lev.der, Lev.int, moment_smul_left _ (Lev.isFn_val (hη i)).continuous, measureIntegral_of (Lev.isFn_val (hη i)).continuous,
      Function.comp_apply, hg, map_natCast, map_mul, map_natCast]
    ring

end ArtinAllFieldsProofs.TripleLevelChange
