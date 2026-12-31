import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections

namespace PadicSections.G.Lemmas₅

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}

theorem sim_refl (f : T.M → Ω) : Sim f f :=
  ⟨1, 0, fun X => by simp⟩

theorem sim_symm {f f' : T.M → Ω} (h : Sim f f') : Sim f' f := by
  obtain ⟨a, η, hη⟩ := h
  refine ⟨a⁻¹, -η, fun X => ?_⟩
  rw [hη X]
  simp only [AddMonoidHom.neg_apply, toMul_neg, Units.val_inv_eq_inv_val]
  have h1 : (a : Ω) ≠ 0 := a.ne_zero
  have h2 : ((Additive.toMul (η X) : Ωˣ) : Ω) ≠ 0 := (Additive.toMul (η X) : Ωˣ).ne_zero
  field_simp

theorem sim_trans {f f' f'' : T.M → Ω} (h : Sim f f') (h' : Sim f' f'') : Sim f f'' := by
  obtain ⟨a, η, hη⟩ := h
  obtain ⟨a', η', hη'⟩ := h'
  refine ⟨a' * a, η' + η, fun X => ?_⟩
  rw [hη' X, hη X]
  simp only [AddMonoidHom.add_apply, toMul_add, Units.val_mul]
  ring

theorem sim_add {f f' : T.M → Ω} (h : Sim f f') (t : T.M) :
    Sim (fun X => f (X + t)) (fun X => f' (X + t)) := by
  obtain ⟨a, η, hη⟩ := h
  refine ⟨a * Additive.toMul (η t), η, fun X => ?_⟩
  simp only
  rw [hη (X + t)]
  simp only [map_add, toMul_add, Units.val_mul]
  ring

theorem sim_neg {f f' : T.M → Ω} (h : Sim f f') :
    Sim (fun X => f (-X)) (fun X => f' (-X)) := by
  obtain ⟨a, η, hη⟩ := h
  refine ⟨a, -η, fun X => ?_⟩
  simp only
  rw [hη (-X)]
  simp

theorem tr_smul (n : ℕ) (A : T.M) (c : Ω) (f : T.M → Ω) :
    T.Tr n A (c • f) = c • T.Tr n A f := by
  funext X
  simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul]
  ring

theorem chix_ne_zero₂ (y X : T.M) : T.χx y X ≠ 0 := by
  unfold ThetaVarietyData.χx
  split_ifs with hy
  · exact (Additive.toMul (T.χ ⟨y, hy⟩ X) : Ωˣ).ne_zero
  · exact one_ne_zero

theorem tr_eq_zero {n : ℕ} {A : T.M} {f : T.M → Ω} (h : T.Tr n A f = 0) : f = 0 := by
  funext Y
  have := congrFun h (Y - A)
  simp only [ThetaVarietyData.Tr, sub_add_cancel, Pi.zero_apply, div_eq_zero_iff] at this
  rcases this with h1 | h1
  · exact h1
  · exact absurd h1 (chix_ne_zero₂ _ _)

theorem eig_ne {n : ℕ} {A : T.M} {f : T.M → Ω} {a : Ω} (hf : f ≠ 0) (h : T.Tr n A f = a • f) :
    a ≠ 0 := by
  rintro rfl
  rw [zero_smul] at h
  exact hf (tr_eq_zero h)

theorem galoisFixed_nsmul₂ (L : IntermediateField K Ω) {X : T.M} (hX : T.IsFixedOverSubfield L X) (n : ℕ) : T.IsFixedOverSubfield L (n • X) := by
  intro σ hσ
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, smul_add, ih, hX σ hσ]

theorem galoisFixed_sub (L : IntermediateField K Ω) {X Y : T.M} (hX : T.IsFixedOverSubfield L X) (hY : T.IsFixedOverSubfield L Y) :
    T.IsFixedOverSubfield L (X - Y) := by
  intro σ hσ
  rw [smul_sub, hX σ hσ, hY σ hσ]

theorem galoisFixed_add₂ (L : IntermediateField K Ω) {X Y : T.M} (hX : T.IsFixedOverSubfield L X) (hY : T.IsFixedOverSubfield L Y) :
    T.IsFixedOverSubfield L (X + Y) := by
  intro σ hσ
  rw [smul_add, hX σ hσ, hY σ hσ]

theorem not_dvd_pow {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (j : ℕ) : ¬ p ∣ l ^ j := by
  intro h
  exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h)).symm

theorem two_le_pow {l : ℕ} (hl : l.Prime) {m : ℕ} (hm : 1 ≤ m) : 2 ≤ l ^ (2 * m) :=
  le_trans hl.two_le (Nat.le_self_pow (by omega) l)

end PadicSections.G.Lemmas₅
