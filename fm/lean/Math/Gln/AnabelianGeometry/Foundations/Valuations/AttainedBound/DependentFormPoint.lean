import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

namespace PadicSections
namespace G

open MvPolynomial

theorem exists_residue_eval_snoc_one_ne_zero {k : Type} [Field k] [IsAlgClosed k] (O : ValuationSubring k) {s d : ℕ}
    (P₀ : MvPolynomial (Fin (s + 1)) O) (hh : P₀.IsHomogeneous d)
    (hne : map (IsLocalRing.residue O) P₀ ≠ 0) :
    ∃ c : Fin s → O, IsLocalRing.residue O (eval (Fin.snoc c 1) P₀) ≠ 0 := by
  have : IsAlgClosed (IsLocalRing.ResidueField O) := GrdNineADropBasic_res_algClosed O
  set F := map (IsLocalRing.residue O) P₀ with hFdef
  have hF : F.IsHomogeneous d := hh.map _
  have hG : (F * X (Fin.last s)).IsHomogeneous (d + 1) := hF.mul (isHomogeneous_X _ _)
  obtain ⟨x, hx⟩ : ∃ x, eval x (F * X (Fin.last s)) ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact mul_ne_zero hne (X_ne_zero _) (hG.eq_zero_of_forall_eval_eq_zero hc)
  rw [map_mul, eval_X] at hx
  have hxl : x (Fin.last s) ≠ 0 := right_ne_zero_of_mul hx
  have hxF : eval x F ≠ 0 := left_ne_zero_of_mul hx
  set y := (x (Fin.last s))⁻¹ • x with hy
  have hyF : eval y F ≠ 0 := by
    rw [hy, GrdNineADropBasic_eval_smul F d hF]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hxl)) hxF
  choose c hc using fun i : Fin s => IsLocalRing.residue_surjective (R := O) (y i.castSucc)
  refine ⟨c, ?_⟩
  rw [map_eval]
  have hfun : (IsLocalRing.residue O) ∘ Fin.snoc c 1 = y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hy, inv_mul_cancel₀ hxl]
    · simp [hc j]
  rw [hfun]
  exact hyF

theorem GrdNineADropPt_mem {k : Type} [Field k] (O : ValuationSubring k) {s d : ℕ}
    (P₀ : MvPolynomial (Fin (s + 1)) O) (hh : P₀.IsHomogeneous d) (c : Fin s → O)
    (hc : IsLocalRing.residue O (eval (Fin.snoc c 1) P₀) ≠ 0) (q : Fin (s + 1) → k)
    (hq : eval q (map O.subtype P₀) = 0)
    (hq' : ∀ i : Fin s, q i.castSucc - c i * q (Fin.last s) ∈ O) : q (Fin.last s) ∈ O := by
  by_contra hn
  have hq0 : q (Fin.last s) ≠ 0 := fun h => hn (h ▸ O.zero_mem)
  have hu : (q (Fin.last s))⁻¹ ∈ O := (O.mem_or_inv_mem _).resolve_left hn
  set u : O := ⟨_, hu⟩ with hudef
  have h1 : (u : k) * q (Fin.last s) = 1 := inv_mul_cancel₀ hq0
  have hunit : IsLocalRing.residue O u = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro h
    obtain ⟨w, hw⟩ := h.exists_right_inv
    have hw' : (u : k) * (w : k) = 1 := by simpa using congrArg Subtype.val hw
    have : (w : k) = q (Fin.last s) := by
      rw [eq_inv_of_mul_eq_one_right hw']; exact inv_inv _
    exact hn (this ▸ w.2)
  set w : Fin (s + 1) → O := Fin.snoc (fun i => c i + u * ⟨_, hq' i⟩) 1 with hwdef
  have hwq : (fun i => (w i : k)) = (u : k) • q := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hwdef, h1]
    · simp only [hwdef, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (-(c j : k)) * h1
  have hsm := GrdNineADropBasic_eval_smul (map O.subtype P₀) d (hh.map _) (u : k) q
  rw [hq, mul_zero, ← hwq] at hsm
  have hev : eval w P₀ = 0 := by
    apply Subtype.val_injective
    show O.subtype (eval w P₀) = 0
    rw [map_eval]
    exact hsm
  apply hc
  have e1 := map_eval (IsLocalRing.residue O) (Fin.snoc c 1) P₀
  have e2 := map_eval (IsLocalRing.residue O) w P₀
  have hfun : (IsLocalRing.residue O) ∘ w = (IsLocalRing.residue O) ∘ Fin.snoc c 1 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hwdef]
    · simp [hwdef, hunit]
  rw [e1, ← hfun, ← e2, hev, map_zero]

theorem GrdNineADropPt_zero {k : Type} [Field k] (O : ValuationSubring k) {s d : ℕ}
    (P₀ : MvPolynomial (Fin (s + 1)) O) (hh : P₀.IsHomogeneous d) (c : Fin s → O)
    (hc : IsLocalRing.residue O (eval (Fin.snoc c 1) P₀) ≠ 0) (q : Fin (s + 1) → k)
    (hq : eval q (map O.subtype P₀) = 0)
    (hq' : ∀ i : Fin s, q i.castSucc - c i * q (Fin.last s) = 0) : q (Fin.last s) = 0 := by
  by_contra hq0
  set u := (q (Fin.last s))⁻¹ with hudef
  have h1 : u * q (Fin.last s) = 1 := inv_mul_cancel₀ hq0
  have hwq : (fun i => ((Fin.snoc c 1 : Fin (s + 1) → O) i : k)) = u • q := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [h1]
    · simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(c j : k)) * h1 - u * hq' j
  have hsm := GrdNineADropBasic_eval_smul (map O.subtype P₀) d (hh.map _) u q
  rw [hq, mul_zero, ← hwq] at hsm
  have hev : eval (Fin.snoc c 1) P₀ = 0 := by
    apply Subtype.val_injective
    show O.subtype (eval (Fin.snoc c 1) P₀) = 0
    rw [map_eval]
    exact hsm
  exact hc (by rw [hev, map_zero])

end G
end PadicSections
