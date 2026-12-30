import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Edges
open Matrix MvPolynomial

variable {k V : Type} [Field k] {r δ : ℕ}

abbrev Edge (centre : V → V) := {v // centre v ≠ v}

variable (k r) in
def generic (v : V) : Mat r (MvPolynomial (V × Fin r × Fin r) k) := of fun x y => X (v, x, y)

variable {centre : V → V}

variable (k) in
def edgePolynomial (e : Fin δ → Edge centre) (s : Fin δ → Fin r × Fin r) :
    MvPolynomial (V × Fin r × Fin r) k :=
  ∏ a, (generic k r (e a).val * (generic k r (centre (e a))).adjugate) (s a).1 (s a).2

lemma aeval_edgePolynomial {A : Type} [CommRing A] [Algebra k A] (Y : V → Mat r A)
    (e : Fin δ → Edge centre) (s : Fin δ → Fin r × Fin r) :
    aeval (fun w => Y w.1 w.2.1 w.2.2) (edgePolynomial k e s) =
      ∏ a, (Y (e a) * (Y (centre (e a))).adjugate) (s a).1 (s a).2 := by
  have h (v) : (aeval fun w => Y w.1 w.2.1 w.2.2).mapMatrix (generic k r v) = Y v := by
    ext; simp [generic]
  rw [edgePolynomial, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← h (e a), ← h (centre _), ← AlgHom.map_adjugate, ← map_mul]
  rfl

lemma isWeightedHomogeneous_adjugate (w : V → ℕ) (v : V) (x y : Fin r) :
    IsWeightedHomogeneous (fun u => w u.1) ((generic k r v).adjugate x y) ((r - 1) * w v) := by
  obtain _ | r := r
  · exact x.elim0
  rw [adjugate_fin_succ_eq_det_submatrix, ← C_1, ← C_neg, ← C_pow, det_apply']
  refine .C_mul (.sum _ _ _ fun σ _ => ?_) _
  rw [← map_intCast (C : k →+* MvPolynomial (V × Fin (r + 1) × Fin (r + 1)) k),
    show (r + 1 - 1) * w v = ∑ _ : Fin r, w v by simp]
  exact .C_mul (.prod _ _ _ fun a _ => isWeightedHomogeneous_X k _ (v, _, _)) _

theorem exists_isWeightedHomogeneous (hr : 0 < r) (e : Fin δ → Edge centre) (w : V → ℕ)
    (hw : ∀ v, w v ≤ 1) : ∃ D ≤ δ * r, ∀ s : Fin δ → Fin r × Fin r,
      IsWeightedHomogeneous (fun u => w u.1) (edgePolynomial k e s) D := by
  refine ⟨∑ a, (w (e a) + (r - 1) * w (centre (e a))), ?_, fun s => .prod _ _ _ fun a _ => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ r fun a _ => ?_).trans (by simp)
    have := hw (e a)
    have := Nat.mul_le_mul_left (r - 1) (hw (centre (e a)))
    omega
  · rw [Matrix.mul_apply]
    exact .sum _ _ _ fun z _ => .mul (isWeightedHomogeneous_X k _ ((e a).val, _, _))
      (isWeightedHomogeneous_adjugate w _ _ _)

variable (k) in
theorem exists_linearIndependent [Finite V] (hr : 0 < r) (hc : ∀ v, centre (centre v) = centre v)
    {D : ℕ} (hD : Nat.card (Edge centre) * (r ^ 2 - 1) = D) (N : ℕ) :
    ∃ (e : Fin (D * N) → Edge centre) (s : (Fin D → Fin (N + 1)) → Fin (D * N) → Fin r × Fin r),
      LinearIndependent k fun μ => edgePolynomial k e (s μ) := by
  classical
  obtain ⟨o⟩ : Nonempty (Fin r × Fin r) := ⟨⟨0, hr⟩, ⟨0, hr⟩⟩
  obtain ⟨u⟩ : Nonempty (Fin D ≃ Edge centre × {x // x ≠ o}) := Finite.card_eq.1 <| by
    rw [Nat.card_fin, Nat.card_prod, ← hD]
    simp [sq]
  obtain ⟨π⟩ : Nonempty (Fin (D * N) ≃ Fin D × Fin N) := ⟨finProdFinEquiv.symm⟩
  let Y (v : V) : Mat r (MvPolynomial (Fin D) k) := if hv : centre v = v then 1 else
    of fun x y => if h : (x, y) = o then 1 else X (u.symm (⟨v, hv⟩, ⟨(x, y), h⟩))
  refine ⟨fun a => (u (π a).1).1, fun μ a => if (π a).2.val < μ (π a).1 then (u (π a).1).2.val else o,
    .of_comp (aeval fun w => Y w.1 w.2.1 w.2.2).toLinearMap ?_⟩
  have hi : LinearIndependent k fun μ : Fin D → Fin (N + 1) =>
      monomial (Finsupp.equivFunOnFinite.symm fun b => (μ b).val) (1 : k) :=
    (basisMonomials (Fin D) k).linearIndependent.comp _
      (Finsupp.equivFunOnFinite.symm.injective.comp Fin.val_injective.comp_left)
  convert hi using 1
  funext μ
  rw [Function.comp_apply, AlgHom.toLinearMap_apply, aeval_edgePolynomial, ← π.symm.prod_comp,
    Fintype.prod_prod_type, monomial_eq, C_1, one_mul, Finsupp.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  trans ∏ a : Fin N, if a.val < μ b then X b else 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    by_cases h : a.val < μ b <;> simp [Y, hc, h, (u b).1.2, (u b).2.2]
  · simp [← Finset.prod_filter, Fin.card_filter_val_lt, Fin.is_le]

end MainClauses.AnabelianReciprocity.ProP.Count.Edges
