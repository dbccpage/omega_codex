import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.SumOfCharacters
namespace ArtinSoluble.L.PatchedFamilies.Ord.Line
open LocalCorrespondence LocalCorrespondence.LF Matrix
variable {x : LF} {n : ℕ} {V U : WD x n} {Φ : x.W} {α : Multiset ℂ}

def Almost (V : WD x n) (Φ : x.W) (α : Multiset ℂ) : Prop := V.N = 0 ∧ ∃ (X : GL (Fin n) ℂ) (d : x.W → Fin n → ℂ) (S : Finset (Fin n)),
  (∀ u, V.ρ u * X.1 = X.1 * diagonal (d u)) ∧ (∀ j ∈ S, ∀ u, deg u = 0 → d u j = 1) ∧ (∀ i ∉ S, ∀ j ∉ S, i = j) ∧ α = S.val.map (d Φ)

theorem Almost.dual (h : Almost U Φ α) (du : V.IsDual U) : Almost V Φ (α.map (·⁻¹)) := by
  obtain ⟨N, X, d, S, e, unr, one, rfl⟩ := h
  obtain ⟨B, p, q⟩ := du
  obtain ⟨Y, hY⟩ := (isUnit_transpose _).2 (B.isUnit.mul X.isUnit)
  refine ⟨by simpa [N] using p, Y⁻¹, d⁻¹, S, fun u => ?_, by simpa using unr, one, by simp⟩
  have d0 i := ((isUnit_diagonal.1 ((X.isUnit_units_mul (diagonal (d u))).1 (e u ▸ ((Group.isUnit u).map U.ρ).mul X.isUnit))).apply i).ne_zero
  have : (V.ρ u)ᵀ * B.1 * (X.1 * diagonal (d u)) = B.1 * X.1 := by rw [← e, ← mul_assoc, q]
  rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, Units.mul_inv_eq_iff_eq_mul, ← transpose_inj, transpose_mul, transpose_mul, hY, transpose_transpose]
  conv_rhs => rw [← this]
  simp [mul_assoc, d0]

theorem Almost.det (h : Almost V Φ α) (ram : ¬ V.Unr) (t : ℂ) : LinearMap.det (1 - t • Z.Form.FC.frob V Φ) = (Z.ofRoots α).eval t := by
  obtain ⟨N, Y, d, S, e, unr, one, rfl⟩ := h
  rw [X.D10.Tm.det_diag N Y e (s := S) fun j => ⟨unr j, fun h => by_contra fun hj => ram ⟨N, iInf₂_eq_top.2 fun u hu => ?_⟩⟩]
  · simp [Z.ofRoots, Polynomial.eval_prod, mul_comm t]
  have : d u = fun _ => 1 := funext fun i => (em (i ∈ S)).elim (unr i · u hu) fun hi => one i hi j hj ▸ h u hu
  simp [Y.eq_mul_inv_iff_mul_eq.2 (e u), this]

theorem Almost.euler {π : Z.Form} {v V Φ} (par : π.IsPar (π.pl v) V) (h : Almost V Φ α) (x0 : π.x = 0) (ram : ¬ π.Unr v) (d : deg Φ = -1) :
    π.euler (π.pl v) = Z.ofRoots α := Polynomial.funext fun t => by
  rw [par.eval_euler d, h.det fun h => ram ⟨V, par, h⟩, x0]; simp

theorem deg_unif {K : DworkFamily.St.Fld} [NumberField K] {w : RamanujanSelberg.Pl K} {a} (A : IsArt a) {Φ} (h : RamanujanSelberg.Unif (lf w).v (a (lf w) Φ)) : deg Φ = -1 :=
  (neg_injective (C.Zeta.TateFactors.ord_artin_eq_neg_deg (x := WeilDeligneTheory.ptV K w) A Φ)).symm.trans (congrArg WithZero.log h)

end ArtinSoluble.L.PatchedFamilies.Ord.Line
