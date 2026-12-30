import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape)
noncomputable section
variable {k : ℕ} (S : NodalGraphShape k 0)

def leggedFlagVertex : GraphFlag k (S.r + 1) → Fin (S.r + 1)
  | Sum.inl a => S.vx (Sum.inl a)
  | Sum.inr v => v

def leggedFlagsEquivOption (v : Fin (S.r + 1)) : Option (S.Fa v) ≃ {b : GraphFlag k (S.r + 1) // leggedFlagVertex S b = v} where
  toFun
    | none => ⟨Sum.inr v, rfl⟩
    | some ⟨Sum.inl a, h⟩ => ⟨Sum.inl a, h⟩
    | some ⟨Sum.inr j, _⟩ => j.elim0
  invFun
    | ⟨Sum.inl a, h⟩ => some ⟨Sum.inl a, h⟩
    | ⟨Sum.inr _, _⟩ => none
  left_inv := by
    rintro (_ | ⟨a | j, h⟩)
    · rfl
    · rfl
    · exact j.elim0
  right_inv := by
    rintro ⟨a | j, h⟩
    · rfl
    · exact Subtype.ext (congrArg Sum.inr (show v = j from h.symm))

abbrev graphWithLegs : NodalGraphShape k (S.r + 1) :=
  ⟨S.r, leggedFlagVertex S, S.gv, fun v => S.nv v + 1,
    fun v => finSuccEquivLast.trans ((Equiv.optionCongr (S.ev v)).trans (leggedFlagsEquivOption S v))⟩

theorem graphWithLegs_ok (h : IsStableConnectedLegless S) : (graphWithLegs S).IsStableConnectedWithLeg :=
  ⟨Nat.le_add_left _ _, fun v => (h.2.1 v).trans (Nat.le_succ _), h.2.2⟩

theorem graphWithLegs_leg_eq_last (v : Fin (S.r + 1)) : ((graphWithLegs S).ev v).symm ⟨Sum.inr v, rfl⟩ = Fin.last (S.nv v) := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.trans_apply, finSuccEquivLast_last]
  rfl

theorem graphWithLegs_ev_symm_inl (v : Fin (S.r + 1)) (a : Fin k × Bool) (h : S.vx (Sum.inl a) = v) :
    ((graphWithLegs S).ev v).symm ⟨Sum.inl a, h⟩ = ((S.ev v).symm ⟨Sum.inl a, h⟩).castSucc := by
  rw [Equiv.symm_apply_eq]
  simp only [Equiv.trans_apply, finSuccEquivLast_castSucc, Equiv.optionCongr_apply, Option.map_some,
    Equiv.apply_symm_apply]
  rfl

theorem two_le_genus_of_stable_legless (h : IsStableConnectedLegless S) {g : ℕ} (hg : (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r) : 2 ≤ g := by
  have h1 : ∑ v : Fin (S.r + 1), S.nv v = k * 2 := by
    have := Fintype.card_congr ((Equiv.sigmaCongrRight S.ev).trans (Equiv.sigmaFiberEquiv S.vx))
    simpa using this
  have h2 : ∑ _v : Fin (S.r + 1), 3 ≤ ∑ v : Fin (S.r + 1), (2 * S.gv v + S.nv v) :=
    Finset.sum_le_sum fun v _ => h.2.1 v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
