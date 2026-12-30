import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.FundamentalGroupType.HeisenbergGroupMaps

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂

theorem sum_sum_mul_single_single {m : ℕ} {g : Fin m → ℕ} (f : ∀ v, Fin (g v) → ZMod p) (v0 : Fin m) (j0 : Fin (g v0)) :
    ∑ v, ∑ j, f v j * (Pi.single v0 (Pi.single j0 1) : ∀ v, Fin (g v) → ZMod p) v j = f v0 j0 := by
  rw [Finset.sum_eq_single v0 (fun v _ hv => by simp [Pi.single_eq_of_ne hv]) (by simp)]
  simp [Pi.single_apply]

variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)]
  {F : Type} [Group F] [TopologicalSpace F] {y : ∀ v : Fin (S.r + 1), S.Fa v → D v}
  {α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v} {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}

theorem exists_potential_of_orthogonal_cycles (hF : Flow_Cut) (hS : S.IsStableConnectedWithLeg) {A : Type} [CommRing A] (w : Fin k → A)
    (h : ∀ z : GraphFlag k n → A, (∀ v, ∑ j, z (S.ev v j).1 = 0) →
      (∀ e, z (Sum.inl (e, false)) + z (Sum.inl (e, true)) = 0) → (∀ j, z (Sum.inr j) = 0) →
      ∑ e, w e * z (Sum.inl (e, false)) = 0) :
    ∃ f : Fin (S.r + 1) → A, f 0 = 0 ∧ ∀ e, w e = f (S.vt e) - f (S.vo e) := by
  choose lam l1 l2 l3 using fun v : Fin (S.r + 1) => hF k n S A (Pi.single 0 1 - Pi.single v 1) 0 0 hS
    (by simp [Finset.sum_sub_distrib])
  refine ⟨fun v => ∑ e, w e * lam v (Sum.inl (e, false)), h _ (fun v => by rw [l1, sub_self]; rfl) (l2 0) (l3 0),
    fun e0 => ?_⟩
  have := h (lam (S.vo e0) - lam (S.vt e0) + (Pi.single (Sum.inl (e0, false)) 1 - Pi.single (Sum.inl (e0, true)) 1))
    (fun v => by
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, l1, sum_flags_single_eq_single_vertex]
      ring)
    (fun e => by
      have e1 := l2 (S.vo e0) e
      have e2 := l2 (S.vt e0) e
      simp only [Pi.zero_apply] at e1 e2
      by_cases he : e = e0
      · subst he
        simp
        linear_combination e1 - e2
      · simp [he]
        linear_combination e1 - e2)
    (fun j => by simp [l3])
  simp [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply] at this
  linear_combination this

theorem character_eq_one_of_cupForm_vanishing (hF : Flow_Cut) (hS : S.IsStableConnectedWithLeg) (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t)
    (κ : F →* Multiplicative (ZMod p)) (hκ : IsLocallyConstant κ) (h0 : ∀ j, κ (flagGroupGenerator y i (Sum.inr j)) = 1)
    (h : ∀ (a b : ∀ v : Fin (S.r + 1), Fin (S.gv v) → ZMod p) (z : GraphFlag k n → ZMod p) (s : Fin k → ZMod p),
      (∀ v, ∑ j, z (S.ev v j).1 = 0) → (∀ e, z (Sum.inl (e, false)) + z (Sum.inl (e, true)) = 0) →
      (∀ j, z (Sum.inr j) = 0) → (∀ c c', (κ (flagGroupGenerator y i c)).toAdd * z c' = 0) →
      ∑ e, ((κ (t e)).toAdd * z (Sum.inl (e, false)) - (κ (flagGroupGenerator y i (Sum.inl (e, false)))).toAdd * s e) -
        ∑ v, ∑ j, ((κ (i v (α v j))).toAdd * b v j - (κ (i v (β v j))).toAdd * a v j) = 0) : κ = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 : ∀ v j, κ (i v (α v j)) = 1 := fun v j => by
    have := h 0 (Pi.single v (Pi.single j 1)) 0 0 (by simp) (by simp) (by simp) (by simp)
    simpa [sum_sum_mul_single_single] using this
  have h2 : ∀ v j, κ (i v (β v j)) = 1 := fun v j => by
    have := h (Pi.single v (Pi.single j 1)) 0 0 0 (by simp) (by simp) (by simp) (by simp)
    simpa [sum_sum_mul_single_single] using this
  have h3 : ∀ e, κ (flagGroupGenerator y i (Sum.inl (e, false))) = 1 := fun e => by
    have := h 0 0 0 (Pi.single e 1) (by simp) (by simp) (by simp) (by simp)
    simpa [Pi.single_apply] using this
  have h4 : ∀ c, κ (flagGroupGenerator y i c) = 1 := by
    rintro (⟨e, _ | _⟩ | j)
    · exact h3 e
    · simpa [h3] using toAdd_edge_flags_add_eq_zero hU κ e
    · exact h0 j
  obtain ⟨f, f0, f1⟩ := exists_potential_of_orthogonal_cycles hF hS (fun e => (κ (t e)).toAdd) fun z z1 z2 z3 => by
    simpa using h 0 0 z 0 z1 z2 z3 (by simp [h4])
  exact (hom_eq_and_conjugator_eq_one_of_generators hV hU (grp_zmod_pgroup p) κ 1 (fun v => Multiplicative.ofAdd (f v)) hκ (IsLocallyConstant.const 1)
    (by simp only [f0, ofAdd_zero]) (by simp [h1]) (by simp [h2]) (by simp [h4]) fun e => by
      rw [MonoidHom.one_apply, mul_one, ← ofAdd_neg, ← ofAdd_add, ← sub_eq_add_neg, ← f1]; rfl).1

end
end AbsoluteGrothendieck.NodalDataConverse
