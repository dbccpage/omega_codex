import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.FundamentalGroupType.CentralCorrections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂

theorem heisenberg_prod_ofFn_of_mul_eq_zero : ∀ {m : ℕ} (f : Fin m → grp_Heis p), (∀ j j', (f j).a * (f j').b = 0) →
    (List.ofFn f).prod = ⟨∑ j, (f j).a, ∑ j, (f j).b, ∑ j, (f j).c⟩ := by
  intro m
  induction m with
  | zero => intro f _; simp [grp_heis_one]
  | succ m ih =>
    intro f h
    rw [List.ofFn_succ, List.prod_cons, ih _ fun j j' => h _ _, grp_heis_mul]
    simp only [Fin.sum_univ_succ, Finset.mul_sum, h, Finset.sum_const_zero, add_zero]

theorem heisenberg_commutator_eq₂ (x z : grp_Heis p) : x * z * x⁻¹ * z⁻¹ = ⟨0, 0, x.a * z.b - z.a * x.b⟩ := by
  simp only [grp_heis_mul, grp_heis_inv]
  ext <;> simp only <;> ring

theorem heisenberg_surfaceRelation_eq {g m : ℕ} (a b : Fin g → grp_Heis p) (ξ : Fin m → grp_Heis p) (h : ∀ j j', (ξ j).a * (ξ j').b = 0) :
    rel a b ξ = ⟨∑ j, (ξ j).a, ∑ j, (ξ j).b, ∑ j, ((a j).a * (b j).b - (b j).a * (a j).b) + ∑ j, (ξ j).c⟩ := by
  unfold rel
  simp only [heisenberg_commutator_eq₂]
  rw [heisenberg_prod_ofFn_of_mul_eq_zero ξ h, heisenberg_prod_ofFn_of_mul_eq_zero _ fun _ _ => by simp, grp_heis_mul]
  simp

def heisenbergFirstCoord₂ : grp_Heis p →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd x.a) fun _ _ => rfl

variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)]
  {F : Type} [Group F] [TopologicalSpace F] {y : ∀ v : Fin (S.r + 1), S.Fa v → D v}
  {α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v} {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}

theorem exists_heisenberg_hom_lifting_character (hF : Flow_Cut) (hS : S.IsStableConnectedWithLeg) (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t)
    (κ : F →* Multiplicative (ZMod p)) (hκ : IsLocallyConstant κ) (h0 : ∀ j, κ (flagGroupGenerator y i (Sum.inr j)) = 1)
    (a b : ∀ v : Fin (S.r + 1), Fin (S.gv v) → ZMod p) (z : GraphFlag k n → ZMod p) (s : Fin k → ZMod p)
    (z1 : ∀ v, ∑ j, z (S.ev v j).1 = 0) (z2 : ∀ e, z (Sum.inl (e, false)) + z (Sum.inl (e, true)) = 0)
    (z3 : ∀ j, z (Sum.inr j) = 0) (z4 : ∀ c c', (κ (flagGroupGenerator y i c)).toAdd * z c' = 0) (c0 : Fin n) :
    ∃ ψ : F →* grp_Heis p, IsLocallyConstant ψ ∧ (∀ f, (ψ f).a = (κ f).toAdd) ∧
      ∀ j, ψ (flagGroupGenerator y i (Sum.inr j)) = ⟨0, 0, (Pi.single c0
        (∑ e, ((κ (t e)).toAdd * z (Sum.inl (e, false)) - (κ (flagGroupGenerator y i (Sum.inl (e, false)))).toAdd * s e) -
          ∑ v, ∑ j, ((κ (i v (α v j))).toAdd * b v j - (κ (i v (β v j))).toAdd * a v j)) : Fin n → ZMod p) j⟩ := by
  have := grp_heis_finite p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ψ, a1, a2, a3⟩ := exists_hom_of_central_corrections hF hS hV hU (grp_heis_pgroup p) (grp_zmod_pgroup p) heisenbergFirstCoord₂
    (fun x : ZMod p => (⟨0, 0, x⟩ : grp_Heis p)) (fun x z => by simp [grp_heis_mul])
    (fun x g => by simp [grp_heis_mul, add_comm]) (fun _ => rfl) κ hκ
    (fun v j => ⟨(κ (i v (α v j))).toAdd, a v j, 0⟩) (fun v j => ⟨(κ (i v (β v j))).toAdd, b v j, 0⟩)
    (fun c => ⟨(κ (flagGroupGenerator y i c)).toAdd, z c, 0⟩) (fun e => ⟨(κ (t e)).toAdd, s e, 0⟩)
    (fun v => -∑ j, ((κ (i v (α v j))).toAdd * b v j - (κ (i v (β v j))).toAdd * a v j))
    (fun e => -((κ (t e)).toAdd * z (Sum.inl (e, false)) - (κ (flagGroupGenerator y i (Sum.inl (e, false)))).toAdd * s e))
    (Pi.single c0
        (∑ e, ((κ (t e)).toAdd * z (Sum.inl (e, false)) - (κ (flagGroupGenerator y i (Sum.inl (e, false)))).toAdd * s e) -
          ∑ v, ∑ j, ((κ (i v (α v j))).toAdd * b v j - (κ (i v (β v j))).toAdd * a v j)))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun v => by
      rw [heisenberg_surfaceRelation_eq _ _ _ fun _ _ => z4 _ _, grp_heis_mul, grp_heis_one]
      simp only [sum_character_flagGroupGenerator_eq_zero hV κ v, z1, Finset.sum_const_zero, add_zero, mul_zero, add_neg_cancel])
    (fun e => by
      have e1 := toAdd_edge_flags_add_eq_zero hU κ e
      have e2 := z2 e
      have e3 := z4 (Sum.inl (e, false)) (Sum.inl (e, true))
      simp only [grp_heis_mul, grp_heis_one, grp_heis_inv]
      ext <;> simp only
      · linear_combination e1
      · linear_combination e2
      · linear_combination e3)
    (by rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _), Finset.sum_neg_distrib, Finset.sum_neg_distrib]; ring)
  refine ⟨ψ, a1, fun f => congrArg Multiplicative.toAdd (a2 f), fun j => ?_⟩
  obtain ⟨q, hq⟩ := a3 j
  rw [hq, h0, z3]
  simp only [grp_heis_mul, grp_heis_inv, toAdd_one]
  ext <;> simp only <;> ring

end
end AbsoluteGrothendieck.NodalDataConverse
