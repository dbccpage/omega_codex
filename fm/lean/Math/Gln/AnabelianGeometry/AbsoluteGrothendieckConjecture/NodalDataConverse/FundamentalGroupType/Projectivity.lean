import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.FundamentalGroupType.CupProductNondegenerate

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)]
  {F : Type} [Group F] [TopologicalSpace F] {y : ∀ v : Fin (S.r + 1), S.Fa v → D v}
  {α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v} {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}

theorem projective_of_isProPFundamentalGroup (hF : Flow_Cut) (hS : S.IsStableConnectedWithLeg) (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t) : PuncturedLineInertia.Proj p F := by
  intro P Q _ _ q ⟨_, hp, hs, hc, _⟩ κ hκ
  have := Finite.of_surjective q hs
  let _ : CommGroup q.ker := { (inferInstance : Group q.ker) with
    mul_comm := fun x z => Subtype.ext (Subgroup.mem_center_iff.1 (hc z.2) x) }
  choose u hu using hs
  have r1 : ∀ v, (rel (fun j => u (κ (i v (α v j)))) (fun j => u (κ (i v (β v j))))
      fun j => u (κ (flagGroupGenerator y i (S.ev v j).1)))⁻¹ ∈ q.ker := fun v => inv_mem (by
    rw [MonoidHom.mem_ker, monoidHom_map_surfaceRelation]
    simp only [hu]
    exact vertex_relation_map_eq_one hV κ v)
  have r2 : ∀ e, (u (κ (t e)) * u (κ (flagGroupGenerator y i (Sum.inl (e, false)))) * (u (κ (t e)))⁻¹ *
      u (κ (flagGroupGenerator y i (Sum.inl (e, true)))))⁻¹ ∈ q.ker := fun e => inv_mem (by
    simp only [MonoidHom.mem_ker, map_mul, map_inv, hu]
    exact edge_relation_map_eq_one hU κ e)
  obtain ⟨ψ, a1, a2, -⟩ := exists_hom_of_central_corrections (A := Additive q.ker) hF hS hV hU hp (hp.of_surjective q fun z => ⟨_, hu z⟩) q
    (fun x => (x.toMul : P)) (fun _ _ => rfl) (fun x g => Subgroup.mem_center_iff.1 (hc x.toMul.2) g)
    (fun x => x.toMul.2) κ hκ _ _ (fun c => u (κ (flagGroupGenerator y i c))) (fun e => u (κ (t e)))
    (fun v => Additive.ofMul ⟨_, r1 v⟩) (fun e => Additive.ofMul ⟨_, r2 e⟩)
    (Pi.single ⟨0, hS.1⟩ (∑ v, Additive.ofMul (⟨_, r1 v⟩ : q.ker) - ∑ e, Additive.ofMul (⟨_, r2 e⟩ : q.ker)))
    (fun _ _ => hu _) (fun _ _ => hu _) (fun _ => hu _) (fun _ => hu _) (fun v => mul_inv_cancel _)
    (fun e => mul_inv_cancel _) (by rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _), add_sub_cancel])
  exact ⟨ψ, a1, a2⟩

theorem leg_character_values_of_isProPFundamentalGroup (hF : Flow_Cut) (hS : S.IsStableConnectedWithLeg) (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t) :
    CurveSurfaceGroup.Vals p fun j : Fin n => i _ (y _ (S.fl j)) := by
  intro e a
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  constructor
  · rintro ⟨l, hl, ha⟩
    obtain ⟨κ, -, h⟩ := exists_monoidHom_of_character_zmod hl
    have := sum_vertices_flags_eq_edges_add_legs (S := S) fun c => (κ (flagGroupGenerator y i c)).toAdd
    simp only [sum_character_flagGroupGenerator_eq_zero hV κ, toAdd_edge_flags_add_eq_zero hU κ, Finset.sum_const_zero, zero_add] at this
    rw [this]
    exact Finset.sum_congr rfl fun j _ => ((h _).trans (ha j)).symm
  · intro ha
    have hp : IsPGroup p (Multiplicative (ZMod (p ^ e))) := IsPGroup.of_card (n := e) (Nat.card_zmod _)
    obtain ⟨ψ, a1, -, a3⟩ := exists_hom_of_central_corrections hF hS hV hU hp hp 1 Multiplicative.ofAdd (fun _ _ => rfl)
      (fun _ _ => mul_comm _ _) (fun _ => rfl) 1 (IsLocallyConstant.const 1) 1 1 1 1 0 0 a
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun v => by simp [surfaceRelation_comm_eq_prod])
      (fun e => by simp) (by simp [ha])
    refine ⟨fun f => (ψ f).toAdd, ⟨(a1.comp Multiplicative.toAdd).comp_continuous continuous_subtype_val,
      fun u _ v _ => by simp only [map_mul, toAdd_mul]⟩, fun j => ?_⟩
    obtain ⟨q, hq⟩ := a3 j
    rw [mul_inv_cancel_comm] at hq
    exact (congrArg Multiplicative.toAdd hq).trans (by simp)

end
end AbsoluteGrothendieck.NodalDataConverse
