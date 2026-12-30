import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CharacteristicLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayer.HomologyTriviality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Part01

noncomputable section
namespace ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem OG_of_T2_R4_VG (t2 : ProPGrothendieck.IR.T2) (r4 : ProPGrothendieck.IR.R4) (vg : ProPGrothendieck.IR.CofinalIrreducibilityCriterion) : ProPGrothendieck.IR.OneLayerGivesAllLayers := by
  intro p _ Y E _ _ _ _ κ cκ inn
  refine ⟨fun gl => ?_, fun c nc u cc hu hc ⟨O, cr, ph, ψ, cψ, ψ1, ir⟩ => ?_⟩
  · obtain ⟨V, o, ph⟩ := exists_isOpen_frattini Y.sf
    obtain ⟨O, le, cr, ir⟩ := exists_irreducible_layer_le gl V o
    exact ⟨O, cr, fun f c => le.trans (ph f c), ir⟩
  let D : Subgroup E :=
    { carrier := {e | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (κ e y) = l y}
      one_mem' := fun l _ y => by simp
      mul_mem' := fun a b l o y => by rw [map_mul, MulAut.mul_apply, a l o, b l o]
      inv_mem' := fun {e} a l o y => by rw [← a l o, map_inv, MulAut.apply_inv_self] }
  have cD : IsClosed (D : Set E) := by
    change IsClosed {e | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (κ e y) = l y}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun o => isClosed_iInter fun y => isClosed_eq (o.comp (cκ.comp (Continuous.prodMk_left y))) continuous_const
  have : CompactSpace D := isCompact_iff_compactSpace.1 cD.isCompact
  have mD : ∀ k, k ∈ D.map κ ↔ k ∈ κ.range ∧ ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y := fun k =>
    ⟨by rintro ⟨e, o, rfl⟩; exact ⟨⟨e, rfl⟩, o⟩, by rintro ⟨⟨e, rfl⟩, o⟩; exact ⟨e, o, rfl⟩⟩
  have n1 : MulAut.conj.range ≤ D.map κ := fun k m => (mD k).2 ⟨inn m, by
    obtain ⟨q, rfl⟩ := m
    intro l _ y
    simp [mul_comm (l q)]⟩
  have n2 : ∀ k ∈ D.map κ, Continuous k ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Y.a) (k ∘ Y.b) l m = om p Y.a Y.b l m := by
    rintro _ ⟨e, o, rfl⟩
    exact ⟨cκ.comp (Continuous.prodMk_right e), fun l m s t => by simp only [om, Function.comp_apply, o l s, o m t]⟩
  have ir' : ActsIrreduciblyOnLayer p (cs (D.map κ)) O := ⟨ψ, cψ, ψ1, fun W a b d => ir W a b fun k ⟨⟨_, ⟨s, m, rfl⟩, e⟩, f⟩ => d k ⟨⟨_, ⟨s, (mD s).2 ⟨m, fun l o y => by
    have := O.quotient_finite_of_isOpen cr.1
    obtain ⟨r, r0, -, t⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite y
    have := congrArg Multiplicative.toAdd (f (l.comp O.subtype) (o.comp continuous_subtype_val) ⟨_, t⟩)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply, e, Subgroup.subtype_apply, map_pow s, map_pow l, map_pow l, toAdd_pow, toAdd_pow] at this
    exact Multiplicative.toAdd.injective (nsmul_right_injective r0.ne' this)⟩, rfl⟩, e⟩, f⟩⟩
  have ac : ∀ {T}, ForallCompactLayerPair T → ∃ M h x χ, T p Y.Q (D.map κ) M O O h x χ := fun H => by
    obtain ⟨h, x, χ, v⟩ := universalStatement_holds p Y.Q Y.g Y.a Y.b _ Y.odd (fun N o _ => Y.pro ⟨N, o⟩) Y.sf n1 n2 O cr.1
    obtain ⟨M, hM⟩ := exists_subgroup_fixing_additive_homs (p := p) (D.map κ) O
    exact ⟨M, h, x, χ, H p Y.Q Y.g Y.a Y.b _ Y.odd (fun N o _ => Y.pro ⟨N, o⟩) Y.sf n1 n2 D (κ.comp (Subgroup.subtype _)) M O O h x χ
      (cκ.comp (continuous_subtype_val.prodMap continuous_id)) (by rw [MonoidHom.range_comp, Subgroup.range_subtype]) cr cr le_rfl v hM ir'⟩
  obtain ⟨_, _, _, _, t⟩ := ac t2
  obtain ⟨_, _, _, _, v⟩ := ac r4
  obtain ⟨_, _, _, _, w⟩ := ac vg
  refine i1_mono (Set.image_mono (Subgroup.map_le_range κ D)) (w (by_contra fun r => ?_) (.inl ph))
  have ci : Continuous c.symm := (cc.homeoOfEquivCompactToT2 (f := c.toEquiv)).continuous_symm
  obtain ⟨n, n0, hn⟩ := v (t ph) r c (fun k => by
    rw [SetLike.mem_coe, SetLike.mem_coe, mD, mD]
    exact and_congr (nc k) ⟨fun a l o y => (a (l.comp c) (o.comp cc) _).trans (by simp), fun a l o y => by simpa using a (l.comp c.symm) (o.comp ci) (c y)⟩) cc
  have cn : ∀ n : ℕ, Continuous ⇑(c ^ n) := fun n => by
    induction n with
    | zero => exact continuous_id
    | succ n ih => rw [pow_succ]; exact ih.comp cc
  obtain ⟨l, m, cl, cm, o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  have pw : ∀ n : ℕ, om p (⇑(c ^ n) ∘ Y.a) (⇑(c ^ n) ∘ Y.b) l m = (u ^ n : ℤ_[p]ˣ) := fun n => by
    induction n with
    | zero => simpa using o
    | succ n ih =>
      rw [pow_succ' u, Units.val_mul, ← ih, pow_succ]
      exact hc (l.comp (c ^ n : MulAut Y.Q)) (m.comp (c ^ n : MulAut Y.Q)) (cl.comp (cn n)) (cm.comp (cn n))
  have := pw n
  simp only [om, Function.comp_apply, trivial_on_homology_of_trivial_on_layer cr (cn n) hn l cl, trivial_on_homology_of_trivial_on_layer cr (cn n) hn m cm] at this o
  exact hu (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero n0, Units.ext (this.symm.trans o)⟩)
end ProPGrothendieck.IR
