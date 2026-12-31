import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.IntegersInClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.Minimum

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open Multiplicative
theorem inf_of (kg : GeneralTorsionPointsSuffice) (jt : LowWeightStableSpaceIsDirections) (dt : LargeEigenvaluesLargeMultiplier) : MultiplierFiniteOnGeometricGroup := by
  intro p _ Y E _ _ _ W j κ ax cj hZ kj cκ
  obtain ⟨L, l1, l2, l3, n, n0, k⟩ := exists_cohomology_coordinates_det_sq Y
  have c1 : ∀ e, Continuous (κ e) := fun e => cκ.comp (Continuous.prodMk_right e)
  have li : Function.Injective L := Function.LeftInverse.injective (g := (· ∘ Sum.elim Y.a Y.b)) l1
  have l4 : ∀ e v, L (L v ∘ κ e ∘ Sum.elim Y.a Y.b) = L v ∘ κ e := fun e v => l3 _ (comp_mulAut_mem_Zc_one (l2 v) _ (c1 e))
  let ρ : (⊤ : Subgroup E) →* Module.End (PadicAlgCl p) (Fin Y.g ⊕ Fin Y.g → PadicAlgCl p) := ⟨⟨fun x => LinearMap.funLeft _ _ (κ x.1⁻¹ ∘ Sum.elim Y.a Y.b) ∘ₗ L,
    LinearMap.ext fun v => li ((l4 _ v).trans (funext fun y => by simp))⟩, fun x y => LinearMap.ext fun v => li ((l4 _ v).trans (Eq.symm ((l4 _ _).trans ((congrArg (· ∘ _) (l4 _ v)).trans (funext fun y => by simp)))))⟩
  have r : ∀ e v, L (ρ (⟨e, trivial⟩ : (⊤ : Subgroup E))⁻¹ v) = L v ∘ κ e := fun e v => (l4 _ v).trans (by simp)
  have sh : W.IsSheafRepresentation ρ := ⟨isOpen_univ, inferInstance, fun v => ⟨fun l => l.continuous_on_pi.comp ((continuous_pi fun i => (mem_continuousTwistedCocycles_iff₂.1 (l2 v)).1.comp
    (cκ.comp (continuous_subtype_val.inv.prodMk continuous_const))).sub continuous_const), .of_forall fun x m => sub_eq_zero.2 (li ((l4 _ v).trans (funext fun y => by
      obtain ⟨q, e⟩ := hZ.le (inv_mem m)
      have a := (mem_continuousTwistedCocycles_iff₂.1 (l2 v)).2
      have := a (q * y * q⁻¹) q
      rw [inv_mul_cancel_right, a, add_comm] at this
      rw [← e]
      simpa [kj] using this.symm)))⟩⟩
  refine ⟨fun e m u h => ?_, fun ⟨O, cr, ph, ir⟩ => ?_⟩
  · have := (MarkedExtensions₂.B.w_det ax sh ⟨e⁻¹, trivial⟩ (inv_mem m)).pow (n := 2)
    rw [show ρ ⟨e⁻¹, trivial⟩ = LinearMap.funLeft _ _ (κ e⁻¹⁻¹ ∘ Sum.elim Y.a Y.b) ∘ₗ L from rfl, inv_inv, k _ u h] at this
    exact (Function.Injective.isOfFinOrder_iff (f := padicIntToAlgCl.toMonoidHom.comp (Units.coeHom _)) (((algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp Subtype.val_injective).comp (Units.val_injective (α := ℤ_[p])))).1 (this.of_pow n0)
  obtain w | ⟨A, w, a0, w1, a1, a2⟩ := (MarkedExtensions₂.B.w2_holds p E W Y.odd ax _ _ ρ sh).1
  · obtain ⟨⟨x, q⟩, m⟩ := ax.2.2.2.2.2.2.2.1
    obtain ⟨⟨u, h, -⟩, d⟩ := dt p Y (κ x) W.ι (c1 x)
    refine ⟨x, u, h, d u h fun α l a b c => ?_⟩
    obtain ⟨s, s1, s2⟩ := w ⟨x, trivial⟩ q α m (MarkedExtensions₂.B.w_ev (v := l ∘ Sum.elim Y.a Y.b) (fun z => b (by rw [← l3 l a, z, map_zero])) (li (by rw [r, map_smul, l3 l a, c])))
    exact (one_lt_sq_iff₀ (norm_nonneg _)).1 (s2 ▸ Real.one_lt_rpow (ax.2.2.2.2.2.2.2.2.1 x q m).1 (one_pos.trans_le s1))
  exfalso
  obtain ⟨v, m, v0⟩ := A.exists_mem_ne_zero_of_ne_bot a0
  replace jt := jt p Y E W j κ ax cj hZ kj cκ O (A.map L) w cr (by rintro _ ⟨v, -, rfl⟩; exact l2 v) w1 (by rintro x _ ⟨v, m, rfl⟩; exact ⟨_, a1 _ v m, r x v⟩) (by
    rintro x q α _ ⟨v, m, rfl⟩ a b c
    exact a2 ⟨x, trivial⟩ q α v m a (fun z => b (by rw [z, map_zero])) (li (by rw [r, map_smul, c]))) _ ⟨v, m, rfl⟩
  let G : Subgroup (MulAut Y.Q) := W.G.map κ ⊓
    { carrier := {e | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (e y) = l y}
      one_mem' := fun l _ y => rfl
      mul_mem' := fun a b l o y => (a l o _).trans (b l o y)
      inv_mem' := fun {e} a l o y => by rw [← a l o, MulAut.apply_inv_self] }
  have n1 : MulAut.conj.range ≤ G := by
    rintro _ ⟨q, rfl⟩
    exact ⟨⟨j q, ax.2.2.2.2.1 (hZ.ge ⟨q, rfl⟩), kj q⟩, fun l _ y => by simp [mul_comm (l q)]⟩
  have n2 : ∀ k ∈ G, Continuous k ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Y.a) (k ∘ Y.b) l m = om p Y.a Y.b l m := by
    rintro _ ⟨⟨e, -, rfl⟩, o⟩
    exact ⟨c1 e, fun l m s t => by simp only [om, Function.comp_apply, o l s, o m t]⟩
  have eT : HomologyTrivialStabilizer₂ p (cs (W.G.map κ)) O = HomologyTrivialStabilizer₂ p (cs G) O := Set.ext fun k => ⟨fun ⟨⟨_, ⟨s, m, rfl⟩, e⟩, f⟩ => ⟨⟨_, ⟨s, ⟨m, fun l o y => by
    have := O.quotient_finite_of_isOpen cr.1
    obtain ⟨r, r0, -, t⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite y
    have := congrArg toAdd (f (l.comp O.subtype) (o.comp continuous_subtype_val) ⟨_, t⟩)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply, e, Subgroup.subtype_apply, map_pow s, map_pow l, map_pow l, toAdd_pow, toAdd_pow] at this
    exact toAdd.injective (nsmul_right_injective r0.ne' this)⟩, rfl⟩, e⟩, f⟩, fun ⟨⟨_, ⟨s, m, rfl⟩, e⟩, f⟩ => ⟨⟨_, ⟨s, m.1, rfl⟩, e⟩, f⟩⟩
  unfold IR.ActsIrreduciblyOnLayer at ir
  rw [eT] at ir jt
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Y.Q Y.g Y.a Y.b G Y.odd pp Y.sf n1 n2 O cr.1
  obtain ⟨b1, b2⟩ := mem_continuousTwistedCocycles_iff₂.1 (l2 v)
  simp only [MonoidHom.one_apply, one_mul] at b2
  have := y_TT p Y.Q Y.g Y.a Y.b G Y.odd pp Y.sf n1 n2 O ⊤ _ cr ir le_top (fun f a => ph (.mk' (fun y => ofAdd (f y)) fun x y => congrArg ofAdd (a.2.2 x trivial y trivial)) a.1)
    ⟨(continuous_algebraMap _ ℂ_[p]).comp b1, fun _ o => (o trivial).elim, fun x _ y _ => (congrArg _ (b2 x y)).trans (map_add _ _ _)⟩
    (kg p Y.Q Y.g Y.a Y.b G Y.odd pp Y.sf n1 n2 O h x χ cr u ⟨.mk' (fun y => ofAdd (L v y)) fun x y => congrArg ofAdd (b2 x y), b1⟩ ir jt)
  exact v0 (li ((funext fun y => (map_eq_zero _).1 (congrFun this y)).trans (map_zero L).symm))
end ProPGrothendieck.IR.SingleIrreducibleLayer
