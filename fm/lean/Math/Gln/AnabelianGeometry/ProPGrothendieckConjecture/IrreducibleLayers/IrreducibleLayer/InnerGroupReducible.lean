import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.InnerGroupReducible

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open Module MvPowerSeries Topology
open scoped MvPowerSeries.WithPiTopology
theorem not_irreducible_layer_conj_range : ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ¬ G1 p ((↑) '' ((MulAut.conj : Q →* _).range : Set (MulAut Q))) := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf n1 n2 gl
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out pp, sf := sf }
  obtain ⟨O', ⟨oO, ch⟩, -, ir⟩ := gl
  obtain ⟨O, rfl⟩ : ∃ O : OpenSubgroup Q, O.toSubgroup = O' := ⟨⟨O', oO⟩, rfl⟩
  obtain ⟨ψ, cψ, -, ir⟩ := ir
  have : O.toSubgroup.Normal := ⟨fun y m q => ch (MulAut.conj q) (show Continuous fun y => q * y * q⁻¹ by fun_prop) y m⟩
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G hp pp sf n1 n2 O O.isOpen
  obtain ⟨-, f2, f3, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf n1 n2 O h x χ ⟨O.isOpen, ch⟩ u
  obtain ⟨ev, ce, he⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ) (TrivSqZeroExt.continuous_inl.comp cψ)
  replace f2 := f2 _ ((TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev) (TrivSqZeroExt.continuous_fst.comp ce)
  rw [show MonoidHom.comp _ χ = ψ from MonoidHom.ext fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun he y)] at f2
  generalize (_ : SurfacePowerSeriesRing p h → ℂ_[p]) ∘ X = ξ at f2
  obtain ⟨c, hc⟩ : ∃ c, ContinuousTwistedCocycles ψ ≤ TwistedCoboundaries ψ ⊔ Submodule.span _ {c} := by
    by_contra! k
    obtain ⟨c, m, n⟩ := SetLike.not_le_iff_exists.1 (k 0)
    have l : TwistedCoboundaries ψ ⊔ Submodule.span _ {c} ≤ ContinuousTwistedCocycles ψ := sup_le (Submodule.span_mono (by rintro _ rfl; exact ⟨by fun_prop, fun u v => by simp only [map_mul]; ring⟩)) (by simpa using m)
    refine (ir _ le_sup_left l ?_).elim (fun e => n (Submodule.mem_sup_left (e.le (Submodule.mem_sup_right (Submodule.subset_span rfl))))) fun e => k c e.ge
    rintro k ⟨⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, e⟩, t⟩ d m
    obtain rfl : k = MulAut.conjNormal q := funext fun y => Subtype.ext ((e y).trans (by simp))
    lift q to O.toSubgroup using i2_mem Y O.isOpen q t
    convert sub_mem (Submodule.smul_mem _ (ψ q) m) (Submodule.smul_mem _ (d q) (Submodule.mem_sup_left (Submodule.subset_span rfl))) using 1
    funext y
    have e : MulAut.conjNormal q.1 y = q * y * q⁻¹ := Subtype.ext (by simp)
    have a1 := (continuous_and_cocycle_of_mem_Zc_padic (l m)).2 (q * y * q⁻¹) q
    have a2 : ψ (q * y * q⁻¹) = ψ y := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [inv_mul_cancel_right, (continuous_and_cocycle_of_mem_Zc_padic (l m)).2, a2] at a1
    simp only [Function.comp, e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -a1
  let φ : (Fin h ⊕ Fin h → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ∑ i, (ξ (.inl i) • LinearMap.proj (.inr i) - ξ (.inr i) • LinearMap.proj (.inl i))
  have a1 := φ.finrank_range_add_finrank_ker
  have a2 := φ.range.finrank_le
  have a3 : φ.ker ≤ Submodule.span _ (Set.range ![(ψ · - 1) ∘ x, c ∘ x]) := fun w m => by
    obtain ⟨d, n, rfl⟩ := (f2 w).1 (by simpa [φ, SurfaceGroupOuterActions.mu] using m)
    exact (sup_le (Submodule.span_le.2 (by rintro _ rfl; exact Submodule.subset_span ⟨0, rfl⟩)) (Submodule.span_le.2 (by rintro _ rfl; exact Submodule.subset_span ⟨1, rfl⟩)) :
      _ ≤ Submodule.comap (LinearMap.funLeft _ _ x) (Submodule.span _ (Set.range ![(ψ · - 1) ∘ x, c ∘ x]))) (hc n)
  have a4 := (Submodule.finrank_mono a3).trans (finrank_range_le_card _)
  have a5 := u.2.1.1
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, finrank_self] at a1 a2 a4
  omega
end ProPGrothendieck.IR.SingleIrreducibleLayer
