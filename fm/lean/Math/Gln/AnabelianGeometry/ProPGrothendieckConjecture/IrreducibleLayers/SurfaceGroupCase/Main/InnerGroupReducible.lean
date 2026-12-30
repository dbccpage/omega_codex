import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.CompleteCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers

noncomputable section
namespace ProPGrothendieck.IR
open Module MvPowerSeries Topology
open scoped MvPowerSeries.WithPiTopology
theorem i2_tr {Q A : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] {O U : Subgroup Q} [O.Normal] [O.FiniteIndex]
    (o : IsOpen (O : Set Q)) (le : O ≤ U) (l : O →* A) (c : Continuous l) (h : ∀ u ∈ U, ∀ y, l (MulAut.conjNormal u y) = l y) :
    ∃ T : U →* A, Continuous T ∧ ∀ y, T (Subgroup.inclusion le y) = l y ^ O.relIndex U := by
  have k y : (l.comp (Subgroup.subgroupOfEquivOfLe le).toMonoidHom).transfer (Subgroup.inclusion le y) = l y ^ O.relIndex U := by
    have := Fintype.ofFinite (Quotient (MulAction.orbitRel (Subgroup.zpowers (Subgroup.inclusion le y)) (U ⧸ O.subgroupOf U)))
    rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, Subgroup.relIndex, Subgroup.index_eq_sum_minimalPeriod _ (Subgroup.inclusion le y), ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [← map_pow l, ← h _ (inv_mem q.out.out.2)]
    exact congrArg l (Subtype.ext (by simp [Subgroup.subgroupOfEquivOfLe, -map_pow]))
  refine ⟨_, continuous_of_continuousAt_one _ ?_, k⟩
  have E : IsOpenEmbedding (Subgroup.inclusion le) := .of_comp _ (Subgroup.isOpen_mono le o).isOpenEmbedding_subtypeVal o.isOpenEmbedding_subtypeVal
  exact (E.continuousAt_iff (x := 1)).1 ((c.pow _).congr fun y => (k y).symm).continuousAt
theorem i2_mem {p : ℕ} [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {O : Subgroup Y.Q} [O.Normal] (o : IsOpen (O : Set Y.Q)) (q : Y.Q)
    (h : ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (MulAut.conjNormal q y) = l y) : q ∈ O := by
  classical
  let U : Subgroup Y.Q :=
    { carrier := {u | ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (MulAut.conjNormal u y) = l y}
      mul_mem' := fun a b l c y => by rw [map_mul, MulAut.mul_apply, a l c, b l c]
      one_mem' := fun l c y => by simp
      inv_mem' := fun a l c y => by rw [← a l c]; simp }
  have le : O ≤ U := fun u m l c y => by
    rw [show MulAut.conjNormal u y = ⟨u, m⟩ * y * ⟨u, m⟩⁻¹ from Subtype.ext (by simp)]
    simp
  have := O.quotient_finite_of_isOpen o
  have := O.finiteIndex_of_finite_quotient
  obtain ⟨n, x, hx⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).1 o
  obtain ⟨n', x', hx'⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y U).1 (Subgroup.isOpen_mono le o)
  have a1 := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).2 n x hx).1
  obtain ⟨a2, -, -, a3⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y U).2 n' x' hx'
  obtain ⟨-, z, -, s⟩ := hx
  choose l cl h1 h2 using fun i : Fin n ⊕ Fin n => FinitelyGeneratedFields.et_ex s (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  have hl : ∀ i k, (l i (z k)).toAdd = if i = k then 1 else 0 := fun i k => by
    cases k
    exacts [h1 i _, h2 i _]
  choose T cT hT using fun i => i2_tr o le (l i) (cl i) fun u m => m _ (cl i)
  choose t zt ht using fun i => exists_continuousTwistedCocycle_extension (ζ := 1) (c := fun u => zC p (T i u).toAdd) ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩ (SurfaceActionWeightCriterion.continuous_zC.comp (continuous_toAdd.comp (cT i))) (by simp)
  choose v hv using fun k => a3 _ (le (z k).2)
  have r0 : (O.relIndex U : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  have e : (Matrix.of fun k j => zC p (v k j)) * (Matrix.of fun j i => t i (x' j) / O.relIndex U) = 1 := Matrix.ext fun k i => by
    have := (hv k _ (zt i)).symm.trans (ht i (Subgroup.inclusion le (z k)))
    simp only [Matrix.mul_apply, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div, this, hT, toAdd_pow, hl, Matrix.one_apply, eq_comm (a := k)]
    split_ifs <;> simp [r0]
  have r := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _) |>.trans_eq' (congrArg Matrix.rank e)
  simp only [Matrix.rank_one, Fintype.card_sum, Fintype.card_fin] at r
  by_contra m
  have := Nat.mul_lt_mul_of_pos_right (Subgroup.index_strictAnti (lt_of_le_not_ge le fun b => m (b h))) (Nat.sub_pos_of_lt Y.sf.1)
  omega
theorem inner_group_not_irreducible_on_layer (fx : FX) : ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ¬ IrreducibleOnCofinalLayers p ((↑) '' ((MulAut.conj : Q →* _).range : Set (MulAut Q))) := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf n1 n2 gl
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out pp, sf := sf }
  obtain ⟨O, -, ch, ψ, cψ, -, ir⟩ := gl ⊤
  have : O.toSubgroup.Normal := ⟨fun y m q => ch (MulAut.conj q) (show Continuous fun y => q * y * q⁻¹ by fun_prop) y m⟩
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G hp pp sf n1 n2 O O.isOpen
  obtain ⟨-, f2, f3, -⟩ := fx p Q g a b G hp pp sf n1 n2 O h x χ ⟨O.isOpen, ch⟩ u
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
end ProPGrothendieck.IR
