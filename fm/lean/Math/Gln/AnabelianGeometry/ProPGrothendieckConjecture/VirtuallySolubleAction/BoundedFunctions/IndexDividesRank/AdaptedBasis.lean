import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.PowerSeriesRoots

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter Topology Multiplicative
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] {V W I I' : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [Fintype I] [Fintype I']
theorem mem_closed_submonoid_of_single_mem [DecidableEq I] (D : Submonoid (Multiplicative (I → ℤ_[p]))) (c : IsClosed (D : Set (Multiplicative (I → ℤ_[p])))) (h : ∀ i, ofAdd (Pi.single i 1) ∈ D) (y) : y ∈ D :=
  DenseRange.induction_on (p := fun y => ofAdd y ∈ D) (DenseRange.piMap fun _ : I => PadicInt.denseRange_natCast (p := p)) y.toAdd c fun n => by
    convert prod_mem (t := Finset.univ) fun i _ => pow_mem (h i) (n i) using 1
    apply toAdd.injective
    ext i
    simp [toAdd_prod, Pi.single_apply]
variable (p I) in
theorem exists_universal_character_single_eq_one_add_X [DecidableEq I] : ∃ χ : Multiplicative (I → ℤ_[p]) →* MvPowerSeries I ℤ_[p], Continuous χ ∧ ∀ i, χ (ofAdd (Pi.single i 1)) = 1 + X i := by
  choose f c h using exists_padic_power_one_add_X (p := p) (I := I)
  refine ⟨∏ i, (f i).comp (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom _ i)), Continuous.congr ?_ fun y => (MonoidHom.finsetProd_apply _ _ y).symm, fun k => ?_⟩
  · exact continuous_finsetProd _ fun i _ => (c i).comp (continuous_apply i)
  · rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single k (fun i _ n => by simp [n]) (by simp)]
    simp [h]
variable {x : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis x χ)
include u
theorem exists_surjective_hom_factoring_characters : ∃ l : V →* Multiplicative (I → ℤ_[p]), Continuous l ∧ (∀ i, l (x i) = ofAdd (Pi.single i 1)) ∧ Function.Surjective l ∧ ∀ Ψ : ContinuousCharacterPoint p V, ∃ ψ : ContinuousCharacterPoint p _, ∀ y, ψ.1 (l y) = Ψ.1 y := by
  have := u.1
  have cc := WithPiTopology.continuous_constantCoeff (σ := I) ℤ_[p]
  have c1 : ∀ y, constantCoeff (χ y) = 1 := mem_closed_subgroup_of_generators_mem₄ u ((constantCoeff.toMonoidHom.comp χ).eqLocus 1) (isClosed_eq (cc.comp u.2.2.2.1) continuous_const) fun i => show constantCoeff (χ _) = 1 by simp [u.2.2.2.2.1]
  let l : V →* Multiplicative (I → ℤ_[p]) := .mk' (fun y => ofAdd fun i => constantCoeff (pderiv (R := ℤ_[p]) i (χ y))) fun a b => by
    rw [← ofAdd_add]; congr 1; ext i; simp [Derivation.leibniz, c1, add_comm]
  have cl : Continuous l := continuous_ofAdd.comp (continuous_pi fun i => cc.comp ((continuous_mvPowerSeries_pderiv₂ i).comp u.2.2.2.1))
  have lx : ∀ i, l (x i) = ofAdd (Pi.single i 1) := fun i => congrArg ofAdd (funext fun k => by
    rw [u.2.2.2.2.1, map_add, pderiv_one, pderiv_X]
    by_cases o : k = i
    · simp [o]
    · simp [o, Ne.symm o])
  obtain ⟨χ₀, c0, h0⟩ := exists_universal_character_single_eq_one_add_X p I
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter u
  refine ⟨l, cl, lx, mem_closed_submonoid_of_single_mem (MonoidHom.mrange l) (isCompact_range cl).isClosed fun i => ⟨_, lx i⟩, fun Ψ => ⟨⟨(E Ψ.1).toMonoidHom.comp χ₀, (k _ Ψ.2).1.comp c0⟩, fun y => .trans (congrArg (E Ψ.1) ?_) ((k _ Ψ.2).2 y)⟩⟩
  exact mem_closed_subgroup_of_generators_mem₄ u ((χ₀.comp l).eqLocus χ) (isClosed_eq (c0.comp cl) u.2.2.2.1) (fun i => show χ₀ (l _) = _ by rw [lx, h0, u.2.2.2.2.1]) y
omit [Fintype I] in
theorem norm_point_sub_one_lt_one (Ψ : ContinuousCharacterPoint p V) (y) : ‖Ψ.1 y - 1‖ < 1 := by
  have := u.1
  have := u.2.1
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := Ψ.1 ⁻¹' Metric.ball 1 1) (Metric.isOpen_ball.preimage Ψ.2) (by simp)
  obtain ⟨e, he⟩ := u.2.2.1 N.toSubgroup N.isOpen N.isNormal'
  have := N.isNormal'
  have := hN (N.toSubgroup.pow_index_mem y)
  rw [he, Set.mem_preimage, map_pow, mem_ball_iff_norm] at this
  exact HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ this
theorem exists_characterBasis_adapted_to_map {x' : I' → W} {χ' : W →* MvPowerSeries I' ℤ_[p]} (u' : IsUniversalCharacterBasis x' χ') (k : V →* W) (c : Continuous k) {e : ℕ} (h : ∀ w, w ^ p ^ e ∈ k.range) :
    ∃ (m n : ℕ) (z : Fin m ⊕ Fin n → V) (θ : V →* MvPowerSeries (Fin m ⊕ Fin n) ℤ_[p]), (Continuous θ ∧ (∀ i, θ (z i) = 1 + X i) ∧ ∀ Ψ : ContinuousCharacterPoint p V, ∃ v : _ →+* ℂ_[p], Continuous v ∧ ∀ y, v (θ y) = Ψ.1 y) ∧
      (∀ (Ψ : ContinuousCharacterPoint p W) i, Ψ.1 (k (z (.inl i))) = 1) ∧ ∀ t : Fin n → ℂ_[p], (∀ j, ‖t j‖ < 1) → ∃ Ψ : ContinuousCharacterPoint p W, ∀ j, 1 + t j = Ψ.1 (k (z (.inr j))) := by
  obtain ⟨l, l1, l2, l3, l4⟩ := exists_surjective_hom_factoring_characters u
  obtain ⟨l', m1, -, m3, m4⟩ := exists_surjective_hom_factoring_characters u'
  have : T2Space (Multiplicative (I' → ℤ_[p])) := inferInstanceAs (T2Space (I' → ℤ_[p]))
  let φ := Fintype.linearCombination ℤ_[p] fun i => (l' (k (x i))).toAdd
  have eφ : ∀ y, ofAdd (φ (l y).toAdd) = l' (k y) := mem_closed_subgroup_of_generators_mem₄ u (((AddMonoidHom.toMultiplicative φ.toAddMonoidHom).comp l).eqLocus (l'.comp k)) (isClosed_eq (φ.continuous_on_pi.comp l1) (continuous_toAdd.comp (m1.comp c)))
    fun i => show ofAdd (φ (l _).toAdd) = _ by simp [l2, φ]
  let bC := Module.finBasis ℤ_[p] (LinearMap.range φ)
  let b := (Module.finBasis ℤ_[p] (LinearMap.ker φ)).sumQuot (bC.map φ.quotKerEquivRange.symm)
  have b1 : ∀ i, φ (b (.inl i)) = 0 := fun i => by rw [Module.Basis.sumQuot_inl]; exact LinearMap.map_coe_ker ..
  have b2 : ∀ j, φ (b (.inr j)) = bC j := fun j => by rw [← φ.quotKerEquivRange_apply_mk, Module.Basis.sumQuot_inr]; simp
  choose z hz using fun i => l3 (ofAdd (b i))
  obtain ⟨χ₀, c0, h0⟩ := exists_universal_character_single_eq_one_add_X p (Fin (Module.finrank ℤ_[p] (LinearMap.ker φ)) ⊕ Fin (Module.finrank ℤ_[p] (LinearMap.range φ)))
  refine ⟨_, _, z, χ₀.comp ((AddMonoidHom.toMultiplicative b.equivFun.toLinearMap.toAddMonoidHom).comp l), ⟨c0.comp (b.equivFun.toLinearMap.continuous_on_pi.comp l1), fun i => ?_, fun Ψ => ?_⟩, fun Ψ i => ?_, fun t o => ?_⟩
  · rw [← h0]
    exact congrArg χ₀ (congrArg ofAdd (show b.equivFun (l _).toAdd = _ by ext; simp [hz, Pi.single_apply, eq_comm]))
  · obtain ⟨ψ, a⟩ := l4 Ψ
    obtain ⟨v, d, f, -⟩ := exists_continuous_eval_hasSum _ fun i => norm_point_sub_one_lt_one u Ψ (z i)
    refine ⟨v, d, fun y => (mem_closed_submonoid_of_single_mem ((v.toMonoidHom.comp χ₀).eqLocusM (ψ.1.comp (AddMonoidHom.toMultiplicative b.equivFun.symm.toLinearMap.toAddMonoidHom)))
      (isClosed_eq (d.comp c0) (ψ.2.comp b.equivFun.symm.toLinearMap.continuous_on_pi)) (fun i => show v (χ₀ _) = ψ.1 (ofAdd (b.equivFun.symm (Pi.single i 1))) from ?_) _).trans
      (.trans (congrArg ψ.1 (congrArg ofAdd (b.equivFun.symm_apply_apply _))) (a y))⟩
    simp [h0, f, ← a, hz, Pi.single_apply]
  · obtain ⟨ψ, a⟩ := m4 Ψ
    simp [← a, ← eφ, hz, b1]
  · choose s hs using fun j => IsAlgClosed.exists_pow_nat_eq (1 + t j) (pow_pos (Fact.out : p.Prime).pos e)
    obtain ⟨v, d, f, -⟩ := exists_continuous_eval_hasSum (fun j => s j - 1) fun j => HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := e) (by simpa [hs] using o j)
    obtain ⟨χ₁, c1, h1⟩ := exists_universal_character_single_eq_one_add_X p (Fin (Module.finrank ℤ_[p] (LinearMap.range φ)))
    let μ := bC.equivFun.toLinearMap ∘ₗ LinearMap.codRestrict (LinearMap.range φ) (p ^ e • LinearMap.id) fun w => by
      obtain ⟨w', a⟩ := m3 (ofAdd w)
      obtain ⟨y, g⟩ := h w'
      exact ⟨_, congrArg toAdd ((eφ y).trans (by rw [g, map_pow, a]; rfl))⟩
    refine ⟨⟨v.toMonoidHom.comp (χ₁.comp ((AddMonoidHom.toMultiplicative μ.toAddMonoidHom).comp l')), d.comp (c1.comp (μ.continuous_on_pi.comp m1))⟩, fun j => show _ = v (χ₁ (ofAdd (μ (l' _).toAdd))) from ?_⟩
    rw [← eφ, hz, toAdd_ofAdd, toAdd_ofAdd, b2, show μ (bC j) = p ^ e • Pi.single j 1 from (map_nsmul bC.equivFun (p ^ e) (bC j)).trans (by congr 1; ext; simp [Pi.single_apply, eq_comm]), ofAdd_nsmul, map_pow, h1]
    simp [f, hs]
end ProPGrothendieck.VirtuallySolubleAction
