import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.UniversalCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.AffinoidDomination
open Filter Topology Function
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

namespace Gen
open Chars

theorem not_surjective {d : Kˣ} (hd : ¬ IsOfFinOrder d) : ¬ Surjective (algebraMap (PadicAlgCl p) ℂ_[p]) := fun h => hd <| by
  have : CompleteSpace (PadicAlgCl p) := ((algebraMap_isometry _ ℂ_[p]).isUniformInducing.completeSpace_congr h).2 inferInstance
  obtain ⟨w, rfl⟩ := recip_surjective d
  refine recip.toMonoidHom.isOfFinOrder ((weil K).subtype_injective.isOfFinOrder_iff.1 ?_)
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed (f := fun n : ℕ+ => {x : PadicAlgCl p | (gal w.1 ^ n.1) x = x})
    (fun n => isClosed_eq (AddMonoidHomClass.isometry_of_norm _ fun x => (spectralNorm_eq_of_equiv (gal w.1 ^ n.1) x).symm).continuous continuous_id)
    (Set.iUnion_eq_univ_iff.2 fun x => by
      have := Subgroup.quotient_finite_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x)
      obtain ⟨n, n0, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (@Subgroup.index_ne_zero_of_finite _ _ _ this) (gal w.1)
      exact ⟨⟨n, n0⟩, h⟩)
  have := Submodule.eq_top_of_nonempty_interior' (LinearMap.eqLocus (gal w.1 ^ n.1).toLinearMap .id) hn
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n.1, n.2, gal_injective (by rw [map_pow, map_one]; exact AlgEquiv.ext (Submodule.eq_top_iff'.1 this))⟩

theorem exists_affinoid (B : Fam K) : ∃ U : Set (Chars Kˣ ℂ_[p]), Affinoid U ∧ ∀ V, U ⊆ V → ∀ (R : Fn p ℂ_[p] (monomials Kˣ ℂ_[p]) V) (η),
    R.IsUniversalCharacter₂ η id → Nonempty (Hom ⟨η⟩ B) := by
  let _ : NormedAlgebra ℂ_[p] B.R := { (cp p B.R).toAlgebra with
    norm_smul_le := fun a x => norm_mul_le_of_le (a₁ := cp p B.R a) (UniformSpace.Completion.induction_on a
      (isClosed_le (isHom_scalarMap p B.R).cont.norm continuous_norm) fun a => by rw [cp_coe_eq_algebraMap, norm_algebraMap', UniformSpace.Completion.norm_coe]) le_rfl }
  obtain ⟨U, c, hU, c0, h⟩ := Dom.units p ((algebraMap (PadicAlgCl p) ℂ_[p]).comp K.val.toRingHom)
    ((continuous_algebraMap (PadicAlgCl p) ℂ_[p]).comp continuous_subtype_val) B.δ
  refine ⟨U, hU, fun V sub R η u => ?_⟩
  let i := Finsupp.linearCombination ℂ_[p] fun g => (η g : R.R)
  let j := Finsupp.linearCombination ℂ_[p] fun g => (B.δ g : B.R)
  have ev (a χ) (k : χ ∈ V) : R.ev χ (i a) = poly a χ := by
    simp only [i, Finsupp.linearCombination_apply, map_finsuppSum, Algebra.smul_def (A := R.R), map_mul, R.ev_const, (u χ k).eq, poly, smul_eq_mul, id,
      Algebra.algebraMap_self_apply, mul_comm]
  have de : DenseRange i := fun r => (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε =>
    ((R.hol r).approx ε hε).elim fun a h => ⟨_, ⟨a, rfl⟩, mem_closedBall_iff_norm'.2 (R.norm_le fun χ k => by rw [map_sub, ev a χ k]; exact h χ k)⟩
  have le (a) : ‖j a‖ ≤ c * ‖i a‖ := (div_le_iff₀' c0).1 <| le_of_forall_gt_imp_ge_of_dense fun M hM => (div_le_iff₀' c0).2 <| by
    have := h a.support (fun g => a g • 1) M ((norm_nonneg _).trans_lt hM) fun χ k => by
      simp only [smul_smul, ← Finset.sum_smul, norm_smul, norm_one, mul_one]
      exact (congrArg norm (ev a χ (sub k))).ge.trans ((R.le_norm _ _).trans hM.le)
    simp only [mul_smul_one] at this; exact this
  obtain ⟨L, hL⟩ : ∃ L : R.R →L[ℂ_[p]] B.R, ∀ g, L (η g) = B.δ g :=
    ⟨j.extendOfNorm i, fun g => by simpa [i, j] using LinearMap.extendOfNorm_eq de ⟨c, le⟩ (.single g 1)⟩
  let f : R.R →ₐ[ℂ_[p]] B.R := .ofLinearMap L (by simpa using hL 1) (de.induction_on₂ (p := fun x y => L (x * y) = L x * L y)
    (isClosed_eq (by fun_prop) (by fun_prop)) fun a b => by
      simp only [i, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul_sum, map_sum, map_smul, smul_mul_smul_comm,
        ← Units.val_mul, ← map_mul η, ← map_mul B.δ, hL])
  exact ⟨f, L.continuous, fun a => (congrArg f (IsScalarTower.algebraMap_apply _ ℂ_[p] R.R a)).trans ((f.commutes _).trans (cp_coe_eq_algebraMap a)), hL⟩

end Gen

open Chars Pointwise in
theorem exists_generic (B : Fam K) {d : Kˣ} (h1 : ‖(d : K) - 1‖ < 1) (hd : ¬ IsOfFinOrder d) : ∃ (A : Fam K) (_ : Hom A B),
    ∀ a : A.R, a ≠ 0 → ∃ x : Point p A.R, x.f a ≠ 0 ∧ ∀ c : PadicAlgCl p, x.f (A.δ d) ≠ algebraMap _ _ c := by
  obtain ⟨U, hU, h⟩ := Gen.exists_affinoid B
  have := Vec.CoefficientExtension₂.zpFinite p K
  obtain ⟨π, hπ⟩ := Vec.CoefficientExtension₂.exists_retract p K
  obtain ⟨l, hl⟩ : ∃ l : Vec.CoefficientExtension₂.U K →ₜ* Multiplicative ℚ_[p], (l (π d)).toAdd ≠ 0 := by
    obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) (Vec.CoefficientExtension₂.U K)
    contrapose! hd
    rw [hπ ⟨d, h1⟩] at hd
    refine (Vec.CoefficientExtension₂.U K).subtype.isOfFinOrder (x := ⟨d, h1⟩) ((Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective).1
      (IsOfFinOrder.prod_mk (isOfFinOrder_of_finite (e ⟨d, h1⟩).1) (b := (e ⟨d, h1⟩).2) ?_))
    rw [show (e ⟨d, h1⟩).2 = 1 from funext fun i => Subtype.ext (hd (.comp ⟨(PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toMultiplicative,
      continuous_subtype_val⟩ ((IsFiniteZpModule.coord i).comp (.comp (.snd _ _) ⟨e.toMonoidHom, e.continuous⟩))))]
    exact .one
  have hV := (hU.union (.singleton 1)).mul ((affinoid_ball (p := p) one_half_lt_one).comp π)
  obtain ⟨R, η, u⟩ := IsFam.exists_fn (p := p) (δ := id) ⟨hV.unif, fun g => (Approx.apply g).unif, hV.equi⟩
    (.mul ⟨1, .inr rfl⟩ (.image _ ⟨1, one_mem_ball one_half_pos.le⟩))
  obtain ⟨φ⟩ := h _ (fun χ k => by exact ⟨χ, .inl k, 1, ⟨1, one_mem_ball one_half_pos.le, rfl⟩, mul_one χ⟩) R η u
  refine ⟨⟨η⟩, φ, fun a ne => ?_⟩
  contrapose! ne
  refine R.ext fun χ m => .trans (not_not.1 fun a0 => Gen.not_surjective hd ?_) (map_zero _).symm
  have alg (ψ m) (k : R.ev ψ a ≠ 0) : ∃ c, ψ d = algebraMap (PadicAlgCl p) ℂ_[p] c :=
    (ne ⟨R.ev ψ, R.continuous ψ, R.lin ψ⟩ k).imp fun _ => ((u ψ m).eq d).symm.trans
  refine (Algebra.linearMap (PadicAlgCl p) ℂ_[p]).range_eq_top.1 (Submodule.eq_top_of_nonempty_interior' _ ⟨1, mem_interior_iff_mem_nhds.2 ?_⟩)
  obtain ⟨e⟩ := IrrationalWeightDivisor.nonempty_exp p ℂ_[p]
  have mem : ∀ᶠ ν in tiny (Vec.CoefficientExtension₂.U K) ℂ_[p], χ * ν.comp π ∈ (U ∪ {1}) * (·.comp π) '' ball ℂ_[p] .univ (1 / 2) := by
    obtain ⟨χ, k, _, ⟨ψ, b, rfl⟩, rfl⟩ := m
    exact eventually_of_mem (tiny_basis.mem_of_mem one_half_pos) fun ν h =>
      ⟨χ, k, _, ⟨ψ * ν, mul_mem_ball one_half_lt_one b h, rfl⟩, (mul_assoc χ (ψ.comp π) (ν.comp π)).symm⟩
  have lim := (R.hol a).approx.tendsto mem m fun g => by
    simpa using ((Approx.apply (C := ℂ_[p]) (π g)).tendsto_tiny one_pos).const_mul (χ g : ℂ_[p])
  have l0 : Tendsto P.padicLogarithm (𝓝 (1 : ℂ_[p])) (𝓝 0) := by simpa using (HasLog.one (p := p) (A := ℂ_[p])).continuousAt_padicLog.tendsto
  have l1 := l0.div_const (algebraMap ℚ_[p] ℂ_[p] (l (π d)).toAdd)
  rw [zero_div] at l1
  filter_upwards [l1.eventually ((e.tendsto l).eventually (mem.and (lim.eventually_ne a0))), l0.eventually (e.spec.and (e.near (Pow.inv_p_pos p))),
    eventually_norm_sub_lt 1 (Pow.inv_p_pos p)] with x k s x1
  obtain ⟨⟨b, hb⟩, c, hc⟩ := And.intro (alg _ k.1 k.2) (alg χ m a0)
  rw [Chars.mul_apply, Units.val_mul, ContinuousMonoidHom.comp_toFun, e.path_apply, div_mul_cancel₀ _ ((map_ne_zero _).2 hl), HasLog.eq_of_padicLog_eq s.2 x1 s.1] at hb
  exact ⟨b / c, by rw [Algebra.linearMap_apply, map_div₀, ← hb, ← hc, mul_div_cancel_left₀ _ (χ d).ne_zero]⟩

end ArtinSoluble.L.Blk.BlockVolumeForm
