import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Matlis
import Gln.AnabelianGeometry.CoveringTowers.Exact.Fixed.Density

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Fixed

open Characters

variable {p g : ℕ} [Fact p.Prime]

variable (p) in
theorem exists_seriesSum : ∃ S : (ℕ → ℤ_[p]) →L[ℤ_[p]] ℤ_[p], ∀ u, S u = u 0 + p * S fun n => u (n + 1) := by
  have hp := summable_geometric_of_lt_one (norm_nonneg _) ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)
  have hle (n : ℕ) (u : ℕ → ℤ_[p]) : ‖p ^ n * u n‖ ≤ ‖(p : ℤ_[p])‖ ^ n := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (u n).norm_le_one
  have hs (u : ℕ → ℤ_[p]) := hp.of_norm_bounded (hle · u)
  refine ⟨⟨⟨⟨fun u => ∑' n, p ^ n * u n, fun u v => by simpa [mul_add] using (hs u).tsum_add (hs v)⟩,
    fun c u => by simpa [mul_left_comm] using (hs u).tsum_mul_left c⟩,
    continuous_tsum (by fun_prop) hp hle⟩, fun u => ?_⟩
  simpa [pow_succ', mul_assoc, (hs _).tsum_mul_left] using (hs u).tsum_eq_zero_add

theorem finite_torsionBy (Y : Type*) [AddCommGroup Y] [Module ℤ_[p] Y] [Module.Finite ℤ_[p] Y] :
    Finite (Submodule.torsionBy ℤ_[p] Y p) := by
  have : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) :=
    PadicInt.maximalIdeal_eq_span_p (p := p) ▸ Finite.of_equiv _ PadicInt.residueField.symm.toEquiv
  have := Module.Finite.of_restrictScalars_finite ℤ_[p] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})
    (Submodule.torsionBy ℤ_[p] Y p)
  exact Module.finite_of_finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})

section Forms

variable {V : Type*} [AddCommGroup V] [Module ℤ_[p] V] [TopologicalSpace V]

theorem exists_eq_p_smul {ψ : V →L[ℤ_[p]] ℤ_[p]} (h : ∀ v, (p : ℤ_[p]) ∣ ψ v) :
    ∃ r : V →L[ℤ_[p]] ℤ_[p], ψ = (p : ℤ_[p]) • r := by
  choose r hr using h
  have hp := mul_right_injective₀ (NeZero.ne (p : ℤ_[p]))
  exact ⟨⟨⟨⟨r, fun v w => hp (by simp [mul_add, ← hr])⟩, fun c v => hp (by simp [mul_left_comm _ c, ← hr])⟩,
    ((continuous_const_mul _).isClosedEmbedding hp).continuous_iff.2 (ψ.continuous.congr hr)⟩,
    ContinuousLinearMap.ext hr⟩

theorem exists_eq_comp_add_sum {ι : Type*} [Fintype ι] {d : V →L[ℤ_[p]] V} {x : ι → V →L[ℤ_[p]] ℤ_[p]}
    (h : ∀ ψ : V →L[ℤ_[p]] ℤ_[p], ∃ (a : V →L[ℤ_[p]] ℤ_[p]) (i : ι) (r : V →L[ℤ_[p]] ℤ_[p]),
      ψ - a.comp d - x i = (p : ℤ_[p]) • r) (ψ : V →L[ℤ_[p]] ℤ_[p]) :
    ∃ (a : V →L[ℤ_[p]] ℤ_[p]) (c : ι → ℤ_[p]), ψ = a.comp d + ∑ i, c i • x i := by
  classical
  choose a k r h using h
  obtain ⟨S, hS⟩ := exists_seriesSum p
  refine ⟨S.comp (.pi fun n => a (r^[n] ψ)), fun i => S fun n => if k (r^[n] ψ) = i then 1 else 0,
    ContinuousLinearMap.ext fun v => ?_⟩
  have : (fun n => r^[n] ψ v) - (fun n => a (r^[n] ψ) (d v)) -
      ∑ i, x i v • (fun n => if k (r^[n] ψ) = i then (1 : ℤ_[p]) else 0) =
      (p : ℤ_[p]) • fun n => r^[n + 1] ψ v :=
    funext fun n => by simpa [Function.iterate_succ_apply', -Function.iterate_succ] using congr($(h (r^[n] ψ)) v)
  replace this := congrArg S this
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, mul_comm (x _ v)] at this
  rw [hS, Function.iterate_zero_apply] at this
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_pi']
  linear_combination this

theorem infinite_image_fixed_forms [IsTopologicalAddGroup V] {H : Type*} [AddCommGroup H]
    {π : (V →L[ℤ_[p]] ℤ_[p]) →+ H} (hπ : Function.Surjective π)
    (hker : ∀ ψ, π ψ = 0 ↔ ∀ v, (p : ℤ_[p]) ∣ ψ v) {f : V →L[ℤ_[p]] V} {f' : H → H}
    (hf : ∀ ψ, π (ψ.comp f) = f' (π ψ)) (hfin : HasFiniteCoinvariants f') (hinf : {s | f' s = s}.Infinite) :
    (π '' {ψ | ψ.comp f = ψ}).Infinite := by
  obtain ⟨F, hF, hfin⟩ := hfin
  have := hF.fintype
  choose L hL using hπ
  let P : Module.End ℤ_[p] (V →L[ℤ_[p]] ℤ_[p]) := ⟨⟨(·.comp f), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have hP (ψ) : P ψ = ψ.comp f := rfl
  let R := LinearMap.range (P - 1)
  have : Module.Finite ℤ_[p] (_ ⧸ R) := by
    refine .of_surjective (R.mkQ ∘ₗ Fintype.linearCombination ℤ_[p] fun s : F => L s)
      (R.mkQ_surjective.forall.2 fun ψ => ?_)
    obtain ⟨a, c, rfl⟩ := exists_eq_comp_add_sum (d := f - .id _ _) (x := fun s : F => L s) (fun ψ =>
      let ⟨t, ht⟩ := hfin (π ψ)
      ⟨L t, ⟨_, ht⟩, exists_eq_p_smul ((hker _).1 (by simp [hf, hL]))⟩) ψ
    exact ⟨c, ((Submodule.Quotient.eq R).2 ⟨a, by simp [hP, Fintype.linearCombination_apply]⟩).symm⟩
  refine infinite_image_fixed π P.toAddMonoidHom hinf
    (Set.Finite.image (fun y : _ ⧸ R => (p : ℤ_[p]) • y.out) (finite_torsionBy (p := p) (_ ⧸ R))) fun s hs => ?_
  obtain ⟨u, hu⟩ := exists_eq_p_smul ((hker ((P - 1) (L s))).1 (by simpa [hP, hf, hL, sub_eq_zero] using hs))
  obtain ⟨a, ha⟩ := (Submodule.Quotient.eq R).1 (Submodule.Quotient.mk_out (R.mkQ u))
  refine ⟨L s + (p : ℤ_[p]) • a, ?_, R.mkQ u, (Submodule.Quotient.mk_eq_zero R).2 ⟨_, hu⟩, ?_⟩
  · rw [map_add, hL, (hker _).2 fun v => dvd_mul_right _ (a v), add_zero]
  · change _ = (P - 1) _
    rw [map_add, map_smul, hu, ha, ← smul_add, add_sub_cancel]

end Forms

variable {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G} (M : Model Φ)

def reduction : (M.complex.module →L[ℤ_[p]] ℤ_[p]) →+ DualModule Φ :=
  .mk' (fun ψ => .mk (fun x => (ψ (M.hom x).toAdd).toZMod)
    (continuous_toZMod.comp (ψ.continuous.comp M.hom.continuous)) fun x y => by
      rw [map_mul, toAdd_mul, map_add, map_add])
    fun _ _ => Characters.ext fun _ => map_add PadicInt.toZMod _ _

theorem duality_reduction (ψ : M.complex.module →L[ℤ_[p]] ℤ_[p]) (v : M.complex.module) :
    M.duality (reduction M ψ) v = (ψ v).toZMod := by
  obtain ⟨x, rfl⟩ := M.surjective (.ofAdd v) |>.imp fun _ h => show (M.hom _).toAdd = v from h
  exact M.duality_hom _ x

theorem reduction_surjective : Function.Surjective (reduction M) := fun s => by
  refine M.mem_subspace_of_forall_duality_eq_zero (A := AddSubgroup.toZModSubmodule p (reduction M).range)
    fun v hv => ?_
  obtain ⟨w, rfl⟩ := M.complex.exists_eq_smul_of_dvd (v := v) fun l => p_dvd_of_forall_coeff fun N t => by
    let c : Iwasawa p (Layer Φ.kernel) →L[ℤ_[p]] ℤ_[p] :=
      ⟨⟨⟨fun a => (Iwasawa.proj p N a).coeff t, by simp⟩, by simp⟩, Iwasawa.continuous_coeff N t⟩
    exact toZMod_eq_zero_iff.1 ((duality_reduction M
      (c.comp ⟨l.restrictScalars _, IsModuleTopology.continuous_of_linearMap l⟩) v).symm.trans (hv _ ⟨_, rfl⟩))
  rw [Nat.cast_smul_eq_nsmul, M.duality_p_smul]

include M in
theorem exists_avoids {e : Φ.group} (hfin : HasFiniteCoinvariants (act e : Module.End (ZMod p) (DualModule Φ)))
    (hinf : {s : DualModule Φ | act e s = s}.Infinite) (S : Finset (DualModule Φ)) :
    ∃ ψ, Avoids ψ S ∧ ∀ x, ψ (MulAut.conjNormal e x) = ψ x := by
  have hker (ψ) : reduction M ψ = 0 ↔ ∀ v, (p : ℤ_[p]) ∣ ψ v := by
    simp only [← toZMod_eq_zero_iff, ← duality_reduction]
    exact ⟨fun h v => by rw [h, map_zero]; rfl, fun h => M.duality_ext fun v => by rw [h, map_zero]; rfl⟩
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, hS⟩ := (infinite_image_fixed_forms (reduction_surjective M) hker
    (f := ⟨M.action.rep e⁻¹, (M.action.isSemilinear _).continuous⟩)
    (fun ψ => M.duality_ext fun v => by rw [M.duality_act, duality_reduction, duality_reduction]; rfl)
    hfin hinf).exists_notMem_finset S
  refine ⟨.comp ⟨ψ.toAddMonoidHom.toMultiplicative, ψ.continuous⟩ M.hom,
    fun s hs => DFunLike.ne_iff.1 (ne_of_mem_of_not_mem hs hS), fun x => ?_⟩
  change ψ (M.hom _).toAdd = ψ (M.hom x).toAdd
  rw [M.hom_conj]
  exact (DFunLike.congr_fun hψ _).symm.trans (congrArg ψ (M.action.rep.inv_self_apply e _))

end MainClauses.AnabelianReciprocity.Tower.Exact.Fixed
