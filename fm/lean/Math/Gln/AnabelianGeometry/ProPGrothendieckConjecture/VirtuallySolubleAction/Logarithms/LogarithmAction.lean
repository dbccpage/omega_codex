import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.GroupSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.DeepLevelGenus

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Filter Topology ProPGrothendieck.IR
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
variable {p : ℕ} [Fact p.Prime]
section
variable {G B : Type} [Group G] [Ring B] [Algebra ℂ_[p] B] (r : G →* B) (l : G → B)
variable (p) in
def iiL : Prop := ∀ g, (∀ m : ℕ, l (g ^ m) = (m : ℂ_[p]) • l g) ∧ ∀ A : Submodule ℂ_[p] B, ((∀ n : ℕ, r (g ^ n) ∈ A) → l g ∈ A) ∧ ∀ a, (∀ n : ℕ, r (g ^ n) * a * r (g ^ n)⁻¹ ∈ A) → l g * a - a * l g ∈ A
theorem iiL_of_tendsto_algebra [TopologicalSpace B] [IsTopologicalRing B] [ContinuousSMul ℂ_[p] B] [T2Space B] [FiniteDimensional ℂ_[p] B]
    (h : ∀ g, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (r (g ^ p ^ n) - 1)) atTop (𝓝 (l g))) : iiL p r l := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have z : Tendsto (fun n : ℕ => (p : ℂ_[p]) ^ n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto _).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p)))
  have u : ∀ g, Tendsto (fun n : ℕ => r (g ^ p ^ n)) atTop (𝓝 1) := fun g => by
    simpa only [smul_inv_smul₀ (pow_ne_zero _ p0), sub_add_cancel, zero_smul, zero_add] using (z.smul (h g)).add_const 1
  refine fun g => ⟨fun m => tendsto_nhds_unique (h _) ?_, fun A => ⟨fun o => A.closed_of_finiteDimensional.mem_of_tendsto (h g) (.of_forall fun n => A.smul_mem _ (sub_mem (o _) (by simpa using o 0))),
    fun a o => A.closed_of_finiteDimensional.mem_of_tendsto (by simpa only [mul_one] using (((h g).mul_const a).sub ((h g).const_mul a)).mul (u g⁻¹)) (.of_forall fun n => ?_)⟩⟩
  · have := (tendsto_finsetSum (Finset.range m) fun i _ => (u g).pow i).mul (h g)
    simp only [mul_smul_comm, geom_sum_mul, one_pow, Finset.sum_const, Finset.card_range, smul_mul_assoc, one_mul] at this
    simpa only [Nat.cast_smul_eq_nsmul, pow_right_comm g m, map_pow r _ m] using this
  · convert A.smul_mem ((p : ℂ_[p]) ^ n)⁻¹ (sub_mem (o (p ^ n)) (show a ∈ A by simpa using o 0)) using 1
    simp only [SetLike.mem_coe, smul_mul_assoc, mul_smul_comm, ← smul_sub, inv_pow g, sub_mul, mul_sub, one_mul, mul_one, mul_assoc a, ← map_mul, mul_inv_cancel, map_one, sub_sub_sub_cancel_right]
end
theorem iiL_of_tendsto_pointwise {G W : Type} [Group G] [AddCommGroup W] [Module ℂ_[p] W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ_[p] W] [T2Space W] [FiniteDimensional ℂ_[p] W]
    (r : G →* End ℂ_[p] W) (l : G → End ℂ_[p] W) (h : ∀ g φ, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (r (g ^ p ^ n) φ - φ)) atTop (𝓝 (l g φ))) : iiL p r l := by
  let := moduleTopology ℂ_[p] (End ℂ_[p] W)
  have : IsModuleTopology ℂ_[p] (End ℂ_[p] W) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing ℂ_[p] (End ℂ_[p] W)
  let e := (finBasis ℂ_[p] W).constr (M' := W) ℂ_[p]
  have : T2Space (End ℂ_[p] W) := .of_injective_continuous e.symm.injective (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap)
  refine iiL_of_tendsto_algebra r l fun g => ?_
  have := (e.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp (show Tendsto (fun n : ℕ => e.symm (((p : ℂ_[p]) ^ n)⁻¹ • (r (g ^ p ^ n) - 1))) atTop (𝓝 (e.symm (l g))) from tendsto_pi_nhds.2 fun i => h g _)
  simpa only [Function.comp_def, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using this
variable {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {ψ : U →* ℂ_[p]}
theorem continuous_and_cocycle_of_mem_Zc₃ {c : U → ℂ_[p]} (m : c ∈ ContinuousTwistedCocycles ψ) : Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  induction m using Submodule.span_induction with
  | mem _ a => exact a
  | zero => exact ⟨continuous_const, by simp⟩
  | add _ _ _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  | smul t _ _ a => exact ⟨a.1.const_smul t, fun u v => by simp only [Pi.smul_apply, a.2, smul_eq_mul]; ring⟩
def zeroExtensionFromSubgroup (c : U → ℂ_[p]) : Q → ℂ_[p] := Function.extend (↑) c 0
section
omit [TopologicalSpace Q]
theorem zeroExtensionFromSubgroup_coe (c : U → ℂ_[p]) (y : U) : zeroExtensionFromSubgroup c y = c y := Subtype.val_injective.extend_apply _ _ _
theorem zeroExtensionFromSubgroup_of_not_mem (c : U → ℂ_[p]) {y} (n : y ∉ U) : zeroExtensionFromSubgroup c y = 0 := Function.extend_apply' _ _ _ fun ⟨z, e⟩ => n (e ▸ z.2)
variable (ψ) in
def iiK : Subgroup (MulAut Q) where
  carrier := {k | ∀ y, zeroExtensionFromSubgroup ψ (k y) = zeroExtensionFromSubgroup ψ y}
  mul_mem' a b y := (a _).trans (b y)
  one_mem' _ := rfl
  inv_mem' {k} a y := (a _).symm.trans (by simp)
theorem apply_mem_of_mem_characterStabilizer {k} (m : k ∈ iiK ψ) (y : U) : k y ∈ U := by_contra fun n => ((Group.isUnit y).map ψ).ne_zero ((zeroExtensionFromSubgroup_coe _ y).symm.trans ((m y).symm.trans (zeroExtensionFromSubgroup_of_not_mem _ n)))
theorem le_characterStabilizer_of_Kp {K : Subgroup (MulAut Q)} (h : PreservesCharacter K ψ) : K ≤ iiK ψ := fun k m y => by
  by_cases o : y ∈ U
  · obtain ⟨z, a, b⟩ := h k m ⟨y, o⟩
    exact (congrArg _ a.symm).trans ((zeroExtensionFromSubgroup_coe ψ z).trans (b.trans (zeroExtensionFromSubgroup_coe _ ⟨y, o⟩).symm))
  · refine (zeroExtensionFromSubgroup_of_not_mem _ fun q => o ?_).trans (zeroExtensionFromSubgroup_of_not_mem _ o).symm
    obtain ⟨z, a, -⟩ := h _ (inv_mem m) ⟨_, q⟩
    simpa [a] using z.2
end
theorem exists_cocycle_zeroExtension_comp {k} (m : k ∈ iiK ψ) (ck : Continuous k) (c : ContinuousTwistedCocycles ψ) : ∃ d : ContinuousTwistedCocycles ψ, zeroExtensionFromSubgroup c.1 ∘ k = zeroExtensionFromSubgroup d.1 := by
  refine ⟨⟨fun y => c.1 ⟨_, apply_mem_of_mem_characterStabilizer m y⟩, Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₃ c.2).1.comp ((ck.comp continuous_subtype_val).subtype_mk _), fun u v => ?_⟩⟩, funext fun y => ?_⟩
  · rw [← zeroExtensionFromSubgroup_coe ψ u, ← m, zeroExtensionFromSubgroup_coe ψ ⟨_, apply_mem_of_mem_characterStabilizer m u⟩, ← (continuous_and_cocycle_of_mem_Zc₃ c.2).2]
    exact congrArg c.1 (Subtype.ext (map_mul k _ _))
  by_cases o : y ∈ U
  · exact (zeroExtensionFromSubgroup_coe _ ⟨_, apply_mem_of_mem_characterStabilizer m ⟨y, o⟩⟩).trans (zeroExtensionFromSubgroup_coe (fun y => c.1 ⟨_, apply_mem_of_mem_characterStabilizer m y⟩) ⟨y, o⟩).symm
  · exact (zeroExtensionFromSubgroup_of_not_mem _ fun q => o (by simpa using apply_mem_of_mem_characterStabilizer (inv_mem m) ⟨_, q⟩)).trans (zeroExtensionFromSubgroup_of_not_mem _ o).symm
variable [IsTopologicalGroup Q] {N : Subgroup Q} (cr : IsOpenCharacteristicSubgroup N) (le : N ≤ ψ.ker.map U.subtype)
include cr le
theorem Pq_zeroExtension_cocycle (op : IsOpen (U : Set Q)) (c : ContinuousTwistedCocycles ψ) : IsPolynomialAlongLayer (zeroExtensionFromSubgroup c.1) := by
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, N, 2, cr, fun l n m => funext fun y => ?_⟩
  · by_cases o : y ∈ U
    · exact (op.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, o⟩)).1 ((continuous_and_cocycle_of_mem_Zc₃ c.2).1.congr fun z => (zeroExtensionFromSubgroup_coe _ z).symm).continuousAt
    · exact continuousAt_const.congr (mem_of_superset ((U.isClosed_of_isOpen op).isOpen_compl.mem_nhds o) fun z q => (zeroExtensionFromSubgroup_of_not_mem _ q).symm)
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 n
  obtain ⟨a, -, rfl⟩ := le (m a (by simp))
  obtain ⟨b, b1, rfl⟩ := le (m b (by simp))
  change zeroExtensionFromSubgroup c.1 (b * (a * y)) - zeroExtensionFromSubgroup c.1 (a * y) - (zeroExtensionFromSubgroup c.1 (b * y) - zeroExtensionFromSubgroup c.1 y) = 0
  by_cases o : y ∈ U
  · lift y to U using o
    simp only [← Subgroup.coe_mul, zeroExtensionFromSubgroup_coe, (continuous_and_cocycle_of_mem_Zc₃ c.2).2 b, show ψ b = 1 from b1]
    ring
  · have k : ∀ (a : U) y, y ∉ U → a * y ∉ U := fun a y o q => o ((U.mul_mem_cancel_left a.2).1 q)
    simp only [zeroExtensionFromSubgroup_of_not_mem _ o, zeroExtensionFromSubgroup_of_not_mem _ (k _ _ o), zeroExtensionFromSubgroup_of_not_mem _ (k _ _ (k _ _ o)), sub_self]
theorem exists_pow_mem_characterStabilizer [CompactSpace Q] {g : MulAut Q} (ct : ∀ n : ℕ, Continuous ⇑(g ^ n)) : ∃ m : ℕ, m ≠ 0 ∧ g ^ m ∈ iiK ψ := by
  have := N.quotient_finite_of_isOpen cr.1
  have k : ∀ y z : Q, (y : Q ⧸ N) = z → zeroExtensionFromSubgroup ψ y = zeroExtensionFromSubgroup ψ z := fun y z e => by
    obtain ⟨a, a1, e⟩ := le (QuotientGroup.eq.1 e)
    obtain rfl : z = y * a := (eq_inv_mul_iff_mul_eq.1 e).symm
    by_cases o : y ∈ U
    · lift y to U using o
      rw [← Subgroup.coe_mul, zeroExtensionFromSubgroup_coe, zeroExtensionFromSubgroup_coe, map_mul, show ψ a = 1 from a1, mul_one]
    · rw [zeroExtensionFromSubgroup_of_not_mem _ o, zeroExtensionFromSubgroup_of_not_mem _ fun q => o ((U.mul_mem_cancel_right a.2).1 q)]
  have j : ∀ (n : ℕ) (y : Q), ((g ^ n) (y : Q ⧸ N).out : Q ⧸ N) = (g ^ n) y := fun n y => QuotientGroup.eq.2 (by
    rw [← map_inv, ← map_mul]; exact cr.2 _ (ct n) _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))
  obtain ⟨n, n', lt, e⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := fun (n : ℕ) (q : Q ⧸ N) => ((g ^ n) q.out : Q ⧸ N)) fun _ => Set.mem_univ _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' lt.le
  refine ⟨m, by omega, fun y => k _ _ ?_⟩
  obtain ⟨y, rfl⟩ := (g ^ n).surjective y
  rw [← MulAut.mul_apply, ← pow_add, ← j, ← j n]
  exact (congrFun e _).symm
end ProPGrothendieck.VirtuallySolubleAction
