import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorActionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Assembly.Rank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.EquivariantExtension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.GroupElements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.T0 AbsoluteGrothendieck.UniformWeightSurfaceGroups Matrix
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gr_dom (h : ℕ) : IsDomain (padicIntMvPowerSeries p h) := NoZeroDivisors.to_isDomain _

def generatorIntersectionForm {g : ℕ} (x y : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]) : ℤ_[p] :=
  ∑ i : Fin g, (x (ProPSurfaceGroupDuality.ga i) * y (ProPSurfaceGroupDuality.gb i) - x (ProPSurfaceGroupDuality.gb i) * y (ProPSurfaceGroupDuality.ga i))

theorem generatorIntersectionForm_nondegenerate {g : ℕ} (x : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]) (h : ∀ y, generatorIntersectionForm x y = 0) : x = 0 := by
  classical
  funext j
  rcases j with i | i | c
  · have := h (Pi.single (ProPSurfaceGroupDuality.gb i) 1)
    simpa [generatorIntersectionForm, Pi.single_apply] using this
  · have := h (Pi.single (ProPSurfaceGroupDuality.ga i) 1)
    simpa [generatorIntersectionForm, Pi.single_apply] using this
  · exact c.elim0

theorem generatorIntersectionForm_add_right {g : ℕ} (x y y' : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]) : generatorIntersectionForm x (y + y') = generatorIntersectionForm x y + generatorIntersectionForm x y' := by
  simp only [generatorIntersectionForm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem generatorIntersectionForm_smul_right {g : ℕ} (c : ℤ_[p]) (x y : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]) : generatorIntersectionForm x (c • y) = c * generatorIntersectionForm x y := by
  simp only [generatorIntersectionForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem generatorIntersectionForm_sub_left {g : ℕ} (x x' y : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]) : generatorIntersectionForm (x - x') y = generatorIntersectionForm x y - generatorIntersectionForm x' y := by
  simp only [generatorIntersectionForm, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem generatorIntersectionForm_sub_right {g : ℕ} (x y y' : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]) : generatorIntersectionForm x (y - y') = generatorIntersectionForm x y - generatorIntersectionForm x y' := by
  simp only [generatorIntersectionForm, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem generatorIntersectionForm_smul_left {g : ℕ} (c : ℤ_[p]) (x y : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]) : generatorIntersectionForm (c • x) y = c * generatorIntersectionForm x y := by
  simp only [generatorIntersectionForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem generatorIntersectionForm_zero_right {g : ℕ} (x : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]) : generatorIntersectionForm x 0 = 0 := by
  simp [generatorIntersectionForm]

theorem gr_th_cc {h : ℕ} (a : Fin h → ℤ_[p]) : MvPowerSeries.constantCoeff (th p a) = 1 := DeterminantFactorization.IntegralLogarithm₃.grp_cc a
theorem gr_th_add {h : ℕ} (a b : Fin h → ℤ_[p]) : th p (a + b) = th p a * th p b := DeterminantFactorization.IntegralLogarithm₃.grp_add_eq_mul a b
theorem gr_th_zero {h : ℕ} : th p (0 : Fin h → ℤ_[p]) = 1 := DeterminantFactorization.IntegralLogarithm₃.grp_zero_eq_one

theorem gr_eps_inv {h : ℕ} (a : padicIntMvPowerSeries p h) :
    MvPowerSeries.constantCoeff (UniformWeightSurfaceGroups.inv p h a) = MvPowerSeries.constantCoeff a := by
  have ha0 : ∀ i : Fin h, MvPowerSeries.constantCoeff
      (DeterminantFactorization.grp p (-(Pi.single i 1 : Fin h → ℤ_[p])) - 1) = 0 := fun i => by
    rw [map_sub, DeterminantFactorization.IntegralLogarithm₃.grp_cc, map_one, sub_self]
  have ha := MvPowerSeries.hasSubst_of_constantCoeff_zero ha0
  unfold UniformWeightSurfaceGroups.inv DeterminantFactorization.push
  have e : a = (a - MvPowerSeries.C (MvPowerSeries.constantCoeff a)) +
      MvPowerSeries.C (MvPowerSeries.constantCoeff a) := by ring
  have h0 : MvPowerSeries.constantCoeff (a - MvPowerSeries.C (MvPowerSeries.constantCoeff a)) = 0 := by
    rw [map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  conv_lhs => rw [e]
  rw [MvPowerSeries.subst_add ha, MvPowerSeries.subst_C, map_add,
    MvPowerSeries.constantCoeff_subst_eq_zero ha ha0 h0, MvPowerSeries.constantCoeff_C, zero_add]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {ρ : H0 →* MulAut F} {W V : Subgroup F} (L : SurfaceTowerFloor p ρ W)

theorem gr_u (j : ProPSurfaceGroupDuality.Gen L.g 0) : (L.u j : padicIntMvPowerSeries p L.h) = th p (L.ab (L.s j)) := by
  show ((L.ψ (L.s j) : (padicIntMvPowerSeries p L.h)ˣ) : padicIntMvPowerSeries p L.h) = _
  exact L.ψ_eq _

theorem gr_iota_u (A : Act L V) (j : ProPSurfaceGroupDuality.Gen L.g 0) : A.ι (L.u j) = (((L.u j)⁻¹ : (padicIntMvPowerSeries p L.h)ˣ) : padicIntMvPowerSeries p L.h) := by
  apply Units.eq_inv_of_mul_eq_one_left
  rw [gr_u, A.ι_th, ← gr_th_add]
  simp only [add_neg_cancel, neg_add_cancel]
  exact gr_th_zero

theorem gr_inv_rel (A : Act L V) : (fun j => UniformWeightSurfaceGroups.inv p L.h (L.rel j)) = ProPSurfaceGroupDuality.rho L.u⁻¹ := by
  have hb := (ProPSurfaceGroupDuality.leafBaseOverGaussField_holds.1 (padicIntMvPowerSeries p L.h) (padicIntMvPowerSeries p L.h) A.ι.toRingHom L.g 0 L.u L.u⁻¹ (surfaceRelator_floor_units_eq_one L)
    (fun s => gr_iota_u L A s)).1
  rw [hb]
  funext j
  show _ = A.ι (L.rel j)
  rw [A.ι_eq]

theorem gr_b_rel (A : Act L V) (z : L.P) : L.b z L.rel = -(L.d z) := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ (padicIntMvPowerSeries p L.h) L.g 0 L.u (surfaceRelator_floor_units_eq_one L)
  show ProPSurfaceGroupDuality.bf L.u z (fun j => UniformWeightSurfaceGroups.inv p L.h (L.rel j)) = -(ProPSurfaceGroupDuality.bd L.u ⬝ᵥ z)
  rw [gr_inv_rel L A]
  exact h7 z

theorem surfaceRelator_one₂ (g : ℕ) : ProPSurfaceGroupDuality.surfaceRelator₄ (1 : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]ˣ) = 1 := by
  simp [ProPSurfaceGroupDuality.surfaceRelator₄]

theorem gr_rho_one (g : ℕ) : ProPSurfaceGroupDuality.rho (1 : ProPSurfaceGroupDuality.Gen g 0 → ℤ_[p]ˣ) = 0 := by
  obtain ⟨-, -, -, -, -, h6, -, -, -, h10⟩ := ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ ℤ_[p] g 0 1 (surfaceRelator_one₂ g)
  apply generatorIntersectionForm_nondegenerate
  intro y
  have e := h6 y
  rw [h10 rfl] at e
  unfold generatorIntersectionForm
  rw [e]
  simp [ProPSurfaceGroupDuality.bd, dotProduct]

theorem gr_cc_u (s : ProPSurfaceGroupDuality.Gen L.g 0) :
    MvPowerSeries.constantCoeff (L.u s : padicIntMvPowerSeries p L.h) = (((1 : ProPSurfaceGroupDuality.Gen L.g 0 → ℤ_[p]ˣ) s : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [gr_u, gr_th_cc]
  simp

theorem gr_eps_rel : (fun j => MvPowerSeries.constantCoeff (L.rel j)) = 0 := by
  have hb := (ProPSurfaceGroupDuality.leafBaseOverGaussField_holds.1 (padicIntMvPowerSeries p L.h) ℤ_[p] MvPowerSeries.constantCoeff L.g 0 L.u 1 (surfaceRelator_floor_units_eq_one L)
    (gr_cc_u L)).1
  rw [show (0 : ProPSurfaceGroupDuality.Gen L.g 0 → ℤ_[p]) = ProPSurfaceGroupDuality.rho 1 from (gr_rho_one L.g).symm, hb]
  rfl

theorem gr_eps_b (z w : L.P) : MvPowerSeries.constantCoeff (L.b z w) =
    generatorIntersectionForm (fun j => MvPowerSeries.constantCoeff (z j)) (fun j => MvPowerSeries.constantCoeff (w j)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10⟩ := ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ ℤ_[p] L.g 0 1 (surfaceRelator_one₂ L.g)
  have hb := (ProPSurfaceGroupDuality.leafBaseOverGaussField_holds.1 (padicIntMvPowerSeries p L.h) ℤ_[p] MvPowerSeries.constantCoeff L.g 0 L.u 1 (surfaceRelator_floor_units_eq_one L)
    (gr_cc_u L)).2.2
  have e1 : MvPowerSeries.constantCoeff (L.b z w) = ProPSurfaceGroupDuality.bf 1 (fun j => MvPowerSeries.constantCoeff (z j))
      (fun j => MvPowerSeries.constantCoeff (UniformWeightSurfaceGroups.inv p L.h (w j))) := by
    unfold SurfaceTowerFloor.b ProPSurfaceGroupDuality.bf
    rw [RingHom.map_dotProduct, hb]
    congr 1
    funext i
    exact RingHom.map_mulVec _ _ _ i
  rw [e1, h10 rfl]
  simp only [gr_eps_inv, generatorIntersectionForm]

theorem gr_b_add_left (z z' w : L.P) : L.b (z + z') w = L.b z w + L.b z' w := by
  simp only [SurfaceTowerFloor.b, ProPSurfaceGroupDuality.bf, Matrix.mulVec_add, dotProduct_add]

theorem gr_b_smul_left (a : padicIntMvPowerSeries p L.h) (z w : L.P) : L.b (a • z) w = a * L.b z w := by
  simp only [SurfaceTowerFloor.b, ProPSurfaceGroupDuality.bf, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem gr_b_sum_left {ι : Type} (s : Finset ι) (c : ι → padicIntMvPowerSeries p L.h) (k : ι → L.P) (w : L.P) :
    L.b (∑ i ∈ s, c i • k i) w = ∑ i ∈ s, c i * L.b (k i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SurfaceTowerFloor.b, ProPSurfaceGroupDuality.bf]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gr_b_add_left, gr_b_smul_left, ih]

theorem gr_b_add_right (A : Act L V) (z w w' : L.P) : L.b z (w + w') = L.b z w + L.b z w' := by
  unfold SurfaceTowerFloor.b ProPSurfaceGroupDuality.bf
  simp only [← A.ι_eq, Pi.add_apply, map_add]
  show ((fun j => A.ι (w j)) + (fun j => A.ι (w' j))) ⬝ᵥ _ = _
  rw [add_dotProduct]

theorem gr_b_smul_right (A : Act L V) (a : padicIntMvPowerSeries p L.h) (z w : L.P) : L.b z (a • w) = A.ι a * L.b z w := by
  unfold SurfaceTowerFloor.b ProPSurfaceGroupDuality.bf
  simp only [← A.ι_eq, Pi.smul_apply, smul_eq_mul, map_mul]
  show (A.ι a • fun j => A.ι (w j)) ⬝ᵥ _ = _
  rw [smul_dotProduct, smul_eq_mul]

def chainBoundaryLinear : L.P →ₗ[padicIntMvPowerSeries p L.h] padicIntMvPowerSeries p L.h where
  toFun := L.d
  map_add' := fun z w => by simp only [SurfaceTowerFloor.d, dotProduct_add]
  map_smul' := fun a z => by simp only [SurfaceTowerFloor.d, dotProduct_smul, smul_eq_mul, RingHom.id_apply]

theorem boundary_chainSpan_eq_zero (A : Act L V) (N : Subgroup F) (hN : ∀ y ∈ N, L.ab y = 0) : ∀ z ∈ L.ChainSpan N, L.d z = 0 := by
  intro z hz
  have : L.ChainSpan N ≤ LinearMap.ker (chainBoundaryLinear L) := by
    unfold SurfaceTowerFloor.ChainSpan
    rw [Submodule.span_le]
    rintro k ⟨y, hy, hk⟩
    show L.d k = 0
    rw [← A.degree_class, (A.Related_iff_class_eq y k).1 hk, A.degree_distinguished_class, hN _ hy]
    exact sub_eq_zero.2 gr_th_zero
  exact this hz

theorem relation_mem_chainSpan (A : Act L V) (N : Subgroup F) : L.rel ∈ L.ChainSpan N := by
  apply Submodule.subset_span
  refine ⟨1, N.one_mem, (A.Related_iff_class_eq 1 L.rel).2 ?_⟩
  rw [action_cocycle_map_one A]
  show (Submodule.span (padicIntMvPowerSeries p L.h) {L.rel}).mkQ L.rel = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_span_singleton_self _

theorem mem_chainSpan_of_class_eq (A : Act L V) (N : Subgroup F) {y : W} (hy : (y : F) ∈ N) {k : L.P} (hk : cl L k = A.D y) :
    k ∈ L.ChainSpan N :=
  Submodule.subset_span ⟨y, hy, (A.Related_iff_class_eq y k).2 hk⟩

end
end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
