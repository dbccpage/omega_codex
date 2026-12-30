import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.LayerPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (FrattiniTowerStep t0_mem u_n)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U V : Subgroup Y.Q}
theorem mem_span_integral_forms_vanishing (o : IsOpen (U : Set Y.Q)) {K : Subgroup Y.Q} {f : Y.Q → ℂ_[p]} (hf : IsZeroExtendedHom U f) (k : ∀ y ∈ K, f y = 0) :
    f ∈ Submodule.span ℂ_[p] {φ | ∃ g : Y.Q → ℤ_[p], IsZeroExtendedHom U g ∧ (∀ y ∈ K, g y = 0) ∧ φ = zC p ∘ g} := by
  classical
  obtain ⟨h, x, l, -, B⟩ := exists_surface_generators_dual_basis Y o
  let E : Submodule ℚ_[p] ℂ_[p] := Submodule.span ℚ_[p] (Set.range fun i => f (x i))
  have : FiniteDimensional ℚ_[p] E := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  let b := Module.finBasis ℚ_[p] E
  let F : Fin h ⊕ Fin h → E := fun i => ⟨f (x i), Submodule.subset_span ⟨i, rfl⟩⟩
  let Z : Y.Q → E := fun y => ∑ i, (l i y).1 • F i
  have fy : ∀ y, f y = (Z y : ℂ_[p]) := fun y => by
    rw [B.2 f hf y, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def (l i y).1 (f (x i))).symm
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun ij : (Fin h ⊕ Fin h) × Fin (Module.finrank ℚ_[p] E) => b.repr (F ij.1) ij.2
  choose A hA using hr
  have hA' : ∀ i j, (A (i, j)).1 = r.1.1 * b.repr (F i) j := fun i j => hA (i, j)
  let g : Fin (Module.finrank ℚ_[p] E) → Y.Q → ℤ_[p] := fun j => ∑ i, A (i, j) • l i
  have hg : ∀ j, IsZeroExtendedHom U (g j) := fun j => Ho_of_mem_span (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (B.1 i).1))
  have gq : ∀ j y, (g j y).1 = r.1.1 * b.repr (Z y) j := fun j y => by
    simp only [g, Z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.mul_sum]
    refine (map_sum PadicInt.Coe.ringHom _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (map_mul PadicInt.Coe.ringHom _ _).trans ?_
    rw [show PadicInt.Coe.ringHom (A (i, j)) = _ from hA' i j]
    exact (mul_assoc r.1.1 (b.repr (F i) j) (l i y).1).trans (congrArg _ (mul_comm _ _))
  have r0 : algebraMap ℚ_[p] ℂ_[p] r.1.1 ≠ 0 := (map_ne_zero _).2 fun o => nonZeroDivisors.coe_ne_zero r (Subtype.ext o)
  have e : f = ∑ j, ((algebraMap ℚ_[p] ℂ_[p] r.1.1)⁻¹ * (b j : ℂ_[p])) • (zC p ∘ g j) := funext fun y => by
    rw [fy y, ← b.sum_repr (Z y), Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, Function.comp, show zC p (g j y) = algebraMap ℚ_[p] ℂ_[p] (g j y).1 from rfl, gq, map_mul, Submodule.coe_smul, Algebra.smul_def]
    field_simp
  rw [e]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g j, hg j, fun y m => Subtype.ext (by
    rw [gq, show Z y = 0 from Subtype.ext ((fy y).symm.trans (k y m))]; simp), rfl⟩)
theorem sq_dvd_relIndex_of_independent_forms {f f' : Y.Q → ZMod p} (a : IsZeroExtendedHom V f) (a' : IsZeroExtendedHom V f') {W : Subgroup Y.Q} (hW : ∀ y ∈ W, f y = 0 ∧ f' y = 0) {y z} (hy : y ∈ V) (hz : z ∈ V) (ne : f y * f' z ≠ f z * f' y) :
    p ^ 2 ∣ W.relIndex V := by
  let Φ : V →* Multiplicative (ZMod p × ZMod p) := MonoidHom.mk' (fun v => .ofAdd (f v, f' v)) fun u v => congrArg Multiplicative.ofAdd (Prod.ext (a.2.2 _ u.2 _ v.2) (a'.2.2 _ u.2 _ v.2))
  obtain ⟨d, hd⟩ : ∃ d, d = f y * f' z - f z * f' y := ⟨_, rfl⟩
  have d0 : d ≠ 0 := hd ▸ sub_ne_zero.2 ne
  have sj : Function.Surjective Φ := fun w => by
    obtain ⟨c, c'⟩ : ∃ c c', w = .ofAdd (c, c') := ⟨w.toAdd.1, w.toAdd.2, rfl⟩
    obtain ⟨c', rfl⟩ := c'
    refine ⟨⟨y, hy⟩ ^ ((c * f' z - c' * f z) / d).val * ⟨z, hz⟩ ^ ((c' * f y - c * f' y) / d).val, congrArg Multiplicative.ofAdd (Prod.ext ?_ ?_)⟩
    · change f (y ^ _ * z ^ _) = c
      rw [a.2.2 _ (pow_mem hy _) _ (pow_mem hz _), u_n a hy, u_n a hz, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      field_simp
      rw [hd]; ring
    · change f' (y ^ _ * z ^ _) = c'
      rw [a'.2.2 _ (pow_mem hy _) _ (pow_mem hz _), u_n a' hy, u_n a' hz, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      field_simp
      rw [hd]; ring
  have le : W.subgroupOf V ≤ Φ.ker := fun v hv => MonoidHom.mem_ker.2 (congrArg Multiplicative.ofAdd (Prod.ext (hW _ (Subgroup.mem_subgroupOf.1 hv)).1 (hW _ (Subgroup.mem_subgroupOf.1 hv)).2))
  have ik : Φ.ker.index = p ^ 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 sj, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]
  exact ik ▸ Subgroup.index_dvd_of_le le
end ProPGrothendieck.SO.A.B
