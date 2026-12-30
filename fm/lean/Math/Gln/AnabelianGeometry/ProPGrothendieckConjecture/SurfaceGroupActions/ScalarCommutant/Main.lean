import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.BoundedTraces

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (s3O s3_X mk_cl)
open scoped Classical
theorem scalarCommutant_LE (rp : FamiliesFromGenerators₂) : CharacterLineExists := by
  intro p _ Y M o
  have pp : p.Prime := Fact.out
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 pp.ne_zero
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  constructor
  · let α (ζ : rootsOfUnity p ℂ_[p]) (i : M.C.I) : Matrix M.C.I M.C.I (PS p Unit) := .of fun k l =>
      if k = .inl o ∧ i = l then (if l = .inl o then (ζ.1 : ℂ_[p]) • (1 + X ()) else (p : ℂ_[p]) • 1) else (1 : Matrix _ _ _) k l
    have C1 : ∀ c : ℂ_[p], ‖c‖ ≤ 1 → ∀ f ∈ s3O p Unit, c • f ∈ s3O p Unit := fun c h f m I => by
      rw [map_smul, norm_smul]; exact mul_le_one₀ h (norm_nonneg _) (m I)
    choose ρ r1 r2 using fun ζ => (rp.1 p Y Unit M.C.I (α ζ ∘ M.e.symm) fun i k l I => by
      have z : ‖(ζ.1 : ℂ_[p]) - 1‖ < 1 := PadicSimpsonCocycles.kf_root (m := 1) (by rw [pow_one]; exact (mem_rootsOfUnity' _ _).1 ζ.2)
      have z1 : ‖(ζ.1 : ℂ_[p])‖ ≤ 1 := by simpa using (IsUltrametricDist.norm_add_le_max (ζ.1 - 1 : ℂ_[p]) 1).trans (max_le z.le norm_one.le)
      refine ⟨(show α ζ (M.e.symm i) k l ∈ s3O p Unit from ?_) I, show ‖constantCoeff ((α ζ (M.e.symm i) - 1) k l)‖ < 1 from ?_⟩
      · simp only [α, of_apply, one_apply]
        split_ifs
        exacts [C1 _ z1 _ (add_mem (one_mem _) (s3_X _)), C1 _ p1.le _ (one_mem _), one_mem _, zero_mem _]
      · simp only [α, of_apply, one_apply, Matrix.sub_apply]
        split_ifs <;> simp_all).exists
    replace r2 : ∀ ζ i, ρ ζ (M.z i) = α ζ i := fun ζ i => (congrFun (r2 ζ) (M.e i)).trans (by simp)
    have t : ∀ ζ k, k ≠ .inl o → ∀ y l, ρ ζ y k l = (1 : Matrix _ _ _) k l := fun ζ k h => mem_closed_submonoid_of_generators₂ Y.pro Y.fr ⟨⟨{y | ∀ l, ρ ζ y k l = (1 : Matrix _ _ _) k l}, fun {x y} s t l => by
      rw [map_mul, mul_apply, ← t l]; simp only [s _]; exact congrFun₂ (one_mul (ρ ζ y)) k l⟩, by simp⟩ (by
        show IsClosed {y | ∀ l, ρ ζ y k l = _}
        rw [Set.ofPred_forall]; exact isClosed_iInter fun l => mk_cl (fun I => (r1 ζ k l I).1) fun _ => continuous_const) fun i l => by
          obtain ⟨i, rfl⟩ := M.e.surjective i
          exact (congrFun₂ (r2 ζ i) k l).trans (if_neg fun e => h e.1)
    have m : ∀ ζ x y l, ρ ζ (x * y) (.inl o) l = (if l = .inl o then 0 else ρ ζ x (.inl o) l) + ρ ζ x (.inl o) (.inl o) * ρ ζ y (.inl o) l := fun ζ x y l => by
      rw [map_mul, mul_apply, ← Finset.sum_erase_add _ _ (Finset.mem_univ (.inl o)), Finset.sum_congr rfl fun k h => by rw [t ζ k (Finset.ne_of_mem_erase h)]]
      simp [one_apply]
    refine ⟨⟨fun ζ => ⟨⟨(ρ ζ · (.inl o) (.inl o)), by simp⟩, fun x y => by simpa using m ζ x y (.inl o)⟩, fun ζ k y => (p : ℂ_[p])⁻¹ • ρ ζ y (.inl o) k.1,
      fun ζ I => ⟨(r1 ζ _ _ I).1, fun k => (r1 ζ _ _ I).1.const_smul (p : ℂ_[p])⁻¹⟩, fun ζ i => ⟨?_, fun k => ?_⟩, fun ζ k x y => ?_⟩⟩
    · show ρ ζ (M.z i) _ _ = _
      rw [r2]; simp [α]
    · simp only [r2, α, of_apply, true_and, if_neg k.2, one_apply_ne' k.2]
      split_ifs <;> simp [p0]
    · simp only [m, if_neg k.2, smul_add, mul_smul_comm]; rfl
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := Y.fr (Multiplicative (ZMod p)) (.of_card (n := 1) (by simp)) fun i => if i = M.e (.inl o) then .ofAdd 1 else 1
  have a : ∀ i ≠ .inl o, M.z i ∈ t.ker := fun i h => (congrFun t2 (M.e i)).trans (if_neg (M.e.injective.ne h))
  refine ⟨t.ker, ⟨inferInstance, ?_, t1.isOpen_fiber 1, o, a⟩, a⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 fun s => ⟨Y.z (M.e (.inl o)) ^ s.toAdd.val, by
    rw [map_pow, show t _ = .ofAdd 1 from (congrFun t2 _).trans (if_pos rfl), ← ofAdd_nsmul]; simp⟩]
  simp
theorem scalarCommutantLevelExists_of_nonsplit (le : CharacterLineExists) (ir : IR) (ns : NoIntertwinersOfSpanning) (ts : NonsplitExtensionExists) (ct : CharacterLineNonsplitStatement) : ScalarCommutantLevelExists := by
  intro p _ Y M
  obtain ⟨o, h⟩ := ir p Y M
  obtain ⟨⟨L⟩, V, v1, v2⟩ := le p Y M o
  have pp : p.Prime := Fact.out
  have : NeZero (p : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 pp.ne_zero⟩
  obtain ⟨ζ, e⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  have n : e.toRootsOfUnity ≠ 1 := fun a => e.ne_one pp.one_lt (by simpa using congrArg (fun x => (x.1 : ℂ_[p])) a)
  obtain ⟨l, -, s⟩ := ts p Y M o L (h L) (ns p Y M o L (h L)) _ n
  exact ⟨V, v1, ct p Y M o L V _ l v1 v2 (h L) (ns p Y M o L (h L)) n s⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
