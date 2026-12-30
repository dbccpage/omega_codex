import Gln.GaussianModel.AllRanks.Statement
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LocalComponents

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField Filter Topology 𝔸 FormsOfAllRanks.Statement
open GaussianFoundations.Ideles (Adele arch)
open scoped SchwartzMap Classical
variable {n : ℕ} {ι : Type} [Fintype ι]

theorem ideleNorm_eq {E : Type} [Field E] [NumberField E] (x : GaussianFoundations.Ideles.Idele E) : ideleNorm x = GaussianFoundations.Ideles.inorm x := rfl

theorem isTest_mul (A : 𝓢(Euc ι, ℂ)) {B : (ι → 𝔸f) → ℂ} (l : IsLocallyConstant B) (c : HasCompactSupport B) :
    Test.IsTest fun x => A (real x) * B (finite x) := by
  have : ∀ᶠ y in 𝓝 0, ∀ x ∈ tsupport B, B (x + y) = B x := c.eventually_forall_of_forall_eventually fun x _ =>
    (((l.comp_continuous (continuous_snd.add continuous_fst)).eventually_eq (0, x)).and ((l.comp_continuous continuous_snd).eventually_eq (0, x))).mono
      fun p e => by simp_all
  rw [nhds_pi] at this
  obtain ⟨I, -, V, near, sub⟩ := mem_pi.1 this
  choose M ne small using fun i => hasBasis_multiples.mem_iff.1 (near i)
  obtain ⟨N, nz, h⟩ := (divisible_ne_zero.and (eventually_all.2 fun i =>
    (divisible_dvd (ne i)).and (eventually_subset_multiples (c.image (continuous_apply i))))).exists
  have key {x y} (m : y - x ∈ lattice ι N) (z : B x ≠ 0) : B y = B x := by
    simpa using sub (a := y - x) (fun i _ => small i (multiples_le_of_dvd (h i).1 (mem_lattice.1 m i))) x (subset_tsupport _ z)
  refine ⟨⟨N, nz, fun z => mem_lattice.2 fun i => (h i).2 _ ⟨_, subset_tsupport _ (right_ne_zero_of_mul z), rfl⟩, fun {x y} e m => ?_⟩,
    fun y => ⟨B y • A, by simp [mul_comm]⟩⟩
  have a := key m
  have b := key (sub_mem_comm_iff.1 m)
  rw [e, show B (finite x) = B (finite y) by clear * - a b; grind]

variable [HasField n]

theorem adeleInclusion_zero_one : adeleInclusion n (0, 1) = (0, 1) := by
  refine GaussianFoundations.Ideles.Adele.ext (((arch_adeleInclusion n (0, 1)).trans (map_zero _)).trans (InfiniteAdeleRing.ringEquiv_mixedSpace _).map_zero.symm) fun v => ?_
  obtain ⟨p, -, -, h⟩ := Restrict.exists_below v
  have z := (h ((0, 1) - 1)).2 (by simp)
  rwa [map_sub, map_sub, map_one, map_one, sub_eq_zero] at z

def columnsEquiv : (Fin (frank n) → Fin (frank n) → Adele (Fld n)) ≃ₜ (Fin n × Fin (frank n) → 𝔸) where
  toFun X p := adelicCoordinates n (X · p.2) p.1
  invFun x i j := (adelicCoordinates n).symm (fun l => x (l, j)) i
  left_inv X := funext₂ fun i j => congrFun ((adelicCoordinates n).symm_apply_apply (X · j)) i
  right_inv x := funext fun p => congrFun ((adelicCoordinates n).apply_symm_apply fun l => x (l, p.2)) p.1
  continuous_toFun := continuous_pi fun p => (continuous_apply p.1).comp ((continuous_adelicCoordinates₃ n).comp (by fun_prop))
  continuous_invFun := continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp ((continuous_adelicCoordinates_symm n).comp (by fun_prop))

theorem columnsEquiv_finite (X : Fin (frank n) → Fin (frank n) → Adele (Fld n)) :
    columnsEquiv (n := n) (fun i j => (0, (X i j).2)) = fun p => (0, (columnsEquiv X p).2) := funext fun p => by
  refine .trans (congrArg (adelicCoordinates n · p.1) (funext fun i => ?_)) ((congrFun (adelicCoordinates_smul n (0, 1) (X · p.2)) p.1).trans (Prod.ext (zero_mul _) (one_mul _)))
  rw [adeleInclusion_zero_one]
  exact (Prod.ext (zero_mul _) (one_mul _)).symm

set_option synthInstance.maxHeartbeats 200000 in
def entriesEquiv : Euc (Fin n × Fin (frank n)) ≃L[ℝ] Fin (frank n) → Fin (frank n) → mixedEmbedding.mixedSpace (Fld n) := LinearEquiv.toContinuousLinearEquiv
  { toFun x i j := (realVectorCoords n).symm (fun l => x (l, j)) i
    invFun X := WithLp.toLp 2 fun p => realVectorCoords n (X · p.2) p.1
    map_add' x y := funext₂ fun i j => congrFun ((realVectorCoords n).symm.map_add (fun l => x (l, j)) fun l => y (l, j)) i
    map_smul' c x := funext₂ fun i j => congrFun ((realVectorCoords n).symm.map_smul c fun l => x (l, j)) i
    left_inv x := PiLp.ext fun p => congrFun ((realVectorCoords n).apply_symm_apply fun l => x (l, p.2)) p.1
    right_inv X := funext₂ fun i j => congrFun ((realVectorCoords n).symm_apply_apply (X · j)) i }

def finiteEquiv : (Fin n × Fin (frank n) → 𝔸f) ≃ₜ (Fin (frank n) → Fin (frank n) → IsDedekindDomain.FiniteAdeleRing (𝓞 (Fld n)) (Fld n)) where
  toFun x i j := (columnsEquiv.symm (fun p => (0, x p)) i j).2
  invFun X p := (columnsEquiv (n := n) (fun i j => (0, X i j)) p).2
  left_inv x := funext fun p => by beta_reduce; rw [columnsEquiv_finite, Homeomorph.apply_symm_apply]
  right_inv X := funext₂ fun i j => by beta_reduce; rw [← columnsEquiv_finite, Homeomorph.symm_apply_apply]
  continuous_toFun := continuous_pi fun i => continuous_pi fun j => continuous_snd.comp ((continuous_apply_apply i j).comp
    (columnsEquiv.symm.continuous.comp (continuous_pi fun p => continuous_const.prodMk (continuous_apply p))))
  continuous_invFun := continuous_pi fun p => continuous_snd.comp ((continuous_apply p).comp
    (columnsEquiv.continuous.comp (continuous_pi fun i => continuous_pi fun j => continuous_const.prodMk (continuous_apply_apply i j))))

def toTest (F : TestFunction (frank n) (Fld n)) : Test (Fin n × Fin (frank n)) ℂ :=
  ⟨_, isTest_mul (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ entriesEquiv F.infinite) (F.constant.comp_continuous finiteEquiv.continuous)
    (F.compact.comp_homeomorph finiteEquiv)⟩

theorem toTest_apply (F : TestFunction (frank n) (Fld n)) (x) : toTest F x = F.infinite (entriesEquiv (real x)) * F.finite (finiteEquiv (finite x)) := rfl

theorem toTest_adele (F : TestFunction (frank n) (Fld n)) (X : Fin (frank n) → Fin (frank n) → Adele (Fld n)) :
    toTest F (columnsEquiv X) = F.infinite (fun i j => arch (X i j)) * F.finite fun i j => (X i j).2 := by
  rw [toTest_apply]
  congr 2
  · exact entriesEquiv.eq_symm_apply.1 (PiLp.ext fun p => congrArg (fun x : Euc (Fin n) => x p.1) (real_adelicCoordinates n (X · p.2)))
  · exact finiteEquiv.eq_symm_apply.1 (funext fun p => (Prod.ext_iff.1 (congrFun (columnsEquiv_finite X) p)).2.symm)

theorem test_induction {P : Test (Fin n × Fin (frank n)) ℂ → Prop} (zero : P 0) (add : ∀ F G, P F → P G → P (F + G)) (product : ∀ F, P (toTest F)) (F) : P F := by
  have ne := F.level_pos.ne'
  rw [← Test.ofCells_slice dvd_rfl ne]
  refine finsum_induction P zero add fun t => ?_
  have (A a) {q : ℚ} (ne : q ≠ 0) : P (Test.cell A a q) := by
    have c : IsCompact (lattice (Fin n × Fin (frank n)) q : Set (Fin n × Fin (frank n) → 𝔸f)) := isCompact_univ_pi fun _ => isCompact_multiples
    let B := LocallyConstant.charFn ℂ ⟨c.isClosed, isOpen_set_pi Set.finite_univ fun _ _ => isOpen_multiples ne⟩
    let e := finiteEquiv.symm.trans (Homeomorph.subRight a)
    convert product ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ entriesEquiv.symm A, B ∘ e, B.isLocallyConstant.comp_continuous e.continuous,
      (HasCompactSupport.intro c fun x o => Set.indicator_of_notMem o _).comp_homeomorph e⟩
    ext x
    simp [toTest_apply, Test.cell_apply _ _ ne, B, e, LocallyConstant.coe_charFn, Set.indicator]
  exact this _ _ (by simpa)

end Grand.Cusp
