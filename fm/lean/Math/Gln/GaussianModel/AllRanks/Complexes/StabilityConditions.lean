import Gln.GaussianModel.AllRanks.Complexes.Defs
import Gln.GaussianModel.Ramanujan.Module.Main
import Gln.GaussianModel.Ramanujan.Module.Large.OrdinaryCohomology
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.TorsionFree

noncomputable section
namespace Grand.GradedComplexes
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Free RamanujanBound.Axes RegularLocal

section
open Variety Variety.Mod
variable {r : ℕ}

theorem projectiveDimension_mvPolynomial_int_le (M : ModuleCat.{0} (MvPolynomial (Fin (r + 1)) ℤ)) : HasProjectiveDimensionLE M (r + 2) := by
  refine hasProjectiveDimensionLE_of_finite (fun M _ _ _ => (ModuleCat.hasProjectiveDimensionLE_iff_forall_primeSpectrum _ _).2 fun p =>
    RegularLocal.hasProjectiveDimensionLE ?_ _) _
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.1]
  refine (Ideal.height_le_ringKrullDim_of_ne_top p.2.ne_top).trans ?_
  grw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, Ring.krullDimLE_iff.1 (inferInstance : Ring.KrullDimLE 1 ℤ), Nat.card_fin]
  norm_cast; omega

theorem projectiveDimension_poly_le (M : Type) [AddCommGroup M] [Module (Poly 0 r) M] : ProjectiveDimensionAtMost (Poly 0 r) M (r + 2) := projectiveDimension_mvPolynomial_int_le (r := r) (ModuleCat.of (Poly 0 r) M)

theorem reach_univ (V : (Sp 0 r).Mod) : Reach .univ V := by
  obtain ⟨D, -, h⟩ := exists_reach (X := Sp 0 r) (fun _ => True) (fun _ => True) (fun _ _ _ => id) (fun V _ =>
    ⟨_, _, cover V .univ, trivial, (surjective_iff _).2 fun _ _ m => le_range_cover (mem_spanDeg m trivial), trivial⟩) _ V trivial (projectiveDimension_poly_le V)
  exact h.mono (Set.subset_univ _)

theorem exists_cover (V : (Sp 0 r).Mod) {g : ℕ} (h : ∀ n : ℤ, g ≤ n → V.Good n) : ∃ (ι : Type) (d : ι → ℤ) (f : (Sp 0 r).free d ⟶ V),
    (∀ i, |d i| ≤ (g + (r + 1) : ℕ)) ∧ (∀ n : ℤ, 0 ≤ n → ∀ m ∈ V.deg n, m ∈ f.hom.range) ∧ (Sp 0 r).Null (V ⧸ f.hom.range) ∧
      (∀ n : ℤ, (g + (r + 1) : ℕ) ≤ n → (ker f).Good n) ∧ ∀ n : ℤ, n < 0 → ∀ m ∈ (ker f).deg n, m = 0 := by
  have reg : V.Regular (coords 0 r).deg (g : ℤ) := fun n => h (g + n • (1 : ℤ)) (by simp)
  have ample : (Sp 0 r).Ample (coords 0 r).deg := fun x (g : ℤ) => by
    obtain ⟨i, hi⟩ : ∃ i, (coords 0 r).val i ∉ x.ideal := by
      by_contra! h
      exact x.relevant (irr_eq.le.trans (Ideal.span_le.2 (Set.range_subset_iff.2 h)))
    filter_upwards [Filter.eventually_ge_atTop (-g).toNat] with n hn
    refine ⟨(coords 0 r).val i ^ (g + n).toNat, ?_, mt (x.isPrime.mem_of_pow_mem _) hi⟩
    exact (Sp 0 r).O.mem_of_eq ((Sp 0 r).pow_mem ((coords 0 r).mem i) _) (show (g + n).toNat • (1 : ℤ) = g + n • (1 : ℤ) by simp; omega)
  let I : Set ℤ := .Icc 0 (g + (r + 1))
  have le : V.spanDeg {(g + (r + 1) • (1 : ℤ) : ℤ)} ≤ (cover V I).hom.range :=
    (spanDeg_mono (Set.singleton_subset_iff.2 (show (g + (r + 1) • (1 : ℤ) : ℤ) ∈ I by simp [I]; omega))).trans le_range_cover
  have onto (n : ℤ) (l : 0 ≤ n) (m) (hm : m ∈ V.deg n) : m ∈ (cover V I).hom.range := by
    obtain c | c := le_total n (g + (r + 1))
    · exact le_range_cover (mem_spanDeg hm ⟨l, c⟩)
    · exact le (reg.mem_spanDeg (n := (n - g).toNat) (by simp) (by omega)
        (V.mem_of_eq hm (show n = g + (n - g).toNat • (1 : ℤ) by rw [nsmul_one]; omega)))
  have null := (reg.null_quot ample (show Fintype.card (Fin (r + 1)) ≤ r + 1 + 1 by simp)).of_surjective _ (Submodule.factor_surjective le)
  refine ⟨_, _, cover V I, ?_, onto, null, fun n l => good_ker _ null (good_free.2 ?_) (h n (by omega)) (onto n (by omega)), fun n l m hm => ?_⟩
  · rintro ⟨⟨c : ℤ, a : 0 ≤ c, b : c ≤ g + (r + 1)⟩, _⟩
    exact show |-c| ≤ _ by rw [abs_le]; omega
  · rintro ⟨⟨c : ℤ, -, e : c ≤ g + (r + 1)⟩, _⟩
    exact space_good (ZMod 0) (Fin (r + 1)) (show _ < n + -c by rw [Nat.card_fin]; omega)
  · have neg {g : ℤ} (l : g < 0) {x} (h : x ∈ (Sp 0 r).deg g) : x = 0 :=
      MvPolynomial.ext _ _ fun d => by_contra fun n => l.not_ge (h n ▸ Finset.sum_nonneg fun i _ => by simp)
    exact Subtype.ext (Finsupp.ext fun i => neg (Int.sub_neg_of_lt (l.trans_le i.1.2.1))
      (by have := (Submodule.mem_iInf _).1 (show m.1 ∈ ((Sp 0 r).free _).deg n from hm) i; exact this))

theorem exists_reach_le (r g : ℕ) : ∃ M : ℕ, ∀ V : (Sp 0 r).Mod, (∀ n : ℤ, g ≤ n → V.Good n) → Reach (X := Sp 0 r) {n : ℤ | |n| ≤ M} V := by
  have key (k g : ℕ) : ∃ M : ℕ, ∀ V : (Sp 0 r).Mod, (∀ n : ℤ, g ≤ n → V.Good n) → (∀ n : ℤ, n < 0 → ∀ m ∈ V.deg n, m = 0) → ProjectiveDimensionAtMost (Poly 0 r) V k →
      Reach (X := Sp 0 r) {n : ℤ | |n| ≤ M} V := by
    have onto {F V : (Sp 0 r).Mod} {f : F ⟶ V} (z : ∀ n : ℤ, n < 0 → ∀ m ∈ V.deg n, m = 0) (o : ∀ n : ℤ, 0 ≤ n → ∀ m ∈ V.deg n, m ∈ f.hom.range) :
        Surjective f.hom := (surjective_iff f).2 fun (g : ℤ) m hm => (le_or_gt 0 g).elim (o g · m hm) fun l => ⟨0, by simp [z g l m hm]⟩
    induction k generalizing g with
    | zero =>
      refine ⟨g + (r + 1), fun V h z p P c u => ?_⟩
      obtain ⟨ι, d, f, hd, o, -⟩ := exists_cover V h
      have := projectiveDimensionAtMost_zero_iff.1 p
      exact c.retract (retractOfProjective f (onto z o)) (u _ _ hd)
    | succ k ih =>
      obtain ⟨M, ih⟩ := ih (g + (r + 1))
      refine ⟨g + (r + 1) + M, fun V h z p => ?_⟩
      obtain ⟨ι, d, f, hd, o, n, a, b⟩ := exists_cover V h
      have s := Free.Short.ker (onto z o)
      exact .of_ker (fun i => (hd i).trans (by omega)) n <| (ih _ a b ((projectiveDimensionAtMost_succ_iff s.inj s.exact s.surj).1 p)).mono
        fun (n : ℤ) (l : |n| ≤ M) => l.trans (by omega)
  obtain ⟨M, k⟩ := key (r + 2) (g + (r + 1))
  refine ⟨g + (r + 1) + M, fun V h => ?_⟩
  obtain ⟨ι, d, f, hd, -, n, a, b⟩ := exists_cover V h
  exact .of_ker (fun i => (hd i).trans (by omega)) n <| (k _ a b (projectiveDimension_poly_le _)).mono fun (n : ℤ) (l : |n| ≤ M) => l.trans (by omega)

end

open CochainComplex HomologicalComplex TensorProduct Factor
variable {r : ℕ} {R : Type} [Ring R] [Algebra (ZMod 0) R] {K L : GradedComplex (spaceDeg r) R}

theorem flat_prod {A M N : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (h : Module.Flat A M) (k : Module.Flat A N) :
    Module.Flat A (M × N) :=
  let F := ![ModuleCat.of A M, .of A N]
  have : ∀ i, Module.Flat A (F i) := Fin.forall_fin_two.2 ⟨h, k⟩
  .of_linearEquiv (DirectSum.linearEquivFunOnFintype A _ (fun i => F i) ≪≫ₗ .piFinTwo A fun i => F i).symm

theorem ord_shortExact (M : GradedModules r R) [Module.Flat (Poly 0 r) (Free.Tot 0 M)] {U V W : (Sp 0 r).Mod} {f : U ⟶ V} {g : V ⟶ W} (e : Free.Short f g) :
    (ShortComplex.mk ((ordMap R f).app M) ((ordMap R g).app M) (NatTrans.congr_app (ordMap_comp e.exact) M)).ShortExact := by
  have mem (V : (Sp 0 r).Mod) (a : ℤ) (z) : z ∈ (ord V).piece M a ↔ z ∈ ((tot 0 M).tensor V).deg a := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact piece_induction (zero_mem _) (fun n m v h => (tot 0 M).tmul_mem V (g := n) ⟨m, rfl⟩ h (add_sub_cancel n a)) (fun _ _ _ _ => add_mem) h
    · refine (Submodule.span_le (p := AddSubgroup.toZModSubmodule 0 ((ord V).piece M a).toAddSubgroup)).2 ?_ h
      rintro _ ⟨n, c, _, ⟨m, rfl⟩, v, hv, e, rfl⟩
      exact (ord V).tmul_mem m (V.mem_of_eq hv (eq_sub_of_add_eq' e))
  have pre {V W : (Sp 0 r).Mod} (f : V ⟶ W) (a : ℤ) (z) (h : ∃ y, f.hom.lTensor _ y = (ord W).val M a z) : ∃ y, ((ordMap R f).app M).app a y = z := by
    obtain ⟨y, hy, e⟩ := Variety.Mod.exists_preimage (Variety.Mod.tensorMap (𝟙 (tot 0 M)) f) ((mem ..).1 (val_mem z)) h
    obtain ⟨y, rfl⟩ := exists_val ((mem ..).2 hy)
    exact ⟨y, val_injective ((val_app ..).trans e)⟩
  refine (GrMod.shortExact_iff _).2 fun a => .mk' ((ShortComplex.moduleCat_exact_iff _).2 fun z h => pre f a z ?_)
    ((ModuleCat.mono_iff_injective _).2 fun x y h => ?_) ((ModuleCat.epi_iff_surjective _).2 fun z => pre g a z (g.hom.lTensor_surjective _ e.surj _))
  · exact (lTensor_exact _ e.exact e.surj _).1 ((val_app ..).symm.trans ((congrArg ((ord W).val M a) h).trans (map_zero _)))
  · exact val_injective (Module.Flat.lTensor_preserves_injective_linearMap _ e.inj
      ((val_app ..).symm.trans ((congrArg ((ord V).val M a) h).trans (val_app ..))))

theorem flat_ind [Algebra ℚ R] (M : GradedModules r R) : Module.Flat (Poly 0 r) (Free.Tot 0 (((ind 0 r).tensorFunctor₂ R).obj M)) := by
  have : IsDedekindDomain (ZMod 0) := inferInstanceAs (IsDedekindDomain ℤ)
  have : Module.IsTorsionFree (ZMod 0) (Free.Tot 0 M) := ⟨fun c h x y (e : c • x = c • y) => by
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective c
    have u : IsUnit (c : R) := map_intCast (algebraMap ℚ R) c ▸ (IsUnit.mk0 (c : ℚ) (Int.cast_ne_zero.2 h.ne_zero)).map _
    exact u.smul_left_cancel.1 (by simpa only [Int.cast_smul_eq_zsmul] using e)⟩
  obtain ⟨θ, e⟩ : ∃ θ : Free.Tot 0 M ⊗[Poly 0 r] (Poly 0 r ⊗[ZMod 0] Poly 0 r) →+ Poly 0 r ⊗[ZMod 0] Free.Tot 0 M, ∀ m x, θ (m ⊗ₜ (1 ⊗ₜ x)) = x ⊗ₜ m :=
    ⟨(TensorProduct.comm ..).toAddMonoidHom.comp (AlgebraTensorModule.cancelBaseChange (ZMod 0) (Poly 0 r) (Poly 0 r) _ _).toAddMonoidHom, by simp⟩
  refine .of_retract (Free.Tot.lift (fun a => θ.comp ((ind 0 r).val M a).toAddMonoidHom) fun i a z => ?_)
    (((Free.Tot.desc 0 M fun n => (Free.Tot.of 0 _ n ∘ₗ tm M _ (one_mem_ind n)).toAddMonoidHom).toZModLinearMap 0).liftBaseChange _) (LinearMap.ext fun z => ?_)
  · induction z using Factor.induction with
    | zero => simp only [map_zero, smul_zero]
    | add x y a b => simp only [map_add, smul_add, a, b]
    | tm n m v h => obtain ⟨x, -, rfl⟩ := id h; simp [val_act (Free.Tot.X_mem i rfl), e, smul_tmul']
  · induction z using Free.Tot.induction with
    | add x y a b => simp only [map_add, a, b]
    | of a z =>
      induction z using Factor.induction with
      | zero => simp only [map_zero]
      | add x y a b => simp only [map_add, a, b]
      | tm n m v h => obtain ⟨x, hx, rfl⟩ := id h; simp [e, ← Free.Tot.of_act hx, act_tensorElement hx]

def Flat (K : GradedComplex (spaceDeg r) R) : Prop := ∀ j, Module.Flat (Poly 0 r) (Free.Tot 0 (K.X j))

open mappingCone in
theorem Flat.cone (hK : Flat K) (hL : Flat L) (f : K ⟶ L) : Flat (mappingCone f) := fun j => by
  have := flat_prod (hK (j + 1)) (hL j)
  refine .of_retract ((Free.Tot.map 0 ((fst f).1.v j (j + 1) rfl)).prod (Free.Tot.map 0 ((snd f).v j j (add_zero j))))
    ((Free.Tot.map 0 ((inl f).v (j + 1) j (by omega))).coprod (Free.Tot.map 0 ((inr f).f j)))
    (LinearMap.ext <| Free.Tot.induction (fun n m => ?_) fun x y a b => by simp only [map_add, a, b])
  simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod, LinearMap.coprod_apply, Free.Tot.map_of, ← map_add]
  exact congr(Free.Tot.of 0 _ n (($(id_X f j (j + 1) rfl)).app n m))

def TorFree (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (k : ℕ) : Prop := ∀ (N P : Type) [AddCommGroup N] [Module A N] [AddCommGroup P]
  [Module A P] (f : N →ₗ[A] P), Module.Projective A P → ProjectiveDimensionAtMost A N k → Injective f → Injective (f.lTensor M)

theorem TorFree.syzygy {A K F M : Type} [CommRing A] [AddCommGroup K] [Module A K] [AddCommGroup F] [Module A F] [AddCommGroup M] [Module A M]
    {u : K →ₗ[A] F} {v : F →ₗ[A] M} (_ : Module.Flat A F) (a : Injective u) (b : Function.Exact u v) (c : Surjective v) {k : ℕ}
    (h : ∀ i < k, TorFree A M i) : TorFree A K k := fun N P _ _ _ _ f _ p i => by
  have w : Injective (u.rTensor N) := by
    obtain _ | k := k
    · have := projectiveDimensionAtMost_zero_iff.1 p
      exact Module.Flat.rTensor_preserves_injective_linearMap _ a
    have s := Finsupp.linearCombination_id_surjective A N
    have x := (Finsupp.linearCombination A (id : N → N)).exact_subtype_ker_map
    rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    exact lTensor_injective_of_exact_of_exact_of_rTensor_injective x s b c ((LinearMap.lTensor_inj_iff_rTensor_inj ..).1
      (h k (by omega) _ _ _ inferInstance ((projectiveDimensionAtMost_succ_iff (Submodule.subtype_injective _) x s).1 p) (Submodule.subtype_injective _)))
      (Module.Flat.lTensor_preserves_injective_linearMap _ a)
  refine Injective.of_comp (f := u.rTensor P) ?_
  rw [← LinearMap.coe_comp, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
  exact (Module.Flat.lTensor_preserves_injective_linearMap f i).comp w

variable [BigLength R]

variable (K) in
theorem exists_flat [Algebra ℚ R] :
    ∃ (P : GradedHomotopyCategory (spaceDeg r) R) (s : P ⟶ (HomotopyCategory.quotient _ _).obj K), Flat P.as ∧ IsIso (((space r).LargeLocalisation R).map s) := by
  obtain ⟨n, h⟩ : ∃ n, ∀ j k, k + n ≤ r + 2 → TorFree (Poly 0 r) (Free.Tot 0 (K.X j)) k := ⟨r + 3, fun _ _ _ => by omega⟩
  induction n generalizing K with
  | zero =>
    exact ⟨_, 𝟙 _, fun j => Module.Flat.iff_lTensor_injective'.2 fun I => h j _ le_rfl _ _ _ inferInstance (projectiveDimension_poly_le _) I.subtype_injective, inferInstance⟩
  | succ n ih =>
    obtain ⟨F, g, hF, _⟩ : ∃ (F : GradedComplex (spaceDeg r) R) (g : F ⟶ K), Flat F ∧ Epi g := by
      obtain ⟨ε, e⟩ := exists_indCounit 0 r R
      exact ⟨(((ind 0 r).tensorFunctor₂ R).mapHomologicalComplex _).obj K, ⟨fun j => ε.app _, fun _ _ _ => (ε.naturality _).symm⟩,
        fun j => flat_ind (K.X j), epi_of_epi_f _ fun _ => e _⟩
    have e : (ShortComplex.mk _ _ (kernel.condition g)).ShortExact := ⟨ShortComplex.exact_kernel g⟩
    obtain ⟨⟨P⟩, s, hP, hs⟩ := ih (kernel g) fun j k l => by
      obtain ⟨a, b, c⟩ := Free.Tot.shortExact (p := 0) (e.map_of_exact (eval _ _ j))
      exact TorFree.syzygy (hF j) a b c (fun i _ => h j i (by omega))
    obtain ⟨s, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective (X := P) s
    have t {K L : GradedComplex (spaceDeg r) R} (f : K ⟶ L) :
      IsTri ((HomotopyCategory.quotient _ _).map f) ((HomotopyCategory.quotient _ _).map (mappingCone.inr f)) :=
      isTri_of_mem (HomotopyCategory.mappingCone_triangleh_distinguished f)
    obtain ⟨_, v, k, -⟩ := (t s).exists_octahedron (t (kernel.ι g)) (t (s ≫ kernel.ι g))
    have := (k.map ((space r).LargeLocalisation R)).isIso_right.2 (((t s).map ((space r).LargeLocalisation R)).isIso_left.1 hs)
    have := mappingCone.quasiIso_descShortComplex e
    refine ⟨_, v ≫ (HomotopyCategory.quotient _ _).map (mappingCone.descShortComplex (.mk _ _ (kernel.condition g))), hP.cone hF _, ?_⟩
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' ‹_› (inferInstanceAs (IsIso (((space r).Q R).map (mappingCone.descShortComplex (.mk _ _ (kernel.condition g))))))

theorem Flat.generated (h : Flat K) {D : Set ℤ} {V : (Sp 0 r).Mod} (v : Reach (X := Sp 0 r) D V) {S : (space r).Large R → Prop}
    (s : ∀ n ∈ D, Generated S (((space r).twist R n).obj (((space r).Q R).obj K))) : Generated S (((space r).Q R).obj (tensorModuleComplex V K)) := by
  have tri {U V W : (Sp 0 r).Mod} {f : U ⟶ V} {g : V ⟶ W} (e : Free.Short f g) := (space r).isTri_Q
    (S := .mk (((ordMap R f).mapHomologicalComplex _).app K) (((ordMap R g).mapHomologicalComplex _).app K)
      (hom_ext _ _ fun j => NatTrans.congr_app (ordMap_comp e.exact) (K.X j)))
    (shortExact_of_degreewise_shortExact _ fun j => have := h j; ord_shortExact (K.X j) e)
  have null {V : (Sp 0 r).Mod} (n : (Sp 0 r).Null V) : IsZero (((space r).Q R).obj (tensorModuleComplex V K)) :=
    isZero_Q fun j => negligible_of_torsion fun i _ z => ord_torsion (M := K.X j) n z i (irr_eq.ge (Ideal.subset_span ⟨i, rfl⟩))
  refine v (fun V => Generated S (((space r).Q R).obj (tensorModuleComplex V K))) ⟨fun e => generated_retract (.map ?_ _), fun e => .cone (tri e).isExt,
    fun e n => ?_, fun e n => ?_⟩ fun ι d hd => ?_
  · exact ⟨((ordRetract R e).i.mapHomologicalComplex _).app K, ((ordRetract R e).r.mapHomologicalComplex _).app K,
      hom_ext _ _ fun j => NatTrans.congr_app (ordRetract R e).retract (K.X j)⟩
  · have i := @asIso _ _ _ _ _ ((tri e).isIso_right.2 (null n))
    exact ⟨(·.iso i), (·.iso i.symm)⟩
  · have i := @asIso _ _ _ _ _ ((tri e).isIso_left.2 (null n))
    exact ⟨(·.iso i), (·.iso i.symm)⟩
  · exact .sum _ (isColimitCofanMkObjOfIsColimit ((space r).Q R) _ (fun i => ((freeIncl 0 r R d i).mapHomologicalComplex _).app K)
      (isColimitOfEval _ _ fun j => (isColimitMapCoconeCofanMkEquiv ..).symm (freeIsColimit 0 (K.X j) d)))
      fun i => (s _ (hd i)).iso (((space r).twistQ R (d i)).app K)

section
variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] (𝔸 : Axes 𝒜 r)

variable (R) in
theorem exists_free [Algebra ℚ R] : ∃ F, Nonempty (F ⊣ 𝔸.toSpace.push R) ∧ ∀ D : Set ℤ, Reach (X := Sp 0 r) D (ray 𝔸 Nat.cast_zero 0).V → ∀ E,
    Generated (fun X => ∃ n ∈ D, X = ((space r).twist R n).obj E) ((𝔸.toSpace.push R).obj (F.obj E)) := by
  obtain ⟨_, _⟩ := exists_under 0 𝔸 Nat.cast_zero
  have zero {K : GradedComplex (spaceDeg r) R} (h : Flat K) (z : IsZero (((space r).Q R).obj K)) : IsZero ((𝔸.Q R).obj (freeComplex₃ 0 K 𝔸)) :=
    Large.isZero_iff.2 fun g j => by
      have := Large.isZero_iff.1 ((generated_isZero (h.generated (S := IsZero) (reach_univ _) fun n _ => .of (Functor.map_isZero _ z))
        fun _ => id).of_iso (pushFree K (ray 𝔸 Nat.cast_zero g))) 0 j
      rwa [Hom.cohomologyLength_push₂, cohomologyLength_twist₂, map_zero, zero_add] at this
  obtain ⟨_, k⟩ := exists_derived (homotopyAdj (algAdj 0 𝔸 R) (.up ℤ)) (L := (space r).LargeLocalisation R) (L' := 𝔸.LargeLocalisation R) (U' := 𝔸.toSpace.push R)
    ((space r).null R).trW (𝔸.null R).trW (Functor.isoWhiskerLeft _ (𝔸.toSpace.pushIso R) ≪≫ descendIso ..) (fun P => Flat P.as) (fun K => exists_flat K.as) <| by
    rintro ⟨K⟩ ⟨L⟩ ⟨f : K ⟶ L⟩ hK hL i
    exact (𝔸.isTri_cone ((((alg 0 𝔸).tensorFunctor₂ R).mapHomologicalComplex _).map f)).isIso_left.2
      ((zero (Flat.cone hK hL f) (((space r).isTri_cone f).isIso_left.1 i)).of_iso ((𝔸.Q R).mapIso (mappingCone.mapHomologicalComplexIso f _).symm))
  refine ⟨_, ⟨.ofIsRightAdjoint _⟩, fun D h E => ?_⟩
  obtain ⟨K, rfl⟩ := Large.exists_Q E
  obtain ⟨P, s, hP, _⟩ := exists_flat K
  have e := asIso (((space r).LargeLocalisation R).map s)
  obtain ⟨i⟩ := k _ (.ofIsRightAdjoint _) P hP
  exact (hP.generated h fun n m => .iso (.of ⟨n, m, rfl⟩) (((space r).twist R n).mapIso e.symm)).iso
    ((pushFree P.as _).symm ≪≫ (𝔸.toSpace.push R).mapIso ((𝔸.twistZero R).app _ ≪≫ i.symm ≪≫ Functor.mapIso _ e))

def affine : 𝔸.Affine (Sp 0 r) := .ofSystem 𝔸 𝔸.toSpace.deg 𝔸.toSpace.ring 𝔸.toSpace.mem (coords 0 r)
  (fun i => Ideal.le_radical (irr_eq.ge (Ideal.subset_span ⟨i, rfl⟩)))
  fun i => (congrArg 𝔸.toSpace.ring (MvPolynomial.map_X (Int.castRingHom (ZMod 0)) i)).trans (toSpace_X 𝔸 i)

theorem affine_red (x) : (affine 𝔸).ring (red 0 x) = 𝔸.toSpace.ring x := congrArg 𝔸.toSpace.ring (MvPolynomial.map_id x)

theorem good_ray (ρ : Ray 0 𝔸 0) {n : ℤ} (h : 𝔸.Good (selfMod 𝒜) (n • 𝔸.h + 0)) : ρ.V.Good n := by
  refine (Affine.Elements.good_iff (φ := affine 𝔸) (d := fun n : ℤ => n • 𝔸.h + 0) (N := selfMod 𝒜)
    ⟨fun a b : ℤ => show (b - a) • 𝔸.h = _ by module, fun n : ℤ => (ρ.of n).comp (AddSubgroupClass.subtype _),
      fun n x y e => Subtype.ext ((ρ.sum_of x.2).symm.trans ((congrArg ρ.sum e).trans (ρ.sum_of y.2))),
      ⟨fun m => let ⟨b, h, e⟩ := ρ.exists_of m; ⟨⟨b, h⟩, e⟩, by rintro ⟨x, rfl⟩; exact ρ.of_mem ..⟩, fun {a b : ℤ} {x} hx y => ?_⟩ n).1 h
  obtain ⟨x, m, rfl⟩ := Free.Tot.exists_red hx
  refine (ρ.bijOn b).injOn (ρ.of_mem ..) (ρ.V.smul_mem' hx (ρ.of_mem a y.1) (sub_add_cancel b a)) ((ρ.sum_of (Subtype.prop _)).trans ?_)
  rw [affine_red, ρ.sum_smul]
  exact (selfMod_act (by simpa [sub_smul] using 𝔸.toSpace.mem (b - a) x m) y).trans (congrArg _ (ρ.sum_of y.2).symm)

end

open Real Slicing in
theorem exists_standard (r g : ℕ) [NeZero r] : ∃ v, ∀ s : Scale r, v ≤ s.v → ∀ {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B]
    [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] (𝔸 : Axes 𝒜 r), (∀ n ≥ g, 𝔸.Good (selfMod 𝒜) (n • 𝔸.h)) →
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], ∃ σ : Stability (𝔸.Mod R), Standard s σ := by
  obtain ⟨M, reach⟩ := exists_reach_le r g
  obtain ⟨M', built⟩ := exists_built_up_push r
  refine ⟨M + M', fun s l G B σ _ _ _ _ _ 𝒜 _ 𝔸 good R _ _ _ => ?_⟩
  have := s.pos; have := s.le; have := s.one_le_C
  have : Algebra (ZMod 0) R := Ring.toIntAlgebra R
  obtain ⟨F, ⟨adj⟩, gen⟩ := exists_free R 𝔸
  replace gen := gen _ <| reach _ fun n l => good_ray 𝔸 _ <| by
    lift n to ℕ using by omega
    simpa using good n (by omega)
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have := adj.isRightAdjoint
  have k : HasFree (s.lines R) (𝔸.U R) (s.ε / 16) := by
    refine .of_adjunction (F := (lines r).toSpace.push R ⋙ F) ((upAdj r R).comp adj) (by linarith) (by linarith) fun θ E b => ?_
    obtain ⟨f, b⟩ : ∃ f, (s.lines R).below (θ + 0 + s.ε / 16 * (M' / (s.v + 1))) ⟨(up r R).obj (((lines r).toSpace.push R).obj E.obj), f⟩ := by
      have k := built R E.obj
      generalize (up r R).obj (((lines r).toSpace.push R).obj E.obj) = X at k
      induction k with
      | of k => obtain ⟨p, a, m, rfl⟩ := k; exact ⟨_, (s.turns_twist R m).below ((Lines.turns_perm s.point p).below b)⟩
      | zero z => exact ⟨.of_isZero z, .zero (FinPart.isZero_iff.2 z)⟩
      | ext t _ _ a c => exact ⟨t.fin₂ a.fst c.fst, IsExt.below₂ (FinPart.isExt_iff.2 t) a.snd c.snd⟩
      | shift _ a => exact ⟨isFin_shift.2 a.fst, (a.snd.shift 1).of_iso (ObjectProperty.isoMk _ (FinPart.shiftIso ..))⟩
      | retract i _ a =>
        exact ⟨isFin_of_retract i a.fst, (s.lines R).below_iff.2 fun _ u => FinPart.perp_iff.2 ((FinPart.perp_iff.1 (a.snd.perp u)).retract_left i)⟩
    refine (gen _).map (up r R) ?_
    rintro _ ⟨n, m, rfl⟩
    refine Generated.iso (((s.turns_twist R (a := fun _ => n) (M := M) fun _ => m).below b).mono ?_).lower ((upTwist r R n).app _).symm
    have : (M' + M : ℝ) / (s.v + 1) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
    rw [add_div] at this; nlinarith
  have : PreservesLimitsOfShape (Discrete ℕ) (𝔸.U R) := comp_preservesLimitsOfShape ..
  obtain ⟨σ, z, t, b, u, c⟩ := k.exists_stability (δ := s.ε / 8) ⟨Lines.stab_milnor _, ⟨s.C, by linarith, s.norm_le_mass_lines⟩, _, s.mass_lines_le⟩
    ⟨by linarith, esize_U_le s, esize_le_U s⟩ (by linarith) (by linarith) (by ring)
  exact ⟨σ, z, t, b _ _, u _ _, fun L t u => c _ _ _ L t u.mono⟩

end Grand.GradedComplexes
