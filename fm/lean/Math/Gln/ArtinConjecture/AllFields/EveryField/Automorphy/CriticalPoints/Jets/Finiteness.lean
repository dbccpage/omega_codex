import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open scoped Matrix

section
variable {O U T R σ : Type} [CommRing O] [CommRing U] [CommRing T] [CommRing R] [Algebra O U] [Algebra O T] [Algebra O R]

theorem adjoin_top [IsCNL O] [Fintype σ] [Nontrivial T] (π : MvPowerSeries σ O →ₐ[O] T) (su : Surjective π) (int : ∀ i, IsIntegral O (π (.X i))) (t : T) :
    t ∈ Algebra.adjoin O (.range fun i => π (.X i)) := by
  set A := Algebra.adjoin O (.range fun i => π (.X i))
  have := isCNL_of_surjective_of_nontrivial π.toRingHom su
  have := IsLocalHom.of_surjective π.toRingHom su
  have nu (a) (h : ¬ IsUnit (MvPowerSeries.constantCoeff a)) : π a ∈ maximalIdeal T := map_nonunit π.toRingHom a fun u => h (u.map _)
  have : IsHausdorff (maximalIdeal O) T := .of_map (J := maximalIdeal T) (Ideal.map_le_iff_le_comap.2 fun a h => by rw [Ideal.mem_comap, ← π.commutes]; exact nu _ h)
  let J : Ideal T := .span (.range fun i => π (.X i))
  obtain ⟨k, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := J) (J := (maximalIdeal O).map (algebraMap O T)) (by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q ⟨l, q⟩ => Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by_contra fun h => ?_)
    exact (Ideal.comap_lt_comap_of_integral_mem_sdiff (le_maximalIdeal q.ne_top) ⟨nu _ (by simp), h⟩ (int i)).not_ge
      ((le_maximalIdeal Ideal.IsPrime.ne_top').trans (Ideal.map_le_iff_le_comap.1 l))) (IsNoetherian.noetherian _)
  have key (k : ℕ) : ∀ t, ∃ a ∈ A, t - a ∈ J ^ k := by
    induction k with
    | zero => exact fun _ => ⟨0, zero_mem _, by simp⟩
    | succ k ih =>
      choose a m e using ih
      refine su.forall.2 fun f => ?_
      obtain ⟨c, h⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Iwasawa.Adic.sub_C_mem f)
      refine ⟨algebraMap O T f.constantCoeff + ∑ i, a (π (c i)) * π (.X i),
        add_mem (A.algebraMap_mem _) (sum_mem fun i _ => mul_mem (m _) (Algebra.subset_adjoin ⟨i, rfl⟩)), ?_⟩
      rw [← sub_sub, ← π.commutes, ← map_sub, ← MvPowerSeries.c_eq_algebraMap, ← h, map_sum, ← Finset.sum_sub_distrib, pow_succ]
      exact sum_mem fun i _ => by rw [map_mul, ← sub_mul]; exact Ideal.mul_mem_mul (e _) (Ideal.subset_span ⟨i, rfl⟩)
  refine (eq_top_of_complete (maximalIdeal O) (N := A.toSubmodule) (fg_adjoin_of_finite (Set.finite_range _) (Set.forall_mem_range.2 int))
    (eq_top_iff.2 fun t _ => ?_)).ge trivial
  obtain ⟨a, m, e⟩ := key k t
  rw [Ideal.smul_top_eq_map]
  exact Submodule.mem_sup.2 ⟨a, m, _, le e, add_sub_cancel ..⟩

theorem ser_mem [IsCNL O] [Nontrivial R] (x : Ser O σ →ₐ[O] R) (int : ∀ i, IsIntegral O (x (Ser.X O i))) (A : Subalgebra O R) (m : ∀ i, x (Ser.X O i) ∈ A) (r) : x r ∈ A := by
  obtain ⟨s, r, rfl⟩ := SerAux.exists_inc r
  let f := x.comp (SerAux.inc O s)
  have e (i) : f.range.val (f.rangeRestrict (.X i)) = x (Ser.X O i.1) := congrArg x (SerAux.inc_X i)
  exact Algebra.adjoin_le (S := A.comap f.range.val) (Set.range_subset_iff.2 fun i => by rw [SetLike.mem_coe, Subalgebra.mem_comap, e]; exact m _)
    (adjoin_top _ f.rangeRestrict_surjective (fun i => (isIntegral_algHom_iff f.range.val Subtype.val_injective).1 (e i ▸ int _)) (f.rangeRestrict r))

theorem ser_ext [IsCNL O] [Nontrivial R] {x y : Ser O σ →ₐ[O] R} (int : ∀ i, IsIntegral O (x (Ser.X O i))) (e : ∀ i, x (Ser.X O i) = y (Ser.X O i)) : x = y :=
  AlgHom.ext (ser_mem (x.prod y) (fun i => .pair (int i) (show IsIntegral O (y _) from e i ▸ int i)) ((AlgHom.fst O R R).equalizer (.snd O R R)) e)

theorem finite_range [IsNoetherianRing O] (f : U →ₐ[O] R) (g : U →ₐ[O] T) (_ : IsNoetherianRing (U ⧸ RingHom.ker f)) (nil : ∀ a, g a = 0 ↔ IsNilpotent (f a))
    [Module.Finite O T] : Module.Finite O f.range := by
  let k := Ideal.Quotient.liftₐ (RingHom.ker f) g fun a h => (nil a).2 ⟨1, by simpa using h⟩
  have : Module.Finite O k.range := .of_injective k.range.val.toLinearMap Subtype.val_injective
  have := Module.finite_of_surjective_of_ker_le_nilradical _ k.rangeRestrict_surjective (Ideal.Quotient.mk_surjective.forall.2 fun t h =>
    ((nil t).1 (congrArg Subtype.val h)).imp fun n e => (Ideal.Quotient.eq_zero_iff_mem (a := t ^ n)).2 ((map_pow f t n).trans e)) (IsNoetherian.noetherian _)
  exact .equiv (Ideal.quotientKerEquivRange f).toLinearEquiv

theorem dom_jet {p : ℕ} [Fact p.Prime] {E : PField p} {B : Dom E} (b : B.Pt) (f : B →+* R) (nil : ∀ a, b.f a = 0 ↔ IsNilpotent (f a)) (φ : ℤ_[p] →+* O)
    (h : ∀ a, f (algebraMap _ B (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E a)) = algebraMap O R (φ a)) : (∃ T : Subalgebra O R, Module.Finite O T ∧ ∀ a, f a ∈ T) ∧
    ((p : O) ∈ Ring.jacobson O → ∀ {X : Type} [TopologicalSpace X] {u : X → B}, IsCont B u → IsCont O fun t => f (u t)) := by
  obtain ⟨E', -, _, m⟩ := b.finite
  let j : ℤ_[p] →+* B := (algebraMap _ B).comp (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E)
  let _ := j.toAlgebra; let _ := f.toAlgebra; let _ := φ.toAlgebra; let _ := (f.comp j).toAlgebra; let _ := (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E').toAlgebra
  have : IsScalarTower ℤ_[p] B R := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] O R := .of_algebraMap_eq h
  have : Module.Finite ℤ_[p] (IntegerSubring₂ E') := EveryFieldAutomorphy.DomainFamilyAlgebra.finite_padicInt_integers E'
  let F := Algebra.algHom ℤ_[p] B R
  have fin := finite_range F (T := IntegerSubring₂ E') ⟨b.f.codRestrict (IntegerSubring₂ E') fun a => ⟨m a, b.le a⟩, fun a => Subtype.ext (b.lin _)⟩ inferInstance fun a => Subtype.ext_iff.trans (nil a)
  refine ⟨⟨(Algebra.TensorProduct.lift (Algebra.ofId O R) F.range.val fun _ _ => .all _ _).range, ?_, fun a => ⟨1 ⊗ₜ F.rangeRestrict a, by simp; rfl⟩⟩, fun hp X _ u c => ?_⟩
  · exact .of_surjective (AlgHom.rangeRestrict _).toLinearMap (AlgHom.rangeRestrict_surjective _)
  refine ((c.algebraMap R).restrict_padic F fun r e x => mul_eq_zero_of_left e x).extend ?_
  rwa [ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
end

section
variable {O C : Type} [CommRing O] [Field C] {R : ArtinLocalAlgebra C} [Algebra O R]
theorem nil_iff {a : R} : IsNilpotent a ↔ R.r a = 0 := ⟨fun h => (h.map R.r).eq_zero, Form.nil_of_r⟩
theorem unit_of_r {a : R} (h : R.r a ≠ 0) : IsUnit a := (IsLocalHom.of_surjective R.r.toRingHom fun c => ⟨_, R.r.commutes c⟩).1 a h.isUnit

theorem isCNL_subalgebra_of_finite [IsCNL O] (B : Subalgebra O R) [Module.Finite O B] : IsCNL B := by
  have key (B : Type) [CommRing B] [Algebra O B] [Module.Finite O B] (I : Ideal B) (_ : I.IsPrime) (l : I ≤ nilradical B) : IsCNL B := by
    have := isCNL_of_finite_of_isDomain (algebraMap O (B ⧸ I)) (RingHom.finite_algebraMap.2 inferInstance)
    have := isLocalHom_of_le_jacobson_bot I (l.trans Ideal.radical_le_jacobson)
    have := (Ideal.Quotient.mk I).domain_isLocalRing
    exact isCNL_of_finite_of_isLocalRing (algebraMap O B) (RingHom.finite_algebraMap.2 ‹_›)
  exact key B _ (RingHom.ker_isPrime (R.r.toRingHom.comp B.val.toRingHom)) fun a h => (IsNilpotent.map_iff (f := B.val) Subtype.val_injective).1 (nil_iff.2 h)
end

variable {p : ℕ} [Fact p.Prime] {O C σ : Type} [CommRing O] [IsScal p O] [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [Algebra O C]
  {R : ArtinLocalAlgebra C} [Algebra O R] [IsScalarTower O C R] (hC : Bounded O C)
include hC

theorem algebraMap_padicIntHom_eq (a : ℤ_[p]) : algebraMap O C (padicIntHom p O a) = algebraMap (PadicAlgCl p) C (algebraMap _ _ a) := by
  have l : ‖(p : C)‖ < 1 := by rw [← map_natCast (algebraMap (PadicAlgCl p) C), norm_algebraMap']; exact EveryFieldAutomorphy.DomainFamilyAlgebra.norm_p
  refine eq_of_norm_sub_le_zero (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) l) fun k => ?_)
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec k)
  rw [eq_add_of_sub_eq e]
  simp only [map_add, map_mul, map_pow, map_natCast]
  rw [add_sub_add_right_eq_sub, ← mul_sub, norm_mul, norm_pow, sub_eq_add_neg]
  exact mul_le_of_le_one_right (by positivity) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hC _) (by rw [norm_neg, norm_algebraMap', EveryFieldAutomorphy.DomainFamilyAlgebra.norm_algebraMap_padicInt₈]; exact c.2)))

omit hC in
theorem toQ_zpow (u : ℤ_[p]ˣ) (h : ℤ) : algebraMap ℤ_[p] _ ↑(u ^ h) = EveryFieldAutomorphy.toQ u ^ h :=
  map_zpow ((algebraMap ℤ_[p] (PadicAlgCl p)).toMonoidHom.comp (Units.coeHom _)) u h

theorem epow_eq {D : Setting p} (g : D.K.G) (h) : epow O g h = algebraMap _ C (EveryFieldAutomorphy.toQ (D.K.ε g) ^ h) := by rw [epow, algebraMap_padicIntHom_eq hC, toQ_zpow]

theorem integral {a : R} {c : PadicAlgCl p} (l : ‖c‖ ≤ 1) (e : R.r a = algebraMap _ _ c) : IsIntegral O a := by
  have i : IsIntegral O (R.r a) := e ▸ (EveryFieldAutomorphy.DomainFamilyAlgebra.integral_iff.2 l).map_of_comp_eq (padicIntHom p O) _ (RingHom.ext (algebraMap_padicIntHom_eq hC))
  obtain ⟨n, z⟩ := (nil_iff (a := a - algebraMap C R (R.r a))).2 (by simp)
  simpa using (IsIntegral.of_pow (R := O) (x := a - algebraMap C R (R.r a)) n.succ_pos (by simp [pow_succ, z, isIntegral_zero])).add (i.algebraMap (B := R))

theorem norm_le {a : C} (i : IsIntegral O a) : ‖a‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := C))).mem_of_integral
    (i.map_of_comp_eq ((algebraMap O C).codRestrict (NormedField.valuation (K := C)).integer hC) (.id C) rfl)

theorem exists_ring {a : σ → R} (fg : (Submodule.span O (.range a)).FG) (sm : ∀ i, ∃ c : PadicAlgCl p, ‖c‖ < 1 ∧ R.r (a i) = algebraMap _ _ c) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (_ : Module.Finite O B) (g : Ser O σ →ₐ[O] B) (j : B →ₐ[O] R), IsLocalHom g ∧ Injective j ∧
      (∀ i, j (g (Ser.X O i)) = a i) ∧ ∀ {X : Type} [TopologicalSpace X] {u : X → B}, (IsCont O fun t => j (u t)) → IsCont B u := by
  choose c l r using sm
  obtain ⟨B, _, m⟩ : ∃ B : Subalgebra O R, Module.Finite O B ∧ ∀ i, a i ∈ B := by
    obtain ⟨s, le, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 fg
    exact ⟨_, Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet fun x m => (le m).elim fun i e => e ▸ integral hC (l i).le (r i),
      fun i => Algebra.span_le_adjoin O _ (e.le (Submodule.subset_span ⟨i, rfl⟩))⟩
  obtain ⟨B, _, _, _, _, j, a, inj, rfl⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (_ : Module.Finite O B) (j : B →ₐ[O] R) (b : σ → B), Injective j ∧ j ∘ b = a :=
    ⟨B, _, _, isCNL_subalgebra_of_finite B, ‹_›, B.val, fun i => ⟨_, m i⟩, Subtype.val_injective, rfl⟩
  have : IsLocalHom (algebraMap O B) := ((local_hom_TFAE _).out 3 1).1 (Ideal.le_radical.trans (radical_map_maximalIdeal Algebra.IsIntegral.isIntegral).le)
  have m (i) : a i ∈ maximalIdeal B := fun u => by
    obtain ⟨b, e⟩ := u.exists_right_inv
    refine (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (l i) (norm_le hC (((Algebra.IsIntegral.isIntegral (R := O) b).map j).map R.r))).ne ?_
    rw [← norm_algebraMap' C (c i), ← r, ← norm_mul, comp_apply, ← map_mul, ← map_mul, e]; simp
  exact ⟨B, _, _, ‹_›, ‹_›, Ser.ev O a, j, (Ser.isLocalHom_iff _).2 (by simpa only [Ser.ev_X m]), inj, fun i => congrArg j (Ser.ev_X m i),
    fun c => (c.of_injective j.toLinearMap inj).extend (IsCont.jacobson_le _)⟩

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalJets
