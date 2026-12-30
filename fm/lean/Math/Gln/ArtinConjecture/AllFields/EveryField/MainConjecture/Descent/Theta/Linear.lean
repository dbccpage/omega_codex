import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.TorsionFreeComplex
import Gln.ForMathlib.Compatibility.ShortNames
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.TupleDescent.DescentTheta
open Function IsLocalRing Ch _root_.ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
variable {O H C ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup H] [Module O H] [Module.Finite O H] [AddCommGroup C] [Module O C] [DifferentialGrading C]

theorem exists_onto (h : ∀ t : O, (∀ x : H, t • x = 0) → t = 0) : ∃ (f : H →ₗ[O] O) (x : H), f x = 1 := by
  obtain ⟨t, t0, ht⟩ := exists_exp O H
  obtain ⟨_ | k, B⟩ := Module.basisOfFiniteTypeTorsionFree' (R := O) (M := H ⧸ Submodule.torsion O H)
  · exact (t0 (h t fun x => ht x ((Submodule.Quotient.mk_eq_zero _).1 (B.ext_elem (·.elim0))))).elim
  obtain ⟨x, e⟩ := Submodule.mkQ_surjective _ (B 0)
  exact ⟨B.coord 0 ∘ₗ Submodule.mkQ _, x, by rw [LinearMap.comp_apply, e]; simp⟩

theorem exists_fun (A : Type) [CommRing A] [Algebra O A] [Module A H] [IsScalarTower O A H] {z : H} (nt : ∀ t : O, t • z = 0 → t = 0) :
    ∃ (f : H →ₗ[O] O) (x : H), f x = 1 ∧ ∀ a : A, (∃ n : ℕ, a ^ n • z = 0) → ∀ x, f (a • x) = 0 := by
  have := Module.Finite.of_restrictScalars_finite O A H
  let J : Submodule A H := (Ideal.torsionOf A H z).radical • ⊤
  obtain ⟨f, ⟨x⟩, e⟩ := exists_onto (O := O) (H := H ⧸ J) fun t h => by
    obtain ⟨n, e⟩ : algebraMap O A t ∈ (Ideal.torsionOf A H z).radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.2 fun P ⟨le, pr⟩ => Module.annihilator_le_of_mem_support (M := H ⧸ J) (p := ⟨P, pr⟩) ?_ (Module.mem_annihilator.2 fun x => by rw [algebraMap_smul, h])
      rw [Module.support_quotient]
      exact ⟨Module.mem_support_iff'.2 ⟨z, fun r n e => n (le e)⟩, pr.radical_le_iff.2 le⟩
    rw [Ideal.mem_torsionOf_iff, ← map_pow, algebraMap_smul] at e
    exact eq_zero_of_pow_eq_zero (nt _ e)
  exact ⟨f ∘ₗ J.mkQ.restrictScalars O, x, e, fun a m x =>
    (congrArg f ((Submodule.Quotient.mk_eq_zero J).2 (Submodule.smul_mem_smul (show a ∈ (Ideal.torsionOf A H z).radical from m) trivial))).trans f.map_zero⟩

open scoped IsMulCommutative in
theorem exists_fun_of_commute (S : ι → Module.End O H) (cm : ∀ i j, Commute (S i) (S j)) {z : H} (nt : ∀ t : O, t • z = 0 → t = 0) (nil : ∀ i, ∃ n : ℕ, (S i ^ n) z = 0) :
    ∃ (f : H →ₗ[O] O) (x : H), f x = 1 ∧ ∀ i x, f (S i x) = 0 := by
  have := Algebra.isMulCommutative_adjoin O (s := .range S) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -; exact cm i j)
  obtain ⟨f, x, e, h⟩ := exists_fun (Algebra.adjoin O (.range S)) nt
  exact ⟨f, x, e, fun i => h ⟨S i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ (nil i)⟩

variable [IsAdicComplete (maximalIdeal O) O] (h : IsDifferentialGraded O C) (tf : ∀ c ≠ (0 : O), ∀ x : C, c • x = 0 → x = 0) (fin : ∀ n, HasFiniteHomology O C n) {k : ℤ}

theorem part_cyc (k) {x : C} (m : d x = 0) : h.part k x ∈ cyc h k := ⟨h.part_mem _ _, (h.d_part ..).trans (by simp [m])⟩

include h tf fin

theorem exists_cobd (g : C →ₗ[O] O) (z : ∀ x ∈ cyc h k, g x = 0) : ∃ m ≠ 0, ∃ η : C →ₗ[O] O, ∀ x, η (d x) = m * g (h.part k x) := by
  obtain ⟨t, t0, r, η, w, cl, ht⟩ := exists_dual h tf fin (k - 1)
  obtain ⟨L, _, _, inj⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra O L), Injective (algebraMap O L) := ⟨_, _, _, IsFractionRing.injective O (FractionRing O)⟩
  obtain ⟨u, hu⟩ : ∃ u : C →ₗ[O] L, ∀ x, u (d x) = algebraMap O L (g (h.part k x)) :=
    Op.EulerCycleRatio.HidaTheory.extend (div_field inj) (dL h) (Algebra.linearMap O L ∘ₗ g ∘ₗ h.part k) fun x m => by simp [z _ (part_cyc h k m)]
  obtain ⟨P, hP⟩ : ∃ P : C →ₗ[O] C, ∀ x, P x = t • (x - ∑ b, η b x • (w b).1) := ⟨t • (.id - ∑ b, (η b).smulRight (w b).1), by simp⟩
  obtain ⟨v, hv⟩ := factor (Algebra.linearMap O L) inj (u ∘ₗ P ∘ₗ h.part (k - 1) ∘ₗ (dL h).ker.subtype) fun x =>
    (ht _ (part_cyc h _ x.2)).elim fun y e => ⟨_, (hu y).symm.trans (congrArg u (e.trans (hP _).symm))⟩
  obtain ⟨ξ, e⟩ := extend_int (dL h) tf v
  exact ⟨t, t0, ξ, fun x => (e ⟨_, h.dd x⟩).trans (inj ((hv _).trans (by simp [← h.d_part, hP, cl, hu, h.part_self (h.part_mem k x), Algebra.smul_def])))⟩

theorem exists_pair (S : ι → Module.End O C) (hom : ∀ i, IsHom 0 (S i)) (cm : ∀ i j, Commute (S i) (S j)) {z : C} (mz : z ∈ DifferentialGrading.X k) (dz : d z = 0)
    (nt : ∀ (t : O) y, d y = t • z → t = 0) (nil : ∀ i, ∃ (n : ℕ) (y : C), (S i ^ n) z = d y) : ∃ f : C →ₗ[O] O, ∃ z ∈ DifferentialGrading.X k, d z = 0 ∧ f z = 1 ∧ (∀ y, f (d y) = 0) ∧
      ∀ i, ∃ m ≠ 0, ∃ η : C →ₗ[O] O, ∀ x, η (d x) = m * f (S i x) := by
  obtain ⟨H, _, _, _, c, su, ker⟩ := (fin k).exists_hom h
  have st (i x) (m : x ∈ cyc h k) : S i x ∈ cyc h k := ⟨show _ ∈ DifferentialGrading.X k by simpa using (hom i).deg m.1, ((hom i).comm x).trans (by rw [show d x = 0 from m.2, map_zero])⟩
  have ex (i) : ∃ U : Module.End O H, ∀ x, U (c x) = c ((S i).restrict (st i) x) :=
    ⟨c.ker.liftQ (c ∘ₗ (S i).restrict (st i)) (fun x m => ((ker x).1 m).elim fun y e => (ker _).2 ⟨S i y, ((hom i).comm y).trans (congrArg _ e)⟩) ∘ₗ
      (c.quotKerEquivOfSurjective su).symm.toLinearMap, by simp⟩
  choose U hU using ex
  obtain ⟨f, x, one, eig⟩ := exists_fun_of_commute U (fun i j => LinearMap.ext (su.forall.2 fun x => by
      simp only [Module.End.mul_apply, hU]; exact congrArg c (Subtype.ext (LinearMap.congr_fun (cm i j) x.1)))) (z := c ⟨z, mz, dz⟩)
    (fun t e => ((ker _).1 ((c.map_smul ..).trans e)).elim (nt t)) fun i => (nil i).imp fun n ⟨y, e⟩ => by
      rw [Module.End.pow_apply, ← Semiconj.iterate_right (f := c) (ga := (S i).restrict (st i)) (fun x => (hU i x).symm), ker, ← Module.End.pow_apply, Module.End.pow_restrict]
      exact ⟨y, e.symm⟩
  obtain ⟨x, rfl⟩ := su x
  obtain ⟨g, e⟩ := extend_int (dL h) tf (f ∘ₗ c ∘ₗ (h.part k).restrict fun _ m => part_cyc h k m)
  replace e (x) (m : x ∈ cyc h k) : g x = f (c ⟨x, m⟩) := (e ⟨x, m.2⟩).trans (congrArg (fun x => f (c x)) (Subtype.ext (h.part_self m.1)))
  refine ⟨g ∘ₗ h.part k, x, x.2.1, x.2.2, by rwa [LinearMap.comp_apply, h.part_self x.2.1, e _ x.2], fun y => ?_, fun i => ?_⟩
  · rw [LinearMap.comp_apply, e _ (part_cyc h k (h.dd y)), (ker _).2 ⟨h.part (k + 1) y, by rw [h.d_part, add_sub_cancel_right]⟩, map_zero]
  · simpa only [LinearMap.comp_apply, (hom i).deg.map_part h h, add_zero] using
      exists_cobd h tf fin (k := k) (g ∘ₗ S i) fun x m => (e _ (st i x m)).trans ((congrArg f (hU i ⟨x, m⟩)).symm.trans (eig ..))

end ArtinAllFields.EF.MC.TupleDescent.DescentTheta
