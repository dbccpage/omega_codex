import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.EF.ParallelLoci.ParallelWeights
open ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical
variable {T Λ : Type} [CommRing T] [IsCNL T] [CommRing Λ] [IsCNL Λ] [Algebra T Λ]

theorem mem_of_near {N : Type} [AddCommGroup N] [Module T N] [Module.Finite T N] (J : ℕ → Submodule T N) (a : Antitone J) (z : ∀ x, (∀ k, x ∈ J k) → x = 0)
    {M : Submodule T N} {x} (h : ∀ k, ∃ y ∈ M, y - x ∈ J k) : x ∈ M := by
  let : Module Tᵐᵒᵖ N := .compHom N ((RingHom.id T).fromOpposite mul_comm)
  have : IsCentralScalar T N := ⟨fun _ _ => rfl⟩
  have : IsLocalRing (TrivSqZeroExt T N) := .of_isUnit_or_isUnit_one_sub_self fun a => by
    simpa [TrivSqZeroExt.isUnit_iff_isUnit_fst] using isUnit_or_isUnit_one_sub_self a.fst
  have := isCNL_of_finite_of_isLocalRing (algebraMap T (TrivSqZeroExt T N)) (RingHom.finite_algebraMap.2 (inferInstanceAs (Module.Finite T (T × N))))
  let I (M : Submodule T N) : Ideal (TrivSqZeroExt T N) := ⟨⟨⟨{r | r.fst = 0 ∧ r.snd ∈ M}, fun a b => ⟨by simp [a.1, b.1], M.add_mem a.2 b.2⟩⟩, rfl, M.zero_mem⟩,
    fun c r m => by simpa [m.1] using M.smul_mem c.fst m.2⟩
  refine ((Submodule.Quotient.mk_eq_zero (I M) (x := .inr x)).1 (IsCont.krull (A := TrivSqZeroExt T N) Module.Finite.fg_top fun n => ?_)).2
  obtain ⟨k, le⟩ := CA.chevalley (fun k => I (J k)) (Antitone.directed_ge fun _ _ l _ m => ⟨m.1, a l m.2⟩)
    (eq_bot_iff.2 fun r m => TrivSqZeroExt.ext (Ideal.mem_iInf.1 m 0).1 (z _ fun k => (Ideal.mem_iInf.1 m k).2)) n
  obtain ⟨y, m, j⟩ := h k
  rw [ringJacobson_eq_maximalIdeal, (Submodule.Quotient.eq (I M) (x := .inr x) (y := (.inr (-(y - x)) : TrivSqZeroExt T N) • 1)).2 ⟨by simp, by simpa⟩, Submodule.Quotient.mk_smul]
  exact Submodule.smul_mem_smul (le ⟨rfl, neg_mem j⟩) trivial

theorem closed_mem {G X : Type} [TopologicalSpace G] [AddCommGroup X] [Module Λ X] [Module T X] [IsScalarTower T Λ X] {f : G → X} (c : IsCont Λ f)
    (M : Submodule T X) (fg : M.FG) : IsClosed {g | f g ∈ M} := isClosed_iff_frequently.2 fun g h => by
  obtain ⟨L, fL, -, ev⟩ := c
  let N := M ⊔ T ∙ f g
  have : Module.Finite T N := Module.Finite.iff_fg.2 (fg.sup (Submodule.fg_span_singleton _))
  refine mem_of_near (fun k => ((Ring.jacobson Λ ^ k • L).restrictScalars T).comap N.subtype) (fun _ _ l _ m => Submodule.smul_mono_left (N := L) (Ideal.pow_le_pow_right l) m)
    (fun x h => Subtype.ext (IsCont.krull fL h)) (M := M.comap N.subtype) (x := ⟨f g, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩) fun k => ?_
  obtain ⟨a, m, e⟩ := (h.and_eventually (ev k g)).exists
  exact ⟨⟨f a, Submodule.mem_sup_left m⟩, m, e⟩

open MvPowerSeries
variable {O κ σ : Type} [CommRing O] [IsCNL O] [IsDomain O] [IsDiscreteValuationRing O] [Field κ] [CharZero κ] [Fintype σ]

theorem inj_of_deriv (F : MvPowerSeries σ O →+* κ) (c : ∀ a, F (.C a) = 0 → a = 0) (h : ∀ r, F r = 0 → ∀ i, F (CompatibilityTheory.MvPowerSeries.pderiv O i r) = 0) (r) (z : F r = 0) : r = 0 := by
  obtain ⟨_, ⟨α, rfl⟩, min⟩ := wellFounded_dvdNotUnit.has_min (.range fun α => coeff α r) ⟨_, 0, rfl⟩
  have dv (β) : coeff α r ∣ coeff β r := by_contra fun n => min _ ⟨β, rfl⟩ (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total ..).resolve_left n) n)
  obtain ⟨s, e⟩ : MvPowerSeries.C (coeff α r) ∣ r := by choose s e using dv; exact ⟨s, MvPowerSeries.ext fun β => (e β).trans (coeff_C_mul β s _).symm⟩
  by_contra ne
  replace ne : coeff α r ≠ 0 := fun z => ne (by simpa [z] using e)
  have one : coeff α s = 1 := by simpa [ne] using congrArg (coeff α) e
  replace z : F s = 0 := (mul_eq_zero.1 (by rwa [e, map_mul] at z)).resolve_left (mt (c _) ne)
  obtain ⟨H, hH⟩ : ∃ H : (σ →₀ ℕ) → MvPowerSeries σ O, ∀ α β, coeff β (H α) = coeff (β + α) s * (∏ i, (β i + α i).choose (α i) : ℕ) := ⟨fun α β => _, fun _ _ => rfl⟩
  have k (m : Multiset σ) : F (H m.toFinsupp) = 0 := by
    induction m using Multiset.induction with
    | empty => rwa [map_zero, show H 0 = s by ext; simp [hH]]
    | cons i m ih =>
      rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
      generalize m.toFinsupp = α at ih
      suffices CompatibilityTheory.MvPowerSeries.pderiv O i (H α) = (α i + 1) • H (.single i 1 + α) by simpa [this, Nat.cast_add_one_ne_zero] using h _ ih i
      ext β
      rw [coeff_pderiv, map_nsmul, hH, hH, add_assoc, nsmul_eq_mul', mul_assoc, mul_assoc]
      congr 1; norm_cast; congr 1
      rw [Fintype.prod_eq_prod_compl_mul i, Fintype.prod_eq_prod_compl_mul i, mul_assoc, mul_assoc]
      refine congrArg₂ _ (Finset.prod_congr rfl fun j m => by simp at m; simp [m]) ?_
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, add_assoc, add_comm 1, Nat.choose_succ_right_eq]; congr 1; omega
  exact ((isUnit_iff_constantCoeff (φ := H α)).2 (by simp [← coeff_zero_eq_constantCoeff, hH, one])).map F |>.ne_zero (by simpa using k α.toMultiset)

theorem exists_expand (r : MvPowerSeries σ O) : ∃ (c : O) (s : σ → MvPowerSeries σ O), r = algebraMap O _ c + ∑ i, s i * .X i := by
  obtain ⟨e, h⟩ := Ser.exists_equiv (O := O) (σ := σ)
  obtain ⟨s, k⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ser.sub_const_mem (e.symm r))
  exact ⟨Ser.const O (e.symm r), fun i => e (s i), by simpa [h] using congrArg e (eq_add_of_sub_eq' k.symm)⟩

variable [Algebra O T] [Algebra O κ] [Algebra T κ] [Algebra Λ κ] [IsScalarTower T Λ κ] [IsScalarTower O T κ] [IsLocalHom (algebraMap T Λ)]

theorem chain (F : MvPowerSeries σ O →ₐ[O] T) (m : ∀ i, F (.X i) ∈ maximalIdeal T) (d : Derivation O T κ) {M : Submodule Λ κ} (fg : M.FG) (h : ∀ a, d a ∈ M) (r) :
    d (F r) = ∑ i, F (CompatibilityTheory.MvPowerSeries.pderiv O i r) • d (F (.X i)) := by
  obtain ⟨δ, e⟩ : ∃ δ : MvPowerSeries σ O →+ κ, ∀ r, δ r = d (F r) - ∑ i, F (CompatibilityTheory.MvPowerSeries.pderiv O i r) • d (F (.X i)) :=
    ⟨.mk' (fun r => d (F r) - ∑ i, F (CompatibilityTheory.MvPowerSeries.pderiv O i r) • d (F (.X i))) fun _ _ => by simp only [map_add, add_smul, Finset.sum_add_distrib]; abel, fun _ => rfl⟩
  refine sub_eq_zero.1 (Submodule.span_eq_bot.1 (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ (.span Λ (.range δ))
    (fg.of_le ?_) ?_ (maximalIdeal_le_jacobson _)) _ ⟨r, e r⟩) <;> refine Submodule.span_le.2 (Set.range_subset_iff.2 fun r => ?_)
  · rw [e]; exact M.sub_mem (h _) (sum_mem fun _ _ => M.smul_of_tower_mem _ (h _))
  obtain ⟨c, s, rfl⟩ := exists_expand r
  rw [map_add, show δ (algebraMap O _ c) = 0 by simp [e], zero_add, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have k : ∑ j, F (CompatibilityTheory.MvPowerSeries.pderiv O j (.X i)) • d (F (.X j)) = d (F (.X i)) := by rw [Fintype.sum_eq_single i fun j h => by simp [h.symm]]; simp
  have : δ (s i * .X i) = algebraMap T Λ (F (.X i)) • δ (s i) := by
    simp only [e, map_mul, Derivation.leibniz, smul_eq_mul, map_add, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, k, algebraMap_smul, smul_sub]; abel
  exact this ▸ Submodule.smul_mem_smul (map_nonunit _ _ (m i)) (Submodule.subset_span ⟨_, rfl⟩)

theorem der_integral {R : Type} [CommRing R] (F : R →+* T) (d : Derivation O T κ) (z : ∀ r, d (F r) = 0) {t} (int : F.IsIntegralElem t) [FaithfulSMul T κ] : d t = 0 := by
  obtain ⟨q, mo, e⟩ := int
  by_contra ne
  have k (q : Polynomial R) : d (q.eval₂ F t) = q.derivative.eval₂ F t • d t := by
    induction q using Polynomial.induction_on' with
    | add _ _ a b => simp [a, b, add_smul]
    | monomial n a => simp [z, Polynomial.derivative_monomial, Algebra.smul_def, mul_assoc]
  have l (n : ℕ) : (Polynomial.derivative^[n] q).eval₂ F t = 0 := by
    induction n with
    | zero => exact e
    | succ n ih => rw [Function.iterate_succ_apply']; simpa [ih, Algebra.smul_def, ne] using k (Polynomial.derivative^[n] q)
  simpa [← Polynomial.factorial_smul_hasseDeriv, Polynomial.hasseDeriv_natDegree_eq_C, mo, Nat.factorial_ne_zero] using congrArg (algebraMap T κ) (l q.natDegree)

theorem exists_prime [FaithfulSMul T κ] [IsLocalHom (algebraMap O T)] {p : ℕ} [Fact p.Prime] (pm : (p : O) ∈ maximalIdeal O) (x : σ → T) (m : ∀ i, x i ∈ maximalIdeal T)
    (res : ∀ t : T, ∃ c, t - algebraMap O T c ∈ maximalIdeal T) (rad : ∀ I : Ideal T, (∀ i, x i ∈ I) → (p : T) ∈ I → ∀ t ∈ maximalIdeal T, t ∈ I.radical)
    {V : Type} (t : V → T) (U : Submodule κ (V → κ)) (dim : Fintype.card σ ≤ Module.finrank κ U)
    (h : ∀ u ∈ U, ∃ d : Derivation O T κ, (∃ M : Submodule Λ κ, M.FG ∧ ∀ a, d a ∈ M) ∧ ∀ v, d (t v) = u v) :
    ∃ Q : Ideal T, Q.IsPrime ∧ (∀ i, x i ∈ Q) ∧ (p : T) ∉ Q := by
  obtain ⟨F, e⟩ := CA.exists_eval (R := O) _ x m
  obtain rfl := funext e
  have mx {r : MvPowerSeries σ O} : r ∈ maximalIdeal _ ↔ constantCoeff r ∈ maximalIdeal O := isUnit_iff_constantCoeff.not
  have fin : F.toRingHom.Finite := by
    refine finite_of_radical (maximalIdeal _) _ (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (Ideal.map_le_iff_le_comap.2 fun r k => ?_))
      (rad _ (fun i => Ideal.mem_map_of_mem F.toRingHom (mx.2 (by simp))) (map_natCast F.toRingHom p ▸ Ideal.mem_map_of_mem _ (mx.2 (by rwa [map_natCast])))))
      (residue_surjective.forall.2 fun t => (res t).elim fun c k => ⟨algebraMap O _ c, (Ideal.Quotient.eq.2 (by simpa using k)).symm⟩)
    obtain ⟨c, s, rfl⟩ := exists_expand r
    have : ¬ IsUnit c := by simpa [MvPowerSeries.algebraMap_apply] using mx.1 k
    exact add_mem (by simpa) (sum_mem fun i _ => Ideal.mul_mem_left _ _ (m i))
  let W : Submodule κ (Derivation O T κ) := ⟨⟨⟨{d | ∀ r, d (F r) = ∑ i, F (CompatibilityTheory.MvPowerSeries.pderiv O i r) • d (F (.X i))}, fun a b r => by simp [a r, b r, Finset.sum_add_distrib]⟩, by simp⟩,
    fun c d a r => by simp [a r, Finset.mul_sum]⟩
  let ev {V : Type} (t : V → T) : W →ₗ[κ] V → κ := ⟨⟨fun d v => d.1 (t v), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inj : Function.Injective (ev fun i => F (.X i)) := (injective_iff_map_eq_zero _).2 fun d z => Subtype.ext (Derivation.ext fun t =>
    der_integral F.toRingHom d.1 (fun r => (d.2 r).trans (Fintype.sum_eq_zero _ fun i => smul_eq_zero_of_right _ (congrFun z i))) (fin.to_isIntegral t))
  have := FiniteDimensional.of_injective _ inj
  have le : U ≤ LinearMap.range (ev t) := fun u k => have ⟨d, ⟨_, fg, b⟩, e⟩ := h u k; ⟨⟨d, chain F m d fg b⟩, funext e⟩
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ((LinearMap.finrank_le_finrank_of_injective inj).antisymm
    ((Module.finrank_pi κ).trans_le (dim.trans ((Submodule.finrank_mono le).trans (ev t).finrank_range_le))))).1 inj
  have p0 : (p : O) ∉ RingHom.ker (algebraMap O κ) := by simp [NeZero.ne p]
  have ker := inj_of_deriv ((algebraMap T κ).comp F.toRingHom) (fun a z => by_contra fun ne => p0 ((eq_maximalIdeal ((RingHom.ker_isPrime (algebraMap O κ)).isMaximal
      ((Submodule.ne_bot_iff _).2 ⟨a, by rwa [RingHom.mem_ker, IsScalarTower.algebraMap_apply O T κ, ← F.commutes], ne⟩))).ge pm)) fun r z i => by
    obtain ⟨d, e⟩ := onto (Pi.single i 1)
    have e (j) : d.1 (F (.X j)) = _ := congrFun e j
    simpa [show F r = 0 by simpa using z, e, Algebra.smul_def, Pi.single_apply] using (d.2 r).symm
  obtain ⟨Q, e⟩ := fin.to_isIntegral.comap_surjective ((injective_iff_map_eq_zero F).2 fun r z => ker r (by simp [z])) ⟨_, RingHom.ker_isPrime (constantCoeff (σ := σ) (R := O))⟩
  have k (r) : F r ∈ Q.1 ↔ constantCoeff r = 0 := SetLike.ext_iff.1 (congrArg (·.1) e) r
  exact ⟨Q.1, Q.2, fun i => (k _).2 (by simp), fun h => p0 (by rw [show (p : O) = 0 by simpa [h] using k p]; exact zero_mem _)⟩

end ArtinAllFields.EF.ParallelLoci.ParallelWeights
