import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.RegularIwasawaAlgebra
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFieldsProofs.RatioQuotientCollision
open ArtinSoluble Iwasawa IsLocalRing ArtinAllFields
variable {p : ℕ} [Fact p.Prime] {κ : Type} [Field κ] [PComplete p κ] {ι : Type} [Fintype ι] [DecidableEq ι]

def coord (s : ι) (z : Multiplicative (ι → ℤ_[p])) : ℤ_[p] := Multiplicative.toAdd z s
theorem continuous_coord (s : ι) : Continuous (coord (p := p) s) := (continuous_apply s).comp continuous_toAdd

def gen (s : ι) : Multiplicative (ι → ℤ_[p]) := Multiplicative.ofAdd (Pi.single s 1)

theorem closure_gen : ((Subgroup.closure (Set.range (gen (p := p) (ι := ι)))).topologicalClosure : Set (Multiplicative (ι → ℤ_[p]))) = Set.univ := by
  rw [Subgroup.topologicalClosure_coe]
  refine (Dense.mono (s₁ := Set.range (Multiplicative.ofAdd ∘ Pi.map fun (_ : ι) (n : ℤ) => (n : ℤ_[p]))) ?_ ?_).closure_eq
  · rintro _ ⟨n, rfl⟩
    have : Multiplicative.ofAdd (Pi.map (fun (_ : ι) (n : ℤ) => (n : ℤ_[p])) n) = ∏ s, gen (p := p) s ^ n s := by
      apply Multiplicative.toAdd.injective
      simp only [gen, toAdd_prod, toAdd_zpow, toAdd_ofAdd]
      funext t; simp [Finset.sum_apply, Pi.single_apply]
    rw [Function.comp_apply, this]
    exact Subgroup.prod_mem _ fun s _ => Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self s)) _
  · exact ((Multiplicative.ofAdd.surjective.denseRange).comp (DenseRange.piMap fun _ => PadicInt.denseRange_intCast) continuous_ofAdd)

theorem moment_mul_coord (μ ν : Iwasawa κ (Multiplicative (ι → ℤ_[p]))) (s : ι) :
    measureIntegral (μ * ν) (coord s) = measureIntegral μ (coord s) * aug κ _ ν + aug κ _ μ * measureIntegral ν (coord s) := by
  have := dvd_moment_mul_sub_sum μ ν (continuous_coord s) (u := ![coord s, 1]) (v := ![1, coord s])
    (Fin.forall_fin_two.2 ⟨continuous_coord s, continuous_const⟩) (Fin.forall_fin_two.2 ⟨continuous_const, continuous_coord s⟩)
    (c := 0) fun a b => by simp [coord, Fin.sum_univ_two]
  rw [map_zero, zero_dvd_iff, sub_eq_zero, Fin.sum_univ_two] at this
  simpa using this

theorem moment_coord_gen (s t : ι) : measureIntegral (of κ (gen (p := p) t) - 1) (coord s) = if t = s then 1 else 0 := by
  have h := moment_add_left (of κ (gen (p := p) t) - 1) 1 (continuous_coord s)
  rw [sub_add_cancel, measureIntegral_of (continuous_coord s), ← map_one (of κ), measureIntegral_of (continuous_coord s), map_one] at h
  rw [show coord s (1 : Multiplicative (ι → ℤ_[p])) = 0 from rfl, map_zero, add_zero] at h
  rw [← h]
  by_cases e : t = s
  · simp [coord, gen, e]
  · simp [coord, gen, e, Ne.symm e]

theorem maximal_eq_span (h : (p : κ) = 0) :
    maximalIdeal (Iwasawa κ (Multiplicative (ι → ℤ_[p]))) = Ideal.span (Set.range fun s => of κ (gen (p := p) (ι := ι) s) - 1) := by
  have hmax : IsAdicComplete (maximalIdeal κ) κ := by rw [(maximalIdeal κ).eq_bot_or_top.resolve_right (maximalIdeal.isMaximal κ).ne_top]; infer_instance
  have e : maximalIdeal (Iwasawa κ (Multiplicative (ι → ℤ_[p]))) = RingHom.ker (aug κ (Multiplicative (ι → ℤ_[p]))) := by
    ext μ
    rw [maximalIdeal_eq, mem_adicIdeal, (maximalIdeal κ).eq_bot_or_top.resolve_right (maximalIdeal.isMaximal κ).ne_top]
    rfl
  rw [e, ker_aug, ← closure_gen, augIdeal_topologicalClosure, augIdeal, ← Set.range_comp]
  rfl

theorem sub_lin_mem (h : (p : κ) = 0) {x : Iwasawa κ (Multiplicative (ι → ℤ_[p]))} (hx : x ∈ maximalIdeal (Iwasawa κ (Multiplicative (ι → ℤ_[p])))) :
    x - ∑ s, algebraMap κ _ (measureIntegral x (coord s)) * (of κ (gen (p := p) s) - 1) ∈
      maximalIdeal (Iwasawa κ (Multiplicative (ι → ℤ_[p]))) • maximalIdeal (Iwasawa κ (Multiplicative (ι → ℤ_[p]))) := by
  have hmax : IsAdicComplete (maximalIdeal κ) κ := by rw [(maximalIdeal κ).eq_bot_or_top.resolve_right (maximalIdeal.isMaximal κ).ne_top]; infer_instance
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((maximal_eq_span h).le hx)
  have lin : ∀ (t : Finset ι) s, measureIntegral (∑ i ∈ t, a i * (of κ (gen (p := p) i) - 1)) (coord s) = ∑ i ∈ t, if i = s then aug κ _ (a i) else 0 := fun t s => by
    induction t using Finset.induction_on with
    | empty => simp [moment_zero_left (continuous_coord s)]
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, moment_add_left _ _ (continuous_coord s), ih, moment_mul_coord, moment_coord_gen]
      simp
  simp only [lin, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← Finset.sum_sub_distrib, smul_eq_mul]
  refine sum_mem fun i _ => ?_
  rw [← sub_mul]
  refine Ideal.mul_mem_mul ?_ ((maximal_eq_span h).ge (Ideal.subset_span ⟨i, rfl⟩))
  rw [maximalIdeal_eq, mem_adicIdeal]; simp

theorem exists_prime (h : (p : κ) = 0) (y : ι → Iwasawa κ (Multiplicative (ι → ℤ_[p])))
    (hy : ∀ t, aug κ _ (y t) = 0) (inv : ∀ s₀ : ι, ∃ c : ι → κ, ∀ s, ∑ t, c t * measureIntegral (y t) (coord s) = if s₀ = s then 1 else 0) (t₀ : ι) :
    ∃ Q : Ideal (Iwasawa κ (Multiplicative (ι → ℤ_[p]))), Q.IsPrime ∧ Q ≤ maximalIdeal _ ∧ (∀ t, t ≠ t₀ → y t ∈ Q) ∧ y t₀ ∉ Q := by
  have hmax : IsAdicComplete (maximalIdeal κ) κ := by rw [(maximalIdeal κ).eq_bot_or_top.resolve_right (maximalIdeal.isMaximal κ).ne_top]; infer_instance
  let M := maximalIdeal (Iwasawa κ (Multiplicative (ι → ℤ_[p])))
  have ym : ∀ t, y t ∈ M := fun t => by rw [show M = _ from maximalIdeal_eq, mem_adicIdeal, hy t]; exact zero_mem _
  have gen_le : M ≤ Ideal.span (Set.range y) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian M) (maximalIdeal_le_jacobson ⊥) ?_
    refine (maximal_eq_span h).le.trans (Ideal.span_le.2 ?_)
    rintro _ ⟨s₀, rfl⟩
    obtain ⟨c, hc⟩ := inv s₀
    let w := ∑ t, algebraMap κ (Iwasawa κ (Multiplicative (ι → ℤ_[p]))) (c t) * y t
    have hw : w ∈ Ideal.span (Set.range y) := sum_mem fun t _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)
    have wm : w ∈ M := sum_mem fun t _ => Ideal.mul_mem_left _ _ (ym t)
    have momw : ∀ s, measureIntegral w (coord s) = if s₀ = s then 1 else 0 := fun s => by
      rw [← hc s]
      have : ∀ T : Finset ι, measureIntegral (∑ t ∈ T, algebraMap κ (Iwasawa κ (Multiplicative (ι → ℤ_[p]))) (c t) * y t) (coord s) = ∑ t ∈ T, c t * measureIntegral (y t) (coord s) := fun T => by
        induction T using Finset.induction_on with
        | empty => simp [moment_zero_left (continuous_coord s)]
        | insert t T ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, moment_add_left _ _ (continuous_coord s), ih, ← Algebra.smul_def, moment_smul_left _ (continuous_coord s)]
      exact this _
    have k := sub_lin_mem h wm
    rw [Finset.sum_eq_single s₀ (fun b _ hb => by rw [momw, if_neg hb.symm, map_zero, zero_mul]) (by simp), momw, if_pos rfl, map_one, one_mul] at k
    show of κ (gen (p := p) s₀) - 1 ∈ _
    rw [show of κ (gen (p := p) s₀) - 1 = w + -(w - (of κ (gen (p := p) s₀) - 1)) by ring]
    exact add_mem (Submodule.mem_sup_left hw) (Submodule.mem_sup_right (neg_mem k))
  classical
  let I : Ideal (Iwasawa κ (Multiplicative (ι → ℤ_[p]))) := Ideal.span ↑((Finset.univ.erase t₀).image y)
  have hI : I ≤ M := Ideal.span_le.2 fun x hx => by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx; exact ym t
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le hI
  refine ⟨Q, hQ.1.1, le, fun t ht => hQ.1.2 (Ideal.subset_span (by simpa using ⟨t, ht, rfl⟩)), fun h0 => ?_⟩
  have QM : Q = M := le.antisymm (gen_le.trans (Ideal.span_le.2 (by
    rintro _ ⟨t, rfl⟩
    by_cases e : t = t₀
    · rw [e]; exact h0
    · exact hQ.1.2 (Ideal.subset_span (by simpa using ⟨t, e, rfl⟩)))))
  have h1 := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes I Q hQ
  have h2 : Cardinal.toENat (Submodule.spanRank I) ≤ ((Finset.univ.erase t₀).card : ℕ∞) := by
    refine le_trans (OrderHomClass.mono Cardinal.toENat (Submodule.spanRank_span_le_card _)) ?_
    simp only [Finset.coe_sort_coe, Cardinal.mk_coe_finset]
    rw [map_natCast]
    exact Nat.cast_le.2 Finset.card_image_le
  have h3 : (M.height : WithBot ℕ∞) = Fintype.card ι := by
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, BaseChange₃.ringKrullDim_iwasawa κ (ContinuousMulEquiv.refl (Multiplicative (ι → ℤ_[p])))]
    simp [ringKrullDim_eq_zero_of_field]
  have h4 : M.height = (Fintype.card ι : ℕ∞) := WithBot.coe_inj.1 (h3.trans (WithBot.coe_natCast _).symm)
  have h5 := (h4.symm.le.trans (QM ▸ h1)).trans h2
  rw [Nat.cast_le, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h5
  have := Fintype.card_pos_iff.2 ⟨t₀⟩
  omega

end ArtinAllFieldsProofs.RatioQuotientCollision
