import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSumLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k]

theorem sum_bind_count {X : Type} {T : Finset X} {A : Multiset X} (h : ∀ c ∈ A, c ∈ T) (f : X → Multiset ℂ) : (A.bind f).sum = ∑ c ∈ T, (A.count c : ℂ) * (f c).sum := by
  rw [Multiset.sum_bind, Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  exact Finset.sum_subset (fun c hc => h c (Multiset.mem_toFinset.1 hc)) fun c _ hc => by
    rw [Multiset.count_eq_zero.2 fun x => hc (Multiset.mem_toFinset.2 x)]; simp

theorem hasMeanInnerProduct_cuspidal_trace_sums (M : PlaceMeanRules k) {ι : Type} {S : Finset (Pl k)} (T : Finset ι) (a b : ι → Sys k) (x y : ι → ℂ) (ha : ∀ i ∈ T, IsUnimodularCuspidalOff S (a i)) (hb : ∀ i ∈ T, IsUnimodularCuspidalOff S (b i))
    {φ ψ : Pl k → ℂ} (hφ : ∀ v ∉ S, φ v = ∑ i ∈ T, x i * tr (a i) v) (hψ : ∀ v ∉ S, ψ v = ∑ i ∈ T, y i * tr (b i) v) :
    HasMeanInnerProduct φ ψ (∑ i ∈ T, ∑ j ∈ T, x i * conj (y j) * if EqOff S (a i) (b j) then 1 else 0) := by
  have h : ∀ p ∈ T ×ˢ T, Bd (fun v => x p.1 * conj (y p.2) * (tr (a p.1) v * conj (tr (b p.2) v))) ∧
      HasDirichletMean₂ (fun v => x p.1 * conj (y p.2) * (tr (a p.1) v * conj (tr (b p.2) v))) (x p.1 * conj (y p.2) * if EqOff S (a p.1) (b p.2) then 1 else 0) := fun p hp => by
    have h1 := ha _ (Finset.mem_product.1 hp).1
    have h2 := hb _ (Finset.mem_product.1 hp).2
    obtain ⟨C, hC⟩ := (M.tm _ h1.tm).mul (M.tm _ h2.tm)
    exact ⟨⟨_, fun v => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hC v) (norm_nonneg _))⟩, M.mul _ _ _ (h1.ip M h2)⟩
  rw [← Finset.sum_product']
  refine M.ae _ _ _ (Finset.sum_induction _ Bd (fun _ _ ⟨C, h⟩ ⟨D, h'⟩ => ⟨C + D, fun v => norm_add_le_of_le (h v) (h' v)⟩) ⟨0, by simp⟩ fun p hp => (h p hp).1)
    ((ev_notMem S).mono fun v hv => ?_) (M.sum _ _ _ _ h)
  simp only [Finset.sum_apply, hφ v hv, hψ v hv, map_sum, map_mul, Finset.sum_mul_sum, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem norm_form {S T : Finset (Pl k)} (st : S ⊆ T) {γ : Sys k} {m : Multiset (Sys k)} (a : ∀ c ∈ m, IsUnimodularCuspidalOff S c) (b : ∀ v ∉ S, γ v = m.bind (· v)) :
    ∃ A : Multiset (Sys k), (∀ c ∈ A, IsUnimodularCuspidalOff T c ∧ ∀ v ∈ T, c v = 0) ∧ ∀ v ∉ T, γ v = A.bind (· v) := by
  refine ⟨m.map fun c v => if v ∈ T then 0 else c v, fun c hc => ?_, fun v hv => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hc
    obtain ⟨⟨f, hf⟩, h⟩ := (a d hd).mono st
    exact ⟨⟨⟨f, fun v hv => by simpa [hv] using hf v hv⟩, fun v hv => by simpa [hv] using h v hv⟩, fun v hv => if_pos hv⟩
  · simp only [Multiset.bind_map, if_neg hv, b v fun x => hv (st x)]

theorem tw_inj {S : Finset (Pl k)} {b : Sys k} (hb : IsUnimodularCuspidalOff S b) {e : Pl k → ℂ} (he : ∀ v, ‖e v‖ = 1) (fr : Free e) {i j : ℕ} (ij : i < j) :
    ¬ EqOff S (tw b (e ^ i)) (tw b (e ^ j)) := fun h => by
  obtain ⟨⟨f, hf⟩, hb⟩ := hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt ij
  refine fr ((d + 1) * f.n) (Nat.mul_pos d.succ_pos f.pos) ((ev_notMem S).mono fun v hv => ?_)
  have h1 := congrArg Multiset.prod (h v hv)
  have p0 : (b v).prod ≠ 0 := Multiset.prod_ne_zero fun x => by simpa using hb v hv 0 x
  have e0 : e v ≠ 0 := norm_ne_zero_iff.1 (by simp [he])
  simp only [tw, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, (hf v hv).1, Pi.pow_apply] at h1
  refine mul_left_cancel₀ (pow_ne_zero f.n (pow_ne_zero i e0)) ?_
  rw [mul_one, pow_mul, ← mul_pow, ← pow_add, ← add_assoc]
  exact (mul_left_cancel₀ p0 h1).symm

theorem distinctTwistsImplication_holds : DistinctTwistsImplication := by
  intro mn ch wa k _ _ γ δ ⟨S₁, m, a, b⟩ ⟨S₂, m', a', b'⟩
  have M := mn k
  obtain ⟨A, hA, eA⟩ := norm_form (Finset.subset_union_left (s₂ := S₂)) a b
  obtain ⟨B, hB, eB⟩ := norm_form (Finset.subset_union_right (s₁ := S₁)) a' b'
  generalize S₁ ∪ S₂ = S at hA eA hB eB
  obtain ⟨T, hT⟩ : ∃ T : Finset (Sys k), ∀ c, c ∈ T ↔ c ∈ A ∨ c ∈ B := ⟨(A + B).toFinset, by simp⟩
  have cu : ∀ c ∈ T, IsUnimodularCuspidalOff S c ∧ ∀ v ∈ S, c v = 0 := fun c hc => ((hT c).1 hc).elim (hA c) (hB c)
  have tA : ∀ v ∉ S, tr γ v = ∑ c ∈ T, (A.count c : ℂ) * tr c v := fun v hv => by
    rw [tr, eA v hv]; exact sum_bind_count (fun c hc => (hT c).2 (Or.inl hc)) _
  have tB : ∀ v ∉ S, tr δ v = ∑ c ∈ T, (B.count c : ℂ) * tr c v := fun v hv => by
    rw [tr, eB v hv]; exact sum_bind_count (fun c hc => (hT c).2 (Or.inr hc)) _
  have diag : ∀ (x y : Sys k → ℂ) (φ ψ : Pl k → ℂ), (∀ v ∉ S, φ v = ∑ c ∈ T, x c * tr c v) → (∀ v ∉ S, ψ v = ∑ c ∈ T, y c * tr c v) →
      HasMeanInnerProduct φ ψ (∑ c ∈ T, x c * conj (y c)) := fun x y φ ψ h h' => by
    convert hasMeanInnerProduct_cuspidal_trace_sums M T id id x y (fun c hc => (cu c hc).1) (fun c hc => (cu c hc).1) h h' using 1
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.sum_eq_single_of_mem c hc fun d hd dc => ?_, if_pos (show EqOff S (id c) (id c) from fun _ _ => rfl), mul_one]
    rw [if_neg fun e : EqOff S (id c) (id d) => dc (funext fun v => ?_), mul_zero]
    by_cases hv : v ∈ S
    · rw [(cu c hc).2 v hv, (cu d hd).2 v hv]
    · exact (e v hv).symm
  refine ⟨⟨∑ c ∈ T, A.count c * B.count c, by simpa using diag _ _ _ _ tA tB⟩, fun h => ?_, fun e he fr => ?_⟩
  · have t : ∀ v ∉ S, (tr γ - tr δ) v = ∑ c ∈ T, ((A.count c : ℂ) - B.count c) * tr c v := fun v hv => by
      simp only [Pi.sub_apply, tA v hv, tB v hv, sub_mul, Finset.sum_sub_distrib]
    have z := tendsto_nhds_unique (diag _ _ _ _ t t) h
    simp only [mul_conj] at z
    rw [← ofReal_sum, ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg _] at z
    have : A = B := Multiset.ext.2 fun c => by
      by_cases hc : c ∈ T
      · exact_mod_cast sub_eq_zero.1 (normSq_eq_zero.1 (z c hc))
      · rw [hT, not_or] at hc
        rw [Multiset.count_eq_zero.2 hc.1, Multiset.count_eq_zero.2 hc.2]
    exact (ev_notMem S).mono fun v hv => by rw [eA v hv, eB v hv, this]
  · have fin : ∀ c ∈ T, ∀ d ∈ T, {j : ℕ | EqOff S c (tw d (e ^ j))}.Finite := fun c _ d hd => Set.Subsingleton.finite fun i hi j hj => by
      rcases lt_trichotomy i j with h | h | h
      · exact absurd (fun v hv => (hi v hv).symm.trans (hj v hv)) (tw_inj (cu d hd).1 ((ch k).norm e he) fr h)
      · exact h
      · exact absurd (fun v hv => (hj v hv).symm.trans (hi v hv)) (tw_inj (cu d hd).1 ((ch k).norm e he) fr h)
    refine (T.finite_toSet.biUnion fun c hc => T.finite_toSet.biUnion (fin c hc)).subset fun j hj => by_contra fun n => hj ?_
    simp only [Set.mem_iUnion, not_exists, Set.mem_setOf_eq, Finset.mem_coe] at n
    have t : ∀ v ∉ S, tr (tw δ (e ^ j)) v = ∑ c ∈ T, (B.count c : ℂ) * tr (tw c (e ^ j)) v := fun v hv => by
      rw [tr, tw, eB v hv, Multiset.map_bind]; exact sum_bind_count (fun c hc => (hT c).2 (Or.inr hc)) _
    convert hasMeanInnerProduct_cuspidal_trace_sums M T id (tw · (e ^ j)) _ _ (fun c hc => (cu c hc).1) (fun c hc => ((wa k).tw S c _ ((ch k).pow e j he)).2 (cu c hc).1) tA t using 1
    exact (Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun d hd => by rw [id, if_neg (n c hc d hd), mul_zero]).symm

end GeneralLinearForms.LanglandsGroupStatements
