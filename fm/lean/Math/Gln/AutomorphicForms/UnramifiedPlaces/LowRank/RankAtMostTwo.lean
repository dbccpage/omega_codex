import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RepresentedSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Pointwise

namespace UnramifiedPlaces.Rank
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent
open GeneralLinearForms.Descent.Part (bt ta)
open GeneralLinearForms.ProductsFromTransfers (tn)

variable {K : Type} [Field K] [NumberField K]

theorem tensor_finset_sum₃ {ι : Type} (s : Finset ι) (a : Multiset ℂ) (b : ι → Multiset ℂ) : ten a (∑ i ∈ s, b i) = ∑ i ∈ s, ten a (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [ten]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]; simp [ten, Multiset.bind_add]

theorem card_tensor₄ (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by
  simp [ten, Multiset.card_bind, Function.comp_def]

theorem tr_mul (α β : Sys K) (v : Pl K) : tr (tn α β) v = tr α v * tr β v := by
  have l (z : ℂ) : ((β v).map fun y => z * y).sum = z * (β v).sum :=
    (Multiset.sum_map_mul_left (s := β v) (a := z) (f := fun y => y)).trans (by rw [Multiset.map_id'])
  have r : ((α v).map fun z => z * (β v).sum).sum = (α v).sum * (β v).sum :=
    (Multiset.sum_map_mul_right (s := α v) (a := (β v).sum) (f := fun y => y)).trans (by rw [Multiset.map_id'])
  refine Eq.trans ?_ r
  rw [tr, tn, ten, Multiset.sum_bind]
  exact congrArg _ (Multiset.map_congr rfl fun z _ => l z)

theorem norm_sum_le_card {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) : ‖a.sum‖ ≤ a.card := by
  have e : a.map (fun x => ‖x‖) = a.map fun _ => (1 : ℝ) := Multiset.map_congr rfl h
  have l : ‖a.sum‖ ≤ (a.map fun x => ‖x‖).sum := norm_multiset_sum_le a
  rw [e] at l
  simpa using l

theorem Cus_empty_ch_of_Chr {e : Pl K → ℂ} (he : Chr e) : IsUnimodularCuspidalOff ∅ (ch e) :=
  ⟨he, fun v _ z hz => by rw [Multiset.mem_singleton.1 hz]; exact (allFieldsUnramifiedCharacterRules_holds K).norm e he v⟩

theorem recip {α : Sys K} {γ : Sys ℚ} {c : ℂ} (ha : Bd (tr α)) (hg : Bd (tr (res K γ))) (h : HasMeanInnerProduct (tr (inductionToRat α)) (tr γ) c) :
    HasMeanInnerProduct (tr α) (tr (res K γ)) c := by
  choose T _ hT using (degs K).fib
  refine (hasDirichletMean_degreeOnePlaceSum_iff hT (degs K) (Pair.bounded_mul_conj ha hg) c).1 ?_
  rw [degreeOnePlaceSum_projection_formula hT, ← trace_inductionToRat hT]
  exact h

theorem inner_le_mul_inner_of_eventually {φ φ' ψ : Pl K → ℂ} {a b C : ℕ} (bφ : Bd φ) (bφ' : Bd φ') (bψ : Bd ψ) (h : HasMeanInnerProduct φ φ' a) (h' : HasMeanInnerProduct ψ ψ b)
    (e : ∀ᶠ v in cofinite, ∃ t : ℝ, t ≤ C ∧ φ v * conj (φ' v) = t * (ψ v * conj (ψ v))) : a ≤ C * b := by
  have ev : ∀ᶠ v in cofinite, (φ v * conj (φ' v)).re ≤ ((C : ℂ) * (ψ v * conj (ψ v))).re := e.mono fun v ⟨t, ht, hv⟩ => by
    rw [hv, mul_conj, ← ofReal_natCast, ← ofReal_mul, ← ofReal_mul, ofReal_re, ofReal_re]
    exact mul_le_mul_of_nonneg_right ht (normSq_nonneg _)
  have l := (auxiliary_assembly_step_holds K).le _ (fun v => (C : ℂ) * (ψ v * conj (ψ v))) _ _ (Pair.bounded_mul_conj bφ bφ') (Pair.bd_smul (C : ℂ) (Pair.bounded_mul_conj bψ bψ)) ev h ((auxiliary_assembly_step_holds K).mul _ _ _ h')
  rw [← Nat.cast_mul, natCast_re, natCast_re] at l
  exact_mod_cast l

theorem exists_induced (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (I : InductionRestrictionRules M) : ∃ χ : Pl M → ℂ, Chr χ ∧
    HasMeanInnerProduct (tr (inductionToRat (ch χ))) (tr (inductionToRat (ch χ))) 1 ∧ ∀ᶠ w in cofinite, (inductionToRat (ch χ) w).card = Module.finrank ℚ M := by
  obtain ⟨⟨χ, hχ⟩, hres, -⟩ := Descent.chi M
  have g1 : ∀ v : Pl M, Hk.gal (1 : Gal(M/ℚ)) v = v := fun v => HeightOneSpectrum.ext (one_smul _ _)
  have c1 : Chr χ := by simpa only [g1] using (hχ 1).1
  have n0 : ∀ v, χ v ≠ 0 := fun v h => by simpa [h] using (allFieldsUnramifiedCharacterRules_holds M).norm χ c1 v
  have A := auxiliary_assembly_step_holds M
  have b1 := bt (Cus_empty_ch_of_Chr c1).wa
  have wγ := I.down _ (Cus_empty_ch_of_Chr c1).wa
  have wr := I.up _ wγ
  refine ⟨χ, c1, ?_, ?_⟩
  · have et : tr (res M (inductionToRat (ch χ))) =ᶠ[cofinite] tr (∑ σ : Gal(M/ℚ), ch fun v => χ (Hk.gal σ v)) := hres.mono fun v hv => by
      unfold tr
      rw [hv, Finset.sum_apply]
      rfl
    have o : ∀ σ : Gal(M/ℚ), HasMeanInnerProduct (tr (ch χ)) (tr (ch fun v => χ (Hk.gal σ v))) (if σ = 1 then 1 else 0) := fun σ => by
      have p := IsUnimodularCuspidalOff.ip A (Cus_empty_ch_of_Chr c1) (Cus_empty_ch_of_Chr (hχ σ).1)
      by_cases h : σ = 1
      · have q : EqOff ∅ (ch χ) (ch fun v => χ (Hk.gal σ v)) := fun v _ => by simp only [ch, h, g1]
        rw [if_pos q] at p
        rwa [if_pos h]
      · have q : ¬ EqOff ∅ (ch χ) (ch fun v => χ (Hk.gal σ v)) := fun x => (hχ σ).2 h 1 one_pos (.of_forall fun v => by
          have y : χ v = χ (Hk.gal σ v) := Multiset.singleton_inj.1 (x v (Finset.notMem_empty v))
          show (χ (Hk.gal σ v) / χ v) ^ 1 = 1
          rw [← y, div_self (n0 v), one_pow])
        rw [if_neg q] at p
        rwa [if_neg h]
    obtain ⟨n, hn⟩ := (waP ℚ _ _ wγ wγ).1
    have h2 := Pair.sum_r A Finset.univ (fun σ : Gal(M/ℚ) => tr (ch fun v => χ (Hk.gal σ v))) (fun σ => if σ = 1 then 1 else 0) b1
      fun σ _ => ⟨bt (Cus_empty_ch_of_Chr (hχ σ).1).wa, o σ⟩
    have h3 := Pair.congr A b1 (bt wr) .rfl et (recip b1 (bt wr) hn)
    rw [match_tr_sum] at h3
    have h4 : (n : ℂ) = 1 := (Pair.unique h3 h2).trans (by simp)
    rwa [h4] at hn
  · obtain ⟨n, hn⟩ := (was ℚ).tm _ wγ
    obtain ⟨v, -, h1, h2⟩ := ((degs M).inf.and_eventually (((degs M).up _ hn).and hres)).exists
    have k := congrArg Multiset.card (h2 (ch χ))
    rw [res, Multiset.card_map, h1.1, Multiset.card_sum] at k
    have k' : n = Nat.card Gal(M/ℚ) := by simpa [ch] using k
    exact hn.mono fun w hw => hw.1.trans (k'.trans (IsGalois.card_aut_eq_finrank ℚ M))

theorem exists_small {R : ∀ (E : Type) [Field E] [NumberField E], Sys E → Prop} (P : Pre R) (ir : Irs) (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (big : 4 * Module.finrank ℚ K < Module.finrank ℚ M) :
    ∃ (s : Sys K) (m N : ℕ), R K s ∧ HasMeanInnerProduct (tr s) (tr s) N ∧ (∀ᶠ v in cofinite, (s v).card = m) ∧ 4 * N < m := by
  obtain ⟨χ, c1, h1, hm⟩ := exists_induced M (ir M)
  have rχ : R M (ch χ) := P.congr M _ _ (P.twist M _ χ (P.restrict M _ P.one) c1) (.of_forall fun v => by simp [tw, res, SatakeSystemBackground.one, ch])
  have rγ := P.induce M _ rχ
  have wγ := (ir M).down _ (Cus_empty_ch_of_Chr c1).wa
  generalize inductionToRat (ch χ) = γ at h1 hm rγ wγ
  have ws := (ir K).up _ wγ
  have wi := (ir K).down _ ws
  obtain ⟨N, hN⟩ := (waP ℚ _ _ wi wγ).1
  have le : N ≤ Module.finrank ℚ K * 1 := inner_le_mul_inner_of_eventually (bt wi) (bt wγ) (bt wγ) hN (by rwa [Nat.cast_one]) (.of_forall fun v => by
    obtain ⟨m, hm, -, e⟩ := (ir K).pow v 1
    have e1 : tr (IR K γ) v = m * tr γ v := by simpa [FunctorialLifts₂.ps, tr] using e γ
    refine ⟨m, by exact_mod_cast hm, ?_⟩
    rw [show tr (inductionToRat (res K γ)) v = _ from e1, ofReal_natCast, mul_assoc])
  refine ⟨res K γ, Module.finrank ℚ M, N, P.restrict K _ rγ, recip (bt ws) (bt ws) hN, ((degs K).up _ hm).mono fun v hv => ?_, by omega⟩
  rw [res, Multiset.card_map]
  exact hv

theorem weaklyAutomorphic_tensor_of_cuspidal (fl : AllRanksTemperedAE K) (pr : ∀ S : Finset (Pl K), ProductsExactOff S) {S : Finset (Pl K)} {c s : Sys K} (hc : IsUnimodularCuspidalOff S c) (ws : IsWeaklyAutomorphic s) : IsWeaklyAutomorphic (tn c s) := by
  obtain ⟨T, r, b, hb, e⟩ := ws.fam
  have w : ∀ i, IsWeaklyAutomorphic (tn c (b i)) := fun i => by
    obtain ⟨⟨f, hf⟩, h1⟩ : IsUnimodularCuspidalOff (S ∪ T) c := hc.mono Finset.subset_union_left
    obtain ⟨⟨g, hg⟩, h2⟩ : IsUnimodularCuspidalOff (S ∪ T) (b i) := (hb i).mono Finset.subset_union_right
    obtain ⟨Y, hY⟩ := pr _ f g _ _ hf hg
    refine (was K).ofI fl Y _ ((ev_notMem _).mono hY) (((degs K).inf.and_eventually (ev_notMem (S ∪ T))).mono fun v hv z hz => ?_)
    obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, h1 v hv.2 x hx, h2 v hv.2 y hy, one_mul]
  refine (IsWeaklyAutomorphic.sum Finset.univ _ fun i _ => w i).congr ((ev_notMem T).mono fun v hv => ?_)
  simp only [Finset.sum_apply, tn, e v hv, tensor_finset_sum₃]

section
variable {T : Finset (Pl K)} {r : ℕ} {d : Fin r → Sys K} {p : Sys K} (hd : ∀ i, IsUnimodularCuspidalOff T (d i)) (e : ∀ v ∉ T, p v = ∑ i, d i v)
include hd e

theorem member (i : Fin r) : ∃ n : ℕ, HasMeanInnerProduct (tr p) (tr (d i)) (1 + n) := by
  have w := IsWeaklyAutomorphic.sum (Finset.univ.erase i) d fun j _ => (hd j).wa
  have e' : p =ᶠ[cofinite] d i + ∑ j ∈ Finset.univ.erase i, d j := (ev_notMem T).mono fun v hv => by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), e v hv, Finset.sum_apply]
  obtain ⟨n, hn⟩ := (waP K _ _ w (hd i).wa).1
  have b := bt (hd i).wa
  exact ⟨n, Pair.congr (auxiliary_assembly_step_holds K) (Pair.bd_add b (bt w)) b (ta e').symm .rfl (Pair.add_l (auxiliary_assembly_step_holds K) b (bt w) b ((was K).cuspCondition₂ T _ (hd i)).2 hn)⟩

theorem count (wp : IsWeaklyAutomorphic p) {a : ℕ} (ha : HasMeanInnerProduct (tr p) (tr p) a) : r ≤ a := by
  choose n hn using member hd e
  have h := Pair.sum_r (auxiliary_assembly_step_holds K) Finset.univ (fun i => tr (d i)) (fun i => 1 + (n i : ℂ)) (bt wp) fun i _ => ⟨bt (hd i).wa, hn i⟩
  have et : tr p =ᶠ[cofinite] ∑ i, tr (d i) := (ev_notMem T).mono fun v hv => by
    rw [← match_tr_sum, tr, tr, e v hv, Finset.sum_apply]
  have u := Pair.unique (Pair.congr (auxiliary_assembly_step_holds K) (bt wp) (bt wp) .rfl et ha) h
  have u' : a = ∑ i, (1 + n i) := by exact_mod_cast u
  rw [u', Finset.sum_add_distrib]
  simp
end

theorem exists_high {S T : Finset (Pl K)} {c s : Sys K} {f : Form K} {m N r : ℕ} {d : Fin r → Sys K} {g : Fin r → Form K} (hc : IsUnimodularCuspidalOff S c) (hf : Par f S c)
    (h3 : f.n < 3) (ws : IsWeaklyAutomorphic s) (hs : HasMeanInnerProduct (tr s) (tr s) N) (hm : ∀ᶠ v in cofinite, (s v).card = m) (lt : 4 * N < m) (wp : IsWeaklyAutomorphic (tn c s))
    (hd : ∀ i, IsUnimodularCuspidalOff T (d i)) (e : ∀ v ∉ T, tn c s v = ∑ i, d i v) (hg : ∀ i, Par (g i) T (d i)) : ∃ i, 3 ≤ (g i).n := by
  by_contra! h
  obtain ⟨a, ha⟩ := (waP K _ _ wp wp).1
  have h1 := count hd e wp ha
  have h2 : a ≤ f.n ^ 2 * N := inner_le_mul_inner_of_eventually (bt wp) (bt wp) (bt ws) ha hs ((ev_notMem S).mono fun v hv => by
    have l := norm_sum_le_card (hc.2 v hv)
    rw [(hf v hv).1] at l
    refine ⟨‖tr c v‖ ^ 2, ?_, ?_⟩
    · rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) l 2
    · rw [tr_mul, map_mul, ofReal_pow, ← mul_conj']
      ring)
  obtain ⟨v, -, v1, v2, v3⟩ := ((degs K).inf.and_eventually ((ev_notMem S).and ((ev_notMem T).and hm))).exists
  have k := congrArg Multiset.card (e v v2)
  rw [tn, card_tensor₄, (hf v v1).1, v3, Multiset.card_sum] at k
  have k' : ∑ i, (d i v).card ≤ r * 2 := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (d i v).card) 2 fun i _ => (hg i v v2).1.trans_le (Nat.le_of_lt_succ (h i))
  have p := f.pos
  rw [← k] at k'
  obtain q | q : f.n = 1 ∨ f.n = 2 := by omega
  all_goals rw [q] at k' h2; omega

theorem all_of_high {R : ∀ (E : Type) [Field E] [NumberField E], Sys E → Prop} (P : Pre R) (ir : Irs) (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (big : 4 * Module.finrank ℚ K < Module.finrank ℚ M) (fl : AllRanksTemperedAE K) (pr : ∀ S : Finset (Pl K), ProductsExactOff S)
    (hT : ∀ α β, R K α → R K β → R K (tn α (cj β))) (ds : ∀ α, R K α → IsWeaklyAutomorphic α)
    (high : ∀ S (f : Form K) c, 3 ≤ f.n → Par f S c → R K c) (S : Finset (Pl K)) (c : Sys K) (hc : IsUnimodularCuspidalOff S c) : R K c := by
  obtain ⟨f, hf⟩ := hc.1
  rcases le_or_gt 3 f.n with h3 | h3
  · exact high S f c h3 hf
  obtain ⟨s, m, N, rs, hs, hm, lt⟩ := exists_small P ir M big
  have wp := weaklyAutomorphic_tensor_of_cuspidal fl pr hc (ds s rs)
  obtain ⟨T, r, d, hd, e⟩ := wp.fam
  choose g hg using fun i => (hd i).1
  obtain ⟨i, hi⟩ := exists_high hc hf h3 (ds s rs) hs hm lt wp hd e hg
  have rα := hT _ _ (high T (g i) _ hi (hg i)) rs
  obtain ⟨n, hn⟩ := member hd e i
  have nz : ¬ HasMeanInnerProduct (tr c) (tr (tn (d i) (cj s))) 0 := fun z => by
    have q : (fun v => tr (tn c s) v * conj (tr (d i) v)) = fun v => tr c v * conj (tr (tn (d i) (cj s)) v) := funext fun v => by
      rw [tr_mul c s, Uniq.trace_tensor_conj, map_mul, conj_conj]
      ring
    rw [HasMeanInnerProduct, q] at hn
    have y := Pair.unique z hn
    have y' : 0 = 1 + n := by exact_mod_cast y
    omega
  obtain ⟨δ, w, e'⟩ := Descent.mem K S c _ hc (ds _ rα) nz
  exact ((Descent.s_part R P).1 K ds S c hc).2 _ δ rα w e'

end UnramifiedPlaces.Rank
