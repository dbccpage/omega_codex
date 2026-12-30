import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Gamma
import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.SymmetricPowers
section
open Filter Topology NumberField
namespace SymmetricPowerDeduction.FamiliesAndTraces
open Loc AutomorphicData
variable {W : AutomorphicData} {K F : TotallyRealSubfield}

theorem ev_out {p : TotallyRealFieldFinitePlace K → Prop} (h : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ S : Finset (Pl K) in atTop, ∀ v, Sum.inl v ∉ S → p v := by
  have hf : {v | ¬ p v}.Finite := h
  classical
  filter_upwards [eventually_ge_atTop (hf.toFinset.image (Sum.inl : TotallyRealFieldFinitePlace K → Pl K))] with S hS v hv
  by_contra hp
  exact hv (hS (Finset.mem_image_of_mem _ (by simpa using hp)))
theorem places_out (S : Finset (Pl K)) : DirichletSeriesPositivity.Places fun v : Out S => (qv v.1 : ℝ) :=
  DirichletSeriesPositivity.placesNF K.K {v | Sum.inl v ∈ S} (S.finite_toSet.preimage Sum.inl_injective.injOn)
theorem two_le_residueCard_real (v : TotallyRealFieldFinitePlace K) : (2 : ℝ) ≤ qv v := (places_out ∅).1 ⟨v, by simp⟩
instance : Infinite (TotallyRealFieldFinitePlace K) := by
  by_contra h
  have : Finite (TotallyRealFieldFinitePlace K) := not_infinite_iff_finite.1 h
  exact (places_out (K := K) ∅).2.2 Summable.of_finite
theorem exists_idx {α : Type} (S : Multiset α) :
    ∃ (n : ℕ) (f : Fin n → α), S = Finset.univ.val.map f := by
  induction S using Quotient.inductionOn with
  | _ l => exact ⟨l.length, l.get, by simp⟩

@[simp] theorem isobaricParameter_map_zero : isobaricParameter (0 : W.IsobaricSumRealShifts K) = 0 := by funext v; simp [isobaricParameter]
@[simp] theorem isobaricParameter_map_add (S T : W.IsobaricSumRealShifts K) : isobaricParameter (S + T) = isobaricParameter S + isobaricParameter T := by
  funext v; simp [isobaricParameter]
theorem isobaricParameter_cons_eq (p) (T : W.IsobaricSumRealShifts K) : isobaricParameter (p ::ₘ T) = shiftFamily p.2 (W.par p.1) + isobaricParameter T := by
  funext v; simp [isobaricParameter, shiftFamily]
theorem isobaricParameter_singleton_eq (ρ : W.Cusp K) : isobaricParameter {(ρ, 0)} = W.par ρ := by funext v; simp [isobaricParameter]
theorem isobaricParameter_univ_map {n} (f : Fin n → W.Cusp K × ℝ) (v) :
    isobaricParameter (Finset.univ.val.map f) v = ∑ i, shift (f i).2 (W.par (f i).1 v) := by
  simp only [isobaricParameter, Finset.sum, Multiset.bind, Multiset.join, Multiset.map_map]; rfl
theorem shift_par_le_isobaricParameter {S : W.IsobaricSumRealShifts K} {p} (h : p ∈ S) (v) : shift p.2 (W.par p.1 v) ≤ isobaricParameter S v := by
  obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem h
  rw [isobaricParameter_cons_eq]; exact le_self_add
theorem unramified_isobaricParameter_iff {S : W.IsobaricSumRealShifts K} {v} : Unr (isobaricParameter S v) ↔ ∀ p ∈ S, Unr (W.par p.1 v) := by
  simp [isobaricParameter, unr_bind]
theorem trPow_add (a b : Multiset ℂ) (k) : DirichletSeriesPositivity.trPow (a + b) k = DirichletSeriesPositivity.trPow a k + DirichletSeriesPositivity.trPow b k := by
  simp [DirichletSeriesPositivity.trPow]
theorem trPow_mul (a : Multiset ℂ) (c k) : DirichletSeriesPositivity.trPow (a.map (· * c)) k = DirichletSeriesPositivity.trPow a k * c ^ k := by
  simp [DirichletSeriesPositivity.trPow, mul_pow, Multiset.sum_map_mul_right]

variable (H : Hyp W)
include H
theorem q_pos (v : TotallyRealFieldFinitePlace K) : 0 < (W.loc K (.inl v)).q := by
  rw [H.lf.q_eq]; linarith [two_le_residueCard_real v]
theorem dim_isobaricParameter_eq_rank (S : W.IsobaricSumRealShifts K) (v) : parameterDim (isobaricParameter S v) = isobaricRank S := by
  induction S using Multiset.induction_on with
  | empty => simp [isobaricRank]
  | cons p T ih => rw [isobaricParameter_cons_eq]; simp [isobaricRank, shiftFamily, H.af.par_dim] at ih ⊢; exact ih
theorem ae_unr (S : W.IsobaricSumRealShifts K) : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, Unr (isobaricParameter S (.inl v)) := by
  induction S using Multiset.induction_on with
  | empty => simp [Unr]
  | cons p T ih =>
    filter_upwards [ih, H.af.par_unr p.1] with v h1 h2
    rw [isobaricParameter_cons_eq]; simp [shiftFamily, h1, h2]
theorem tr_idx {n} (f : Fin n → W.Cusp K × ℝ) (v k) : tr (isobaricParameter (Finset.univ.val.map f)) v k
    = ∑ i, tr (W.par (f i).1) v k * ((qv v : ℂ) ^ (-((f i).2 : ℂ))) ^ k := by
  rw [tr, isobaricParameter_univ_map]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp [DirichletSeriesPositivity.trPow]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, sat_add, trPow_add, ih,
      sat_shift (q_pos H v).ne', trPow_mul, H.lf.q_eq]; rfl
theorem stable_par (ρ : W.Cusp K) {v : TotallyRealFieldFinitePlace K} (h : Unr (W.par ρ (.inl v))) :
    DirichletSeriesPositivity.Stable (sat (W.par ρ (.inl v))) :=
  (H.lf.laws _ _).stable_sat (q_pos H v) h (H.af.exp ρ _).2
theorem tr_dual (ρ : W.Cusp K) {v : TotallyRealFieldFinitePlace K} (h : Unr (W.par ρ (.inl v))) (k) :
    tr (dualFamily₂ (W.par ρ)) v k = starRingEnd ℂ (tr (W.par ρ) v k) := by
  have e := stable_par H ρ h
  simp only [tr, dualFamily₂, (H.lf.laws _ _).sat_dual h]
  conv_lhs => rw [← e]
  simp [DirichletSeriesPositivity.trPow, map_multiset_sum, Multiset.map_map]
theorem trace_tensorFamily {φ ψ : W.Fam K} {v : TotallyRealFieldFinitePlace K} (h : Unr (φ (.inl v))) (h' : Unr (ψ (.inl v))) (k) :
    tr (tensorFamily₂ φ ψ) v k = tr φ v k * tr ψ v k :=
  (H.lf.laws _ _).trPow_satake_tensorParameter (q_pos H v).ne' h h' k

omit H in
theorem cpow_term (q : ℕ) (hq : (2 : ℝ) ≤ q) (k : ℕ) (s : ℂ) (x y : ℝ) :
    (q : ℂ) ^ (-((k + 1 : ℂ) * (s + x + y))) = ((q : ℂ) ^ (-(x : ℂ))) ^ (k + 1) *
      starRingEnd ℂ (((q : ℂ) ^ (-(y : ℂ))) ^ (k + 1)) * (q : ℂ) ^ (-((k + 1 : ℂ) * s)) := by
  have h0 : (q : ℂ) ≠ 0 := by
    intro h; have : q = 0 := by exact_mod_cast h
    subst this; norm_num at hq
  have : ((q : ℂ) ^ (-(y : ℂ))) = (((q : ℝ) ^ (-y) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith)]; simp
  rw [map_pow, this, Complex.conj_ofReal, ← this, ← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul,
    ← Complex.cpow_add _ _ h0, ← Complex.cpow_add _ _ h0]
  congr 1; push_cast; ring

theorem rankinSelberg_eulerProduct_isobaric_eq_prod {n} (f : Fin n → W.Cusp K × ℝ) : ∀ᶠ S₀ : Finset (Pl K) in atTop,
    ∃ (L : Fin n → Fin n → ℂ → ℂ) (x₀ : ℝ), DirichletSeriesPositivity.RS L ∧ ∀ s : ℂ, x₀ ≤ s.re → ∃ y, HasSum
      (DirichletSeriesPositivity.logEulerSeriesTermComplex (fun v : Out S₀ => (qv v.1 : ℝ))
        (fun v k => ‖tr (isobaricParameter (Finset.univ.val.map f)) v.1 k‖ ^ 2) s) y ∧
      Complex.exp y = ∏ i, ∏ j, L i j (s + ((f i).2 : ℂ) + starRingEnd ℂ ((f j).2 : ℂ)) := by
  have h1 := (eventually_all.2 fun i => eventually_all.2 fun j => H.af.rs (f i).1 (f j).1)
  have h2 := ev_out (eventually_all.2 fun i => H.af.par_unr (f i).1)
  filter_upwards [h1, h2] with S₀ h1 h2
  choose L hE hD hB hP _ using h1
  refine ⟨L, 2 + 2 * ∑ i, |(f i).2|, ⟨hD, hB, fun i => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨c, hc, ht⟩ := hP i i rfl
    have t0 : Tendsto (fun s : ℂ => ‖s - 1‖⁻¹) (𝓝[≠] 1) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun s : ℂ => ‖s - 1‖) (𝓝 1) (𝓝 ‖(1 : ℂ) - 1‖) :=
          (continuous_id.sub continuous_const).norm.tendsto 1
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa [sub_eq_zero] using hs
    refine (ht.norm.pos_mul_atTop (norm_pos_iff.2 hc) t0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : ‖s - 1‖ ≠ 0 := by simpa [sub_eq_zero] using hs
    rw [norm_mul]; field_simp
  · have hb : ∀ i, -(∑ i, |(f i).2|) ≤ (f i).2 := fun i => by
      have := Finset.single_le_sum (f := fun i => |(f i).2|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
      linarith [neg_abs_le (f i).2]
    have := fun i j => hE i j (s + ((f i).2 : ℂ) + ((f j).2 : ℂ)) (by
      simp; linarith [hb i, hb j])
    choose y hy hy' using this
    refine ⟨∑ i, ∑ j, y i j, ?_, by simp [Complex.exp_sum, hy']⟩
    convert hasSum_sum fun i _ => hasSum_sum fun j _ => hy i j using 1
    funext x
    simp only [DirichletSeriesPositivity.logEulerSeriesTermComplex, term]
    push_cast
    rw [← Complex.mul_conj', tr_idx H, map_sum, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [trace_tensorFamily H (h2 _ x.1.2 i) ((H.lf.laws _ _).unramified_dualParameter (h2 _ x.1.2 j)),
      tr_dual H _ (h2 _ x.1.2 j), cpow_term _ (two_le_residueCard_real _), map_mul]
    ring

omit H in
theorem ser_iff (S₀ : Finset (Pl K)) (c : TotallyRealFieldFinitePlace K → ℕ → ℝ) (s : ℝ) :
    Summable (DirichletSeriesPositivity.logEulerSeriesTerm (fun v : Out S₀ => (qv v.1 : ℝ)) (fun v k => c v.1 k) s) ↔
      Summable (term (fun v k => (c v k : ℂ)) S₀ s) := by
  rw [← Complex.summable_ofReal]
  refine Iff.of_eq (congrArg (fun f => Summable f) (funext fun x => ?_))
  simp only [DirichletSeriesPositivity.logEulerSeriesTerm, term]; push_cast
  rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
omit H in
theorem serC_eq (S₀ : Finset (Pl K)) (c : TotallyRealFieldFinitePlace K → ℕ → ℝ) (s : ℂ) :
    DirichletSeriesPositivity.logEulerSeriesTermComplex (fun v : Out S₀ => (qv v.1 : ℝ)) (fun v k => c v.1 k) s
      = term (fun v k => (c v k : ℂ)) S₀ s := by
  funext x; simp [DirichletSeriesPositivity.logEulerSeriesTermComplex, term]

theorem norm_prod_satake_isobaricParameter (S : W.IsobaricSumRealShifts K) {v : TotallyRealFieldFinitePlace K} (h : Unr (isobaricParameter S (.inl v))) :
    ‖(sat (isobaricParameter S (.inl v))).prod‖ = (qv v : ℝ) ^ (-(S.map fun p => (W.rank p.1 : ℝ) * p.2).sum) := by
  have hq : (0 : ℝ) < qv v := by linarith [two_le_residueCard_real v]
  induction S using Multiset.induction_on with
  | empty => simp
  | cons p T ih =>
    rw [isobaricParameter_cons_eq] at h ⊢
    simp only [Pi.add_apply, shiftFamily, unr_add, unr_shift] at h
    have hc : (sat (W.par p.1 (.inl v))).card = W.rank p.1 := by
      rw [sat, Multiset.card_map, (H.lf.laws _ _).card_unr h.1, H.af.par_dim]
    simp only [Pi.add_apply, shiftFamily, sat_add, Multiset.prod_add, norm_mul, ih h.2,
      sat_shift (q_pos H v).ne', Multiset.prod_map_mul, Multiset.map_id', H.af.cc_unit _ _ h.1,
      Multiset.map_const', Multiset.prod_replicate, hc, norm_pow, H.lf.q_eq, Multiset.map_cons,
      Multiset.sum_cons, Complex.norm_cpow_eq_rpow_re_of_pos hq, one_mul]
    rw [← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq]; congr 1; simp; ring

theorem isobaricSumConvergenceLemma_holds : IsobaricSumUnitarityCriterion W := by
  intro K S hd hs
  obtain ⟨n, f, rfl⟩ := exists_idx S
  rcases n with _ | n
  · simp [Unitary]
  obtain ⟨S₀, ⟨L, x₀, hL, hE⟩, hs⟩ := ((rankinSelberg_eulerProduct_isobaric_eq_prod H f).and hs).exists
  obtain ⟨i₀, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => -(f i).2) Finset.univ_nonempty
  have key := (DirichletSeriesPositivity.lemma101 (Out S₀) (fun v => (qv v.1 : ℝ))
    (fun v k => ‖tr (isobaricParameter (Finset.univ.val.map f)) v.1 k‖ ^ 2) (Fin (n + 1))
    (fun i => ((f i).2 : ℂ)) L (-(f i₀).2) x₀ (fun v => by linarith [two_le_residueCard_real v.1])
    (fun _ _ => by positivity) hL ⟨⟨i₀, by simp⟩, by rintro _ ⟨i, rfl⟩; simpa using hi i⟩
    (by obtain ⟨y, hy, -⟩ := hE x₀ (by simp)
        rw [ser_iff S₀ fun v k => ‖tr (isobaricParameter (Finset.univ.val.map f)) v k‖ ^ 2, ← serC_eq]
        exact hy.summable)
    (fun s hs => by obtain ⟨y, hy, e⟩ := hE s hs.le; rw [hy.tsum_eq, e])).2
    (fun i => W.rank (f i).1) (fun i => H.af.rank_pos _) ?_
    (fun s h => (ser_iff S₀ (fun v k => ‖tr (isobaricParameter (Finset.univ.val.map f)) v k‖ ^ 2) s).2 (hs s h))
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    simpa using key i
  · obtain ⟨v, h1, h2⟩ := (hd.and (ae_unr H _)).exists
    have := two_le_residueCard_real v
    rw [norm_prod_satake_isobaricParameter H _ h2, ← Real.rpow_zero (qv v : ℝ),
      Real.rpow_right_inj (by linarith) (by linarith), neg_eq_zero, Multiset.map_map] at h1
    simp only [Complex.ofReal_re]; exact h1
end SymmetricPowerDeduction.FamiliesAndTraces
end
section
open Filter Topology NumberField
namespace SymmetricPowerDeduction.FamiliesAndTraces
open Loc AutomorphicData
variable {W : AutomorphicData} {K F F' : TotallyRealSubfield}

theorem mem_above' {h : F ≤ K} {v w} : w ∈ above h v ↔ below h w = v := by simp [above]
theorem tendsto_belowF (h : F ≤ K) : Tendsto (finitePlaceBelow h) cofinite cofinite := by
  refine Tendsto.cofinite_of_finite_preimage_singleton fun v => ?_
  refine ((below_finite h (.inl v)).preimage Sum.inl_injective.injOn).subset fun w hw => ?_
  have : finitePlaceBelow h w = v := hw
  simp [below, this]
theorem dividesPrime_belowF (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) (p : ℕ) : Dv (finitePlaceBelow h w) p ↔ Dv w p := by
  let _ := (incl h).toAlgebra
  show algebraMap (𝓞 F.K) (𝓞 K.K) p ∈ w.asIdeal ↔ _
  rw [map_natCast]; rfl
theorem belowF_tr {E : TotallyRealSubfield} (h : F ≤ K) (h' : K ≤ E) (w) :
    finitePlaceBelow h (finitePlaceBelow h' w) = finitePlaceBelow (h.trans h') w := by
  apply IsDedekindDomain.HeightOneSpectrum.ext; ext x; rfl
theorem above_inl {h : F ≤ K} {v : TotallyRealFieldFinitePlace F} {w} (hw : w ∈ above h (.inl v)) :
    ∃ w', w = .inl w' ∧ finitePlaceBelow h w' = v := by
  rw [mem_above'] at hw
  rcases w with w | w
  · exact ⟨w, rfl, Sum.inl.inj hw⟩
  · cases hw
theorem restrictParameter_add (h : F ≤ K) (v w) (φ ψ : (W.loc F v).Par) :
    restrictParameter h v w (φ + ψ) = restrictParameter h v w φ + restrictParameter h v w ψ := by simp [restrictParameter]
theorem restrictParameter_shift₂ (h : F ≤ K) (v w x) (φ : (W.loc F v).Par) :
    restrictParameter h v w (shift x φ) = shift x (restrictParameter h v w φ) := by
  simp [restrictParameter, shift, Multiset.map_bind, Multiset.bind_map]
theorem restrictFamily_isobaricParameter (h : F ≤ K) (S : W.IsobaricSumRealShifts F) (w) :
    RestrictFamily h (isobaricParameter S) w = S.bind fun p => shift p.2 (RestrictFamily h (W.par p.1) w) := by
  induction S using Multiset.induction_on with
  | empty => simp [RestrictFamily, restrictParameter]
  | cons p T ih => rw [isobaricParameter_cons_eq, Multiset.cons_bind, ← ih]; simp [RestrictFamily, restrictParameter_add, shiftFamily, restrictParameter_shift₂]

variable (H : Hyp W)
include H
theorem exists_above (h : F ≤ K) (hr : 0 < rk F K) (v : TotallyRealFieldFinitePlace F) : ∃ w, finitePlaceBelow h w = v := by
  have := H.ff.sum_deg h (.inl v)
  obtain ⟨w, hw⟩ : (above h (.inl v)).Nonempty := by
    by_contra hn; rw [Finset.not_nonempty_iff_eq_empty.1 hn] at this; simp at this; omega
  obtain ⟨w', -, e⟩ := above_inl hw; exact ⟨w', e⟩
theorem two_above (h : F ≤ K) (hr : rk F K = 2) (v : TotallyRealFieldFinitePlace F)
    (hd : ∀ w, finitePlaceBelow h w = v → deg h (.inl w) = 1) :
    ∃ w w', w ≠ w' ∧ finitePlaceBelow h w = v ∧ finitePlaceBelow h w' = v := by
  classical
  have := H.ff.sum_deg h (.inl v)
  rw [hr, Finset.sum_congr rfl (g := fun _ => 1) fun w hw => by
    obtain ⟨w', rfl, e⟩ := above_inl hw; exact hd w' e] at this
  obtain ⟨a, b, hab, e⟩ := Finset.card_eq_two.1 (by simpa using this)
  obtain ⟨a', rfl, ea⟩ := above_inl (h := h) (v := v) (w := a) (by simp [e])
  obtain ⟨b', rfl, eb⟩ := above_inl (h := h) (v := v) (w := b) (by simp [e])
  exact ⟨a', b', fun h => hab (by rw [h]), ea, eb⟩
theorem par_ne (ρ : W.Cusp K) (v) : ∃ a, a ∈ W.par ρ v := by
  apply Multiset.exists_mem_of_ne_zero; intro h
  have := H.af.par_dim ρ v; have := H.af.rank_pos ρ; simp [h] at *; omega
theorem exists_mem_tensor (v : Pl K) (a b) : ∃ c, c ∈ (W.loc K v).ten a b := by
  apply Multiset.exists_mem_of_ne_zero; intro h
  have l := H.lf.laws K v
  have := l.dimTensor a b; have := Nat.mul_pos (l.dim_pos a) (l.dim_pos b); simp [h] at *; omega
theorem unr_res (h : F ≤ K) {φ : W.Fam F} {w : TotallyRealFieldFinitePlace K} (hu : Unr (φ (.inl (finitePlaceBelow h w)))) :
    Unr (RestrictFamily h φ (.inl w)) := by
  intro x hx
  simp only [RestrictFamily, restrictParameter, Multiset.mem_bind, Multiset.mem_map] at hx
  obtain ⟨a, ha, c, hc, rfl⟩ := hx
  obtain ⟨c', e, hc', -⟩ := H.lf.res_unr h _ w rfl a.1 (hu a ha)
  have : c ∈ ({c'} : Multiset _) := e ▸ hc
  rwa [Multiset.mem_singleton.1 this]

theorem exists_cuspidal_quadratic_baseChange (h : F ≤ F') (hr : rk F F' = 2) {w₁ : TotallyRealFieldFinitePlace F'} (he : placeRamificationIdx h w₁ = 2) (ρ : W.Cusp F)
    (hu : Unr (W.par ρ (.inl (finitePlaceBelow h w₁)))) : ∃ ρ' : W.Cusp F',
      (∀ᶠ w : TotallyRealFieldFinitePlace F' in cofinite, W.par ρ' (.inl w) = RestrictFamily h (W.par ρ) (.inl w)) ∧
      ∀ w, deg h w = 1 → W.par ρ' w = RestrictFamily h (W.par ρ) w := by
  obtain ⟨η, h1, h2, h3⟩ := H.af.ac h hr
  refine h3 ρ fun e => h2 w₁ he fun b hb => ?_
  have l := H.lf.laws F (.inl (finitePlaceBelow h w₁))
  obtain ⟨a, ha⟩ := par_ne H ρ (.inl (finitePlaceBelow h w₁))
  obtain ⟨c, hc⟩ := exists_mem_tensor H _ a.1 b.1
  have : (c, a.2 + b.2) ∈ W.par ρ (.inl (finitePlaceBelow h w₁)) := by
    rw [← e, H.af.par_tw _ _ h1]; exact mem_tensorParameter.2 ⟨a, ha, b, hb, hc, rfl⟩
  obtain ⟨d, ed, hd, -⟩ := l.unramifiedTensor₂ _ _ (l.unr_dual _ (hu a ha)).1 (hu _ this)
  have := l.frob _ _ _ hc
  rw [ed, Multiset.mem_singleton] at this; rwa [this]

theorem ramifiedQuadraticUnramifiedDescent_holds : RamifiedQuadraticUnramifiedDescent W := by
  intro F F' h S w₁ hr he hu
  classical
  have : ∀ ρ : W.Cusp F, ∃ ρ' : W.Cusp F', Unr (W.par ρ (.inl (finitePlaceBelow h w₁))) →
      (∀ᶠ w : TotallyRealFieldFinitePlace F' in cofinite, W.par ρ' (.inl w) = RestrictFamily h (W.par ρ) (.inl w)) ∧
      ∀ w, deg h w = 1 → W.par ρ' w = RestrictFamily h (W.par ρ) w := fun ρ => by
    by_cases hρ : Unr (W.par ρ (.inl (finitePlaceBelow h w₁)))
    · obtain ⟨ρ', h'⟩ := exists_cuspidal_quadratic_baseChange H h hr he ρ hρ; exact ⟨ρ', fun _ => h'⟩
    · exact ⟨W.one _, fun h => absurd h hρ⟩
  choose bc hbc using this
  rw [unramified_isobaricParameter_iff] at hu
  refine ⟨bc, fun p hp => (hbc _ (hu p hp)).2, fun S' hS' => H.af.smo _ _ ?_⟩
  have := (eventually_all_finset S.toFinset).2 fun p hp =>
    (hbc _ (hu p (Multiset.mem_toFinset.1 hp))).1
  filter_upwards [hS', this] with w h1 h2
  rw [h1, restrictFamily_isobaricParameter, isobaricParameter, Multiset.bind_map]
  exact Multiset.bind_congr fun p hp => by rw [h2 p (Multiset.mem_toFinset.2 hp)]

theorem split_facts (h : F ≤ K) (w : Pl K) (hd : deg h w = 1) :
    Function.Injective (restrictParameter (W := W) h (below h w) w) ∧
    (∀ φ, sup (restrictParameter (W := W) h (below h w) w φ) = restrictParameter h (below h w) w (sup φ)) ∧
    (∀ φ, Unr (restrictParameter (W := W) h (below h w) w φ) ↔ Unr φ) := by
  obtain ⟨e, he⟩ := H.lf.split h _ w rfl hd
  have k : ∀ φ, restrictParameter (W := W) h (below h w) w φ = φ.map (Prod.map e id) := fun φ => by
    simp only [restrictParameter, (he _).1, Multiset.map_singleton]; exact Multiset.bind_singleton _ _
  refine ⟨fun φ ψ hh => ?_, fun φ => ?_, fun φ => ?_⟩
  · rw [k, k] at hh
    exact Multiset.map_injective (e.injective.prodMap Function.injective_id) hh
  · rw [k, k]; simp [sup, Multiset.bind_map, Multiset.map_bind, he]
  · rw [k]; simp only [Unr, Multiset.forall_mem_map_iff, Prod.map_fst, (he _).2.2.2]

theorem read_off (h : F ≤ F') (hr : rk F F' = 2) {φ : W.Fam F} {φ' : W.Fam F'} {S : W.IsobaricSumRealShifts F}
    {S' : W.IsobaricSumRealShifts F'} {v' v'' w₁ : TotallyRealFieldFinitePlace F'} (hS : ∀ v, v ≠ finitePlaceBelow h v' → WeaklyMatchesAtPlace φ S v)
    (hS' : ∀ w, w ≠ v'' → WeaklyMatchesAtPlace φ' S' w) (hne : v' ≠ v'') (hd : deg h (.inl v') = 1)
    (e' : φ' (.inl v') = RestrictFamily h φ (.inl v'))
    (eae : ∀ᶠ w : TotallyRealFieldFinitePlace F' in cofinite, φ' (.inl w) = RestrictFamily h φ (.inl w))
    (hu : ∀ᶠ v : TotallyRealFieldFinitePlace F in cofinite, Unr (φ (.inl v))) (he : placeRamificationIdx h w₁ = 2)
    (h1 : finitePlaceBelow h w₁ ≠ finitePlaceBelow h v') (hu1 : Unr (φ (.inl (finitePlaceBelow h w₁)))) (v) : WeaklyMatchesAtPlace φ S v := by
  by_cases hv : v = finitePlaceBelow h v'
  swap
  · exact hS v hv
  subst hv
  obtain ⟨bc, hb, hbc⟩ := ramifiedQuadraticUnramifiedDescent_holds H h S w₁ hr he (by rw [(hS _ h1).2.1 hu1]; exact hu1)
  have e : S' = _ := hbc S' (by
    have a1 := (tendsto_belowF h).eventually (hu.and (eventually_cofinite_ne (finitePlaceBelow h v')))
    filter_upwards [eae, a1, eventually_cofinite_ne v''] with w b1 b2 b3
    rw [(hS' w b3).2.1 (b1 ▸ unr_res H h b2.1), b1]
    show restrictParameter h _ _ (φ (.inl (finitePlaceBelow h w))) = restrictParameter h _ _ (isobaricParameter S (.inl (finitePlaceBelow h w)))
    rw [(hS _ b2.2).2.1 b2.1])
  have k : isobaricParameter S' (.inl v') = RestrictFamily h (isobaricParameter S) (.inl v') := by
    rw [e, restrictFamily_isobaricParameter, isobaricParameter, Multiset.bind_map]
    exact Multiset.bind_congr fun p hp => by rw [hb p hp _ hd]
  obtain ⟨i1, i2, i3⟩ := split_facts H h (.inl v') hd
  obtain ⟨w1, w2, w3⟩ := hS' v' hne
  rw [k, e'] at w1 w2 w3
  refine ⟨i1 ((i2 _).symm.trans (w1.trans (i2 _))), fun hu => i1 (w2 ((i3 _).2 hu)),
    fun hU => i1 (w3 fun p hp => ?_)⟩
  rw [e] at hp
  obtain ⟨p', hp', rfl⟩ := Multiset.mem_map.1 hp
  exact hU p' hp'
end SymmetricPowerDeduction.FamiliesAndTraces
end
section
open Filter Topology NumberField
namespace SymmetricPowerDeduction.FamiliesAndTraces
open Loc AutomorphicData
variable {W : AutomorphicData} {K F F' : TotallyRealSubfield}

def Sym {l : Loc} (φ : l.Par) : Prop := φ.map (fun a => (a.1, -a.2)) = φ
theorem Sym.add {l : Loc} {φ ψ : l.Par} (h : Sym φ) (h' : Sym ψ) : Sym (φ + ψ) := by
  unfold Sym at *; rw [Multiset.map_add, h, h']
theorem Sym.tensor₆ {l : Loc} {φ ψ : l.Par} (h : Sym φ) (h' : Sym ψ) : Sym (tenP φ ψ) := by
  unfold Sym at *
  conv_rhs => rw [← h, ← h']
  simp [tenP, Multiset.map_bind, Multiset.bind_map, add_comm]
theorem Sym.ind (h : F ≤ K) (v w) {φ : (W.loc K w).Par} (h' : Sym φ) : Sym (induceParameter h v w φ) := by
  unfold Sym at *
  conv_rhs => rw [← h']
  simp [induceParameter, Multiset.map_bind, Multiset.bind_map]
theorem Sym.sym_inducedFamily (h : F ≤ K) {φ : W.Fam K} (h' : ∀ w, Sym (φ w)) (v) : Sym (InduceFamily h φ v) :=
  Finset.sum_induction _ Sym (fun _ _ => Sym.add) (by simp [Sym]) fun w _ => (h' w).ind h v w
theorem exists_of_mem_inducedFamily {h : F ≤ K} {φ : W.Fam K} {v x} (hx : x ∈ InduceFamily h φ v) :
    ∃ w, below h w = v ∧ ∃ a ∈ φ w, x.1 ∈ W.ind h v w a.1 ∧ x.2 = a.2 := by
  simp only [InduceFamily, Multiset.mem_sum, induceParameter, Multiset.mem_bind, Multiset.mem_map] at hx
  obtain ⟨w, hw, a, ha, c, hc, rfl⟩ := hx
  exact ⟨w, mem_above'.1 hw, a, ha, hc, rfl⟩
theorem ev_above (h : F ≤ K) {p : TotallyRealFieldFinitePlace K → Prop} (hp : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v : TotallyRealFieldFinitePlace F in cofinite, ∀ w, finitePlaceBelow h w = v → p w := by
  refine Set.Finite.subset (Set.Finite.image (finitePlaceBelow h) hp) fun v hv => ?_
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall] at hv
  obtain ⟨w, e, hw⟩ := hv; exact ⟨w, hw, e⟩
theorem term_le {c c' : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s} (C : ℝ)
    (h : ∀ v, Sum.inl v ∉ S → ∀ k, ‖c v k‖ ≤ C * ‖c' v k‖) (h' : Summable (term c' S s)) :
    Summable (term c S s) := by
  refine Summable.of_norm_bounded (h'.norm.mul_left C) fun x => ?_
  simp only [term, norm_div, norm_mul]
  rw [← mul_div_assoc, ← mul_assoc]; gcongr; exact h _ x.1.2 _

variable (H : Hyp W)
include H
theorem norm_det_sym {v : TotallyRealFieldFinitePlace K} {φ : (W.loc K (.inl v)).Par} (hu : Unr φ) (hs : Sym φ) :
    ‖(sat φ).prod‖ = 1 := by
  have e := (H.lf.laws _ _).stable_sat (q_pos H v) hu hs
  have : (sat φ).prod = (starRingEnd ℂ (sat φ).prod)⁻¹ := by
    conv_lhs => rw [← e]
    rw [Multiset.prod_map_inv, map_multiset_prod]
  have h0 : (sat φ).prod ≠ 0 := Multiset.prod_ne_zero fun h => by
    obtain ⟨a, -, e⟩ := (H.lf.laws _ _).norm_sat (q_pos H v) hu h
    have := Real.rpow_pos_of_pos (q_pos H v) (-a.2); simp at e; linarith
  have := congrArg norm this
  rw [norm_inv, Complex.norm_conj] at this
  have h1 := norm_pos_iff.2 h0
  field_simp at this
  nlinarith
theorem tr_self (ρ : W.Cusp K) {v : TotallyRealFieldFinitePlace K} (h : Unr (W.par ρ (.inl v))) (k) :
    tr (tensorFamily₂ (W.par ρ) (dualFamily₂ (W.par ρ))) v k = ((‖tr (W.par ρ) v k‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_tensorFamily H h ((H.lf.laws _ _).unramified_dualParameter h), tr_dual H _ h, Complex.mul_conj']; simp
theorem eventually_rankinSelberg_eulerProduct_self (ρ : W.Cusp K) : ∀ᶠ S : Finset (Pl K) in atTop, ∀ s : ℝ, 1 < s →
    ∃ z, HasPartialEulerProduct (tr (tensorFamily₂ (W.par ρ) (dualFamily₂ (W.par ρ)))) S s z := by
  filter_upwards [H.af.rs ρ ρ] with S ⟨L, hL, _⟩ s hs using ⟨_, hL s hs⟩
theorem norm_trace_le_dim_of_tempered {φ : W.Fam K} {v : TotallyRealFieldFinitePlace K} (hu : Unr (φ (.inl v))) (ht : IsTemperedParameter₂ (φ (.inl v))) (k) :
    ‖tr φ v k‖ ≤ parameterDim (φ (.inl v)) := by
  rw [← (H.lf.laws _ _).card_unr hu, tr, DirichletSeriesPositivity.trPow]
  refine (norm_multiset_sum_le _).trans ?_
  refine (Multiset.sum_le_card_nsmul _ 1 ?_).trans (by simp [sat])
  simp only [Multiset.map_map, Multiset.forall_mem_map_iff]
  intro α hα
  obtain ⟨a, ha, e⟩ := (H.lf.laws _ _).norm_sat (q_pos H v) hu hα
  simp [e, ht a ha]

theorem unitary_of_eventually_eq_tensor (π τ : W.Cusp K) (ht : TemperedAlmostEverywhere τ) (S : W.IsobaricSumRealShifts K)
    (e : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, isobaricParameter S (.inl v) = tensorFamily₂ (W.par π) (W.par τ) (.inl v)) :
    Unitary S := by
  have g := e.and (ht.and ((H.af.par_unr π).and (H.af.par_unr τ)))
  refine isobaricSumConvergenceLemma_holds H K S ?_ ?_
  · filter_upwards [g] with v ⟨a, _, c, d⟩
    rw [a]; exact norm_det_sym H ((H.lf.laws _ _).unramified_tensorParameter c d)
      (Sym.tensor₆ (H.af.exp _ _).2 (H.af.exp _ _).2)
  · filter_upwards [ev_out g, eventually_rankinSelberg_eulerProduct_self H π] with S₀ g hs s h1
    obtain ⟨z, y, hy, -⟩ := hs s h1
    refine term_le ((W.rank τ : ℝ) ^ 2) (fun v hv k => ?_) hy.summable
    obtain ⟨a, b, c, d⟩ := g v hv
    have := norm_trace_le_dim_of_tempered H d b k
    rw [H.af.par_dim] at this
    rw [tr_self H _ c, tr, a, ← tr, trace_tensorFamily H c d, norm_mul]
    simp only [Complex.norm_real, norm_pow, norm_norm, norm_mul]
    rw [mul_pow, mul_comm]; gcongr

theorem unramified_inducedFamily (h : F ≤ K) {φ : W.Fam K} {v : TotallyRealFieldFinitePlace F}
    (g : ∀ w, finitePlaceBelow h w = v → placeRamificationIdx h w = 1 ∧ Unr (φ (.inl w))) : Unr (InduceFamily h φ (.inl v)) := by
  intro x hx
  obtain ⟨w, hw, a, ha, hc, -⟩ := exists_of_mem_inducedFamily hx
  obtain ⟨w, rfl, e⟩ := above_inl (mem_above'.2 hw)
  exact ((H.lf.ind_unr h v w e (g w e).1).2.2 a.1 ((g w e).2 a ha)).1 _ hc

theorem unit_ind (h : F ≤ K) (ρ : W.Cusp K) (S : W.IsobaricSumRealShifts F)
    (e : ∀ᶠ v : TotallyRealFieldFinitePlace F in cofinite, isobaricParameter S (.inl v) = InduceFamily h (W.par ρ) (.inl v)) : Unitary S := by
  have g := e.and (ev_above h ((H.ff.unram h).and (H.af.par_unr ρ)))
  refine isobaricSumConvergenceLemma_holds H F S ?_ ?_
  · filter_upwards [g] with v ⟨a, b⟩
    rw [a]; exact norm_det_sym H (unramified_inducedFamily H h b) (Sym.sym_inducedFamily h (fun w => (H.af.exp _ _).2) _)
  have u2 : ∀ w, Unr (W.par ρ (.inl w)) → Unr (tensorFamily₂ (W.par ρ) (dualFamily₂ (W.par ρ)) (.inl w)) :=
    fun w c => (H.lf.laws _ _).unramified_tensorParameter c ((H.lf.laws _ _).unramified_dualParameter c)
  filter_upwards [ev_out g, (tendsto_pre h).eventually (eventually_rankinSelberg_eulerProduct_self H ρ),
    good_pre H.ff h ((H.af.par_unr ρ).mono u2)] with S₀ g hs gp s h1
  obtain ⟨z, hz⟩ := hs s h1
  obtain ⟨y, hy, -⟩ := eul_ind H.lf h gp hz
  refine term_le (rk F K) (fun v hv k => ?_) hy.summable
  obtain ⟨a, b⟩ := g v hv
  let β : Pl K → ℂ := Sum.elim
    (fun w => if placeResidueDeg h w ∣ k then tr (W.par ρ) w (k / placeResidueDeg h w) else 0) 0
  have e1 : tr (isobaricParameter S) v k = ∑ w ∈ above h (.inl v), deg h w * β w := by
    rw [tr, a, InduceFamily, trPow_sat_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨w, rfl, e⟩ := above_inl hw
    rw [trPow_satake_inducedParameter H.lf h e (b w e).1 _ (b w e).2]; simp [β, deg, (b w e).1]
  have e2 : tr (InduceFamily h (tensorFamily₂ (W.par ρ) (dualFamily₂ (W.par ρ)))) v k
      = ((∑ w ∈ above h (.inl v), deg h w * ‖β w‖ ^ 2 : ℝ) : ℂ) := by
    rw [tr, InduceFamily, trPow_sat_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨w, rfl, e⟩ := above_inl hw
    rw [trPow_satake_inducedParameter H.lf h e (b w e).1 _ (u2 _ (b w e).2), tr_self H _ (b w e).2]
    by_cases hd : placeResidueDeg h w ∣ k <;> simp [β, deg, (b w e).1, hd]
  rw [e2, e1, Complex.norm_real, Complex.norm_real, ← H.ff.sum_deg h (.inl v),
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  refine le_trans ?_ (Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (r := fun w => deg h w * ‖β w‖)
    (fun _ _ => by positivity) (fun _ _ => by positivity) fun _ _ => by ring)
  gcongr
  exact (norm_sum_le _ _).trans (by simp)

theorem datum_ind (h : F ≤ K) (ρ : W.Cusp K) :
    Datum (rk F K * W.rank ρ) (1 / 2) (InduceFamily h (W.par ρ)) := by
  refine ⟨fun v => ?_, ?_, fun v x hx => ?_⟩
  · have : ∀ (A : Finset (Pl K)) (f : Pl K → (W.loc F v).Par), parameterDim (∑ w ∈ A, f w)
        = ∑ w ∈ A, parameterDim (f w) := fun A f => by
      classical induction A using Finset.induction_on <;> simp [*]
    rw [InduceFamily, this, ← H.ff.sum_deg h v, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← H.af.par_dim ρ w]
    simp [parameterDim, induceParameter, Multiset.map_bind, Multiset.sum_bind, H.lf.ind_dim h v w (mem_above'.1 hw),
      Multiset.sum_map_mul_left]
  · exact (ev_above h ((H.ff.unram h).and (H.af.par_unr ρ))).mono fun v => unramified_inducedFamily H h
  · obtain ⟨w, -, a, ha, -, e⟩ := exists_of_mem_inducedFamily hx
    rw [e]; exact ((H.af.exp ρ w).1 a ha).le
theorem datum_tensorFamily (π τ : W.Cusp K) :
    Datum (W.rank π * W.rank τ) 1 (tensorFamily₂ (W.par π) (W.par τ)) := by
  refine ⟨fun v => ?_, ?_, fun v x hx => ?_⟩
  · rw [tensorFamily₂, (H.lf.laws _ _).dim_tensorParameter, H.af.par_dim, H.af.par_dim]
  · filter_upwards [H.af.par_unr π, H.af.par_unr τ] with v a b using (H.lf.laws _ _).unramified_tensorParameter a b
  · obtain ⟨a, ha, b, hb, -, e⟩ := mem_tensorParameter.1 hx
    have := (H.af.exp π v).1 a ha; have := (H.af.exp τ v).1 b hb
    rw [e]; linarith [abs_add_le a.2 b.2]
end SymmetricPowerDeduction.FamiliesAndTraces
end
section
open Filter Topology NumberField
namespace SymmetricPowerDeduction.FamiliesAndTraces
open Loc AutomorphicData
variable {W : AutomorphicData} {K F F' : TotallyRealSubfield}

structure Aux (W : AutomorphicData) : Prop where
  N : IfNice W
  R : IfReal W
  B : CuspidalBaseChangeExists₂ W
  l55 : PaddingLemma W
  isobaricComparison : IsobaricParameterComparison W

theorem exists_prime (n : ℕ) : ∃ N, n ≤ N ∧ (2 * N + 1).Prime := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (2 * n + 3)
  obtain ⟨N, rfl⟩ := pp.odd_of_ne_two (by omega)
  exact ⟨N, by omega, pp⟩
theorem eventually_isobaricParameter_eq_of_weak {φ : W.Fam K} {S : W.IsobaricSumRealShifts K} {v₀} (h : ∀ v, v ≠ v₀ → WeaklyMatchesAtPlace φ S v)
    (hu : ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl v))) :
    ∀ᶠ v : TotallyRealFieldFinitePlace K in cofinite, isobaricParameter S (.inl v) = φ (.inl v) := by
  filter_upwards [hu, eventually_cofinite_ne v₀] with v a b using (h v b).2.1 a

variable (H : Hyp W)
include H
theorem tensorFamily_comm (φ ψ : W.Fam K) : tensorFamily₂ φ ψ = tensorFamily₂ ψ φ :=
  funext fun v => (H.lf.laws _ v).tensorComm₂ _ _
theorem tensorFamily_assoc (φ ψ χ : W.Fam K) : tensorFamily₂ (tensorFamily₂ φ ψ) χ = tensorFamily₂ φ (tensorFamily₂ ψ χ) :=
  funext fun v => (H.lf.laws _ v).tensorAssoc₂ _ _ _
theorem tensorFamily_induced_eq (h : F ≤ K) (φ : W.Fam F) (ψ : W.Fam K) :
    tensorFamily₂ φ (InduceFamily h ψ) = InduceFamily h (tensorFamily₂ (RestrictFamily h φ) ψ) := by
  funext v
  simp only [tensorFamily₂, InduceFamily, tensorParameter_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain rfl := mem_above'.1 hw
  exact H.lf.proj h _ w rfl _ _
theorem restrictFamily_tensor_eq (h : F ≤ K) (φ ψ : W.Fam F) :
    RestrictFamily h (tensorFamily₂ φ ψ) = tensorFamily₂ (RestrictFamily h φ) (RestrictFamily h ψ) := funext fun w => H.lf.restrictTensor h _ w rfl _ _
theorem dim_restrictFamily (h : F ≤ K) (φ : W.Fam F) (w) : parameterDim (RestrictFamily h φ w) = parameterDim (φ (below h w)) := by
  simp [parameterDim, RestrictFamily, restrictParameter, Multiset.map_bind, Multiset.sum_bind, H.lf.res_dim h _ w rfl]
theorem rank_of {ρ : W.Cusp K} {φ : W.Fam K} {v n} (e : W.par ρ v = φ v) (d : parameterDim (φ v) = n) :
    W.rank ρ = n := by rw [← H.af.par_dim ρ v, e, d]
omit H in
theorem exact_all (X : Aux W) {φ : W.Fam K} {S : W.IsobaricSumRealShifts K} {n b} (d : Datum n b φ)
    (hw : ∀ v, WeaklyMatchesAtPlace φ S v) (hU : Unitary S) (hs : ∀ v, Small (φ (.inr v)))
    (hm : ∀ μ : W.Cusp K, W.rank μ = 1 → HasMeromorphicFunctionalEq (tensorFamily₂ φ (W.par μ))) : isobaricParameter S = φ := by
  funext v
  rcases v with v | v
  · exact (hw v).2.2 hU
  · exact (X.isobaricComparison K n b φ S d (fun v => (hw v).1) hm v).2 hU (hs v)

theorem exists_weak_induction_away_from_place (X : Aux W) (h : F ≤ K) (ρ : W.Cusp K) (v₀ : TotallyRealFieldFinitePlace F) (h₀ : Dv v₀ 2) :
    ∃ S : W.IsobaricSumRealShifts F, ∀ v, v ≠ v₀ → WeaklyMatchesAtPlace (InduceFamily h (W.par ρ)) S v := by
  obtain ⟨N, hN, hp⟩ := exists_prime (rk F K * W.rank ρ)
  obtain ⟨L, hL⟩ := X.l55 F _ N (1 / 2) (by norm_num) hN hp
  obtain ⟨lam, hl⟩ := exists_spread N (max L 1)
  obtain ⟨S, -, hS⟩ := hL v₀ (fun _ => lam) _ h₀ (fun _ => hl.mono (le_max_left _ _))
    (datum_ind H h ρ) fun τ hτ => by
      obtain ⟨g, -⟩ := X.R.inG hp h₀ (fun _ => hl.mono (le_max_right _ _)) τ hτ
      obtain ⟨τ', e⟩ := X.B h _ τ hp ⟨N, rfl⟩ g
      obtain ⟨w⟩ : Nonempty (TotallyRealFieldFinitePlace K) := inferInstance
      have r : W.rank τ' = 2 * N + 1 := rank_of H (congrFun e (.inl w))
        (by rw [dim_restrictFamily H, H.af.par_dim, g.1])
      rw [tensorFamily_induced_eq H, ← e]
      refine X.N.nice_ind h _ (datum_tensorFamily H τ' ρ).1 (datum_tensorFamily H τ' ρ).2.1
        ((H.af.rankinSelberg_functionalEq _ _).2 ?_)
      have := Nat.le_mul_of_pos_left (W.rank ρ) (rk_pos h)
      omega
  exact ⟨S, hS⟩

theorem c1 (X : Aux W) : C1 W := by
  intro F K h ρ
  classical
  obtain ⟨v₀, h₀⟩ := exists_dyadic F
  obtain ⟨S, hS⟩ := exists_weak_induction_away_from_place H X h ρ v₀ h₀
  have d := datum_ind H h ρ
  have hU := unit_ind H h ρ S (eventually_isobaricParameter_eq_of_weak hS d.2.1)
  have g := (ev_above h ((H.ff.unram h).and (H.af.par_unr ρ))).and (eventually_cofinite_ne v₀)
  obtain ⟨F', K', hF, hK, h', e, r1, r2, s1, s2, v₁, b, e1, e2⟩ :=
    H.ff.quad h {v₀} (Set.Finite.toFinset g)
  have g1 : (∀ w, finitePlaceBelow h w = v₁ → placeRamificationIdx h w = 1 ∧ Unr (W.par ρ (.inl w))) ∧ v₁ ≠ v₀ := by
    by_contra c; exact b ((Set.Finite.mem_toFinset g).2 c)
  obtain ⟨w₁, hw₁⟩ := exists_above H (h.trans hK) (rk_pos (h.trans hK)) v₁
  have t : ∀ w, finitePlaceBelow hF (finitePlaceBelow h' w) = finitePlaceBelow h (finitePlaceBelow hK w) := fun w => by
    rw [belowF_tr, belowF_tr]
  rw [← belowF_tr h hK] at hw₁
  obtain ⟨ρ', a1, a2⟩ := exists_cuspidal_quadratic_baseChange H hK r2 (e2 w₁ hw₁) ρ (g1.1 _ hw₁).2
  obtain ⟨v', v'', ne, p1, p2⟩ := two_above H hF r1 v₀ fun w hw => s1 w (by simp [hw])
  obtain ⟨S', hS'⟩ := exists_weak_induction_away_from_place H X h' ρ' v'' (by rw [← dividesPrime_belowF hF, p2]; exact h₀)
  have mk := H.lf.mackey h hF hK h' e (r2.trans r1.symm) (W.par ρ)
  have key : ∀ v : TotallyRealFieldFinitePlace F', (∀ w, finitePlaceBelow h' w = v →
      W.par ρ' (.inl w) = RestrictFamily hK (W.par ρ) (.inl w)) →
      InduceFamily h' (W.par ρ') (.inl v) = RestrictFamily hF (InduceFamily h (W.par ρ)) (.inl v) := fun v hv => by
    rw [mk]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨w, rfl, e⟩ := above_inl hw
    rw [hv w e]
  have hw := read_off H hF r1 (w₁ := finitePlaceBelow h' w₁) (p1 ▸ hS) hS' ne (s1 _ (by simp [p1]))
    (key _ fun w hw => a2 _ (s2 w (by rw [← t, hw, p1]; simp))) ((ev_above h' a1).mono key) d.2.1
    (e1 _ (by rw [t, hw₁])) (by rw [t, hw₁, p1]; exact g1.2)
    (by rw [t, hw₁]; exact unramified_inducedFamily H h g1.1)
  refine ⟨S, hU, exact_all X d hw hU (fun v x hx => ?_) fun μ hμ => ?_⟩
  · obtain ⟨w, -, a, ha, -, e⟩ := exists_of_mem_inducedFamily hx
    rw [e]; exact (H.af.exp ρ w).1 a ha
  · obtain ⟨μ', e⟩ := H.af.norm h μ hμ
    rw [tensorFamily_comm H, tensorFamily_induced_eq H, ← e]
    exact X.N.meroFuncEq_ind h _ (datum_tensorFamily H μ' ρ).1 (datum_tensorFamily H μ' ρ).2.1 (H.af.rankinSelberg_functionalEq _ _).1

def IsBC (h : F ≤ F') (ρ : W.Cusp F) (ρ' : W.Cusp F') : Prop :=
  (∀ᶠ w : TotallyRealFieldFinitePlace F' in cofinite, W.par ρ' (.inl w) = RestrictFamily h (W.par ρ) (.inl w)) ∧
    ∀ w, deg h w = 1 → W.par ρ' w = RestrictFamily h (W.par ρ) w

theorem quad_pair (π τ : W.Cusp F) (v₀ u : TotallyRealFieldFinitePlace F) : ∃ (F' : TotallyRealSubfield) (h : F ≤ F') (π' τ' : W.Cusp F')
    (v'' u' : TotallyRealFieldFinitePlace F'), IsBC h π π' ∧ IsBC h τ τ' ∧ finitePlaceBelow h v'' = v₀ ∧ finitePlaceBelow h u' = u ∧
    deg h (.inl u') = 1 ∧ ∀ S S', (∀ v, v ≠ v₀ → WeaklyMatchesAtPlace (tensorFamily₂ (W.par π) (W.par τ)) S v) →
      (∀ w, w ≠ v'' → WeaklyMatchesAtPlace (tensorFamily₂ (W.par π') (W.par τ')) S' w) →
      ∀ v, WeaklyMatchesAtPlace (tensorFamily₂ (W.par π) (W.par τ)) S v := by
  classical
  have g := ((H.af.par_unr π).and (H.af.par_unr τ)).and (eventually_cofinite_ne v₀)
  obtain ⟨F', -, h, -, -, -, r1, -, s1, -, v₁, b, e1, -⟩ :=
    H.ff.quad (le_refl F) {v₀, u} (Set.Finite.toFinset g)
  have g1 : (Unr (W.par π (.inl v₁)) ∧ Unr (W.par τ (.inl v₁))) ∧ v₁ ≠ v₀ := by
    by_contra c; exact b ((Set.Finite.mem_toFinset g).2 c)
  obtain ⟨w₁, rfl⟩ := exists_above H h (rk_pos h) v₁
  obtain ⟨u', hu⟩ := exists_above H h (rk_pos h) u
  obtain ⟨π', a⟩ := exists_cuspidal_quadratic_baseChange H h r1 (e1 w₁ rfl) π g1.1.1
  obtain ⟨τ', c⟩ := exists_cuspidal_quadratic_baseChange H h r1 (e1 w₁ rfl) τ g1.1.2
  obtain ⟨v', v'', ne, p1, p2⟩ := two_above H h r1 v₀ fun w hw => s1 w (by simp [hw])
  refine ⟨F', h, π', τ', v'', u', a, c, p2, hu, s1 _ (by simp [hu]), fun S S' hS hS' => ?_⟩
  have d := s1 v' (by simp [p1])
  refine read_off H h r1 (w₁ := w₁) (p1 ▸ hS) hS' ne d ?_ ?_ (datum_tensorFamily H π τ).2.1 (e1 _ rfl)
    (p1 ▸ g1.2) ((H.lf.laws _ _).unramified_tensorParameter g1.1.1 g1.1.2)
  · rw [restrictFamily_tensor_eq H]; simp only [tensorFamily₂]; rw [a.2 _ d, c.2 _ d]
  · filter_upwards [a.1, c.1] with w a c
    rw [restrictFamily_tensor_eq H]; simp only [tensorFamily₂]; rw [a, c]

theorem realParameter_restrict_eq (h : F ≤ K) (φ : W.Fam F) (w : TotallyRealFieldInfinitePlace K) :
    reP (RestrictFamily h φ) w = reP φ (w.comap (incl h)) := by
  have := (H.lf.re_res h (w.comap (incl h)) w rfl).1
  simp only [reP, RestrictFamily, restrictParameter, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  rw [← Multiset.bind_singleton]
  refine Multiset.bind_congr fun a _ => ?_
  exact (Multiset.map_map (fun c => (c, a.2)) (W.re w) _).symm.trans
    ((congrArg _ (this a.1)).trans (Multiset.map_singleton _ _))

theorem inG_baseChange (h : F ≤ F') {m} {τ : W.Cusp F} {τ' : W.Cusp F'} (b : IsBC h τ τ') (g : InRegularSelfDualClass m τ)
    {u' : TotallyRealFieldFinitePlace F'} (hu : Dv (finitePlaceBelow h u') 2 ∧ IsSupercuspidalAt₃ τ (finitePlaceBelow h u')) (d : deg h (.inl u') = 1) :
    InRegularSelfDualClass m τ' := by
  refine ⟨rank_of H (b.2 _ d) (by rw [dim_restrictFamily H, H.af.par_dim, g.1]), fun w => ?_, ?_, ?_,
    u', (dividesPrime_belowF h _ _).1 hu.1, ?_⟩
  · obtain ⟨M, h1, h2⟩ := g.2.1 (w.comap (incl h))
    refine ⟨M, h1, ?_⟩
    rw [← h2, realPlaceExponents, realPlaceExponents, ← realParameter_restrict_eq H, reP, reP, b.2 (.inr w) rfl]
  · have := H.af.smo {(W.dual τ', 0)} {(τ', 0)} (by
      filter_upwards [b.1] with w hw
      rw [isobaricParameter_singleton_eq, isobaricParameter_singleton_eq, H.af.par_dual, dualFamily₂, hw, RestrictFamily, ← H.lf.res_dual h _ _ rfl]
      exact congrArg _ ((congrFun (H.af.par_dual τ) _).symm.trans (by rw [g.2.2.1])))
    simpa [SD] using this
  · filter_upwards [b.1, (tendsto_belowF h).eventually (g.2.2.2.1.and (H.af.par_unr τ)),
      H.ff.unram h] with w h1 ⟨h2, h3⟩ h4
    have : sat (RestrictFamily h (W.par τ) (.inl w)) = (W.par τ (.inl (finitePlaceBelow h w))).map fun a =>
        (W.loc F _).ev a.1 ^ placeResidueDeg h w * ((W.loc F' (.inl w)).q : ℂ) ^ (-(a.2 : ℂ)) := by
      simp only [sat, RestrictFamily, restrictParameter, Multiset.map_bind]
      rw [← Multiset.bind_singleton]
      refine Multiset.bind_congr fun a ha => ?_
      obtain ⟨c, e, -, e'⟩ := H.lf.res_unr h _ w rfl a.1 (h3 a ha)
      rw [← e']
      exact (congrArg (fun M => Multiset.map _ (Multiset.map _ M)) e).trans (by simp)
    rw [h1, this, ← one_pow (placeResidueDeg h w), ← h2, sat, ← Multiset.prod_map_pow]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    rw [H.lf.q_eq, H.lf.q_eq, (H.lf.ind_unr h _ w rfl h4).1, mul_pow]
    push_cast
    rw [← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  · obtain ⟨a, e, l⟩ := hu.2
    obtain ⟨ε, he⟩ := H.lf.split h (.inl (finitePlaceBelow h u')) (.inl u') rfl d
    refine ⟨ε a, ?_, (he a).2.2.1.trans l⟩
    rw [b.2 _ d, RestrictFamily]
    exact (congrArg (restrictParameter h _ _) e).trans (by simp [restrictParameter, (he a).1])
end SymmetricPowerDeduction.FamiliesAndTraces
end
section
open Filter Topology NumberField
namespace SymmetricPowerDeduction.FamiliesAndTraces
open Loc AutomorphicData
variable {W : AutomorphicData} {K F F' : TotallyRealSubfield}

theorem tensorFamily_isobaricParameter_cons (φ : W.Fam K) (p) (S : W.IsobaricSumRealShifts K) : tensorFamily₂ φ (isobaricParameter (p ::ₘ S))
    = shiftFamily p.2 (tensorFamily₂ φ (W.par p.1)) + tensorFamily₂ φ (isobaricParameter S) := by
  funext v; rw [isobaricParameter_cons_eq]; simp [tensorFamily₂, shiftFamily, tensorParameter_shift]
theorem tensorFamily_zero (φ : W.Fam K) : tensorFamily₂ φ 0 = 0 := by funext v; simp [tensorFamily₂]

variable (H : Hyp W) (X : Aux W)
include H X
theorem nice_tensor_isobaricParameter_of_rank_ne (π : W.Cusp K) (S : W.IsobaricSumRealShifts K) (h : ∀ p ∈ S, W.rank π ≠ W.rank p.1) :
    Nice (tensorFamily₂ (W.par π) (isobaricParameter S)) := by
  induction S using Multiset.induction_on with
  | empty => rw [isobaricParameter_map_zero, tensorFamily_zero]; exact X.N.nice_zero K
  | cons p S ih =>
    rw [tensorFamily_isobaricParameter_cons]
    exact X.N.nice_add (X.N.nice_shift _ ((H.af.rankinSelberg_functionalEq _ _).2 (h p (by simp))))
      (ih fun q hq => h q (by simp [hq]))
omit X in
theorem hasMeromorphicFunctionalEq_tensor_twist (π τ μ : W.Cusp K) (h : W.rank μ = 1) :
    HasMeromorphicFunctionalEq (tensorFamily₂ (tensorFamily₂ (W.par π) (W.par τ)) (W.par μ)) := by
  rw [tensorFamily_assoc H, ← H.af.par_tw _ _ h]; exact (H.af.rankinSelberg_functionalEq _ _).1

theorem exists_weak_tensor_of_odd_prime_away_from_place (h5 : TensorTransferPrimeRanks W) (m : ℕ) (π τ : W.Cusp K) (hm : m.Prime) (ho : Odd m) (g : InRegularSelfDualClass m τ)
    (v₀ : TotallyRealFieldFinitePlace K) (h₀ : Dv v₀ 2) :
    ∃ S : W.IsobaricSumRealShifts K, ∀ v, v ≠ v₀ → WeaklyMatchesAtPlace (tensorFamily₂ (W.par π) (W.par τ)) S v := by
  obtain ⟨N, hN, hp⟩ := exists_prime (W.rank π * W.rank τ)
  obtain ⟨L, hL⟩ := X.l55 K _ N 1 (by norm_num) hN hp
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ v, ∀ a ∈ realPlaceExponents (W.par τ) v, 2 * ‖a‖ < C := by
    obtain ⟨C, hC⟩ := exists_nat_gt (2 * ∑ v, ((realPlaceExponents (W.par τ) v).map (‖·‖)).sum)
    refine ⟨C, fun v a ha => lt_of_le_of_lt ?_ hC⟩
    have p : ∀ v, ∀ x ∈ (realPlaceExponents (W.par τ) v).map (‖·‖), 0 ≤ x := fun v => by
      simp only [Multiset.forall_mem_map_iff]; intros; positivity
    have := Multiset.single_le_sum (p v) _ (Multiset.mem_map_of_mem (‖·‖) ha)
    have := Finset.single_le_sum (f := fun v => ((realPlaceExponents (W.par τ) v).map (‖·‖)).sum)
      (fun v _ => Multiset.sum_nonneg (p v)) (Finset.mem_univ v)
    linarith
  obtain ⟨lam, hl⟩ := exists_spread N (max L (max 1 C))
  obtain ⟨S, -, hS⟩ := hL v₀ (fun _ => lam) _ h₀ (fun _ => hl.mono (by simp))
    (datum_tensorFamily H π τ) fun τ' hτ => by
      obtain ⟨g', w⟩ := X.R.inG hp h₀ (fun _ => hl.mono (by simp)) τ' hτ
      obtain ⟨ρ, e⟩ := h5 K m _ τ τ' hm ho hp ⟨N, rfl⟩ g g' fun v a ha p hp p' hp' ne => by
        rw [w] at hp hp'
        exact (hC v a ha).trans_le ((hl.mono (by simp)).gap hp hp' ne)
      rw [tensorFamily_comm H, tensorFamily_assoc H, ← e]
      refine (H.af.rankinSelberg_functionalEq _ _).2 ?_
      rw [rank_of H (congrFun e (.inl v₀)) ((datum_tensorFamily H τ τ').1 _), g'.1]
      have := H.af.rank_pos τ
      nlinarith [Nat.le_mul_of_pos_right (W.rank π) this]
  exact ⟨S, hS⟩

omit X in
theorem small_tensorFamily_of_tempered (π : W.Cusp K) {ψ : W.Fam K} {v} (h : IsTemperedParameter₂ (ψ v)) :
    Small (tensorFamily₂ (W.par π) ψ v) := fun x hx => by
  obtain ⟨a, ha, b, hb, -, e⟩ := mem_tensorParameter.1 hx
  rw [e, h b hb, add_zero]; exact (H.af.exp π v).1 a ha

theorem unitaryTensorTransferOddPrimeRank_of_primeRanks (h5 : TensorTransferPrimeRanks W) : UnitaryTensorTransferOddPrimeRank W := by
  intro K m π τ hm ho g
  obtain ⟨v₀, h₀⟩ := exists_dyadic K
  obtain ⟨u, hu⟩ := g.2.2.2.2
  obtain ⟨F', h, π', τ', v'', u', -, b, p, rfl, d, key⟩ := quad_pair H π τ v₀ u
  obtain ⟨S, hS⟩ := exists_weak_tensor_of_odd_prime_away_from_place H X h5 m π τ hm ho g v₀ h₀
  obtain ⟨S', hS'⟩ := exists_weak_tensor_of_odd_prime_away_from_place H X h5 m π' τ' hm ho (inG_baseChange H h b g hu d) v''
    (by rw [← dividesPrime_belowF h, p]; exact h₀)
  have t := X.R.temp ho g
  have hU := unitary_of_eventually_eq_tensor H π τ (.of_forall fun v => t _) S (eventually_isobaricParameter_eq_of_weak hS (datum_tensorFamily H π τ).2.1)
  exact ⟨S, hU, exact_all X (datum_tensorFamily H π τ) (key S S' hS hS') hU
    (fun v => small_tensorFamily_of_tempered H π (t _)) (hasMeromorphicFunctionalEq_tensor_twist H π τ)⟩

omit X in
theorem rank_summand {π τ : W.Cusp K} {u} (sc : IsSupercuspidalAt₃ τ u) {S : W.IsobaricSumRealShifts K}
    (e : isobaricParameter S = tensorFamily₂ (W.par π) (W.par τ)) {p} (hp : p ∈ S) :
    W.rank τ ≤ W.rank π * W.rank p.1 := by
  have l := H.lf.laws K (.inl u)
  obtain ⟨a, ea, -⟩ := sc
  obtain ⟨c, hc⟩ := par_ne H p.1 (.inl u)
  have := Multiset.mem_of_le (shift_par_le_isobaricParameter hp (.inl u))
    (Multiset.mem_map_of_mem (fun a => (a.1, a.2 + p.2)) hc)
  rw [e] at this
  obtain ⟨b, hb, a', ha', h1, -⟩ := mem_tensorParameter.1 this
  rw [ea, Multiset.mem_singleton] at ha'; subst ha'
  have h2 := Multiset.single_le_sum (by simp) _
    (Multiset.mem_map_of_mem (W.loc K (.inl u)).dim (l.frob _ _ _ h1))
  rw [l.dimTensor, l.dim_dual] at h2
  have h3 := H.af.par_dim τ (.inl u)
  rw [ea] at h3; simp [parameterDim] at h3
  rw [← h3, ← H.af.par_dim π (.inl u), ← H.af.par_dim p.1 (.inl u)]
  exact h2.trans (Nat.mul_le_mul (Laws.dim_le_parameterDim hb) (Laws.dim_le_parameterDim (a := c) hc))

theorem nice_triple (h6 : UnitaryTensorTransferOddPrimeRank W) (π₁ π₂ τ : W.Cusp K) {m} (hm : m.Prime) (ho : Odd m)
    (g : InRegularSelfDualClass m τ) (h : W.rank π₁ * W.rank π₂ < m) :
    ∃ S : W.IsobaricSumRealShifts K, isobaricParameter S = tensorFamily₂ (W.par π₂) (W.par τ) ∧ Nice (tensorFamily₂ (W.par π₁) (isobaricParameter S)) := by
  obtain ⟨S, -, e⟩ := h6 K m π₂ τ hm ho g
  refine ⟨S, e, nice_tensor_isobaricParameter_of_rank_ne H X _ _ fun p hp c => ?_⟩
  obtain ⟨u, -, sc⟩ := g.2.2.2.2
  have := rank_summand H sc e hp
  rw [g.1, ← c, mul_comm] at this; omega

theorem exists_weak_tensor_rank_mul_away_from_place (h6 : UnitaryTensorTransferOddPrimeRank W) (π₁ π₂ : W.Cusp K) (v₀ : TotallyRealFieldFinitePlace K) (h₀ : Dv v₀ 2) :
    ∃ S : W.IsobaricSumRealShifts K, isobaricRank S = W.rank π₁ * W.rank π₂ ∧
      ∀ v, v ≠ v₀ → WeaklyMatchesAtPlace (tensorFamily₂ (W.par π₁) (W.par π₂)) S v := by
  obtain ⟨N, hN, hp⟩ := exists_prime (W.rank π₁ * W.rank π₂)
  obtain ⟨L, hL⟩ := X.l55 K _ N 1 (by norm_num) hN hp
  obtain ⟨lam, hl⟩ := exists_spread N (max L 1)
  refine hL v₀ (fun _ => lam) _ h₀ (fun _ => hl.mono (by simp)) (datum_tensorFamily H _ _) fun τ hτ => ?_
  obtain ⟨g, -⟩ := X.R.inG hp h₀ (fun _ => hl.mono (by simp)) τ hτ
  obtain ⟨S, e, n⟩ := nice_triple H X h6 π₁ π₂ τ hp ⟨N, rfl⟩ g (by omega)
  rwa [tensorFamily_comm H, tensorFamily_assoc H, ← e]

theorem weakTensorProductTransfer_of_oddPrimeRank (h6 : UnitaryTensorTransferOddPrimeRank W) : WeakTensorProductTransfer W := by
  intro K π₁ π₂
  obtain ⟨v₀, h₀⟩ := exists_dyadic K
  obtain ⟨F', h, π', τ', v'', -, -, -, p, -, -, key⟩ := quad_pair H π₁ π₂ v₀ v₀
  obtain ⟨S, r, hS⟩ := exists_weak_tensor_rank_mul_away_from_place H X h6 π₁ π₂ v₀ h₀
  obtain ⟨S', -, hS'⟩ := exists_weak_tensor_rank_mul_away_from_place H X h6 π' τ' v'' (by rw [← dividesPrime_belowF h, p]; exact h₀)
  have hw := key S S' hS hS'
  have ae := eventually_isobaricParameter_eq_of_weak hS (datum_tensorFamily H _ _).2.1
  refine ⟨S, r, hw, ?_, X.isobaricComparison K _ _ _ S (datum_tensorFamily H _ _) (fun v => (hw v).1) (hasMeromorphicFunctionalEq_tensor_twist H _ _)⟩
  rintro (t | t)
  · exact unitary_of_eventually_eq_tensor H π₂ π₁ t S (tensorFamily_comm H _ _ ▸ ae)
  · exact unitary_of_eventually_eq_tensor H π₁ π₂ t S ae
end SymmetricPowerDeduction.FamiliesAndTraces
end
section
open Filter Topology NumberField
namespace SymmetricPowerDeduction.FamiliesAndTraces
open Loc AutomorphicData
variable {W : AutomorphicData} {K : TotallyRealSubfield}

noncomputable def bx (h : WeakTensorProductTransfer W) (ρ π : W.Cusp K) : W.IsobaricSumRealShifts K := (h K ρ π).choose
noncomputable def isobaricBoxProduct (h : WeakTensorProductTransfer W) (S : W.IsobaricSumRealShifts K) (π : W.Cusp K) : W.IsobaricSumRealShifts K :=
  S.bind fun p => (bx h p.1 π).map fun q => (q.1, q.2 + p.2)
noncomputable def pw (h : WeakTensorProductTransfer W) (π : W.Cusp K) : ℕ → W.IsobaricSumRealShifts K
  | 0 => {(W.one K, 0)}
  | k + 1 => isobaricBoxProduct h (pw h π k) π
def tp (π : W.Cusp K) : ℕ → W.Fam K
  | 0 => W.par (W.one K)
  | k + 1 => tensorFamily₂ (tp π k) (W.par π)
theorem isobaricParameter_isobaricBoxProduct (h : WeakTensorProductTransfer W) (S : W.IsobaricSumRealShifts K) (π v) :
    isobaricParameter (isobaricBoxProduct h S π) v = S.bind fun p => shift p.2 (isobaricParameter (bx h p.1 π) v) := by
  simp [isobaricParameter, isobaricBoxProduct, Multiset.bind_assoc, Multiset.bind_map, shift_bind, shift_shift]
theorem tensorFamily_isobaricParameter (S : W.IsobaricSumRealShifts K) (ψ : W.Fam K) (v) :
    tensorFamily₂ (isobaricParameter S) ψ v = S.bind fun p => shift p.2 (tensorFamily₂ (W.par p.1) ψ v) := by
  simp [isobaricParameter, tensorFamily₂, bind_tensorParameter, shift_tensorParameter]
theorem isobaricParameter_isobaricBoxProduct_eq_tensor (h : WeakTensorProductTransfer W) {S : W.IsobaricSumRealShifts K} {π v}
    (e : ∀ p ∈ S, isobaricParameter (bx h p.1 π) v = tensorFamily₂ (W.par p.1) (W.par π) v) :
    isobaricParameter (isobaricBoxProduct h S π) v = tensorFamily₂ (isobaricParameter S) (W.par π) v := by
  rw [isobaricParameter_isobaricBoxProduct, tensorFamily_isobaricParameter]; exact Multiset.bind_congr fun p hp => by rw [e p hp]
theorem le_of_mul {x δ : ℝ} (h : ∀ k : ℕ, k * x < k * δ + 1 / 2) : x ≤ δ := by
  by_contra c
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / 2 / (x - δ))
  rw [div_lt_iff₀ (by linarith)] at hk
  have := h k; nlinarith

variable (H : Hyp W) (h : WeakTensorProductTransfer W) (π : W.Cusp K)
include H
theorem exists_mem_tensorPower {v a} (ha : a ∈ W.par π v) (k : ℕ) : ∃ c, (c, k * a.2) ∈ tp π k v := by
  induction k with
  | zero => exact ⟨_, by rw [tp, H.af.par_one]; simp; rfl⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨d, hd⟩ := exists_mem_tensor H v c a.1
    exact ⟨d, mem_tensorParameter.2 ⟨_, hc, a, ha, hd, by push_cast; ring⟩⟩
theorem abs_exponent_tensorPower_le {v δ} (hb : ∀ b ∈ W.par π v, |b.2| ≤ δ) (k : ℕ) : ∀ x ∈ tp π k v, |x.2| ≤ k * δ := by
  induction k with
  | zero => rw [tp, H.af.par_one]; simp
  | succ k ih =>
    intro x hx
    obtain ⟨a, ha, b, hb', -, e⟩ := mem_tensorParameter.1 hx
    rw [e]; push_cast; linarith [abs_add_le a.2 b.2, ih a ha, hb b hb']
theorem neg_mem (ρ : W.Cusp K) {v a} (ha : a ∈ W.par ρ v) : (a.1, -a.2) ∈ W.par ρ v := by
  rw [← (H.af.exp ρ v).2]; exact Multiset.mem_map_of_mem (fun a => (a.1, -a.2)) ha
omit H in
theorem mem_isobaricParameter {S : W.IsobaricSumRealShifts K} {p} (hp : p ∈ S) {v a} (ha : a ∈ W.par p.1 v) :
    (a.1, a.2 + p.2) ∈ isobaricParameter S v :=
  Multiset.mem_of_le (shift_par_le_isobaricParameter hp v) (Multiset.mem_map.2 ⟨a, ha, rfl⟩)
omit H in
theorem exists_of_mem_isobaricParameter {S : W.IsobaricSumRealShifts K} {v x} (hx : x ∈ isobaricParameter S v) :
    ∃ p ∈ S, ∃ a ∈ W.par p.1 v, x = (a.1, a.2 + p.2) := by
  simp only [isobaricParameter, shift, Multiset.mem_bind, Multiset.mem_map] at hx
  obtain ⟨p, hp, a, ha, e⟩ := hx; exact ⟨p, hp, a, ha, e.symm⟩
theorem summand_bd {S : W.IsobaricSumRealShifts K} {v D} (hb : ∀ x ∈ isobaricParameter S v, |x.2| ≤ D) {p} (hp : p ∈ S) :
    |p.2| ≤ D := by
  obtain ⟨a, ha⟩ := par_ne H p.1 v
  have h1 := abs_le.1 (hb _ (mem_isobaricParameter hp ha))
  have h2 := abs_le.1 (hb _ (mem_isobaricParameter hp (neg_mem H _ ha)))
  simp only at h1 h2
  rw [abs_le]; constructor <;> linarith
theorem exp_lt {S : W.IsobaricSumRealShifts K} {v D x} (hb : ∀ p ∈ S, |p.2| ≤ D) (hx : x ∈ isobaricParameter S v) :
    |x.2| < D + 1 / 2 := by
  obtain ⟨p, hp, a, ha, rfl⟩ := exists_of_mem_isobaricParameter hx
  linarith [abs_add_le a.2 p.2, hb p hp, (H.af.exp _ _).1 a ha]

theorem tensorPower_eq_and_unramified {v : TotallyRealFieldFinitePlace K} (hu : Unr (W.par π (.inl v))) (k) :
    isobaricParameter (pw h π k) (.inl v) = tp π k (.inl v) ∧ Unr (tp π k (.inl v)) := by
  have l := H.lf.laws K (.inl v)
  induction k with
  | zero => exact ⟨by rw [pw, isobaricParameter_singleton_eq, tp], by
      rw [tp, H.af.par_one]; simpa [Unr] using (H.lf.unr_one K v).1⟩
  | succ k ih =>
    refine ⟨?_, l.unramified_tensorParameter ih.2 hu⟩
    rw [pw, isobaricParameter_isobaricBoxProduct_eq_tensor h fun p hp => ((h K p.1 π).choose_spec.2.1 v).2.1
      (l.unramified_tensorParameter (unramified_isobaricParameter_iff.1 (ih.1 ▸ ih.2) p hp) hu)]
    exact congrArg (tenP · _) ih.1
theorem sup_isobaricPower_eq_sup_tensorPower (v : TotallyRealFieldFinitePlace K) (k) : sup (isobaricParameter (pw h π k) (.inl v)) = sup (tp π k (.inl v)) := by
  have l := H.lf.laws K (.inl v)
  induction k with
  | zero => rw [pw, isobaricParameter_singleton_eq, tp]
  | succ k ih =>
    rw [pw, tp, tensorFamily₂, l.supTensor, ← ih, ← l.supTensor, isobaricParameter_isobaricBoxProduct, ← tensorFamily₂, tensorFamily_isobaricParameter, Loc.sup_bind, Loc.sup_bind]
    exact Multiset.bind_congr fun p _ => by
      rw [sup_shift, sup_shift]; exact congrArg _ ((h K p.1 π).choose_spec.2.1 v).1

include h
theorem cmp {v w : TotallyRealFieldFinitePlace K} (hv : Unr (W.par π (.inl v))) (hw : Unr (W.par π (.inl w))) {δ}
    (hb : ∀ b ∈ W.par π (.inl w), |b.2| ≤ δ) {a} (ha : a ∈ W.par π (.inl v)) : |a.2| ≤ δ := by
  refine le_of_mul fun k => ?_
  obtain ⟨c, hc⟩ := exists_mem_tensorPower H π ha k
  rw [← (tensorPower_eq_and_unramified H h π hv k).1] at hc
  have := exp_lt H (fun p hp => summand_bd H ((tensorPower_eq_and_unramified H h π hw k).1 ▸ abs_exponent_tensorPower_le H π hb k) hp) hc
  simpa [abs_mul] using this
theorem temperedAt_of_unramified_of_temperedAE (t : TemperedAlmostEverywhere π) {v : TotallyRealFieldFinitePlace K} (hv : Unr (W.par π (.inl v))) : IsTemperedAt π (.inl v) := by
  obtain ⟨w, h1, h2⟩ := (t.and (H.af.par_unr π)).exists
  intro a ha
  simpa using cmp H h π hv h2 (δ := 0) (fun b hb => by simp [h1 b hb]) ha

theorem exists_isMaxMod_satake_rpow : ∃ δ : ℝ, ∀ v : TotallyRealFieldFinitePlace K,
    Unr (W.par π (.inl v)) → DirichletSeriesPositivity.IsMaxMod (sat (W.par π (.inl v))) ((qv v : ℝ) ^ δ) := by
  classical
  have mx : ∀ v, ∃ a ∈ W.par π v, 0 ≤ -a.2 ∧ ∀ b ∈ W.par π v, |b.2| ≤ -a.2 := fun v => by
    obtain ⟨a₀, ha₀⟩ := par_ne H π v
    obtain ⟨a, ha, hm⟩ := (W.par π v).toFinset.exists_max_image (fun a => -a.2)
      ⟨a₀, Multiset.mem_toFinset.2 ha₀⟩
    simp only [Multiset.mem_toFinset] at ha hm
    have : ∀ b ∈ W.par π v, |b.2| ≤ -a.2 := fun b hb => by
      have := hm b hb; have := hm _ (neg_mem H π hb)
      rw [abs_le]; constructor <;> linarith
    exact ⟨a, ha, (abs_nonneg _).trans (this a ha), this⟩
  obtain ⟨w, hw⟩ := (H.af.par_unr π).exists
  obtain ⟨a, ha, -, hb⟩ := mx (.inl w)
  refine ⟨-a.2, fun v hv => ?_⟩
  have l := H.lf.laws K (.inl v)
  have q1 : (1 : ℝ) ≤ qv v := by linarith [two_le_residueCard_real v]
  obtain ⟨a', ha', -, hb'⟩ := mx (.inl v)
  have e : -a'.2 = -a.2 := le_antisymm ((neg_le_abs _).trans (cmp H h π hv hw hb ha'))
    ((neg_le_abs _).trans (cmp H h π hw hv hb' ha))
  refine ⟨⟨_, Multiset.mem_map_of_mem _ ha', ?_⟩, fun α hα => ?_⟩
  · rw [norm_mul, (l.unr_dim _ (hv _ ha')).2, Complex.norm_cpow_eq_rpow_re_of_pos (q_pos H v),
      H.lf.q_eq, ← e]; simp
  · obtain ⟨b, hb, e'⟩ := l.norm_sat (q_pos H v) hv hα
    rw [e', H.lf.q_eq, ← e]
    exact Real.rpow_le_rpow_of_exponent_le q1 ((neg_le_abs _).trans (hb' b hb))

theorem temperedAt_of_tensorPower_eq {v} (hU : ∀ k, Unitary (pw h π k)) (e : ∀ k, isobaricParameter (pw h π k) v = tp π k v) :
    IsTemperedAt π v := fun a ha => by
  have : |a.2| ≤ 0 := le_of_mul fun k => by
    obtain ⟨c, hc⟩ := exists_mem_tensorPower H π ha k
    have := exp_lt H (D := 0) (fun p hp => by simp [hU k p hp]) (e k ▸ hc)
    simpa [abs_mul] using this
  simpa using this
theorem temperedAlmostEverywhere_of_unitary_power (hU : ∀ k, Unitary (pw h π k)) : TemperedAlmostEverywhere π :=
  (H.af.par_unr π).mono fun _ hv => temperedAt_of_tensorPower_eq H h π hU fun k => (tensorPower_eq_and_unramified H h π hv k).1

theorem temperedAE_of_tempered_finite_place {v : TotallyRealFieldFinitePlace K} (t : IsTemperedParameter₂ (sup (W.par π (.inl v)))) : TemperedAlmostEverywhere π := by
  have l := H.lf.laws K (.inl v)
  refine temperedAlmostEverywhere_of_unitary_power H h π fun k p hp => ?_
  have t' : IsTemperedParameter₂ (sup (tp π k (.inl v))) := by
    clear hp
    induction k with
    | zero =>
      rw [tp, H.af.par_one, l.sup_unr (by simpa [Unr] using (H.lf.unr_one K v).1)]; simp [IsTemperedParameter₂]
    | succ k ih => rw [tp, tensorFamily₂, l.supTensor]; exact tempered_tensorParameter ih t
  rw [← sup_isobaricPower_eq_sup_tensorPower H h] at t'
  have : ∀ a ∈ W.par p.1 (.inl v), a.2 + p.2 + (((W.loc K _).len a.1 : ℝ) - 1) / 2 = 0 := by
    intro a ha
    have := t' (_, _) (Multiset.mem_bind.2 ⟨_, mem_isobaricParameter hp ha, Multiset.mem_map_of_mem _
      (Multiset.mem_range.2 (l.len_pos a.1))⟩)
    simpa using this
  obtain ⟨a, ha⟩ := par_ne H p.1 (.inl v)
  have h1 := this a ha
  have h2 := this _ (neg_mem H _ ha)
  have h3 := t' (_, _) (Multiset.mem_bind.2 ⟨_, mem_isobaricParameter hp ha, Multiset.mem_map_of_mem _
      (Multiset.mem_range.2 (Nat.sub_lt (l.len_pos a.1) one_pos))⟩)
  simp only [Nat.cast_sub (l.len_pos a.1)] at h1 h2 h3
  push_cast at h3; linarith

omit H in
theorem unitary_power_of_temperedAlmostEverywhere (t : TemperedAlmostEverywhere π) (k) : Unitary (pw h π k) ∧
    ∀ v : TotallyRealFieldFinitePlace K, isobaricParameter (pw h π k) (.inl v) = tp π k (.inl v) := by
  have u := fun ρ => (h K ρ π).choose_spec.2.2.1 (.inr t)
  induction k with
  | zero => exact ⟨by simp [pw, Unitary], fun v => by rw [pw, isobaricParameter_singleton_eq, tp]⟩
  | succ k ih =>
    refine ⟨fun q hq => ?_, fun v => ?_⟩
    · simp only [pw, isobaricBoxProduct, Multiset.mem_bind, Multiset.mem_map] at hq
      obtain ⟨p, hp, r, hr, rfl⟩ := hq
      simp [ih.1 p hp, u _ r hr]
    · rw [pw, isobaricParameter_isobaricBoxProduct_eq_tensor h fun p _ => ((h K p.1 π).choose_spec.2.1 v).2.2 (u _)]
      exact congrArg (tenP · _) (ih.2 v)
theorem temperedAt_of_temperedAE (t : TemperedAlmostEverywhere π) (v : TotallyRealFieldFinitePlace K) : IsTemperedAt π (.inl v) :=
  temperedAt_of_tensorPower_eq H h π (fun k => (unitary_power_of_temperedAlmostEverywhere h π t k).1) fun k => (unitary_power_of_temperedAlmostEverywhere h π t k).2 v

omit H h in
theorem ps_bind (X : Aux W) (S : W.IsobaricSumRealShifts K) (f : W.Cusp K → W.Fam K) (v) :
    realPlaceExponents (fun w => S.bind fun p => shift p.2 (f p.1 w)) v
      = S.bind fun p => (realPlaceExponents (f p.1) v).map (· + (p.2 : ℂ)) := by
  induction S using Multiset.induction_on with
  | empty => simp [realPlaceExponents, reP, toRealWeilRep, DirichletSeriesPositivity.holomorphicExponents]
  | cons p S ih =>
    rw [Multiset.cons_bind, ← ih, ← X.R.ps_shift, ← X.R.ps_add]; congr 1; funext w; simp [shiftFamily]
theorem temperedAE_of_real_place (X : Aux W) {v : TotallyRealFieldInfinitePlace K} (t : ∀ a ∈ reP (W.par π) v, a.1.isLeft ∧ a.2 = 0) :
    TemperedAlmostEverywhere π := by
  have t0 : ∀ p ∈ realPlaceExponents (W.par π) v, p.re = 0 := by
    intro p hp
    simp only [realPlaceExponents, DirichletSeriesPositivity.holomorphicExponents, toRealWeilRep, Multiset.mem_add, Multiset.mem_map, Multiset.mem_filterMap] at hp
    rcases hp with (⟨c, ⟨⟨a | a, x⟩, ha, e⟩, rfl⟩ | ⟨c, ⟨⟨a | a, x⟩, ha, e⟩, rfl⟩) |
      ⟨c, ⟨⟨a | a, x⟩, ha, e⟩, rfl⟩ <;> have := t _ ha <;> simp at e this
    subst e this; simp
  have im : ∀ k, ∀ p ∈ realPlaceExponents (isobaricParameter (pw h π k)) v, p.re = 0 := by
    intro k
    induction k with
    | zero =>
      rw [pw, isobaricParameter_singleton_eq]; simp [realPlaceExponents, reP, H.af.par_one, H.lf.re_one, toRealWeilRep, DirichletSeriesPositivity.holomorphicExponents]
    | succ k ih =>
      have e : realPlaceExponents (isobaricParameter (pw h π (k + 1))) v = realPlaceExponents (tensorFamily₂ (isobaricParameter (pw h π k)) (W.par π)) v := by
        rw [pw, funext (isobaricParameter_isobaricBoxProduct h _ π), funext (tensorFamily_isobaricParameter _ _),
          ps_bind X _ (fun ρ => isobaricParameter (bx h ρ π)),
          ps_bind X _ (fun ρ => tensorFamily₂ (W.par ρ) (W.par π))]
        exact Multiset.bind_congr fun p _ => congrArg _ ((h K p.1 π).choose_spec.2.2.2 v).1
      rw [e, X.R.psTensor]
      simp only [Multiset.mem_bind, Multiset.mem_map]
      rintro _ ⟨a, ha, b, hb, rfl⟩; simp [ih a ha, t0 b hb]
  refine temperedAlmostEverywhere_of_unitary_power H h π fun k p hp => ?_
  have := DirichletSeriesPositivity.arith107c (realPlaceExponents (W.par p.1) v) p.2 (fun c => by
    have := X.R.card_ps (W.par p.1) v
    rw [c, H.af.par_dim] at this; exact (H.af.rank_pos _).ne this) (X.R.ps_stable _ v)
    fun z hz => im k _ (by
      rw [show isobaricParameter (pw h π k) = _ from rfl]
      exact (ps_bind X (pw h π k) W.par v).symm ▸
        Multiset.mem_bind.2 ⟨p, hp, Multiset.mem_map_of_mem _ hz⟩)
  simpa using this
end SymmetricPowerDeduction.FamiliesAndTraces
end
section
open Filter Topology NumberField
namespace SymmetricPowerDeduction.FamiliesAndTraces
open Loc AutomorphicData
variable {W : AutomorphicData} {K : TotallyRealSubfield} (H : Hyp W)
include H

theorem tensorFamily_dual_dual (ρ : W.Cusp K) :
    tensorFamily₂ (W.par ρ) (dualFamily₂ (W.par (W.dual ρ))) = tensorFamily₂ (W.par ρ) (W.par ρ) := by
  funext v; simp [tensorFamily₂, dualFamily₂, H.af.par_dual, (H.lf.laws _ v).dualParameter_dualParameter]

theorem temperedAE_of_rank_le_five_of_transfer (h : WeakTensorProductTransfer W) (π : W.Cusp K) (r : W.rank π ≤ 5) : TemperedAlmostEverywhere π := by
  obtain ⟨δ, hδ⟩ := exists_isMaxMod_satake_rpow H h π
  suffices δ = 0 by
    subst this
    filter_upwards [H.af.par_unr π] with v hv a ha
    have l := H.lf.laws K (.inl v)
    have q1 : (1 : ℝ) < qv v := by linarith [two_le_residueCard_real v]
    have : ∀ a ∈ W.par π (.inl v), -a.2 ≤ 0 := fun a ha => by
      have := (hδ v hv).2 _ (Multiset.mem_map_of_mem _ ha)
      rw [norm_mul, (l.unr_dim _ (hv _ ha)).2, Complex.norm_cpow_eq_rpow_re_of_pos (q_pos H v),
        H.lf.q_eq, one_mul, Real.rpow_le_rpow_left_iff q1] at this
      simpa using this
    have h1 := this a ha; have h2 := this _ (neg_mem H π ha)
    simp only at h2; linarith
  obtain ⟨Y, rY, wY, -⟩ := h K π (W.dual π)
  obtain ⟨n, f, rfl⟩ := exists_idx Y
  have : Nonempty (Fin n) := by
    rcases n with _ | n
    · have := Nat.mul_pos (H.af.rank_pos π) (H.af.rank_pos (W.dual π))
      rw [← rY] at this; simp [isobaricRank] at this
    · infer_instance
  obtain ⟨S₀, ⟨⟨⟨⟨⟨L, x₀, hL, hE⟩, hs⟩, hT⟩, hD⟩, hu⟩, hu'⟩ := ((((((rankinSelberg_eulerProduct_isobaric_eq_prod H f).and (eventually_rankinSelberg_eulerProduct_self H π)).and
    (eventually_all.2 fun i => H.af.takeda_symmSq_holomorphic (f i).1)).and
    (eventually_all.2 fun i => H.af.rs (f i).1 (W.dual (f i).1))).and
    (ev_out (H.af.par_unr π))).and (ev_out (eventually_all.2 fun i => H.af.par_unr (f i).1))).exists
  choose Sy x₁ hSy hSE using hT
  choose D hDE hDd _ using hD
  have trY : ∀ v, Sum.inl v ∉ S₀ → ∀ k, tr (isobaricParameter (Finset.univ.val.map f)) v k
      = ((‖tr (W.par π) v k‖ ^ 2 : ℝ) : ℂ) := fun v hv k => by
    have l := H.lf.laws K (.inl v)
    rw [← tr_self H π (hu v hv), tr, (wY v).2.1, H.af.par_dual, tr]
    rw [H.af.par_dual]; exact l.unramified_tensorParameter (hu v hv) (l.unramified_dualParameter (hu v hv))
  let B := ∑ i, (|x₁ i| + 2 * |(f i).2|)
  have hB : ∀ i, |x₁ i| + 2 * |(f i).2| ≤ B := fun i => Finset.single_le_sum
    (f := fun i => |x₁ i| + 2 * |(f i).2|) (fun _ _ => by positivity) (Finset.mem_univ i)
  refine DirichletSeriesPositivity.prop107a (Out S₀) (fun v => (qv v.1 : ℝ)) (fun v => sat (W.par π (.inl v.1))) δ (Fin n)
    (fun i => ((f i).2 : ℂ)) L Sy D (max x₀ (B + 1)) (places_out S₀) (fun v => ⟨?_,
      stable_par H π (hu _ v.2), hδ _ (hu _ v.2)⟩) (fun s h1 => ?_) hL (fun s h1 => ?_)
    (fun i => ⟨hSy i, hDd i, fun s hs => (hDE i s hs).ne⟩) fun s h1 => ?_
  · rw [sat, Multiset.card_map, (H.lf.laws _ _).card_unr (hu _ v.2), H.af.par_dim]; exact r
  · obtain ⟨z, y, hy, -⟩ := hs s h1
    have := (ser_iff S₀ (fun v k => ‖tr (W.par π) v k‖ ^ 2) s).2
      (term_le 1 (fun v hv k => by rw [tr_self H π (hu v hv), one_mul]) hy.summable)
    simpa [DirichletSeriesPositivity.logEulerSeriesTerm, Function.comp_def, tr] using
      this.comp_injective (i := fun v : Out S₀ => (v, 0)) (Prod.mk_left_injective 0)
  · obtain ⟨y, hy, e⟩ := hE s ((le_max_left _ _).trans h1.le)
    rw [← e, ← hy.tsum_eq]
    refine congrArg (fun c => Complex.exp (∑' x, DirichletSeriesPositivity.logEulerSeriesTermComplex _ c s x)) (funext₂ fun v k => ?_)
    rw [trY _ v.2, Complex.norm_real, Real.norm_of_nonneg (by positivity), tr]; ring
  · have b := (le_max_right _ _).trans_lt h1
    have c1 := fun i => hSE i (s + 2 * ((f i).2 : ℂ)) (by
      simp; linarith [hB i, le_abs_self (x₁ i), neg_abs_le (f i).2])
    have c2 := fun i => hDE i (s + 2 * ((f i).2 : ℂ)) (by
      simp; linarith [hB i, abs_nonneg (x₁ i), neg_abs_le (f i).2])
    choose y hy ey using c1
    choose y' hy' ey' using c2
    have : HasSum (DirichletSeriesPositivity.logEulerSeriesTermComplex (fun v : Out S₀ => (qv v.1 : ℝ))
        (fun v j => ‖DirichletSeriesPositivity.trPow (sat (W.par π (.inl v.1))) (2 * j)‖ ^ 2) s)
        (∑ i, (2 * y i - y' i)) := by
      refine (congrArg (HasSum · _) (funext fun x => ?_)).mpr
        (hasSum_sum fun i _ => ((hy i).mul_left 2).sub (hy' i))
      simp only [DirichletSeriesPositivity.logEulerSeriesTermComplex, term]
      rw [← tr, ← trY _ x.1.2, tr_idx H, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tensorFamily_dual_dual H, trace_tensorFamily H (hu' _ x.1.2 i) (hu' _ x.1.2 i)]
      have q0 := residueCard_cast_ne_zero₇ x.1.1
      have : (qv x.1.1 : ℂ) ^ (-((x.2 + 1 : ℂ) * (s + 2 * (f i).2))) = ((qv x.1.1 : ℂ) ^
          (-((f i).2 : ℂ))) ^ (2 * (x.2 + 1)) * (qv x.1.1 : ℂ) ^ (-((x.2 + 1 : ℂ) * s)) := by
        rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ q0]; congr 1; push_cast; ring
      rw [this]; push_cast; ring
    rw [this.tsum_eq, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ey, ey', Complex.exp_sub, two_mul (y i), Complex.exp_add, sq]

theorem temperedAECriterion_of_weakTensorProductTransfer (X : Aux W) (h : WeakTensorProductTransfer W) : TemperedAECriterion W := fun _ π =>
  ⟨fun c => c.elim (temperedAE_of_rank_le_five_of_transfer H h π) fun c => c.elim (fun ⟨_, t⟩ => temperedAE_of_tempered_finite_place H h π t)
    fun ⟨_, t⟩ => temperedAE_of_real_place H h π X t, temperedAt_of_temperedAE H h π⟩

theorem rank_tw (ρ χ : W.Cusp K) (h : W.rank χ = 1) : W.rank (W.tw ρ χ) = W.rank ρ := by
  obtain ⟨w⟩ : Nonempty (TotallyRealFieldFinitePlace K) := inferInstance
  rw [rank_of H (congrFun (H.af.par_tw ρ χ h) (.inl w)) ((datum_tensorFamily H _ _).1 _), h, mul_one]
theorem par_rank_one {χ : W.Cusp K} (h : W.rank χ = 1) (v) : ∃ a, W.par χ v = {(a, 0)} := by
  obtain ⟨a, ha⟩ := par_ne H χ v
  have := (H.lf.laws K v).card_le_parameterDim (W.par χ v)
  rw [H.af.par_dim, h] at this
  obtain ⟨b, e⟩ := Multiset.card_eq_one.1
    (le_antisymm this (Multiset.card_pos_iff_exists_mem.2 ⟨a, ha⟩))
  have := neg_mem H χ (a := b) (by simp [e])
  rw [e, Multiset.mem_singleton] at this
  have := congrArg Prod.snd this
  exact ⟨b.1, by rw [e]; congr 1; exact Prod.ext rfl (by simp only at this ⊢; linarith)⟩
theorem sat_rank_one {χ : W.Cusp K} (h : W.rank χ = 1) (v : TotallyRealFieldFinitePlace K) :
    sat (W.par χ (.inl v)) = {tr (W.par χ) v 1} ∧
      ∀ k, tr (W.par χ) v k = tr (W.par χ) v 1 ^ k := by
  obtain ⟨a, e⟩ := par_rank_one H h (.inl v)
  simp [tr, e, sat, DirichletSeriesPositivity.trPow]

theorem exists_character_frequently_mul_trace_ne_one (t : TotallyRealFieldFinitePlace K → Multiset ℂ) (n : ℕ) (ht : ∀ v, (t v).card ≤ n) (j : TotallyRealFieldInfinitePlace K → Bool) :
    ∃ χ : W.Cusp K, W.rank χ = 1 ∧ (∀ v, reP (W.par χ) v = {(.inl (j v, 0), 0)}) ∧
      ∃ᶠ v in cofinite, ∀ α ∈ t v, ∀ β ∈ t v,
        α * tr (W.par χ) v 1 * (β * tr (W.par χ) v 1) ≠ 1 := by
  classical
  obtain ⟨l, hl, pl⟩ := Nat.exists_infinite_primes (n * n + 3)
  obtain ⟨χ₁, r1, e1, a1⟩ := H.af.chi1 K j
  obtain ⟨χ₂, r2, e2, a2, f2⟩ := H.af.chi2 K l pl (by omega)
  have : ∀ r : ℕ, ∃ χ : W.Cusp K, W.rank χ = 1 ∧ (∀ v, reP (W.par χ) v = {(.inl (j v, 0), 0)}) ∧
      ∀ v, Unr (W.par χ₁ (.inl v)) → Unr (W.par χ₂ (.inl v)) → Unr (W.par χ (.inl v)) ∧
        tr (W.par χ) v 1 = tr (W.par χ₁) v 1 * tr (W.par χ₂) v 1 ^ r := by
    intro r
    induction r with
    | zero => exact ⟨χ₁, r1, e1, fun v a _ => ⟨a, by simp⟩⟩
    | succ r ih =>
      obtain ⟨χ, a, b, c⟩ := ih
      refine ⟨W.tw χ χ₂, (rank_tw H _ _ r2).trans a, fun v => ?_, fun v u u' => ?_⟩
      · obtain ⟨x, hx⟩ := par_rank_one H r2 (.inr v)
        have := e2 v
        rw [reP, hx, ← H.lf.re_one K v] at this
        have : x = (W.loc K _).one := by simpa using this
        rw [← b v, reP, reP, H.af.par_tw _ _ r2, tensorFamily₂, hx, this, (H.lf.laws _ _).tensorParameter_one]
      · rw [H.af.par_tw _ _ r2, trace_tensorFamily H (c v u u').1 u', (c v u u').2]
        exact ⟨(H.lf.laws _ _).unramified_tensorParameter (c v u u').1 u', by ring⟩
  choose χ h1 h2 h3 using this
  by_contra hc
  simp only [not_exists, not_and, not_frequently] at hc
  have := (eventually_all_finset (Finset.range l)).2 fun r _ => hc (χ r) (h1 r) (h2 r)
  obtain ⟨v, c2, ⟨⟨⟨b, b1⟩, b2⟩, u1⟩, u2⟩ := (f2.and_eventually
    ((((this.and a1).and a2).and (H.af.par_unr χ₁)).and (H.af.par_unr χ₂))).exists
  rw [(sat_rank_one H r1 v).2] at b1
  rw [(sat_rank_one H r2 v).2] at b2
  set c := tr (W.par χ₂) v 1
  have : Fact l.Prime := ⟨pl⟩
  have o : orderOf c = l := orderOf_eq_prime b2 c2
  have o2 : orderOf (c ^ 2) = l := by
    rw [Nat.Coprime.orderOf_pow, o]
    rw [o]; exact (Nat.coprime_primes pl Nat.prime_two).2 (by omega)
  have inj : Set.InjOn (fun r => (c ^ 2) ^ r) (Finset.range l : Set ℕ) := by
    rw [Finset.coe_range, ← o2]; exact pow_injOn_Iio_orderOf
  have := Finset.card_le_card_of_injOn (t := ((t v).toFinset ×ˢ (t v).toFinset).image
    fun x => (x.1 * x.2)⁻¹) _ (fun r hr => by
      have := b r hr
      push Not at this
      obtain ⟨α, hα, β, hβ, e⟩ := this
      rw [(h3 r v u1 u2).2] at e
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(α, β), by simp [hα, hβ], ?_⟩)
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← e]; simp only
      linear_combination (-(α * β * (c ^ 2) ^ r)) * b1) inj
  have h4 := (Multiset.toFinset_card_le (t v)).trans (ht v)
  have h5 := (this.trans Finset.card_image_le).trans
    ((Finset.card_product _ _).le.trans (Nat.mul_le_mul h4 h4))
  rw [Finset.card_range] at h5; omega
end SymmetricPowerDeduction.FamiliesAndTraces
end
section
open Filter Topology NumberField
namespace SymmetricPowerDeduction.FamiliesAndTraces
open Loc AutomorphicData
variable {W : AutomorphicData} {K : TotallyRealSubfield} (H : Hyp W)
include H

theorem tensorPower_eq_at_infinite_place (h : WeakTensorProductTransfer W) (π : W.Cusp K) (t : TemperedAlmostEverywhere π) {ν : ℝ} (v : TotallyRealFieldInfinitePlace K) (h0 : 0 ≤ ν)
    (hb : ∀ b ∈ W.par π (.inr v), |b.2| ≤ ν) (k : ℕ) (hk : k * ν < 1 / 2) :
    isobaricParameter (pw h π k) (.inr v) = tp π k (.inr v) := by
  induction k with
  | zero => rw [pw, isobaricParameter_singleton_eq, tp]
  | succ k ih =>
    push_cast at hk
    have ih := ih (by linarith)
    rw [pw, isobaricParameter_isobaricBoxProduct_eq_tensor h fun p hp => ((h K p.1 π).choose_spec.2.2.2 v).2
      ((h K p.1 π).choose_spec.2.2.1 (.inr t)) fun x hx => ?_]
    · exact congrArg (tenP · _) ih
    · obtain ⟨a, ha, b, hb', -, e⟩ := mem_tensorParameter.1 hx
      have := abs_exponent_tensorPower_le H π hb k _ (ih ▸ mem_isobaricParameter hp ha)
      rw [(unitary_power_of_temperedAlmostEverywhere h π t k).1 p hp, add_zero] at this
      rw [e]; linarith [abs_add_le a.2 b.2, hb b hb']

theorem isobaricParameter_twist (S : W.IsobaricSumRealShifts K) (χ : W.Cusp K) (r : W.rank χ = 1) :
    isobaricParameter (S.map fun p => (W.tw p.1 χ, p.2)) = tensorFamily₂ (isobaricParameter S) (W.par χ) := by
  funext v; rw [tensorFamily_isobaricParameter, isobaricParameter, Multiset.bind_map]; simp only [H.af.par_tw _ _ r]
omit H in
theorem tempered_isobaricParameter {S : W.IsobaricSumRealShifts K} (u : Unitary S) {v} (h : ∀ p ∈ S, IsTemperedAt p.1 v) :
    IsTemperedParameter₂ (isobaricParameter S v) := fun x hx => by
  obtain ⟨p, hp, a, ha, rfl⟩ := exists_of_mem_isobaricParameter hx
  simp [u p hp, h p hp a ha]
omit H in
theorem rank_le {S : W.IsobaricSumRealShifts K} {p} (hp : p ∈ S) : W.rank p.1 ≤ isobaricRank S :=
  Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem (fun p => W.rank p.1) hp)
omit H in
theorem parameterLFactorInv_eq_zero {l : Loc} {φ : l.Par} {a} (ha : a ∈ φ) {s} (h : l.Linv a.1 (s + a.2) = 0) :
    ParameterLFactorInv φ s = 0 := Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, ha, h⟩)

theorem no_exp (X : Aux W) (h6 : UnitaryTensorTransferOddPrimeRank W) (h : WeakTensorProductTransfer W) (ρ : W.Cusp K) (t : TemperedAlmostEverywhere ρ) (v : TotallyRealFieldInfinitePlace K)
    {c} {x : ℝ} (hc : (c, -x) ∈ W.par ρ (.inr v)) (h1 : 1 / 2 ≤ 2 * x) (h2 : 2 * x < 1) : False := by
  have tf := temperedAt_of_temperedAE H h ρ t
  obtain ⟨S₀, r₀, w₀, u₀, -⟩ := h K ρ (W.dual ρ)
  have u₀ := u₀ (.inl t)
  have e₀ := fun v => (w₀ v).2.2 u₀
  obtain ⟨N, hN, hp⟩ := exists_prime (isobaricRank S₀)
  obtain ⟨L, hL⟩ := H.l58 K N hp
  obtain ⟨lam, hl⟩ := exists_spread N (max L 1)
  obtain ⟨v₀, h₀⟩ := exists_dyadic K
  have r1 : W.rank (W.one K) = 1 := by
    rw [← H.af.par_dim _ (.inr v), H.af.par_one]; simp [parameterDim, (H.lf.laws _ _).dim_one]
  let S₁ : W.IsobaricSumRealShifts K := Multiset.replicate (N - isobaricRank S₀) (W.one K, 0)
  have rS : isobaricRank (S₀ + S₁) = N := by simp [isobaricRank, S₁, r1] at hN ⊢; omega
  have uS : Unitary (S₀ + S₁) := fun p hp => by
    rcases Multiset.mem_add.1 hp with a | a
    · exact u₀ p a
    · rw [Multiset.eq_of_mem_replicate a]
  obtain ⟨χ, rχ, eχ, fχ⟩ := exists_character_frequently_mul_trace_ne_one H (fun w => sat (isobaricParameter (S₀ + S₁) (.inl w))) N (fun w => by
    rw [sat, Multiset.card_map, ← rS, ← dim_isobaricParameter_eq_rank H _ (.inl w)]
    exact (H.lf.laws _ _).card_le_parameterDim _) fun _ => decide (Odd N)
  let tw : W.IsobaricSumRealShifts K → W.IsobaricSumRealShifts K := Multiset.map fun p => (W.tw p.1 χ, p.2)
  have rtw : ∀ S, isobaricRank (tw S) = isobaricRank S := fun S => by simp [tw, isobaricRank, rank_tw H _ _ rχ]
  have nice : ∀ τ ∈ W.T K N (fun _ => lam) v₀, ∀ S, isobaricRank S ≤ N →
      Nice (tensorFamily₂ (W.par τ) (isobaricParameter (tw S))) := fun τ hτ S hS =>
    nice_tensor_isobaricParameter_of_rank_ne H X _ _ fun p hp' => by
      have := rank_le hp'
      rw [(H.l11 K N _ v₀ hp h₀ (fun _ => hl.mono (by simp)) τ hτ).1]; rw [rtw] at this; omega
  obtain ⟨τ, hτ, nz⟩ := hL v₀ (fun _ => lam) (tw (S₀ + S₁)) (2 * x - 1 / 2) h₀
    (fun _ => hl.mono (by simp)) (fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp; exact uS q hq) ((rtw _).trans rS)
    (fun w _ => by
      rw [isobaricParameter_twist H _ _ rχ]
      refine tempered_tensorParameter ?_ ?_
      · rw [isobaricParameter_map_add]
        intro a ha
        rcases Multiset.mem_add.1 ha with b | b
        · rw [e₀, H.af.par_dual] at b; exact tempered_tensorParameter (tf w) (isTemperedParameter_dualParameter (tf w)) a b
        · refine tempered_isobaricParameter (fun p hp => uS p (by simp [hp])) (fun p hp => ?_) a b
          rw [Multiset.eq_of_mem_replicate hp, IsTemperedAt, H.af.par_one]; simp [IsTemperedParameter₂]
      · obtain ⟨a, e⟩ := par_rank_one H rχ (.inl w); rw [e]; simp [IsTemperedParameter₂])
    (fun τ hτ => nice τ hτ _ rS.le) (by linarith) (by linarith) fun _ => by
      refine (fχ.and_eventually ((ae_unr H (S₀ + S₁)).and (H.af.par_unr χ))).mono ?_
      rintro w ⟨a, b, d⟩
      have : ∀ α ∈ sat (isobaricParameter (tw (S₀ + S₁)) (.inl w)), ∀ β ∈ sat (isobaricParameter (tw (S₀ + S₁)) (.inl w)),
          α * β ≠ 1 := by
        rw [isobaricParameter_twist H _ _ rχ, tensorFamily₂, (H.lf.laws _ _).satakeClass_tensorParameter (q_pos H w).ne' b d,
          (sat_rank_one H rχ w).1]
        simp only [Multiset.map_singleton, Multiset.mem_bind, Multiset.mem_singleton]
        rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩; exact a α hα β hβ
      exact ⟨fun α hα => this α hα α hα, fun α hα β hβ => this α hα β (Multiset.mem_of_mem_erase hβ)⟩
  obtain ⟨g, -⟩ := X.R.inG hp h₀ (fun _ => hl.mono (by simp)) τ hτ
  obtain ⟨f, -, -, df, -, lf, -⟩ := nice τ hτ _ rS.le
  obtain ⟨f₀, -, -, df₀, -, lf₀, -⟩ := nice τ hτ S₀ hN
  obtain ⟨f₁, -, -, df₁, -, lf₁, -⟩ := nice τ hτ S₁ (by simp [isobaricRank, S₁, r1])
  have sp : tensorFamily₂ (W.par τ) (isobaricParameter (tw (S₀ + S₁)))
      = tensorFamily₂ (W.par τ) (isobaricParameter (tw S₀)) + tensorFamily₂ (W.par τ) (isobaricParameter (tw S₁)) := by
    funext w; simp [tw, tensorFamily₂]
  obtain ⟨S, eS, k, -, -, dk, -, lk, -⟩ := nice_triple H X h6 (W.tw ρ χ) (W.dual ρ) τ hp ⟨N, rfl⟩ g
    (by rw [rank_tw H _ _ rχ]; omega)
  have re : tensorFamily₂ (W.par (W.tw ρ χ)) (isobaricParameter S)
      = tensorFamily₂ (tensorFamily₂ (W.par ρ) (W.par (W.dual ρ))) (tensorFamily₂ (W.par χ) (W.par τ)) := by
    rw [eS, H.af.par_tw _ _ rχ, tensorFamily_assoc H, tensorFamily_assoc H, ← tensorFamily_assoc H (W.par χ),
      tensorFamily_comm H (W.par χ), tensorFamily_assoc H]
  have z := X.N.lam_fin dk df₀ lk lf₀ (fun w => by
    rw [re, isobaricParameter_twist H _ _ rχ, tensorFamily_comm H (W.par τ), tensorFamily_assoc H (isobaricParameter S₀)]
    exact congrArg (tenP · _) (e₀ w).symm) (1 / 2 + (2 * x - 1 / 2 : ℝ))
  have l := H.lf.laws K (.inr v)
  have m1 : ((W.loc K _).one, -x + -x) ∈ tensorFamily₂ (W.par ρ) (W.par (W.dual ρ)) (.inr v) := by
    rw [tensorFamily_comm H, H.af.par_dual]
    exact mem_tensorParameter.2 ⟨_, Multiset.mem_map_of_mem _ (neg_mem H ρ hc), _, hc, l.one_mem c, by simp⟩
  have m2 : ((W.loc K _).one, 0 + 0) ∈ tensorFamily₂ (W.par χ) (W.par τ) (.inr v) := by
    obtain ⟨a, ha, ea⟩ := Multiset.mem_map.1 (eχ v ▸ Multiset.mem_singleton_self _ :
      _ ∈ reP (W.par χ) v)
    obtain ⟨b, hb, eb⟩ := Multiset.mem_map.1
      ((H.l11 K N _ v₀ hp h₀ (fun _ => hl.mono (by simp)) τ hτ).2.2.2.2 v ▸
        Multiset.mem_cons_self _ _ : _ ∈ reP (W.par τ) v)
    simp only [Prod.mk.injEq] at ea eb
    refine mem_tensorParameter.2 ⟨a, ha, b, hb, ?_, by simp [ea.2, eb.2]⟩
    rw [← Multiset.mem_map_of_injective (W.re v).injective, H.lf.real_tensor, ea.1, eb.1, H.lf.re_one]
    simp [RI.realWeilTensorDecomposition]
  rw [Finset.prod_eq_zero (Finset.mem_univ v) (parameterLFactorInv_eq_zero (a := ((W.loc K _).one, -x + -x + (0 + 0)))
    (re ▸ mem_tensorParameter.2 ⟨_, m1, _, m2, by simp [l.oneTensor], rfl⟩) (by
      rw [H.lf.re_L, H.lf.re_one]
      simp only [RI.RealWeilLFactorInv]
      rw [inv_eq_zero, Complex.Gammaℝ_eq_zero_iff]
      exact ⟨0, by push_cast; simp; ring⟩)), mul_zero] at z
  apply nz f df lf
  rw [X.N.lam_mul df₀ df₁ df lf₀ lf₁ (sp ▸ lf), sp]
  simp only [Pi.add_apply, parameterLFactorInv_add, Finset.prod_mul_distrib]
  linear_combination (-(f₁ _ * ParameterLFactorInv (tensorFamily₂ (W.par τ) (isobaricParameter (tw S₀)) (.inl v₀)) _ *
    ParameterLFactorInv (tensorFamily₂ (W.par τ) (isobaricParameter (tw S₁)) (.inl v₀)) _ *
    ∏ w : TotallyRealFieldInfinitePlace K, ParameterLFactorInv (tensorFamily₂ (W.par τ) (isobaricParameter (tw S₁)) (.inr w)) (1 / 2 + (2 * x - 1 / 2 : ℝ)))) * z

theorem archimedeanTemperedOfTemperedAE_of_tensorTransfer (X : Aux W) (h6 : UnitaryTensorTransferOddPrimeRank W) (h : WeakTensorProductTransfer W) : ArchimedeanTemperedOfTemperedAE W := by
  intro K π t v
  classical
  obtain ⟨a₀, ha₀⟩ := par_ne H π (.inr v)
  obtain ⟨a, ha, hm⟩ := (W.par π (.inr v)).toFinset.exists_max_image (fun a => -a.2)
    ⟨a₀, Multiset.mem_toFinset.2 ha₀⟩
  simp only [Multiset.mem_toFinset] at ha hm
  have hb : ∀ b ∈ W.par π (.inr v), |b.2| ≤ -a.2 := fun b hb => by
    have := hm b hb; have := hm _ (neg_mem H π hb)
    rw [abs_le]; constructor <;> linarith
  rcases ((abs_nonneg _).trans (hb a ha)).eq_or_lt with e | e
  · intro b hb'; simpa [← e] using hb b hb'
  exfalso
  obtain ⟨⟨k, k1, k2, k3⟩, A⟩ := DirichletSeriesPositivity.arith108 _ e ((neg_le_abs _).trans_lt ((H.af.exp π _).1 a ha))
  obtain ⟨c, hc⟩ := exists_mem_tensorPower H π ha k
  rw [← tensorPower_eq_at_infinite_place H h π t v e.le hb k k2] at hc
  obtain ⟨p, hp, b, hb', eb⟩ := exists_of_mem_isobaricParameter hc
  have u := unitary_power_of_temperedAlmostEverywhere h π t k
  rw [u.1 p hp, add_zero] at eb
  refine no_exp H X h6 h p.1 (.of_forall fun w d hd => ?_) v (c := c) (x := k * -a.2)
    (by rw [mul_neg, neg_neg, eb]; exact hb') (A k k1 k2 k3).1 (A k k1 k2 k3).2.1
  have := abs_exponent_tensorPower_le H π (δ := 0) (fun b hb => by simp [temperedAt_of_temperedAE H h π t w b hb]) k _ (u.2 w ▸ mem_isobaricParameter hp hd)
  simpa [u.1 p hp] using this

omit H in
theorem temperedAt_of_temperedAlmostEverywhere (h7 : TemperedAECriterion W) (h8 : ArchimedeanTemperedOfTemperedAE W) {π : W.Cusp K} (t : TemperedAlmostEverywhere π) (v) : IsTemperedAt π v := by
  rcases v with v | v
  exacts [(h7 K π).2 t v, h8 K π t v]
theorem c2 (h : WeakTensorProductTransfer W) (h8 : ArchimedeanTemperedOfTemperedAE W) : C2 W := by
  intro K π₁ π₂ t
  obtain ⟨S, -, w, u, r⟩ := h K π₁ π₂
  refine ⟨S, u t, funext fun v => ?_⟩
  rcases v with v | v
  · exact (w v).2.2 (u t)
  · refine (r v).2 (u t) ?_
    rcases t with t | t
    · rw [tensorFamily_comm H]; exact small_tensorFamily_of_tempered H _ (h8 K _ t v)
    · exact small_tensorFamily_of_tempered H _ (h8 K _ t v)
omit H in
theorem c3 (h7 : TemperedAECriterion W) (h8 : ArchimedeanTemperedOfTemperedAE W) : RamanujanRankLeFive₂ W := fun K π r =>
  temperedAt_of_temperedAlmostEverywhere h7 h8 ((h7 K π).1 (.inl r))
theorem ramSel (h : RamanujanRankLeFive₂ W) : RamanujanSelbergRankTwo W := by
  intro K π r
  have t := h K π (by omega)
  refine ⟨fun v hv => ?_, fun v ε ε' s₁ s₂ e => ?_⟩
  · have := norm_trace_le_dim_of_tempered H hv (t _) 1
    rwa [H.af.par_dim, r] at this
  · have : ∀ c ∈ (toRealWeilRep (reP (W.par π) v)).1, c.2.re = 0 := by
      simp only [toRealWeilRep, reP, Multiset.mem_filterMap, Multiset.mem_map, Option.map_eq_some_iff]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, c, -, rfl⟩
      simp [t _ a ha]
    rw [e] at this
    have h1 := this (ε, s₁) (by simp)
    have h2 := this (ε', s₂) (by simp)
    refine ⟨1 / 4 + ((s₁.im - s₂.im) / 2) ^ 2, by linarith [sq_nonneg ((s₁.im - s₂.im) / 2)], ?_⟩
    rw [← Complex.re_add_im s₁, ← Complex.re_add_im s₂]
    simp only at h1 h2
    simp [h1, h2]
    linear_combination (-((s₁.im - s₂.im : ℂ) / 2) ^ 2) * Complex.I_sq
end SymmetricPowerDeduction.FamiliesAndTraces
end
section
open Filter Topology NumberField
namespace SymmetricPowerDeduction.FamiliesAndTraces
open Loc AutomorphicData
variable {W : AutomorphicData} {K : TotallyRealSubfield}

def un (M : Multiset (W.Cusp K)) : W.IsobaricSumRealShifts K := M.map fun ρ => (ρ, 0)
theorem unitary_unshiftedIsobaric (M : Multiset (W.Cusp K)) : Unitary (un M) := fun p hp => by
  obtain ⟨ρ, -, rfl⟩ := Multiset.mem_map.1 hp; rfl
theorem un_map_fst_of_unitary {S : W.IsobaricSumRealShifts K} (u : Unitary S) : un (S.map Prod.fst) = S := by
  rw [un, Multiset.map_map]
  exact (Multiset.map_congr (g := id) rfl fun p hp =>
    show (p.1, (0 : ℝ)) = p from Prod.ext rfl (Eq.symm (u p hp))).trans (Multiset.map_id S)
theorem unshiftedIsobaric_inj {M M' : Multiset (W.Cusp K)} (h : un M = un M') : M = M' :=
  Multiset.map_injective (Prod.mk_left_injective 0) h
theorem isobaricParameter_unshiftedIsobaric (M : Multiset (W.Cusp K)) (v) : isobaricParameter (un M) v = M.bind fun ρ => W.par ρ v := by
  simp [isobaricParameter, un, Multiset.bind_map]

variable (H : Hyp W)
include H
theorem cusp_ext {ρ ρ' : W.Cusp K} (h : W.par ρ = W.par ρ') : ρ = ρ' := by
  simpa using H.af.smo {(ρ, 0)} {(ρ', 0)} (.of_forall fun v => by rw [isobaricParameter_singleton_eq, isobaricParameter_singleton_eq, h])
theorem dualFamily_dualFamily (φ : W.Fam K) : dualFamily₂ (dualFamily₂ φ) = φ :=
  funext fun v => (H.lf.laws _ v).dualParameter_dualParameter _
theorem dual_tensorFamily (φ ψ : W.Fam K) : dualFamily₂ (tensorFamily₂ φ ψ) = tensorFamily₂ (dualFamily₂ φ) (dualFamily₂ ψ) :=
  funext fun v => (H.lf.laws _ v).dual_tensorParameter _ _
theorem dual_dual (ρ : W.Cusp K) : W.dual (W.dual ρ) = ρ :=
  cusp_ext H (by rw [H.af.par_dual, H.af.par_dual, dualFamily_dualFamily H])
theorem rank_dual (ρ : W.Cusp K) : W.rank (W.dual ρ) = W.rank ρ := by
  obtain ⟨w⟩ : Nonempty (TotallyRealFieldFinitePlace K) := inferInstance
  rw [← H.af.par_dim _ (.inl w), H.af.par_dual, dualFamily₂, (H.lf.laws _ _).parameterDim_dualParameter, H.af.par_dim]
theorem tensorFamily_dual_tensor_self_of_rank_one {ω : W.Cusp K} (r : W.rank ω = 1) (φ : W.Fam K) :
    tensorFamily₂ φ (tensorFamily₂ (dualFamily₂ (W.par ω)) (W.par ω)) = φ := by
  funext v
  have l := H.lf.laws K v
  obtain ⟨a, e⟩ := par_rank_one H r v
  have d := H.af.par_dim ω v
  rw [e, r] at d
  have d' := l.card_le_parameterDim (tenP (dualP {(a, 0)}) {(a, 0)})
  rw [l.dim_tensorParameter, l.parameterDim_dualParameter, d] at d'
  have m : ((W.loc K v).one, (0 : ℝ)) ∈ tenP (dualP {(a, 0)}) {(a, (0 : ℝ))} :=
    mem_tensorParameter.2 ⟨((W.loc K v).dual a, 0), by simp [dualP], (a, 0), by simp, l.one_mem a, by simp⟩
  simp only [tensorFamily₂, dualFamily₂, e]
  rw [← Multiset.eq_of_le_of_card_le (Multiset.singleton_le.2 m) (by simpa using d'), l.tensorParameter_one]
omit H in
open Classical in
theorem ord_count (O : IfOrd W) (M : Multiset (W.Cusp K)) (ρ : W.Cusp K) :
    Ord (tensorFamily₂ (isobaricParameter (un M)) (dualFamily₂ (W.par ρ))) (M.count ρ) := by
  induction M using Multiset.induction_on with
  | empty =>
    have : tensorFamily₂ (isobaricParameter (un 0)) (dualFamily₂ (W.par ρ)) = 0 := by funext v; simp [tensorFamily₂, un]
    rw [this]; exact O.zero K
  | cons a M ih =>
    have : tensorFamily₂ (isobaricParameter (un (a ::ₘ M))) (dualFamily₂ (W.par ρ)) = tensorFamily₂ (isobaricParameter (un M)) (dualFamily₂ (W.par ρ))
        + tensorFamily₂ (W.par a) (dualFamily₂ (W.par ρ)) := by funext v; simp [tensorFamily₂, isobaricParameter_unshiftedIsobaric, add_comm]
    rw [this, Multiset.count_cons]
    convert O.add ih (O.rs a ρ) using 3
    exact eq_comm

theorem c4 (O : IfOrd W) (h2 : C2 W) (h3 : RamanujanRankLeFive₂ W) : SymmetricPowerIsobaricLift W := by
  intro K π ω rπ rω hω
  classical
  have t : TemperedAlmostEverywhere π := .of_forall fun v => h3 K π (by omega) _
  choose S uS eS using fun ρ => h2 K π ρ (.inl t)
  let M : W.Cusp K → Multiset (W.Cusp K) := fun ρ => (S ρ).map Prod.fst
  have eM : ∀ ρ, isobaricParameter (un (M ρ)) = tensorFamily₂ (W.par π) (W.par ρ) := fun ρ => by
    rw [un_map_fst_of_unitary (uS ρ), eS]
  have rω' := (rank_dual H ω).trans rω
  let w : W.Cusp K ≃ W.Cusp K := ⟨(W.tw · ω), (W.tw · (W.dual ω)),
    fun ρ => cusp_ext H (by
      rw [H.af.par_tw _ _ rω', H.af.par_tw _ _ rω, H.af.par_dual, tensorFamily_assoc H,
        tensorFamily_comm H (W.par ω), tensorFamily_dual_tensor_self_of_rank_one H rω]),
    fun ρ => cusp_ext H (by
      rw [H.af.par_tw _ _ rω, H.af.par_tw _ _ rω', H.af.par_dual, tensorFamily_assoc H, tensorFamily_dual_tensor_self_of_rank_one H rω])⟩
  have pw : ∀ A : Multiset (W.Cusp K), isobaricParameter (un (A.map w)) = tensorFamily₂ (isobaricParameter (un A)) (W.par ω) :=
    fun A => by
      rw [← isobaricParameter_twist H _ _ rω]; simp [un, w]
  have pd : ∀ A : Multiset (W.Cusp K), isobaricParameter (un (A.map W.dual)) = dualFamily₂ (isobaricParameter (un A)) :=
    fun A => by
      funext v; simp [isobaricParameter_unshiftedIsobaric, dualFamily₂, dualP, Multiset.bind_map, Multiset.map_bind, H.af.par_dual]
  have sym : ∀ ρ ρ', (M ρ).count ρ' = (M ρ').count (w ρ) := fun ρ ρ' => by
    have a := ord_count O (M ρ) ρ'
    have b := ord_count O (M (W.dual ρ')) (W.dual ρ)
    rw [eM] at a b
    rw [H.af.par_dual, H.af.par_dual, dualFamily_dualFamily H, tensorFamily_assoc H, tensorFamily_comm H (dualFamily₂ _),
      ← tensorFamily_assoc H] at b
    have e : M ρ' = ((M (W.dual ρ')).map W.dual).map w := unshiftedIsobaric_inj (H.af.smo _ _ (.of_forall fun v => by
      rw [pw, pd, eM, eM, dual_tensorFamily H, H.af.par_dual, dualFamily_dualFamily H, tensorFamily_assoc H,
        tensorFamily_comm H (W.par ρ'), ← tensorFamily_assoc H, ← H.af.par_dual, ← H.af.par_tw _ _ rω, hω]))
    rw [O.uniq a b, e, Multiset.count_map_eq_count' _ _ w.injective]
    conv_rhs => rw [← dual_dual H ρ]
    rw [Multiset.count_map_eq_count' _ _ (Function.LeftInverse.injective (dual_dual H))]
  have rk : ∀ f : W.Cusp K →₀ ℕ, (f.sum fun ρ n => n * W.rank ρ) = isobaricRank (un f.toMultiset) := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp [un, isobaricRank]
    | add f g a b => rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), a, b]; simp [un, isobaricRank]
    | single a n => simp [un, isobaricRank, Multiset.map_nsmul, Multiset.sum_nsmul]
  obtain ⟨v⟩ : Nonempty (TotallyRealFieldFinitePlace K) := inferInstance
  obtain ⟨V, v0, v1, vr, vk⟩ := DirichletSeriesPositivity.symPower (W.Cusp K) w (fun ρ => Multiset.toFinsupp (M ρ)) W.rank
    (W.one K) (fun ρ ρ' => by simp [sym ρ ρ']) H.af.rank_pos (fun ρ => rank_tw H _ _ rω)
    (fun ρ => by
      rw [rk, Multiset.toFinsupp_toMultiset, ← dim_isobaricParameter_eq_rank H _ (.inl v), eM, (datum_tensorFamily H _ _).1, rπ])
    (by rw [← H.af.par_dim _ (.inl v), H.af.par_one]; simp [parameterDim, (H.lf.laws _ _).dim_one])
  have bx : ∀ f : W.Cusp K →₀ ℕ, isobaricParameter (un (f.sum fun ρ c => c • Multiset.toFinsupp (M ρ)).toMultiset)
      = tensorFamily₂ (W.par π) (isobaricParameter (un f.toMultiset)) := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero => simp [un, tensorFamily_zero]
    | add f g a b =>
      rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul])]
      funext v; have := congrFun a v; have := congrFun b v
      simp_all [isobaricParameter_unshiftedIsobaric, tensorFamily₂]
    | single a n =>
      funext v; have := congrFun (eM a) v
      rw [Finsupp.sum_single_index (by simp), map_nsmul, Multiset.toFinsupp_toMultiset,
        Finsupp.toMultiset_single]
      induction n with
      | zero => simp [isobaricParameter_unshiftedIsobaric, tensorFamily₂]
      | succ n ih => simp_all [isobaricParameter_unshiftedIsobaric, tensorFamily₂, succ_nsmul]
  refine ⟨fun k => un (V k).toMultiset, fun k => ⟨unitary_unshiftedIsobaric _, by rw [← rk, vk]⟩,
    by simp [v0, un, isobaricParameter_singleton_eq], ?_, fun k => ?_⟩
  · simp only [v1, Multiset.toFinsupp_toMultiset, eM]
    funext v; rw [tensorFamily₂, H.af.par_one, (H.lf.laws _ _).tensorParameter_one]
  · rw [← bx, vr, ← pw, Finsupp.toMultiset_map, ← isobaricParameter_map_add]; simp [un]
end SymmetricPowerDeduction.FamiliesAndTraces
end
