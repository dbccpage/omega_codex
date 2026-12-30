import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric
open scoped Manifold InnerProductSpace Topology ComplexConjugate
open Module (finrank)

namespace TranslateSimpleZeros

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} [DiscreteTopology Λ] {c : Curve Λ} {K : Submodule ℂ W} {s : W → ℂ} [UptoSplit]

omit [DiscreteTopology Λ] [UptoSplit] in
private lemma span_card {T : Finset c.C} (ρ : c.C → W →L[ℂ] ℂ)
    (h : ∀ v, K.starProjection v = ∑ P ∈ T, ρ P v • c.vel P) :
    finrank ℂ K ≤ T.card ∧ (T.card = finrank ℂ K → LinearIndepOn ℂ c.vel (T : Set c.C)) := by
  classical
  set S := Submodule.span ℂ (c.vel '' (T : Set c.C)) with hS
  have hKS : K ≤ S := by
    intro k hk
    rw [← (Submodule.starProjection_eq_self_iff).2 hk, h k]
    exact Submodule.sum_mem _ fun P hP =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨P, hP, rfl⟩)
  have hST : finrank ℂ S ≤ T.card := by
    rw [hS, ← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  have hKle : finrank ℂ K ≤ finrank ℂ S := Submodule.finrank_mono hKS
  refine ⟨hKle.trans hST, fun hc => ?_⟩
  rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span, Set.finrank,
    ← Set.image_eq_range]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]
  rw [← hS]
  omega

omit [DiscreteTopology Λ] [UptoSplit] in
private lemma proj_eq_sum (hm : c.MinimalIn K) {T : Finset c.C} (ρ : c.C → W →L[ℂ] ℂ)
    (h : ∀ w v, ∑ P ∈ T, ρ P v * c.form w P = c.gram w v) (v : W) :
    K.starProjection v = ∑ P ∈ T, ρ P v • c.vel P := by
  refine ext_inner_left ℂ fun w => ?_
  rw [← hm w v, ← h w v, inner_sum]
  simp only [inner_smul_right, Curve.form]

omit [DiscreteTopology Λ] [UptoSplit] in
private lemma exists_smallNhdsOne (T F : Finset c.C) (hTF : ∀ P ∈ T, P ∉ F) :
    ∃ O : c.C → Set ℂ, (∀ P, O P ∈ 𝓝 (c.pt P)) ∧ (∀ P, O P ⊆ (chartAt ℂ P).target) ∧
      (∀ P, ∀ z ∈ O P, AnalyticAt ℂ (c.lf P) z) ∧ (∀ P ∈ T, ∀ z ∈ O P, c.loc P z ∉ F) ∧
      ∀ P ∈ T, ∀ Q ∈ T, ∀ z ∈ O P, ∀ z' ∈ O Q, c.loc P z = c.loc Q z' → P = Q := by
  classical
  obtain ⟨U, hU, hd⟩ := (Set.toFinite ((T ∪ F : Finset c.C) : Set c.C)).t2_separation
  refine ⟨fun P => (chartAt ℂ P).target ∩ c.loc P ⁻¹' U P ∩ {z | AnalyticAt ℂ (c.lf P) z},
    fun P => ?_, fun P => fun z hz => hz.1.1, fun P => fun z hz => hz.2, ?_, ?_⟩
  · have h1 : (chartAt ℂ P).target ∈ 𝓝 (c.pt P) :=
      (chartAt ℂ P).open_target.mem_nhds (mem_chart_target ℂ P)
    have h2 : c.loc P ⁻¹' U P ∈ 𝓝 (c.pt P) := by
      have hc : ContinuousAt (c.loc P) (c.pt P) :=
        (chartAt ℂ P).continuousAt_symm (mem_chart_target ℂ P)
      have hP : c.loc P (c.pt P) = P := (chartAt ℂ P).left_inv (mem_chart_source ℂ P)
      apply hc.preimage_mem_nhds
      rw [hP]
      exact (hU P).2.mem_nhds (hU P).1
    exact Filter.inter_mem (Filter.inter_mem h1 h2) (c.an P).eventually_analyticAt
  · intro P hP z hz hF
    have hne : P ≠ c.loc P z := fun e => hTF P hP (e ▸ hF)
    have := hd (by simp [hP]) (by simp [hF] : c.loc P z ∈ ((T ∪ F : Finset c.C) : Set c.C)) hne
    exact Set.disjoint_left.mp this hz.1.2 (hU _).1
  · intro P hP Q hQ z hz z' hz' e
    by_contra hne
    have := hd (by simp [hP] : P ∈ ((T ∪ F : Finset c.C) : Set c.C)) (by simp [hQ] : Q ∈ ((T ∪ F : Finset c.C) : Set c.C)) hne
    exact Set.disjoint_left.mp this hz.1.2 (e ▸ hz'.1.2)

open Classical in
private lemma track_count (h : Level Λ 1 s) {e : W} {Z : Multiset c.C} (hZ : c.Zeros 1 s e Z)
    (O : c.C → Set ℂ) (hO : ∀ P, O P ∈ 𝓝 (c.pt P)) :
    ∃ A : c.C → W → Multiset ℂ,
      (∀ P ∈ Z.toFinset, A P e = Multiset.replicate (Z.count P) (c.pt P)) ∧
      (∀ᶠ y in 𝓝 e, c.Zeros 1 s y (∑ P ∈ Z.toFinset, (A P y).map (c.loc P)) ∧
        ∀ P ∈ Z.toFinset, (A P y).card = Z.count P ∧ ∀ z ∈ A P y, z ∈ O P) ∧
      ∀ P ∈ Z.toFinset, ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (O P) →
        AnalyticAt ℂ (fun y => ((A P y).map g).sum) e ∧
        ∀ v, fderiv ℂ (fun y => ((A P y).map g).sum) e v = planeResidue (c.dlog 1 s e v P * deriv g) (c.pt P) := by
  obtain ⟨A, hA, hev, hder⟩ := Curve.Zeros.track h hZ (T := Z.toFinset)
    (fun P => Multiset.mem_toFinset) O hO
  have hloc : ∀ P : c.C, c.loc P (c.pt P) = P := fun P =>
    (chartAt ℂ P).left_inv (mem_chart_source ℂ P)
  have hcount : ∀ P ∈ Z.toFinset, (A P e).card = Z.count P := by
    obtain ⟨hZe, -⟩ := hev.self_of_nhds
    have hEq := Curve.Zeros.unique hZ hZe
    intro P hP
    have hsum : (∑ Q ∈ Z.toFinset, (A Q e).map (c.loc Q)) =
        ∑ Q ∈ Z.toFinset, Multiset.replicate (A Q e).card Q := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      rw [(hA Q hQ).1, Multiset.map_replicate, Multiset.card_replicate, hloc]
    rw [hEq, hsum, Multiset.count_sum']
    rw [Finset.sum_eq_single P]
    · simp
    · intro Q _ hQP
      simp [Multiset.count_replicate, hQP]
    · intro hP'; exact absurd hP hP'
  refine ⟨A, fun P hP => ?_, ?_, hder⟩
  · rw [(hA P hP).1, hcount P hP]
  · filter_upwards [hev] with y hy
    exact ⟨hy.1, fun P hP => ⟨(hy.2 P hP).1.trans (hcount P hP), (hy.2 P hP).2⟩⟩

private lemma linIndep (h : Level Λ 1 s) (hm : c.MinimalIn K) (e : W) (T : Finset c.C)
    (hZ : c.Zeros 1 s e T.val) : LinearIndepOn ℂ c.vel (T : Set c.C) := by
  obtain ⟨ρ, -, hρ⟩ := Curve.Zeros.dual h hZ
  have hsum : ∀ w v, ∑ P ∈ T, ρ P v * c.form w P = c.gram w v := fun w v => by
    rw [hρ _ (c.form_hol w) v, Curve.gram]
    simp
  have hcard : T.card = finrank ℂ K :=
    (Curve.Zeros.eq_of_subset h hm hZ (T := 0) Multiset.nodup_zero (by simp)).1
  exact (span_card ρ (proj_eq_sum hm ρ hsum)).2 hcard

private lemma isOpen_simple (h : Level Λ 1 s) (F : Finset c.C) :
    IsOpen {e | ∃ Z, c.Zeros 1 s e Z ∧ Z.Nodup ∧ ∀ P ∈ F, P ∉ Z} := by
  classical
  refine isOpen_iff_mem_nhds.2 fun e ⟨Z, hZ, hnd, hF⟩ => ?_
  obtain ⟨O, hO, hOt, -, hOF, hdisj⟩ := exists_smallNhdsOne Z.toFinset F
    fun P hP hPF => hF P hPF (Multiset.mem_toFinset.1 hP)
  obtain ⟨A, -, hev, -⟩ := track_count h hZ O hO
  filter_upwards [hev] with y ⟨hY, hA⟩
  refine ⟨_, hY, ?_, fun Q hQF hQ => ?_⟩
  · rw [Multiset.nodup_iff_count_le_one]
    intro Q
    rw [Multiset.count_sum']
    by_cases hQ : ∃ P ∈ Z.toFinset, Q ∈ (A P y).map (c.loc P)
    · obtain ⟨P0, hP0, hQ0⟩ := hQ
      rw [Finset.sum_eq_single P0]
      · calc _ ≤ ((A P0 y).map (c.loc P0)).card := Multiset.count_le_card _ _
          _ = 1 := by
            rw [Multiset.card_map, (hA P0 hP0).1,
              Multiset.count_eq_one_of_mem hnd (Multiset.mem_toFinset.1 hP0)]
      · intro P hP hne
        rw [Multiset.count_eq_zero]
        intro hQP
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hQP
        obtain ⟨z0, hz0, hzq⟩ := Multiset.mem_map.1 hQ0
        exact hne (hdisj P hP P0 hP0 z ((hA P hP).2 z hz) z0 ((hA P0 hP0).2 z0 hz0) hzq.symm)
      · intro hP; exact absurd hP0 hP
    · push Not at hQ
      rw [Finset.sum_eq_zero fun P hP => Multiset.count_eq_zero.2 (hQ P hP)]
      exact zero_le_one
  · obtain ⟨P, hP, hQP⟩ := Multiset.mem_sum.1 hQ
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hQP
    exact hOF P hP z ((hA P hP).2 z hz) hQF

omit [FiniteDimensional ℂ W] [DiscreteTopology Λ] [UptoSplit] in
open Classical in
private lemma all_eq_of_card_le {T : Finset c.C} {O : c.C → Set ℂ} {A : c.C → Multiset ℂ}
    (hOt : ∀ P, O P ⊆ (chartAt ℂ P).target)
    (hd : ∀ P ∈ T, ∀ Q ∈ T, ∀ z ∈ O P, ∀ z' ∈ O Q, c.loc P z = c.loc Q z' → P = Q)
    (hA : ∀ P ∈ T, A P ≠ 0 ∧ ∀ z ∈ A P, z ∈ O P)
    (hc : (∑ P ∈ T, (A P).map (c.loc P)).toFinset.card ≤ T.card) :
    ∀ P ∈ T, ∀ z ∈ A P, ∀ z' ∈ A P, z = z' := by
  by_contra hne
  push Not at hne
  obtain ⟨P₁, hP₁, z, hz, z', hz', hzz⟩ := hne
  set t : c.C → Finset c.C := fun P => ((A P).map (c.loc P)).toFinset with ht
  have hU : (∑ P ∈ T, (A P).map (c.loc P)).toFinset = T.biUnion t := by
    ext Q
    simp [t, Multiset.mem_sum]
  have hdis : (T : Set c.C).PairwiseDisjoint t := by
    intro P hP Q hQ hPQ
    refine Finset.disjoint_left.mpr fun R hR hR' => hPQ ?_
    simp only [t, Multiset.mem_toFinset, Multiset.mem_map] at hR hR'
    obtain ⟨u, hu, rfl⟩ := hR
    obtain ⟨u', hu', hu'e⟩ := hR'
    exact hd P hP Q hQ u ((hA P hP).2 u hu) u' ((hA Q hQ).2 u' hu') hu'e.symm
  have hone : ∀ P ∈ T, 1 ≤ (t P).card := by
    intro P hP
    obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero (hA P hP).1
    exact Finset.card_pos.mpr ⟨c.loc P u, by simp [t]; exact ⟨u, hu, rfl⟩⟩
  have htwo : 1 < (t P₁).card := by
    refine Finset.one_lt_card.mpr ⟨c.loc P₁ z, by simp [t]; exact ⟨z, hz, rfl⟩,
      c.loc P₁ z', by simp [t]; exact ⟨z', hz', rfl⟩, fun he => hzz ?_⟩
    exact (chartAt ℂ P₁).symm.injOn (by simpa using hOt P₁ ((hA P₁ hP₁).2 z hz))
      (by simpa using hOt P₁ ((hA P₁ hP₁).2 z' hz')) he
  have hlt : ∑ P ∈ T, (1 : ℕ) < ∑ P ∈ T, (t P).card :=
    Finset.sum_lt_sum hone ⟨P₁, hP₁, htwo⟩
  rw [hU, Finset.card_biUnion hdis] at hc
  simp at hlt
  omega

omit [FiniteDimensional ℂ W] [UptoSplit] in
private lemma fderiv_sum_of_replicate {A : W → Multiset ℂ} {e : W} {k : ℕ} (hk : 0 < k) {p : ℂ}
    (he : ∀ᶠ y in 𝓝 e, ∃ w, A y = Multiset.replicate k w) (h0 : A e = Multiset.replicate k p)
    (hid : DifferentiableAt ℂ (fun y => ((A y).map id).sum) e) {g : ℂ → ℂ}
    (hg : DifferentiableAt ℂ g p) (v : W) :
    fderiv ℂ (fun y => ((A y).map g).sum) e v =
      deriv g p * fderiv ℂ (fun y => ((A y).map id).sum) e v := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set S : W → ℂ := fun y => ((A y).map id).sum with hS
  have hrep : ∀ y w, A y = Multiset.replicate k w → S y / k = w := by
    intro y w hy
    simp only [hS, hy, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, id]
    field_simp
  have hev : (fun y => ((A y).map g).sum) =ᶠ[𝓝 e] fun y => (k : ℂ) * g (S y / k) := by
    filter_upwards [he] with y ⟨w, hy⟩
    rw [hrep y w hy, hy, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  have hp : S e / k = p := hrep e p h0
  have hw : HasFDerivAt (fun y => S y / k) ((k : ℂ)⁻¹ • fderiv ℂ S e) e := by
    simpa [div_eq_mul_inv, mul_comm] using hid.hasFDerivAt.mul_const ((k : ℂ)⁻¹)
  have hgd : HasDerivAt g (deriv g p) (S e / k) := by rw [hp]; exact hg.hasDerivAt
  have hc := (hgd.comp_hasFDerivAt e hw).const_mul (k : ℂ)
  rw [hev.fderiv_eq, show (fun y => (k : ℂ) * g (S y / k)) =
    fun y => (k : ℂ) * (g ∘ fun y => S y / k) y from rfl, hc.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  field_simp

omit [FiniteDimensional ℂ W] [UptoSplit] in
private lemma deriv_inner_right (u : W) {f : ℂ → W} {z : ℂ} (h : DifferentiableAt ℂ f z) :
    deriv (fun z => ⟪u, f z⟫_ℂ) z = ⟪u, deriv f z⟫_ℂ := by
  simpa [Function.comp_def] using ((innerSL ℂ u).hasFDerivAt.comp_hasDerivAt z h.hasDerivAt).deriv

private lemma planeResidue_dlog_mul_form_eq (u v e : W) (P : c.C) :
    planeResidue (c.dlog 1 s e v P * c.rd 1 0 (c.form u) P) (c.pt P) =
      planeResidue (c.dlog 1 s e v P * deriv (fun z => ⟪u, c.lf P z⟫_ℂ)) (c.pt P) := by
  apply planeResidue_congr
  apply Filter.EventuallyEq.filter_mono _ nhdsWithin_le_nhds
  filter_upwards [c.curve_chartCoeff_form u P, (c.an P).eventually_analyticAt] with z hz ha
  simp only [Pi.mul_apply, hz, deriv_inner_right u ha.differentiableAt]

open Classical in
private lemma dense_simple (h : Level Λ 1 s) (hm : c.MinimalIn K) (F : Finset c.C) :
    Dense {e | ∃ Z, c.Zeros 1 s e Z ∧ Z.Nodup ∧ ∀ P ∈ F, P ∉ Z} := by
  obtain ⟨P₀⟩ : Nonempty c.C := inferInstance
  set F' := insert P₀ F with hF'
  set G : Set W := ⋂ P ∈ (F' : Set c.C), {e | s (c.x P - e) ≠ 0} with hG
  have hGmem : ∀ e ∈ G, ∀ P ∈ F', s (c.x P - e) ≠ 0 :=
    fun e he P hP => Set.mem_iInter₂.mp he P (Finset.mem_coe.mpr hP)
  have hop : ∀ P : c.C, IsOpen {e : W | s (c.x P - e) ≠ 0} := fun P =>
    isOpen_ne_fun (h.continuous.comp (continuous_const.sub continuous_id)) continuous_const
  have hGo : IsOpen G := isOpen_biInter_finset fun P _ => hop P
  have hGd : Dense G := by
    refine dense_biInter_of_isOpen (fun P _ => hop P) (F' : Set c.C).toFinite.countable
      fun P _ => ?_
    have := h.dense.preimage (Homeomorph.subLeft (c.x P)).isOpenMap
    simpa using this
  rw [dense_iff_inter_open]
  intro U hU hUne
  have hUG : (U ∩ G).Nonempty := by
    obtain ⟨y, hy⟩ := hGd.inter_open_nonempty U hU hUne
    exact ⟨y, hy⟩
  have hzeros : ∀ e ∈ G, ∃ Z, c.Zeros 1 s e Z := fun e he =>
    (c.exists_zeros h e).mpr ⟨P₀, hGmem e he P₀ (Finset.mem_insert_self _ _)⟩
  have hcardZ : ∀ e Z, c.Zeros 1 s e Z → Z.card = finrank ℂ K := fun e Z hZ =>
    (Curve.Zeros.eq_of_subset h hm hZ (T := 0) Multiset.nodup_zero (by simp)).1
  set S : Set ℕ := {k | ∃ e ∈ U ∩ G, ∃ Z, c.Zeros 1 s e Z ∧ Z.toFinset.card = k} with hS
  have hbdd : BddAbove S := ⟨finrank ℂ K, by
    rintro k ⟨e, -, Z, hZ, rfl⟩
    exact (Multiset.toFinset_card_le Z).trans (hcardZ e Z hZ).le⟩
  have hne : S.Nonempty := by
    obtain ⟨e, he⟩ := hUG
    obtain ⟨Z, hZ⟩ := hzeros e he.2
    exact ⟨_, e, he, Z, hZ, rfl⟩
  obtain ⟨e, heUG, Z, hZ, hN⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ y ∈ U ∩ G, ∀ Y, c.Zeros 1 s y Y → Y.toFinset.card ≤ Z.toFinset.card :=
    fun y hy Y hY => hN ▸ le_csSup hbdd ⟨y, hy, Y, hY, rfl⟩
  set T := Z.toFinset with hT
  have hTF : ∀ P ∈ T, P ∉ F := by
    intro P hP hPF
    exact hGmem e heUG.2 P (Finset.mem_insert_of_mem hPF)
      ((Curve.Zeros.mem_iff h hZ P).mp (Multiset.mem_toFinset.mp hP))
  obtain ⟨O, hO, hOt, hOa, -, hOd⟩ := exists_smallNhdsOne T F hTF
  obtain ⟨A, hA0, hAev, hAd⟩ := track_count h hZ O hO
  have hcnt : ∀ P ∈ T, 0 < Z.count P :=
    fun P hP => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)
  have hrep : ∀ᶠ y in 𝓝 e, ∀ P ∈ T, ∃ w, A P y = Multiset.replicate (Z.count P) w := by
    filter_upwards [hAev, (hU.inter hGo).mem_nhds heUG] with y ⟨hY, hAy⟩ hy
    have hne0 : ∀ P ∈ T, A P y ≠ 0 := fun P hP =>
      Multiset.card_pos.mp (by rw [(hAy P hP).1]; exact hcnt P hP)
    have hall := all_eq_of_card_le hOt hOd (fun P hP => ⟨hne0 P hP, (hAy P hP).2⟩)
      (hmax y hy _ hY)
    intro P hP
    obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero (hne0 P hP)
    refine ⟨w, ?_⟩
    rw [← (hAy P hP).1]
    exact Multiset.eq_replicate_of_mem fun b hb => hall P hP b hb w hw
  set ρ : c.C → W →L[ℂ] ℂ := fun P => fderiv ℂ (fun y => ((A P y).map id).sum) e with hρ
  have hpair : ∀ u v, ∑ P ∈ T, ρ P v * c.form u P = c.gram u v := by
    intro u v
    have hrs := Curve.Zeros.res_sum h hZ (T := T) (fun P hP => Multiset.mem_toFinset.mpr hP)
      (fun P => c.form_hol u P) v
    rw [Nat.cast_one, one_mul] at hrs
    rw [Curve.gram, ← hrs]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hgA : AnalyticOnNhd ℂ (fun z => ⟪u, c.lf P z⟫_ℂ) (O P) :=
      fun z hz => ((innerSL ℂ u).analyticAt _).comp (hOa P z hz)
    have hpO := mem_of_mem_nhds (hO P)
    rw [planeResidue_dlog_mul_form_eq, ← (hAd P hP _ hgA).2 v,
      fderiv_sum_of_replicate (hcnt P hP) (hrep.mono fun y hy => hy P hP) (hA0 P hP)
        (hAd P hP id analyticOnNhd_id).1.differentiableAt (hgA _ hpO).differentiableAt v,
      deriv_inner_right u (c.an P).differentiableAt]
    simp only [hρ, Curve.form, Curve.vel]
    ring
  have hle := (span_card ρ (proj_eq_sum hm ρ hpair)).1
  have hnd : Z.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp
    (le_antisymm (Multiset.toFinset_card_le Z) (hcardZ e Z hZ ▸ hle))
  exact ⟨e, heUG.1, Z, hZ, hnd, fun P hPF hPZ => hTF P (Multiset.mem_toFinset.mpr hPZ) hPF⟩

end TranslateSimpleZeros

theorem curveSimpleLemmas_holds : CurveSimpleLemmasOf := by
  intro _
  exact ⟨fun W _ _ _ Λ _ c K s F h hm =>
    ⟨TranslateSimpleZeros.isOpen_simple h F, TranslateSimpleZeros.dense_simple h hm F,
      fun e T hZ => TranslateSimpleZeros.linIndep h hm e T hZ⟩⟩

end AbcNumberFields.Torelli
