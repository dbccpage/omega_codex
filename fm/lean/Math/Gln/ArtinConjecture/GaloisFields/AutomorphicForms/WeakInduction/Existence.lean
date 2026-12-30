import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.Adjunction
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

theorem norm_int (n : ℤ) : ‖((n : ℤ) : ℂ)‖ = |(n : ℝ)| := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]

theorem nq_datF_eq_one (hO : Orth) {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F} (hf : Sph f.φ) : nq (cuspFormDatum f) = 1 := by
  unfold nq; rw [ip_datF_eq_ite_near_of_orth hO hf hf, if_pos (show Near f f from ae_refl _)]; simp

theorem memDataClosure_of_mem_span {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    {v : Dat K} (hv : v ∈ Span k K) : MemDataClosure (Span k K) v := fun ε hε =>
  ⟨v, hv, by rw [sub_self]; unfold nq; rw [dataInner_zero_left fin_zero]; simpa using hε⟩

theorem core_main (hO : Orth) (hL : LuoRudnickSarnakExponentBound) (hTw : ArtinGalois.InducedDatumApproximation.Tw) (hR1 : ArtinGalois.EL.R1) (hCl : ArtinGalois.TemperedRankinSelbergFiniteness.Claim) (hAdj : Adj)
    (hIP : IsSemidefiniteInnerProduct) (hD : WeakTransferIffDataEq) (hCh : ArtinGalois.InducedDatumApproximation.Chars) (hCI : ArtinGalois.InducedDatumApproximation.CharInd)
    {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]
    (hTP : WeakTensorProductExists k) (hPP : ArtinGalois.InducedDatumApproximation.PP k K) (B : RamanujanSelberg.Form K) (hB : Sph B.φ) : ∃ S : RamanujanSelberg.RealIsobaricSum k, WeakInd B S := by
  obtain ⟨η, hη, hηc⟩ := hCh k K
  have hηf : ∀ i, ArtinGalois.InducedDatumApproximation.FinChar (η i) := fun i => (hη i).1
  have hη2 : ∀ i, EqAtAlmostAllPlaces (cuspFormDatum (η i) ^ 2) 1 := fun i => (hη i).2
  have hCI' : ∀ χ : RamanujanSelberg.Form K, ArtinGalois.InducedDatumApproximation.FinChar χ → Auto (ind k (cuspFormDatum χ)) := hCI k K hTP hPP
  have hbf : HasFiniteNorm (cuspFormDatum B) := finiteNorm_formDatum hO hB
  have hbb : HasExponentBound (cuspFormDatum B) := hasExponentBound_formDatum hL hB
  have hb1 : nq (cuspFormDatum B) = 1 := nq_datF_eq_one hO hB
  have hd0 : (0 : ℝ) < Module.finrank k K := Nat.cast_pos.2 Module.finrank_pos
  let T : ℕ → Dat K → Dat k := fun i x => ind k (cuspFormDatum (η i) * x)
  have hTm : ∀ i, IsBoundedDataMap (T i) (Module.finrank k K) := fun i => twisted_induction_map_properties hIP hR1 (hηf i)
  have hSf := span_fin (k := k) (K := K) hO hIP hR1
  have hSb := bdP_of_mem_span (k := k) (K := K) hL hR1
  have hQ : ∀ x ∈ Span k K, ∀ y ∈ Span k K, InnerTendsto T x y :=
    innerTendsto_of_mem_span hO hIP hR1 hTm fun χ χ' π π' hχ hχ' hπ hπ' =>
      tendsto_inner_generators hO hL hTP hTw hR1 hCl hAdj hIP hCI' hηf hηc hχ hχ' hπ hπ'
  have htw : ∀ i, ∃ g : RamanujanSelberg.Form K, Sph g.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum B * cuspFormDatum (η i)) := fun i => by
    obtain ⟨g, hg, -, hga⟩ := (hTw K).1 B (η i) hB (hηf i).2.1 (hηf i).1
    exact ⟨g, hg, hga⟩
  choose g hgs hga using htw
  have hgind : ∀ i, EqAtAlmostAllPlaces (ind k (cuspFormDatum (g i))) (T i (cuspFormDatum B)) := fun i => by
    have := ind_AE (F := k) (hga i); rw [mul_comm] at this; exact this
  have hPPg := fun i => hPP (g i) (hgs i)
  choose π n hπs hn1 hnp using fun i => (hPPg i).2.2
  choose n₀ hn₀ using fun i => (hPPg i).1.1
  have hTbb : ∀ i, HasExponentBound (T i (cuspFormDatum B)) := fun i =>
    HasExponentBound.ind (HasExponentBound.mul_bdd (by norm_num) (char_bdd' hR1 (hηf i)) hbb)
  have hgb : ∀ i, HasExponentBound (ind k (cuspFormDatum (g i))) := fun i => HasExponentBound.ind (hasExponentBound_formDatum hL (hgs i))
  have hgf : ∀ i, HasFiniteNorm (ind k (cuspFormDatum (g i))) := fun i => pair_fin (hn₀ i)
  have hTbf : ∀ i, HasFiniteNorm (T i (cuspFormDatum B)) := fun i => (hTm i).fin _ hbf
  have hπf : ∀ i, HasFiniteNorm (cuspFormDatum (π i)) := fun i => finiteNorm_formDatum hO (hπs i)
  have hπb : ∀ i, HasExponentBound (cuspFormDatum (π i)) := fun i => hasExponentBound_formDatum hL (hπs i)
  have F1 : ∀ i, ip (T i (cuspFormDatum B)) (cuspFormDatum (π i)) = n i := fun i => by
    rw [(ae_ip' (hgb i) (hTbb i) (hπb i) (hgind i) (hgf i) (hπf i)).2, datumInner_eq_of_pair (hnp i)]
  have F2 : ∀ i, ip (T i (cuspFormDatum B)) (T i (cuspFormDatum B)) = n₀ i := fun i => by
    rw [dataInner_eq_of_ae_of_ae (hgb i) (hTbb i) (hgb i) (hTbb i) (hgind i) (hgind i) (hgf i) (hgf i), datumInner_eq_of_pair (hn₀ i)]
  have hclo : MemDataClosure (Span k K) (cuspFormDatum B) := by
    refine density span_lin hSf hTm hQ hbf hb1 hd0 fun i => ⟨cuspFormDatum (π i), gen (η i) (π i), hπf i,
      (nq_datF_eq_one hO (hπs i)).le, gen_mem (hηf i) (hπs i), normSq_gen_le_finrank hO hIP hR1 (hηf i) (hπs i), ?_, fun u hu => ?_⟩
    · rw [F1 i, norm_int]
      have : (1 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn1 i
      exact this.trans (le_abs_self _)
    · exact rel hO hL hIP hR1 (hηf i) (hη2 i) (hπs i) (fin_sub hbf (hSf u hu)) (hbb.sub (hSb u hu))
  have hQbb : InnerTendsto T (cuspFormDatum B) (cuspFormDatum B) := qLim_of_clo hSf hd0.le hTm hQ hbf hbf hclo hclo
  have hnq : Tendsto (fun i => ((n₀ i : ℤ) : ℝ)) atTop (𝓝 1) := by
    have := (Complex.continuous_re.tendsto _).comp hQbb
    refine (this.congr fun i => ?_).trans (by rw [← hb1]; rfl)
    simp only [Function.comp_apply]; rw [F2 i]; simp
  obtain ⟨i₁, hi₁⟩ := eventually_atTop.1 (hnq.eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)))
  have hn₀1 : ∀ i ≥ i₁, n₀ i = 1 := fun i hi => by
    have h := hi₁ i hi
    rw [Real.dist_eq, abs_lt] at h
    have h1 : (0 : ℝ) < n₀ i := by linarith
    have h2 : (n₀ i : ℝ) < 2 := by linarith
    have h1' : 0 < n₀ i := by exact_mod_cast h1
    have h2' : n₀ i < 2 := by exact_mod_cast h2
    omega
  have hn1' : ∀ i ≥ i₁, n i = 1 := fun i hi => by
    have h := datumInner_cauchy_schwarz (hTbf i) (hπf i)
    rw [F1 i, F2 i, hn₀1 i hi, ip_datF_eq_ite_near_of_orth hO (hπs i) (hπs i), if_pos (show Near (π i) (π i) from ae_refl _),
      norm_int] at h
    simp only [Int.cast_one, norm_one, mul_one] at h
    have h3 : (n i : ℝ) ≤ 1 := by
      have := (sq_le_one_iff_abs_le_one _).1 h
      rw [abs_abs] at this
      exact (le_abs_self _).trans this
    have h4 : n i ≤ 1 := by exact_mod_cast h3
    have := hn1 i; omega
  have hcusp : ∀ i ≥ i₁, EqAtAlmostAllPlaces (T i (cuspFormDatum B)) (cuspFormDatum (π i)) := fun i hi => by
    have hO' := (hO k (π i) (π i) (hπs i) (hπs i)).2
    rw [if_pos (show Near (π i) (π i) from ae_refl _)] at hO'
    have p1 := pair_sub_left (hn₀ i) (pair_swap (hnp i))
    have p2 := pair_sub_left (hnp i) hO'
    have hY := pair_sub_left (pair_swap p1) (pair_swap p2)
    have hY0 : Pair (ind k (cuspFormDatum (g i)) - isobaricSumDatum (ofList [π i])) (ind k (cuspFormDatum (g i)) - isobaricSumDatum (ofList [π i])) 0 := by
      rw [sumDatum_ofList, listDatum_cons, listDatum_nil, add_zero]
      convert hY using 1
      rw [hn₀1 i hi, hn1' i hi]; simp
    have hA := (hPPg i).2.1 (ofList [π i]) (isSum_ofList fun f hf => by rw [List.mem_singleton.1 hf]; exact hπs i) hY0
    rw [sumDatum_ofList, listDatum_cons, listDatum_nil, add_zero] at hA
    exact ae_trans (ae_symm (hgind i)) hA
  let w : ℕ → Dat K := fun i => gen (η i) (π i)
  have hwv : ∀ i ≥ i₁, ∀ v ∈ Span k K, ip (T i (cuspFormDatum B)) (T i v) = ip (w i) v := fun i hi v hv => by
    have hvf := hSf v hv
    have hTvf := (hTm i).fin v hvf
    have hTvb : HasExponentBound (T i v) := HasExponentBound.ind (HasExponentBound.mul_bdd (by norm_num) (char_bdd' hR1 (hηf i)) (hSb v hv))
    rw [← (ae_ip' (hTbb i) (hπb i) hTvb (hcusp i hi) (hTbf i) hTvf).2, datumInner_conj_symm hTvf (hπf i),
      rel hO hL hIP hR1 (hηf i) (hη2 i) (hπs i) hvf (hSb v hv)]
    show star (ip v (gen (η i) (π i))) = ip (gen (η i) (π i)) v
    rw [datumInner_conj_symm hvf (gen_fin hO hIP hR1 (hηf i) (hπs i))]
  have hwlim : ∀ v ∈ Span k K, Tendsto (fun i => ip (w i) v) atTop (𝓝 (ip (cuspFormDatum B) v)) := fun v hv => by
    refine (qLim_of_clo hSf hd0.le hTm hQ hbf (hSf v hv) hclo (memDataClosure_of_mem_span hv)).congr' ?_
    filter_upwards [eventually_ge_atTop i₁] with i hi
    exact hwv i hi v hv
  have hweak : ∀ c : Dat K, HasFiniteNorm c → Tendsto (fun i => ip (w i) c) atTop (𝓝 (ip (cuspFormDatum B) c)) := fun c hc =>
    weak_ext span_lin hSf hd0 (fun i => gen_mem (hηf i) (hπs i))
      (fun i => normSq_gen_le_finrank hO hIP hR1 (hηf i) (hπs i)) hbf hclo hwlim hc
  have hs : ∀ i, ∃ P : List (RamanujanSelberg.Form k), AllSpherical P ∧
      (i₁ ≤ i → ∀ X, HasFiniteNorm X → HasExponentBound X → ip (dL P) X = ip (w i) (res K X)) := by
    intro i
    by_cases hi : i₁ ≤ i
    · obtain ⟨L, hLs, hLt, hLa⟩ := ind_char hR1 hCI' (hηf i)
      obtain ⟨P, hPs, hPa, -⟩ := prod_lists hTP hLs hLt (L' := [π i])
        (fun f hf => by rw [List.mem_singleton.1 hf]; exact hπs i)
      refine ⟨P, hPs, fun _ X hX hXb => ?_⟩
      have hae : EqAtAlmostAllPlaces (dL P) (ind k (cuspFormDatum (η i)) * cuspFormDatum (π i)) := by
        refine ae_trans (ae_symm hPa) ?_
        rw [listDatum_cons, listDatum_nil, add_zero]; exact ae_mul (ae_symm hLa) (ae_refl _)
      have hb2 : HasExponentBound (ind k (cuspFormDatum (η i)) * cuspFormDatum (π i)) :=
        HasExponentBound.mul_bdd (by positivity) (ind_bdd (F := k) (by norm_num) (char_bdd' hR1 (hηf i))) (hπb i)
      rw [← inner_ind_mul_eq_inner_gen_res hO hAdj hIP hR1 (hηf i) (hπs i) hX]
      exact (ae_ip' (bdP_dL hL hPs) hb2 hXb hae (finN_dL hO hPs) hX).2.symm
    · exact ⟨[], fun _ h => by simp at h, fun h => absurd h hi⟩
  choose s hss hsr using hs
  have hwsum : ∀ X, HasFiniteNorm X → HasExponentBound X → Tendsto (fun i => ip (dL (s i)) X) atTop (𝓝 (ip (ind k (cuspFormDatum B)) X)) := by
    intro X hX hXb
    rw [adj' hIP hX hbf]
    refine (hweak _ (res_fin' hIP hX)).congr' ?_
    filter_upwards [eventually_ge_atTop i₁] with i hi
    exact (hsr i hi X hX hXb).symm
  obtain ⟨P, hPs, hP0⟩ := pprime hO hL (ind_fin' hIP hbf) (HasExponentBound.ind hbb) (fun π hπ => by
      obtain ⟨m, hm⟩ := (hPP B hB).1.2 π hπ; exact ⟨m, datumInner_eq_of_pair hm⟩) hss hwsum
  obtain ⟨na, hna⟩ := (hPP B hB).1.1
  obtain ⟨α1, h1⟩ : ∃ α, Pair (dL P) (ind k (cuspFormDatum B)) α := pair_list_left hna.1 fun f hf => by
    obtain ⟨m, hm⟩ := (hPP B hB).1.2 f (hPs f hf); exact ⟨_, pair_swap hm⟩
  obtain ⟨α2, h2⟩ : ∃ α, Pair (dL P) (dL P) α := pair_list_left (finN_dL hO hPs).1 fun f hf => by
    obtain ⟨γ, hγ⟩ := pair_list_left (finiteNorm_formDatum hO (hPs f hf)).1 fun f' hf' =>
      ⟨_, (hO k f' f (hPs f' hf') (hPs f hf)).2⟩
    exact ⟨_, pair_swap hγ⟩
  have hY := pair_sub_left (pair_swap (pair_sub_left hna h1)) (pair_swap (pair_sub_left (pair_swap h1) h2))
  have hY0 : Pair (ind k (cuspFormDatum B) - isobaricSumDatum (ofList P)) (ind k (cuspFormDatum B) - isobaricSumDatum (ofList P)) 0 := by
    rw [sumDatum_ofList]
    convert hY using 1
    exact ((datumInner_eq_of_pair hY).symm.trans hP0).symm
  have hAE := (hPP B hB).2.1 (ofList P) (isSum_ofList hPs) hY0
  exact ⟨ofList P, ((hD k K).1 B (ofList P) hB (isSum_ofList hPs)).2 (ae_symm hAE)⟩

end ArtinGaloisProofs.e_core
