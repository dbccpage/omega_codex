import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductMatching.TermBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.entMatchL
open ArtinGalois.Pair ArtinGalois.Par ArtinGaloisProofs.entMatch
open LocalCorrespondence (lf WD)

theorem coreL {k K : DworkFamily.St.Fld} [NumberField k] [IsCMField k] [NumberField K] (hK : k ≤ K)
    {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hLLC : LocalCorrespondence.LLC) (hComp : ArtinGalois.LocalGlobalCompatibilityInputs.Comp)
    (hCompTw : ArtinGalois.LocalGlobalCompatibilityInputs.CompTw) (hMS : ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar)
    (Tw : ArtinGalois.FieldTowers.Tower k) (Sig : Finset (RamanujanSelberg.Pl k)) (B : RamanujanSelberg.Form K) (hB : ArtinGalois.Aut.Sph B.φ)
    (g : RamanujanSelberg.Form K) (hg : ArtinGalois.Aut.Sph g.φ) (hgn : g.n = B.n) (hgae : EqAtAlmostAllPlaces (cuspFormDatum g) (star (cuspFormDatum B)))
    (ramB : letI := ArtinGalois.alg hK; ∀ w : RamanujanSelberg.Pl K, (¬ ∃ a, RamanujanSelberg.Sat w B.φ a) → ∀ v : RamanujanSelberg.Pl k,
      w.asIdeal.under (𝓞 k) = v.asIdeal → v ∈ Sig)
    (t : Tw.Dat) (ht : ∀ w, ∀ z ∈ t w, ‖z‖ = 1) (SK : RamanujanSelberg.RealIsobaricSum K) (hU : SK.Unitary)
    (hex : letI := ArtinGalois.alg hK; ∀ (w : RamanujanSelberg.Pl K) (v : {w : RamanujanSelberg.Pl k // w ∉ Tw.S}), w.under (𝓞 k) = v.1 → v.1 ∉ Sig →
      SK.HasIsobaricSatakeParameters w ((t v).map fun a => a ^ w.asIdeal.inertiaDeg (𝓞 k))) :
    ∃ (m : ℕ) (c : Fin m → Fin SK.r) (η : Fin m → Fam K) (SKp : Finset (RamanujanSelberg.Pl K)), Function.Injective c ∧
      (∀ i, ArtinGalois.Aut.Sph (SK.f (c i)).φ ∧ ArtinGalois.AutomorphicAnalyticInputs.IsRankinSelbergFamily r (SK.f (c i)) g (η i)) ∧
      (letI := ArtinGalois.alg hK; ∀ v ∈ SKp, ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ Sig) ∧ v.under (𝓞 k) = w) ∧
      ∃ Φ, IsGeometricFrobeniusFamily Φ ∧ ∀ u : ℂ, 1 < u.re → ∃ x : Fin m → ℂ,
        (∀ i, HasProd (fun v : RamanujanSelberg.Pl K => (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹) (x i)) ∧
        ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct Tw Sig (letI := ArtinGalois.alg hK; ind k (cuspFormDatum B)) t u =
          ∏ i, (x i * ∏ v ∈ SKp, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u)) := by
  letI := ArtinGalois.alg hK
  set S' := Tw.S ∪ Sig with hS'
  have hPf : {w : RamanujanSelberg.Pl K | w.under (𝓞 k) ∈ S'}.Finite := by
    have : {w : RamanujanSelberg.Pl K | w.under (𝓞 k) ∈ S'} = ⋃ v ∈ (S' : Set (RamanujanSelberg.Pl k)), {w : RamanujanSelberg.Pl K | w.under (𝓞 k) = v} := by
      ext w; simp
    rw [this]; exact S'.finite_toSet.biUnion fun v _ => ArtinGaloisProofs.LocalParameterResInd.fib_fin v
  set P := hPf.toFinset with hP
  have hmemP : ∀ w, w ∉ P → w.under (𝓞 k) ∉ Tw.S ∧ w.under (𝓞 k) ∉ Sig := fun w hw => by
    rw [hP, Set.Finite.mem_toFinset, Set.mem_setOf_eq, hS', Finset.mem_union, not_or] at hw
    exact hw
  have hsat : ∀ w (hw : w ∉ P), ∃ b : Fin SK.r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat w (SK.f i).φ (b i)) ∧
      (t ⟨w.under (𝓞 k), (hmemP w hw).1⟩).map (fun a => a ^ w.asIdeal.inertiaDeg (𝓞 k)) = ∑ i, b i := fun w hw => by
    obtain ⟨b, hb, he⟩ := hex w ⟨w.under (𝓞 k), (hmemP w hw).1⟩ rfl (hmemP w hw).2
    refine ⟨b, hb, he.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    simp [hU i]
  have hSph : ∀ i, ArtinGalois.Aut.Sph (SK.f i).φ := fun i => by
    refine Filter.eventually_cofinite.2 (hPf.subset fun w hw => ?_)
    by_contra hw'
    obtain ⟨b, hb, -⟩ := hsat w (by simpa [hP] using hw')
    exact hw ⟨b i, hb i⟩
  choose θ hθ using fun i => fam_of hL hComp (SK.f i) (hSph i)
  obtain ⟨φB, hφB⟩ := fam_of hL hComp B hB
  obtain ⟨ηd, hηd⟩ := ArtinGaloisProofs.LocalParameterResInd.ex_dual φB
  have hgF : OfForm r g ηd := (hCompTw a ε r hL K B g φB ηd hφB hg).1 hηd hgae
  choose η hη using fun i => ArtinGaloisProofs.LocalParameterResInd.exists_tensor_family₃ (θ i) φB
  choose θs hθs1 hθs2 using fun i => hMS a ε r hL K (SK.f i) (θ i) (hSph i) (hθ i)
  obtain ⟨θB, hθB1, hθB2⟩ := hMS a ε r hL K B φB hB hφB
  choose Φ hΦ using fun v : RamanujanSelberg.Pl K => (hLLC.2.1.1 (lf v)).2.2
  have hSKp : ∀ v ∈ P, ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ Sig) ∧ v.under (𝓞 k) = w := fun v hv => by
    rw [hP, Set.Finite.mem_toFinset, Set.mem_setOf_eq, hS', Finset.mem_union] at hv
    exact ⟨_, hv, rfl⟩
  refine ⟨SK.r, id, η, P, Function.injective_id, fun i => ⟨hSph i, θ i, ηd, φB, hθ i, hgF,
    ArtinGaloisProofs.LocalParameterResInd.dual_flip hηd, hη i⟩, hSKp, Φ, hΦ, fun u hu => ?_⟩
  set z := u - 1 / 2 with hz
  have h1z : (1 : ℂ) + z = 1 / 2 + u := by rw [hz]; ring
  have hsre : (1 / 2 + u).re = 1 / 2 + u.re := by simp
  have hNPi := fun i => (hNP a ε r hL K (SK.f i) (θ i) (hθ i)).2.1
  have hNPB := (hNP a ε r hL K B φB hφB).2.1
  have hBsat : ∀ w, w ∉ P → ∃ aB, RamanujanSelberg.Sat w B.φ aB := fun w hw => by
    by_contra h
    exact (hmemP w hw).2 (ramB w h _ rfl)
  have gdi : ∀ i v, ArtinGaloisProofs.a12_ht.Gd (Φ v) (θs i) ((θ i).fin v) := fun i v => gd_fin_of_expLe (hθs2 i) v (hΦ v)
  have gdB : ∀ v, ArtinGaloisProofs.a12_ht.Gd (Φ v) θB (φB.fin v) := fun v => gd_fin_of_expLe hθB2 v (hΦ v)
  have hy : ∀ i (v : RamanujanSelberg.Pl K), ((lf v).q : ℝ) ^ ((θs i + θB) - (1 / 2 + u).re) < 1 := fun i v =>
    Real.rpow_lt_one_of_one_lt_of_neg (ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt (lf v)) (by rw [hsre]; linarith [hθs1 i])
  let T : Fin SK.r → RamanujanSelberg.Pl K × ℕ → ℂ := fun i x => if x.1 ∈ P then 0 else
    cuspFormDatum B x.1 (x.2 + 1) * cuspFormDatum (SK.f i) x.1 (x.2 + 1) /
      (((x.2 : ℂ) + 1) * ((RamanujanSelberg.q x.1 : ℝ) : ℂ) ^ (((x.2 : ℂ) + 1) * (1 + z)))
  have hloc : ∀ i v, v ∉ P → ∃ L, HasSum (fun m => T i (v, m)) L ∧
      (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹ = Complex.exp L := by
    intro i v hv
    obtain ⟨b, hb, hbt⟩ := hsat v hv
    obtain ⟨aB, haB⟩ := hBsat v hv
    obtain ⟨u1, r1⟩ := hNPi i v (b i) (hb i)
    obtain ⟨u2, r2⟩ := hNPB v aB haB
    obtain ⟨L, hs, he⟩ := local_match ((hη i).1 v) (gdi i v) (gdB v) u1 u2 (1 / 2 + u) (hy i v)
    refine ⟨L, ?_, he⟩
    convert hs using 1
    funext m
    simp only [T, if_neg hv]
    rw [r1 _ (hΦ v), r2 _ (hΦ v), cuspFormDatum, cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq (SK.f i) (hb i), ArtinGaloisProofs.WeakTransferDataEquality.sat_eq B haB, q_cpow_neg_pow_succ_div_eq,
      h1z]
    ring
  have hzre : (1 + z).re = 1 / 2 + u.re := by rw [h1z, hsre]
  have hσ : 1 < (1 + z).re - θB := by rw [hzre]; linarith
  have hTs : ∀ i, Summable (T i) := fun i => by
    refine Summable.of_norm_bounded ((summable_q_rpow_neg_mul_succ (K := K) hσ).mul_left (((SK.f i).n : ℝ) * B.n)) ?_
    rintro ⟨v, m⟩
    by_cases hv : v ∈ P
    · simp only [T, if_pos hv, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (ArtinGaloisProofs.e_adj.qpos v).le _)
    · obtain ⟨b, hb, hbt⟩ := hsat v hv
      obtain ⟨aB, haB⟩ := hBsat v hv
      obtain ⟨u2, r2⟩ := hNPB v aB haB
      simp only [T, if_neg hv]
      have h1 : ‖cuspFormDatum B v (m + 1)‖ ≤ (B.n : ℝ) * (RamanujanSelberg.q v ^ θB) ^ (m + 1) := by
        rw [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq B haB, ← haB.1]
        refine ps_bound (fun w hw => ?_) _
        rw [← r2 _ (hΦ v)] at hw
        have := roots_bound (gdB v) u2.1 w hw
        rwa [lf_q_eq_q] at this
      have h2 : ‖cuspFormDatum (SK.f i) v (m + 1)‖ ≤ ((SK.f i).n : ℝ) := by
        rw [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq (SK.f i) (hb i), ← (hb i).1]
        have := ps_bound (a := b i) (R := 1) (fun w hw => ?_) (m + 1)
        · simpa using this
        have hw' : w ∈ ∑ j, b j := Multiset.mem_of_le (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem b (Finset.mem_univ i))) hw
        rw [← hbt] at hw'
        obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.1 hw'
        rw [norm_pow, ht _ a' ha', one_pow]
      have := term_bound v m _ _ (1 + z) h1 h2 (Nat.cast_nonneg _)
      refine this.trans (le_of_eq ?_)
      ring
  have hF : ∀ x, term (cuspFormDatum B) (res K (eulerProductPowerSumDatum Tw Sig t)) z x = ∑ i, T i x := by
    rintro ⟨v, m⟩
    by_cases hv : v ∈ P
    · have hA : eulerProductPowerSumDatum Tw Sig t (v.under (𝓞 k)) (v.asIdeal.inertiaDeg (𝓞 k) * (m + 1)) = 0 := by
        have : v.under (𝓞 k) ∈ S' := by simpa [hP] using hv
        rw [hS', Finset.mem_union] at this
        unfold eulerProductPowerSumDatum
        split_ifs with h1 h2
        all_goals first | rfl | (exfalso; tauto)
      simp only [term, res, hA, star_zero, mul_zero, zero_div, T, if_pos hv, Finset.sum_const_zero]
    · obtain ⟨b, hb, hbt⟩ := hsat v hv
      have hA : star (eulerProductPowerSumDatum Tw Sig t (v.under (𝓞 k)) (v.asIdeal.inertiaDeg (𝓞 k) * (m + 1))) =
          ∑ i, cuspFormDatum (SK.f i) v (m + 1) := by
        unfold eulerProductPowerSumDatum
        rw [dif_pos (hmemP v hv).1, if_neg (hmemP v hv).2, star_star, ← ps_map_pow, hbt, ps_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq (SK.f i) (hb i)]
      simp only [term, res, T, if_neg hv]
      rw [hA, Finset.mul_sum, Finset.sum_div]
  have hne : ∀ i v, ((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u) ≠ 0 := fun i v =>
    Linv_ne_zero_of_rpow_lt_one (ArtinGaloisProofs.a12_ht.gd_add_of_isTen ((hη i).1 v) (gdi i v) (gdB v)) _ (hy i v)
  choose! Lf hLf hLe using hloc
  let L' : Fin SK.r → RamanujanSelberg.Pl K → ℂ := fun i v => if v ∈ P then 0 else Lf i v
  have hL' : ∀ i v, HasSum (fun m => T i (v, m)) (L' i v) := fun i v => by
    by_cases hv : v ∈ P
    · simp only [L', T, if_pos hv]; exact hasSum_zero
    · simp only [L', if_neg hv]; exact hLf i v hv
  have hS : ∀ i, HasSum (L' i) (∑' x, T i x) := fun i => (hTs i).hasSum.prod_fiberwise (hL' i)
  refine ⟨fun i => Complex.exp (∑' x, T i x) * ∏ v ∈ P, (((η i).fin v).WeilDeligneLFactorInv (Φ v) (1 / 2 + u))⁻¹,
    fun i => hasProd_split _ _ P (hS i) (fun v hv => by simp only [L', if_neg hv]; exact hLe i v hv)
      (fun v hv => by simp only [L', if_pos hv]), ?_⟩
  have hFs : Summable (term (cuspFormDatum B) (res K (eulerProductPowerSumDatum Tw Sig t)) z) := by
    rw [show term (cuspFormDatum B) (res K (eulerProductPowerSumDatum Tw Sig t)) z = fun x => ∑ i, T i x from funext hF]
    exact summable_sum fun i _ => hTs i
  rw [lSeries_eq_exp_tsum Tw Sig (cuspFormDatum B) t u hFs, tsum_congr hF, Summable.tsum_finsetSum (fun i _ => hTs i), Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun v _ => inv_mul_cancel₀ (hne i v)),
    Finset.prod_const_one, mul_one]

end ArtinGaloisProofs.entMatchL
