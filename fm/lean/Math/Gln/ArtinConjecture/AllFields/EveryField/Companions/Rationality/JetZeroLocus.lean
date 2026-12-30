import Gln.ArtinConjecture.AllFields.EveryField.Companions.Rationality.RationalJets
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFields.EF.Companions₂.OrderRationality
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve Model)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers Pole)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {M : Model 𝔈 K} {𝒯 : Torus K} {t : Bool}
  {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ} {𝒱 : ArtinSoluble.L.Loc.Weight N} {I : Type}

namespace JetZeroLocus
set_option maxHeartbeats 600000
open PowerSeries (rescale coeff)
open ArtinSoluble.C.Rec (CompletedUnramifiedField)
variable {Λ : Type} [CommRing Λ] [IsCNL Λ]

theorem norm_fact (n : ℕ) : ‖(p : ℂ_[p]) ^ n‖ ≤ ‖(n.factorial : ℂ_[p])‖ := by
  have e (a : ℕ) : ‖(a : ℂ_[p])‖ = ‖(a : ℚ_[p])‖ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  rw [norm_pow, e, e, ← norm_pow, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 n.factorial_ne_zero), Padic.valuation_natCast]
  exact zpow_le_zpow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos) (neg_le_neg (Nat.cast_le.2 (padicValNat_factorial_le p n)))

theorem exists_exp (d : Dir 𝒯 t) : ∃ (c : ℕ) (s : 𝒯.G →* (CompletedUnramifiedIntegers p K)⟦X⟧), ∀ g n, (coeff n (s g)).1 = (p ^ c * P.padicLogarithm (d.κ g).1) ^ n / n.factorial := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (Chars.continuous_padicLog_char p d.κ).continuousOn
  obtain ⟨c, hc⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (ArtinSoluble.C.Rec.LF.norm_p_lt p ℂ_[p])).mul_const B).eventually_le_const
    (show (0 : ℝ) * B < 1 by simp)).exists
  have lg (g) : P.padicLogarithm (d.κ g).1 ∈ CompletedUnramifiedField p K := (Subring.isClosed_topologicalClosure _).mem_of_tendsto (HasLog.of_compact p d.κ g).tendsto_padicLog <| .of_forall fun n => by
    rw [div_eq_mul_inv]
    exact (CompletedUnramifiedField p K).mul_mem ((CompletedUnramifiedField p K).sub_mem ((CompletedUnramifiedField p K).pow_mem (d.mem g).1 _) (one_mem _)) (ArtinSoluble.C.Rec.inv_mem_Wf (natCast_mem _ _))
  have mem (g) (n : ℕ) : (p ^ (c + 1) * P.padicLogarithm (d.κ g).1) ^ n / n.factorial ∈ CompletedUnramifiedIntegers p K := by
    constructor
    · rw [div_eq_mul_inv]
      exact (CompletedUnramifiedField p K).mul_mem (pow_mem (mul_mem (pow_mem (natCast_mem _ _) _) (lg g)) _) (ArtinSoluble.C.Rec.inv_mem_Wf (natCast_mem _ _))
    · change ‖(_ : ℂ_[p])‖ ≤ 1
      rw [norm_div, pow_succ', mul_assoc, mul_pow, norm_mul]
      refine div_le_one_of_le₀ ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (norm_fact n)) (norm_nonneg _)
      rw [norm_pow, norm_mul, norm_pow]
      exact pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_left (hB g trivial) (by positivity)).trans hc)
  obtain ⟨s, hs⟩ : ∃ s : 𝒯.G → (CompletedUnramifiedIntegers p K)⟦X⟧, ∀ g n, (coeff n (s g)).1 = (p ^ (c + 1) * P.padicLogarithm (d.κ g).1) ^ n / n.factorial :=
    ⟨fun g => .mk fun n => ⟨_, mem g n⟩, fun g n => by rw [PowerSeries.coeff_mk]⟩
  have e (g) : PowerSeries.map (CompletedUnramifiedIntegers p K).subtype (s g) = rescale (p ^ (c + 1) * P.padicLogarithm (d.κ g).1) (PowerSeries.exp _) :=
    PowerSeries.ext fun n => by simp [hs, div_eq_mul_inv]
  have inj := PowerSeries.map_injective (CompletedUnramifiedIntegers p K).subtype Subtype.val_injective
  refine ⟨c + 1, ⟨⟨s, inj ?_⟩, fun a b => inj ?_⟩, hs⟩
  · have := Chars.padicLog_char_apply_mul p d.κ 1 1
    rw [mul_one, left_eq_add] at this
    rw [e, this]; simp
  · change PowerSeries.map _ (s _) = PowerSeries.map _ (s _ * s _)
    rw [RingHom.map_mul, e, e, e, PowerSeries.exp_mul_exp_eq_exp_add, Chars.padicLog_char_apply_mul p, mul_add]

theorem mem_max {f : Λ⟦X⟧} : f ∈ maximalIdeal _ ↔ PowerSeries.constantCoeff f ∈ maximalIdeal Λ := PowerSeries.isUnit_iff_constantCoeff.not

theorem coeff_mem (k : ℕ) {f : Λ⟦X⟧} (h : f ∈ maximalIdeal _ ^ k) (n) : coeff n f ∈ maximalIdeal Λ ^ (k - n) := by
  induction k generalizing f n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [PowerSeries.coeff_mul]
    refine sum_mem fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases z : x.2 = 0
    · refine Ideal.pow_le_pow_right (show _ ≤ k - x.1 + 1 by omega) ?_
      rw [pow_succ, z, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact Ideal.mul_mem_mul (ih ha _) (mem_max.1 hb)
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (ih ha _))

theorem exists_tay [PComplete p Λ] [Algebra (Z2 p) Λ] (j : CompletedUnramifiedIntegers p K →+* Λ) (d : Dir 𝒯 t) {η : 𝒯.G →* Λˣ} (sm : ∀ g, (η g).1 - 1 ∈ maximalIdeal Λ) :
    ∃ (c : ℕ) (E : Iwasawa Λ 𝒯.G →+* Λ⟦X⟧), ∀ (C : CompleteFieldOverPadicComplex p) (A : FiniteBanachAlgebra C) (ι : Λ →+* A) (γ : Path 𝒯 t C m), IsCoefficientCompatiblePoint j ι → γ.toDir = d → (∀ g, ι (η g) = algebraMap C A (γ.χ g)) →
      ∀ z n, ι (coeff n (E z)) = ((p : A) ^ c) ^ n * coeff n (γ.jet (ev ι z)) := by
  obtain ⟨c, s, hs⟩ := exists_exp d
  have s0 (g) : PowerSeries.constantCoeff (s g) = 1 := Subtype.ext (by simpa using hs g 0)
  have one (g) : PowerSeries.C (η g).1 * PowerSeries.map j (s g) - 1 ∈ maximalIdeal _ := mem_max.2 <| by
    have : PowerSeries.constantCoeff (PowerSeries.map j (s g)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, s0, j.map_one]
    simpa only [map_sub, map_mul, this, map_one, mul_one, PowerSeries.constantCoeff_C] using sm g
  obtain ⟨E, Ea, Eg⟩ : ∃ E : Iwasawa Λ 𝒯.G →+* Λ⟦X⟧, (∀ a, E (algebraMap Λ _ a) = .C a) ∧ ∀ g, E (Iwasawa.of Λ g) = PowerSeries.C (η g).1 * PowerSeries.map j (s g) :=
    ⟨Iwasawa.eval PowerSeries.C (maximalIdeal _) (PowerSeries.C.toMonoidHom.comp ((Units.coeHom Λ).comp η) * (PowerSeries.map j).toMonoidHom.comp s).toHomUnits
      (.of_sub_one_mem (p := p) (mem_max.2 (by rw [map_natCast]; exact PComplete.mem_maximalIdeal p Λ)) one),
      fun _ => Iwasawa.eval_algebraMap .., fun _ => Iwasawa.eval_of ..⟩
  have loc : Iwasawa.adicIdeal 𝒯.G (maximalIdeal Λ) ≤ (maximalIdeal _).comap E :=
    sup_le (Ideal.map_le_iff_le_comap.2 fun a h => mem_max.2 (by rw [Ea, PowerSeries.constantCoeff_C]; exact h))
      (Iwasawa.augIdeal_le.2 fun g _ => by rw [Ideal.mem_comap, E.map_sub, Eg, E.map_one]; exact one g)
  refine ⟨c, E, fun C A ι γ pt dir ctr z n => ?_⟩
  subst dir
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨T, hT⟩ : ∃ T : Iwasawa Λ 𝒯.G →+* A⟦X⟧, ∀ z, T z = γ.jet (ev ι z) := ⟨γ.tay pt.point, fun _ => rfl⟩
  let L := ((PowerSeries.map ι).comp E).eqLocus ((rescale ((p : A) ^ c)).comp T)
  have hL (z) : z ∈ L ↔ ∀ n, ι (coeff n (E z)) = ((p : A) ^ c) ^ n * coeff n (T z) := by simp [L, PowerSeries.ext_iff]
  have La (a) : algebraMap Λ _ a ∈ L := (hL _).2 fun n => by
    rw [Ea, hT, funext (ev_algebraMap (p := p) (C := C) (G := 𝒯.G) ι a), γ.jet_const]
    cases n <;> simp
  have Lg (g) : Iwasawa.of Λ g ∈ L := (hL _).2 fun n => by
    have : γ.jet (ev ι (Iwasawa.of Λ g)) = PowerSeries.map (algebraMap C A) (γ.jet fun χ => (χ g : C)) :=
      γ.jet_eq <| (γ.hasSum_jet (An.HolOn.of_hol (Chars.Hol.apply g))).mono fun x h => by
        simpa [ev_of (p := p), Function.comp_def, Algebra.smul_def] using h.map (algebraMap C A) (continuous_algebraMap _ _)
    rw [Eg, hT, this, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_map, γ.jet_char, map_mul, ctr, pt.wi, hs,
      IsScalarTower.algebraMap_apply ℂ_[p] C A, map_div₀]
    simp only [div_eq_mul_inv, RingHom.map_mul, RingHom.map_pow, map_natCast]
    ring
  have ap (k : ℕ) : ∃ y ∈ L, z - y ∈ Iwasawa.adicIdeal 𝒯.G (maximalIdeal Λ) ^ (k + n) := by
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar 𝒯.G _ (PComplete.mem_maximalIdeal p Λ) (k + n)
    obtain ⟨y, hy, k⟩ := Iwasawa.exists_proj_eq U L La Lg (Iwasawa.proj U z)
    exact ⟨y, hy, Iwasawa.augIdeal_le.2 hU ((Iwasawa.ker_proj (p := p) U).le (by simp [k]))⟩
  choose y yL hy using ap
  obtain ⟨U, -, aff, D, hD⟩ := γ.jet_le (A := A)
  obtain ⟨r, -, r1, sub⟩ := aff.subset_ball (p := p)
  obtain ⟨B, ρ, ρ0, ρ1, hB⟩ := pt.point.exists_forall
  have pos := le_max_of_le_left (c := r) ρ0
  replace hB := hB _ (le_max_left ρ r)
  have lim : Tendsto (fun k : ℕ => B * max ρ r ^ k) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pos (max_lt ρ1 r1)).const_mul B
  have l1 : Tendsto (fun k => ι (coeff n (E (z - y k)))) atTop (𝓝 0) := squeeze_zero_norm (fun k => hB k _ (by
    simpa only [Nat.add_sub_cancel] using coeff_mem _ (Ideal.mem_comap.1 (Ideal.le_comap_pow E _ (Ideal.pow_right_mono loc _ (hy k)))) n)) lim
  have l2 : Tendsto (fun k => coeff n (T (z - y k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => B * max ρ r ^ k * D ^ n) (fun k => ?_) (by simpa using lim.mul_const (D ^ n))
    rw [hT]
    exact hD _ _ (pt.point.hol_ev (p := p) _ U aff) (fun χ h => norm_ev_of_mem (p := p) pos hB (s := .univ) (fun g o => (sub h g o).trans (le_max_right ..)) k _
      (Ideal.pow_le_pow_right (Nat.le_add_right ..) (hy k))) n
  have := tendsto_const_nhds_iff.1 <| (l1.sub (l2.const_mul (((p : A) ^ c) ^ n))).congr (f₂ := fun _ => ι (coeff n (E z)) - ((p : A) ^ c) ^ n * coeff n (T z))
    fun k => by simp only [map_sub, (hL _).1 (yL k)]; ring
  rw [← hT]
  linear_combination this

theorem exists_sum [PComplete p Λ] (j : CompletedUnramifiedIntegers p K →+* Λ) {r : I → CompletedUnramifiedIntegers p K} (h : Tendsto (fun α => (r α : ℂ_[p])) cofinite (𝓝 0)) (u : I → Λ) :
    ∃ s, ∀ (A : Type) [NormedCommRing A] (ι : Λ →+* A), IsPoint ι → HasSum (fun α => ι (j (r α) * u α)) (ι s) := by
  let _ : WithIdeal Λ := ⟨maximalIdeal Λ⟩
  have ad : IsAdic (maximalIdeal Λ) := rfl
  have : CompleteSpace Λ := (ad.isAdicComplete_iff.1 inferInstance).1
  obtain ⟨s, hs⟩ : Summable fun α => j (r α) * u α := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| ad.hasBasis_nhds_zero.tendsto_right_iff.2 fun n _ => by
    have ne : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 h).eventually_le_const (norm_pos_iff.2 ne)] with α le
    obtain ⟨a, e⟩ : (p : CompletedUnramifiedIntegers p K) ^ n ∣ r α := ⟨⟨_, ArtinSoluble.C.Rec.IsRingOfIntegersOfClosed.div _ (r α).2 _ (pow_mem (natCast_mem _ p) n) le⟩, Subtype.ext (mul_div_cancel₀ _ ne).symm⟩
    rw [e, map_mul, map_pow, map_natCast, mul_assoc]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p Λ) n)
  refine ⟨s, fun A _ ι ⟨B, ρ, a, b, hB⟩ => hs.map ι (continuous_of_continuousAt_zero ι ?_)⟩
  refine (ad.hasBasis_nhds_zero.tendsto_iff Metric.nhds_basis_ball).2 fun ε e => ?_
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul B).eventually_lt_const (show B * 0 < ε by simpa)).exists
  exact ⟨k, trivial, fun x hx => by simpa using (hB k x hx).trans_lt hk⟩

theorem hasSum_coeff {A : FiniteBanachAlgebra C} (γ : Path 𝒯 t C m) (F : I → 𝒯.hol t C m A)
    (h : ∀ U ⊆ 𝒯.hyp t C m, Chars.Affinoid U → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ χ ∈ U, ‖(F i).1 χ‖ ≤ ε) (n) :
    HasSum (fun i => coeff n (γ.jetHom A (F i))) (coeff n (γ.jet fun χ => ∑' i, (F i).1 χ)) := by
  let S : 𝒯.hol t C m A := ⟨fun χ => ∑' i, (F i).1 χ, fun U a b => (UnifLim.tsum (fun i => ((F i).2 U a b).unif) (h U a b)).approx⟩
  obtain ⟨U, sub, aff, D, hD⟩ := γ.jet_le (A := A)
  refine Metric.tendsto_atTop.2 fun ε e => ?_
  obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt e (D ^ n)
  refine ⟨(eventually_cofinite.1 (h U sub aff δ pos)).toFinset, fun s hs => lt_of_le_of_lt ?_ lt⟩
  change dist _ (coeff n (γ.jetHom A S)) ≤ _
  rw [dist_eq_norm', ← map_sum, ← map_sum, ← map_sub, ← map_sub, mul_comm]
  refine hD _ δ ((S - ∑ i ∈ s, F i).2 U sub aff) (fun χ o => ?_) n
  have sm : Summable fun i => (F i).1 χ := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (h U sub aff ε e).mono fun i k => by simpa using k χ o
  have : (S - ∑ i ∈ s, F i).1 χ = ∑' i, (F i).1 χ - ∑ i ∈ s, (F i).1 χ := by simp [S]
  rw [this, ← sm.sum_add_tsum_compl (s := s), add_sub_cancel_left]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg pos.le fun i => by_contra fun k => i.2 (hs ((Set.Finite.mem_toFinset _).2 fun l => k (l χ o)))

open scoped PowerSeries.WithPiTopology in
theorem hasSum_rows [PComplete p Λ] [Fintype I] {f : I → GL (Fin N) K → Z2 p} (h : ∀ b, IsRow M t m 𝒱 (f b)) (z : I → Pole p (M.Idx N) → Iwasawa Λ 𝒯.G) {A : FiniteBanachAlgebra C} {ι : Λ →+* A}
    (pt : IsPoint ι) (γ : Path 𝒯 t C m) (Ω : C⟦X⟧) (n) :
    HasSum (fun α => ∑ b, coeff n (PowerSeries.map (algebraMap C A) (Ω * γ.jet (vec M t (f b) α)) * γ.jet (ev ι (z b α))))
      (coeff n (PowerSeries.map (algebraMap C A) Ω * γ.jet fun χ => ∑' α, ∑ b, vec M t (f b) α χ • ev ι (z b α) χ)) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  let v (b α) : 𝒯.hol t C m A := ⟨fun χ => vec M t (f b) α χ • (1 : A), fun U s a => ((h b).hol α U s a).smul a (.const _)⟩
  let w (b α) : 𝒯.hol t C m A := ⟨ev ι (z b α), Torus.holOn_ev pt _⟩
  have jv (b α) : γ.jetHom A (v b α) = PowerSeries.map (algebraMap C A) (γ.jet (vec M t (f b) α)) :=
    γ.jet_eq <| (γ.hasSum_jet ((h b).hol α)).mono fun x h => by
      simpa [v, Function.comp_def, Algebra.smul_def] using h.map (algebraMap C A) (continuous_algebraMap _ _)
  have jw (b α) : γ.jetHom A (w b α) = γ.jet (ev ι (z b α)) := rfl
  have val (α χ) : (∑ b, v b α * w b α).1 χ = ∑ b, vec M t (f b) α χ • ev ι (z b α) χ := by simp [v, w]
  have := hasSum_coeff γ (fun α => ∑ b, v b α * w b α) fun U s a ε e => by
    obtain ⟨B, hB⟩ := pt.bdd
    choose β lim le using fun b => (h b).null s a
    filter_upwards [eventually_all.2 fun b => ((lim b).mul_const B).eventually_le_const (show 0 * B < ε by simpa)] with α k χ o
    rw [val]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg e.le fun b _ => (norm_smul_le _ _).trans (le_trans ?_ (k b))
    exact mul_le_mul (le b χ o α) (norm_ev_le (p := p) hB _ _) (norm_nonneg _) ((norm_nonneg _).trans (le b χ o α))
  have := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff A).1
    (((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff A).2 this).mul_left (PowerSeries.map (algebraMap C A) Ω)) n
  simpa only [val, map_sum, map_mul, jv, jw, Finset.mul_sum, mul_assoc] using this
end JetZeroLocus

theorem exists_ideal {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] [Fintype I] {f : I → GL (Fin N) K → Z2 p} (h : ∀ b, IsRow M t m 𝒱 (f b))
    (z : I → Pole p (M.Idx N) → Iwasawa Λ 𝒯.G) {j : CompletedUnramifiedIntegers p K →+* Λ} (d : Dir 𝒯 t) {η : 𝒯.G →* Λˣ} (cen : IsCentre (m := m) (j := j) η) (k : ℕ) :
    ∃ J : Ideal Λ, ∀ (C : CompleteFieldOverPadicComplex p) (A : FiniteBanachAlgebra C) (ι : Λ →+* A) (γ : Path 𝒯 t C m), IsCoefficientCompatiblePoint j ι → γ.toDir = d → (∀ g, ι (η g) = algebraMap C A (γ.χ g)) →
      (PowerSeries.X ^ (k + 1) ∣ γ.jet (fun χ => ∑' α, ∑ b, vec M t (f b) α χ • ev ι (z b α) χ) ↔ J ≤ RingHom.ker ι) := by
  obtain ⟨Ω, un, H⟩ := jet_rat h d
  choose e r lim hr using H
  obtain ⟨c, E, hE⟩ := JetZeroLocus.exists_tay (m := m) j d cen.small
  choose s hs using fun b (x : ℕ × ℕ) => JetZeroLocus.exists_sum j (lim x.1 b) fun α => PowerSeries.coeff x.2 (E (z b α))
  let S (n : ℕ) := (Finset.range (n + 1)).sup e
  let l (n : ℕ) : Λ := ∑ b, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (p : Λ) ^ (S n - e x.1 + c * x.1) * s b x
  refine ⟨.span (l '' .Iio (k + 1)), fun C A ι γ pt dir ctr => ?_⟩
  rw [← ((un.map (PowerSeries.map (algebraMap ℂ_[p] C))).map (PowerSeries.map (algebraMap C A))).dvd_mul_left, PowerSeries.X_pow_dvd_iff, Ideal.span_le, Set.image_subset_iff]
  refine forall₂_congr fun n _ => ?_
  have up : IsUnit (p : A) := by simpa only [map_natCast] using (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ_[p]) ≠ 0).isUnit.map (algebraMap ℂ_[p] A)
  change _ ↔ ι (l n) = 0
  rw [← (up.pow (S n + c * n)).mul_right_eq_zero]
  refine Eq.congr_left (((JetZeroLocus.hasSum_rows h z pt.point γ _ n).mul_left _).unique ?_)
  simp only [l, map_sum ι, ι.map_mul, ι.map_pow, map_natCast]
  refine (hasSum_sum fun b _ => hasSum_sum fun x _ => (hs b x A ι pt.point).mul_left _).congr_fun fun α => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [PowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x o => ?_
  obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 o
  obtain ⟨a, ha⟩ : ∃ a, S (x.1 + x.2) = e x.1 + a := Nat.exists_eq_add_of_le (Finset.le_sup (Finset.mem_range.2 (by omega)))
  rw [ι.map_mul, hE C A ι γ pt dir ctr, pt.wi, IsScalarTower.algebraMap_apply ℂ_[p] C A, ← hr _ C γ dir, PowerSeries.coeff_map, (algebraMap C A).map_mul,
    (algebraMap C A).map_pow, map_natCast, ha, Nat.add_sub_cancel_left]
  ring

end ArtinAllFields.EF.Companions₂.OrderRationality
