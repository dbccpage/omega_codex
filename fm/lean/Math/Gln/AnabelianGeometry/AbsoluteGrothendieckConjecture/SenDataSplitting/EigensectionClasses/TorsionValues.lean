import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Eigenfunctions

namespace AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.W71.Fn Filter Topology PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CharZero CC] {h : ℕ} {io : ℂ_[p] →+* CC} {β : (Fin h → ℤ_[p]) → CC}

def isGenericTrivialRadius (β : (Fin h → ℤ_[p]) → CC) (ψ : AddChar (Fin h → ℤ_[p]) CC) (r : ℝ) : Prop :=
  0 < r ∧ (∀ a, r * ‖β a‖ ≠ expConvergenceRadius p) ∧ ∀ a, r * ‖β a‖ < expConvergenceRadius p → ψ a = 1

theorem sum_char_mul_constantCoeff_eq_zero (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {ψ : AddChar (Fin h → ℤ_[p]) CC} {r : ℝ} (hr : isGenericTrivialRadius β ψ r) {ι : Type} (s : Finset ι)
    (a : ι → Fin h → ℤ_[p]) (g : ι → PowerSeries CC) (hg : ∀ i ∈ s, Conv r (g i))
    (e : ∑ i ∈ s, es (β (a i)) * g i = 0) : ∑ i ∈ s, ψ (a i) * constantCoeff (g i) = 0 := by
  classical
  obtain ⟨Ξ, -, hΞ⟩ := fn_Xi hio hβ hr.1
  choose ξ hξ using fun b => (hΞ b).exists
  have hm : ∀ i ∈ s, ξ (a i) ∈ Ξ := fun i _ => (hξ _).1
  have h1 := fn_uniq (fn_padic io hio) hβ hr.1 hr.2.1 hΞ
    (fun b => ∑ i ∈ s.filter (fun i => ξ (a i) = b), es (β (a i - ξ (a i))) * g i) ⟨by
      rw [← e, ← Finset.sum_fiberwise_of_maps_to hm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← (Finset.mem_filter.mp hi).2, ← mul_assoc, ← expSeries_add₅, ← (pointMap_padicInt_linear hβ).2.1, add_sub_cancel],
    fun b _ => fn_conv_sum hr.1.le _ _ fun i hi => fn_conv_mul hr.1.le
      (conv_es_of_extendsPadicNorm (fn_padic io hio) hr.1.le (hξ _).2) (hg i (Finset.mem_filter.mp hi).1)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_eq_zero fun b hb => ?_
  have h2 := congrArg (fun f => ψ b * constantCoeff f) (h1 b hb)
  simp only [map_sum, map_mul, eigensection_constantCoeff_es, one_mul, map_zero, mul_zero, Finset.mul_sum] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.mp hi).2, ← mul_one (ψ (ξ (a i))), ← hr.2.2 _ (hξ (a i)).2, ← AddChar.map_add_eq_mul,
    add_sub_cancel]

theorem sum_char_mul_constantCoeff_eq (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {ψ : AddChar (Fin h → ℤ_[p]) CC} {r : ℝ} (hr : isGenericTrivialRadius β ψ r) {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (a : ι → Fin h → ℤ_[p]) (g : ι → PowerSeries CC) (b : κ → Fin h → ℤ_[p]) (k : κ → PowerSeries CC)
    (hg : ∀ i ∈ s, Conv r (g i)) (hk : ∀ i ∈ t, Conv r (k i))
    (e : ∑ i ∈ s, es (β (a i)) * g i = ∑ i ∈ t, es (β (b i)) * k i) :
    ∑ i ∈ s, ψ (a i) * constantCoeff (g i) = ∑ i ∈ t, ψ (b i) * constantCoeff (k i) := by
  have := sum_char_mul_constantCoeff_eq_zero hio hβ hr (s.disjSum t) (Sum.elim a b) (Sum.elim g fun i => -k i) (by
    rintro (i | i) hi
    · exact hg i (by simpa using hi)
    · exact fn_conv_neg (hk i (by simpa using hi))) (by simp [Finset.sum_disjSum, e])
  simpa [Finset.sum_disjSum, add_neg_eq_zero] using this

theorem valAt_val_of_hol (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {ψ : AddChar (Fin h → ℤ_[p]) CC} {r : ℝ} (hr : isGenericTrivialRadius β ψ r) {f : PowerSeries CC} (hf : Hol β f) :
    ValAt β ψ f (val β ψ f) := by
  obtain ⟨S, u, e, hu⟩ := hf r hr.1
  exact Classical.epsilon_spec (p := ValAt β ψ f) ⟨_, r, fun r' h1 T g hg => sum_char_mul_constantCoeff_eq hio hβ hr S T id u id g hu
    (fun a ha => fn_conv_mono hr.1.le h1 (hg.2 a ha)) (e.symm.trans hg.1)⟩

theorem val_eq_sum_char_mul_constantCoeff (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1))
    {ψ : AddChar (Fin h → ℤ_[p]) CC} {r : ℝ} (hr : isGenericTrivialRadius β ψ r) {f : PowerSeries CC} (hf : Hol β f) {ι : Type}
    (s : Finset ι) (a : ι → Fin h → ℤ_[p]) (g : ι → PowerSeries CC) (hg : ∀ i ∈ s, Conv r (g i))
    (e : f = ∑ i ∈ s, es (β (a i)) * g i) : val β ψ f = ∑ i ∈ s, ψ (a i) * constantCoeff (g i) := by
  obtain ⟨r0, h0⟩ := valAt_val_of_hol hio hβ hr hf
  obtain ⟨S, u, hu⟩ := hf (max r0 r) (hr.1.trans_le (le_max_right _ _))
  rw [h0 _ (le_max_left _ _) S u hu]
  exact sum_char_mul_constantCoeff_eq hio hβ hr S s id u a g (fun b hb => fn_conv_mono hr.1.le (le_max_right _ _) (hu.2 b hb)) hg
    (hu.1.symm.trans e)

theorem exists_isGenericTrivialRadius [IsAlgClosed CC] (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) {ψ : AddChar (Fin h → ℤ_[p]) CC}
    (hψ : Tors β ψ) : ∃ r, isGenericTrivialRadius β ψ r := by
  obtain ⟨⟨n, hn⟩, h0⟩ := hψ
  have hop : IsOpen {a | ψ a = 1} := Metric.isOpen_iff.mpr fun a ha =>
    ⟨(p : ℝ) ^ (-(n : ℤ)), zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _, fun b hb => by
      have h1 : ∀ i, (p : ℤ_[p]) ^ n ∣ (b - a) i := fun i => Ideal.mem_span_singleton.mp
        ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp ((norm_le_pi_norm (b - a) i).trans
          (by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hb).le)))
      choose t ht using h1
      have h2 : b = a + p ^ n • t := funext fun i => by
        have := ht i
        simp only [Pi.sub_apply] at this
        rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
        linear_combination this
      show ψ b = 1
      rw [h2, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, hn, show ψ a = 1 from ha, mul_one]⟩
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ a, ψ a ≠ 1 → c ≤ ‖β a‖ := by
    rcases Set.eq_empty_or_nonempty {a | ψ a = 1}ᶜ with e | e
    · exact ⟨1, one_pos, fun a ha => absurd (show a ∈ {a | ψ a = 1}ᶜ from ha) (e ▸ Set.notMem_empty a)⟩
    · obtain ⟨a0, h1, h2⟩ := hop.isClosed_compl.isCompact.exists_isMinOn e (continuous_beta_of_eq_sum hio hβ).norm.continuousOn
      exact ⟨‖β a0‖, norm_pos_iff.mpr fun h3 => h1 (h0 a0 h3), fun a ha => h2 ha⟩
  obtain ⟨r, r1, r0, -, rω⟩ := fn_radius hio hβ (expConvergenceRadius p / c)
  refine ⟨r, r0, rω, fun a ha => not_not.mp fun h1 => ?_⟩
  have := (div_le_iff₀ c0).mp r1
  linarith [mul_le_mul_of_nonneg_left (hc a h1) r0.le]

theorem val_add_mul_C_X_es [IsAlgClosed CC] (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (ψ : AddChar (Fin h → ℤ_[p]) CC)
    (hψ : Tors β ψ) : (∃ r0 : ℝ, ∀ r, r0 ≤ r → ∀ T g, Rep β r 0 T g →
        ∑ a ∈ T, ψ a * constantCoeff (g a) = 0) ∧
      (∀ f, Hol β f → ValAt β ψ f (val β ψ f)) ∧
      (∀ f g, Hol β f → Hol β g → val β ψ (f + g) = val β ψ f + val β ψ g ∧
        val β ψ (f * g) = val β ψ f * val β ψ g) ∧
      (∀ c, val β ψ (C c) = c) ∧ val β ψ X = 0 ∧ ∀ a, val β ψ (es (β a)) = ψ a := by
  obtain ⟨r, hr⟩ := exists_isGenericTrivialRadius hio hβ hψ
  obtain ⟨l0, l1, -⟩ := pointMap_padicInt_linear hβ
  refine ⟨⟨r, fun r' h1 T g hg => sum_char_mul_constantCoeff_eq_zero hio hβ hr T id g (fun a ha => fn_conv_mono hr.1.le h1 (hg.2 a ha)) hg.1.symm⟩,
    fun f hf => valAt_val_of_hol hio hβ hr hf, fun f g hf hg => ?_, fun c => ?_, ?_, fun a => ?_⟩
  · obtain ⟨S, u, e, hu⟩ := hf r hr.1
    obtain ⟨S', v, e', hv⟩ := hg r hr.1
    rw [val_eq_sum_char_mul_constantCoeff hio hβ hr hf S id u hu e, val_eq_sum_char_mul_constantCoeff hio hβ hr hg S' id v hv e']
    constructor
    · rw [val_eq_sum_char_mul_constantCoeff hio hβ hr (fun r' h1 => (holR_add_mul_derivative l1 r' h1 f g (hf r' h1) (hg r' h1)).1) (S.disjSum S')
        (Sum.elim id id) (Sum.elim u v) (by
          rintro (a | a) ha
          · exact hu a (by simpa using ha)
          · exact hv a (by simpa using ha)) (by simp [Finset.sum_disjSum, ← e, ← e'])]
      simp [Finset.sum_disjSum]
    · rw [val_eq_sum_char_mul_constantCoeff hio hβ hr (fun r' h1 => (holR_add_mul_derivative l1 r' h1 f g (hf r' h1) (hg r' h1)).2.1) (S ×ˢ S')
        (fun q => q.1 + q.2) (fun q => u q.1 * v q.2) (fun q hq =>
          fn_conv_mul hr.1.le (hu _ (Finset.mem_product.mp hq).1) (hv _ (Finset.mem_product.mp hq).2)) (by
          rw [e, e', Finset.sum_mul_sum, ← Finset.sum_product']
          exact Finset.sum_congr rfl fun q _ => by rw [l1, expSeries_add₅]; ring),
        Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_congr rfl fun q _ => by rw [AddChar.map_add_eq_mul, map_mul]; simp only [id]; ring
  · rw [val_eq_sum_char_mul_constantCoeff hio hβ hr (hol_C₂ l0 c) {0} id (fun _ => C c) (fun _ _ => fn_conv_C c) (by simp [l0, expSeries_zero₅])]
    simp
  · rw [val_eq_sum_char_mul_constantCoeff hio hβ hr (hol_X l0) {0} id (fun _ => X) (fun _ _ => fn_conv_X) (by simp [l0, expSeries_zero₅])]
    simp
  · rw [val_eq_sum_char_mul_constantCoeff hio hβ hr (eigensection_hol_es a) {a} id (fun _ => C 1) (fun _ _ => fn_conv_C 1) (by simp)]
    simp

theorem val_one_eq_constantCoeff [IsAlgClosed CC] (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (f : PowerSeries CC) (hf : Hol β f) :
    val β 1 f = constantCoeff f := by
  obtain ⟨r, hr⟩ := exists_isGenericTrivialRadius hio hβ (ψ := 1) ⟨⟨0, by simp⟩, by simp⟩
  obtain ⟨S, u, e, hu⟩ := hf r hr.1
  rw [val_eq_sum_char_mul_constantCoeff hio hβ hr hf S id u hu e, e]
  simp [eigensection_constantCoeff_es]

omit [IsUltrametricDist CC] in
theorem eq_zero_of_sum_character_mul_eq_zero [IsAlgClosed CC] {Q : Type} [AddCommGroup Q] [Fintype Q] (c : Q → CC)
    (hc : ∀ ψ : Multiplicative Q →* CCˣ, ∑ q, (ψ (Multiplicative.ofAdd q) : CC) * c q = 0) : c = 0 := by
  classical
  have : NeZero ((Monoid.exponent (Multiplicative Q) : ℕ) : CC) :=
    ⟨Nat.cast_ne_zero.mpr (Monoid.exponent_ne_zero_of_finite)⟩
  have hcard := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative Q) CC
  have : Finite (Multiplicative Q →* CCˣ) := Nat.finite_of_card_ne_zero (hcard ▸ Nat.card_pos.ne')
  let _ := Fintype.ofFinite (Multiplicative Q →* CCˣ)
  have hli := (linearIndependent_monoidHom (Multiplicative Q) CC).comp
    (fun ψ : Multiplicative Q →* CCˣ => (Units.coeHom CC).comp ψ)
    fun a b e => MonoidHom.ext fun q => Units.ext (DFunLike.congr_fun e q)
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, hcard, Nat.card_eq_fintype_card])
  funext q0
  obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun CC).mp
    (hsp ▸ Submodule.mem_top (x := (Pi.single (Multiplicative.ofAdd q0) 1 : Multiplicative Q → CC)))
  have h1 : c q0 = ∑ q, (Pi.single (Multiplicative.ofAdd q0) 1 : Multiplicative Q → CC) (Multiplicative.ofAdd q) *
      c q := by simp [Pi.single_apply]
  rw [h1, ← ht]
  simp only [Finset.sum_apply, Finset.sum_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun ψ _ => by rw [← Finset.mul_sum]; exact mul_eq_zero_of_right _ (hc ψ)

theorem exists_eq_X_mul_of_val_eq_zero [CompleteSpace CC] [IsAlgClosed CC] (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (f : PowerSeries CC) (hf : Hol β f)
    (h0 : ∀ ψ, Tors β ψ → val β ψ f = 0) : ∃ g, Hol β g ∧ f = X * g := by
  classical
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr ((val_one_eq_constantCoeff hio hβ f hf).symm.trans (h0 1 ⟨⟨0, by simp⟩, by simp⟩))
  refine ⟨g, fun r' hr' => ?_, rfl⟩
  obtain ⟨h1, h2⟩ := fn_ind CC io h β hio hβ
  obtain ⟨r, r1, r0, rt, rω⟩ := h1 r'
  obtain ⟨Ξ, -, hΞ, h3, -, h4⟩ := h2 r r0 rt rω
  obtain ⟨u, hu⟩ := h3 _ (hf r r0)
  let T := fn_T hβ r r0.le
  have hq : ∀ a b : Fin h → ℤ_[p], (a : (Fin h → ℤ_[p]) ⧸ T) = b ↔ r * ‖β (b - a)‖ < expConvergenceRadius p := fun a b => by
    rw [QuotientAddGroup.eq, neg_add_eq_sub]
    rfl
  have hbij : Set.BijOn (fun a : Fin h → ℤ_[p] => (a : (Fin h → ℤ_[p]) ⧸ T)) Ξ Set.univ := ⟨fun _ _ => trivial, fun a ha b hb e =>
    (hΞ b).unique ⟨ha, (hq a b).mp e⟩ ⟨hb, (hq b b).mp rfl⟩, fun q _ => by
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨ξ, hξ⟩ := (hΞ a).exists
      exact ⟨ξ, hξ.1, (hq ξ a).mpr hξ.2⟩⟩
  have : Finite ((Fin h → ℤ_[p]) ⧸ T) := Set.finite_univ_iff.mp (hbij.finite_iff_finite.mp Ξ.finite_toSet)
  let _ := Fintype.ofFinite ((Fin h → ℤ_[p]) ⧸ T)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ a : Fin h → ℤ_[p], p ^ n • a ∈ T := by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have h5 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr (one_pos.trans hp)).le
      (inv_lt_one_of_one_lt₀ hp)).mul_const (∑ i, ‖β (Pi.single i 1)‖)).const_mul r
    rw [zero_mul, mul_zero] at h5
    obtain ⟨n, hn⟩ := (h5.eventually (gt_mem_nhds (AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pos (p := p)))).exists
    refine ⟨n, fun a => lt_of_le_of_lt (mul_le_mul_of_nonneg_left (fn_beta_le hio hβ _ fun i => ?_) r0.le) hn⟩
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  choose! ξ hξ1 hξ2 using fun q => hbij.surjOn (Set.mem_univ q)
  have h6 := eq_zero_of_sum_character_mul_eq_zero (fun q => constantCoeff (u (ξ q))) fun χ => by
    let ψ : AddChar (Fin h → ℤ_[p]) CC :=
      { toFun := fun a => χ (Multiplicative.ofAdd (a : (Fin h → ℤ_[p]) ⧸ T))
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun a b => by simp }
    have hψ : ∀ a ∈ T, ψ a = 1 := fun a ha => by
      show ((χ (Multiplicative.ofAdd (a : (Fin h → ℤ_[p]) ⧸ T)) : CCˣ) : CC) = 1
      rw [(QuotientAddGroup.eq_zero_iff a).mpr ha]
      simp
    have h7 := h0 ψ ⟨⟨n, fun a => by rw [← AddChar.map_nsmul_eq_pow, hψ _ (hn a)]⟩, fun a ha => hψ a (by
      show r * ‖β a‖ < _
      rw [ha, norm_zero, mul_zero]
      exact AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pos)⟩
    rw [val_eq_sum_char_mul_constantCoeff hio hβ ⟨r0, rω, hψ⟩ hf Ξ id u hu.2 hu.1] at h7
    rw [← h7]
    refine Finset.sum_bij (fun q _ => ξ q) (fun q _ => hξ1 q) (fun a _ b _ e => by rw [← hξ2 a, ← hξ2 b, e])
      (fun a ha => ⟨a, Finset.mem_univ _, hbij.injOn (hξ1 _) ha (hξ2 _)⟩) fun q _ => ?_
    exact congrArg (· * _) (by show _ = ((χ (Multiplicative.ofAdd (ξ q : (Fin h → ℤ_[p]) ⧸ T)) : CCˣ) : CC); rw [show ((ξ q : (Fin h → ℤ_[p]) ⧸ T)) = q from hξ2 q])
  obtain ⟨g', hg', e⟩ := (h4 _ u hu).mpr fun a ha => by
    have := congrFun h6 (a : (Fin h → ℤ_[p]) ⧸ T)
    rwa [hbij.injOn (hξ1 _) ha (hξ2 _)] at this
  rw [mul_left_cancel₀ X_ne_zero e]
  exact (holR_add_mul_derivative (pointMap_padicInt_linear hβ).2.1 r r0 _ _ hg' hg').2.2.2 r' hr' r1

end
end AbsoluteGrothendieck.W71.Ch
