import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.IndexDivisibility

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem m0_of (pa : IntersectionNumbers) (s1 : S1) (uu : CommutingPairUniform) (nm : FixedRankIndexFormula) (dp : ProfiniteDepthStatement) : M0 := by
  intro p hp Y s t q hs hq ht cm ps pt h2
  classical
  replace s1 := s1 p Y s t q hs hq ht cm ps pt
  replace uu := uu p Y s t q hs hq ht cm ps pt
  obtain ⟨m₀, nm⟩ := nm p Y s t q hs hq ht cm ps pt
  have oT : IsOpen ((⊤ : Subgroup Y.Q) : Set Y.Q) := isOpen_univ
  obtain rfl : m₀ = 0 := by have := nm ⊤ oT; rw [h2, Subgroup.index_top] at this; omega
  obtain ⟨I, hI⟩ := pa p Y
  obtain ⟨g, x₀, l₀, sf, B₀⟩ := exists_surface_generators_dual_basis Y oT
  have g2 : 2 ≤ g := sf.1
  have z {V} {f : Y.Q → ℤ_[p]} (h : IsZeroExtendedHom V f) : f 1 = 0 := by simpa using h.2.2 1 V.one_mem 1 V.one_mem
  obtain ⟨U, cr, le⟩ := exists_Cr_subset_of_isOpen Y (W := {(x₀ (.inl ⟨0, by omega⟩)).1}ᶜ) isOpen_compl_singleton fun e => by
    have := (B₀.1 (.inl ⟨0, by omega⟩)).2.2 (.inl ⟨0, by omega⟩)
    rw [Function.comp, ← show (1 : Y.Q) = _ from e, z (B₀.1 _).1] at this
    simp at this
  obtain ⟨h, x, l, -, B⟩ := exists_surface_generators_dual_basis Y cr.1
  have kT {k : MulAut Y.Q} : IsOpenInvariant k ⊤ := ⟨oT, by simp⟩
  have hh : 2 * g + 3 ≤ 2 * h := by
    obtain ⟨j, e⟩ := (uu U cr.1).exists
    have := e 0
    rw [mul_zero, pow_zero, B.tr continuous_id (Ke_of_Cr cr continuous_id), B₀.tr continuous_id kT, B.one, B₀.one] at this
    obtain ⟨a, ha⟩ := Y.pro ⟨U, cr.1⟩
    have i3 : 3 ≤ U.index := by
      rcases a with _ | a
      · exact (le ((Subgroup.index_eq_one.1 ha).ge (Subgroup.mem_top _)) rfl).elim
      · have := hp.1.two_le
        have := Y.odd
        exact ha ▸ le_trans (by omega) (Nat.le_self_pow a.succ_ne_zero p)
    have : (2 - (h + h) : ℤ) = U.index * (2 - (g + g)) := by
      simp only [Matrix.trace_one, Fintype.card_sum, Fintype.card_fin, map_natCast] at this
      exact_mod_cast this
    nlinarith
  obtain ⟨φ, ⟨hφ, m, m0, fφ⟩, φ0⟩ : ∃ φ ∈ PowerFixedForms p t U, φ ≠ 0 := by_contra fun n => by
    have := nm U cr.1
    rw [fx, Submodule.span_eq_bot.2 fun φ a => by_contra fun o => n ⟨φ, a, o⟩] at this
    simp at this
  obtain ⟨v₀, n0⟩ := Function.ne_iff.1 φ0
  have v0 : v₀ ∈ U := by_contra fun o => n0 (hφ.2.1 _ o)
  obtain ⟨c, dp⟩ := dp p Y.Q U (proP_surfaceGroup Y) finite_forms_zmod cr
  have on := m0_on B₀ (pt.pow m).2
  obtain ⟨δ, d0, lb⟩ := m0_lb Y.odd on
  have p0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.1.pos)
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos (pow_pos (mul_pos (pow_pos p0 c) d0) (g + g)) (norm_pos_iff.2 n0)) p1
  let O : Subgroup Y.Q := ⟨⟨⟨{y | y ∈ U ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom U l → (p : ℤ_[p]) ^ n ∣ l y}, fun a b => ⟨mul_mem a.1 b.1, fun l o => o.2.2 _ a.1 _ b.1 ▸ (a.2 l o).add (b.2 l o)⟩⟩, one_mem _, fun l o => z o ▸ dvd_zero _⟩,
    fun {y} a => ⟨inv_mem a.1, fun l o => by rw [eq_neg_of_add_eq_zero_left ((o.2.2 _ (inv_mem a.1) _ a.1).symm.trans ((congrArg l (inv_mul_cancel y)).trans (z o)))]; exact (a.2 l o).neg_right⟩⟩
  have OU : O ≤ U := fun _ a => a.1
  have co : IsOpenCharacteristicSubgroup O := ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1) (by
    filter_upwards [cr.1.mem_nhds U.one_mem, eventually_all.2 fun i => (B.1 i).1.1.continuousAt.eventually (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 hp.1.pos : (0 : ℝ) < p) (-n : ℤ)))] with y a b
    refine ⟨a, fun f o => ?_⟩
    rw [B.z o y]
    exact Finset.dvd_sum fun i _ => (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (by simpa [z (B.1 i).1] using b i))).mul_right _),
    fun k ck y a => ⟨cr.2 k ck y a.1, fun f o => a.2 _ (isForm_comp_of_isOpenInvariant o ck (Ke_of_Cr cr ck))⟩⟩
  have pO y (a : y ∈ U) : y ^ p ^ n ∈ O := ⟨pow_mem a _, fun f o => by rw [Ho_apply_pow o a]; exact ⟨_, by push_cast; rfl⟩⟩
  obtain ⟨-, u2⟩ := dp _ (pt.pow m) n O fun _ => .rfl
  obtain ⟨P, P1, P2⟩ := lb (n + c)
  have e0 : (t ^ m) ^ p ^ (n + c) = t ^ (m * p ^ (n + c)) := (pow_mul _ _ _).symm
  have N0 : m * p ^ (n + c) ≠ 0 := mul_ne_zero m0 (pow_ne_zero _ hp.1.ne_zero)
  rw [← map_pow, ← B₀.pow (continuous_coe_pow ht.1 m) kT] at P1
  have on' := m0_on B₀ ((pt.pow m).pow (p ^ (n + c))).2
  have fu := comp_pow_eq_of_comp_eq fφ (p ^ (n + c))
  rw [e0] at u2 P1 on' fu
  generalize m * p ^ (n + c) = N at u2 P1 on' fu N0
  have h1 : HasMultiplier₂ (t ^ N) 1 := by simpa using hasMultiplier_pow ht N
  have kO := Ke_of_Cr co h1.1
  have eo : EqOnHomology O (aeval (pb (t ^ N)) (((X - 1) * P).map (zC p))) 0 := by
    obtain ⟨_, x', l', -, B'⟩ := exists_surface_generators_dual_basis Y co.1
    obtain ⟨j, e⟩ := (uu O co.1).exists
    obtain ⟨S, a, b⟩ := exists_separable_annihilator_pb_pow ht.1 s1 N0 kO
    obtain ⟨S', a', b'⟩ := exists_separable_annihilator_pb_pow ht.1 s1 (mul_ne_zero N0 (pow_ne_zero j hp.1.ne_zero)) (Ke_of_Cr co (continuous_coe_pow ht.1 _))
    rw [Eo_aeval_pb_iff_aeval_matrix B' (continuous_coe_pow ht.1 _) (Ke_of_Cr co (continuous_coe_pow ht.1 _)), pow_mul, B'.pow h1.1 kO, map_pow] at b'
    refine (Eo_aeval_pb_iff_aeval_matrix B' h1.1 kO _).2 (aeval_eq_zero_of_spectrum_roots Y.odd (fun _ => m0_ev (m0_on B' u2)) (fun _ => m0_ev on') (pow_ne_zero j hp.1.ne_zero) (d := O.index) (fun i => ?_) a ((Eo_aeval_pb_iff_aeval_matrix B' h1.1 kO _).1 b) a' b' (by simp) P1)
    have := e (N * i)
    rwa [mul_left_comm, pow_mul, B'.tr (continuous_coe_pow h1.1 _) (kO.pow _), B₀.tr (continuous_coe_pow h1.1 _) kT, B'.pow h1.1 kO, B₀.pow h1.1 kT, AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply,
      map_pow, map_pow, pow_mul, pow_mul] at this
  have pn : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)
  obtain ⟨f, ⟨f1, f2, -⟩, f3⟩ := exists_isFixedAnnihilatedForm_div (S := 0) (σ := 1) ⟨hφ, fu, by simp⟩ OU kO (Ke_of_Cr co continuous_id) pn fun y a => a.2 φ hφ
  obtain ⟨J1, J2, J3, -, -⟩ := hI O co.1
  obtain ⟨K1, K2, -, K4, -⟩ := hI U cr.1
  obtain ⟨w, wO, rfl⟩ := (J1 f).1 f1
  obtain ⟨v, vU, rfl⟩ := (K1 φ).1 hφ
  have hy := (J1 _).2 ⟨_, pO v₀ v0, rfl⟩
  have hψ := isForm_aeval_pullback h1.1 kO P hy
  have ψw : aeval (pz (t ^ N)) P (I O (v₀ ^ p ^ n)) w = -(P.eval 1 * I U v v₀) := by
    have a (j : ℕ) : I O (v₀ ^ p ^ n) (((t ^ N) ^ j) w) = -I U v v₀ := by
      have := J3 _ _ (hasMultiplier_pow h1 j) (kO.pow j) w (((t ^ N) ^ j)⁻¹ (v₀ ^ p ^ n))
      rw [MulAut.apply_inv_self, one_pow, Units.val_one, one_mul, ← congrFun (comp_pow_eq_of_comp_eq f2 j), Function.comp, MulAut.apply_inv_self] at this
      rw [J2, this, neg_inj]
      exact mul_left_cancel₀ pn (by rw [← f3 _ (pO _ v0), Ho_apply_pow hφ v0, Nat.cast_pow])
    simp only [aeval_pullback_apply_eq_sum, a, eval_eq_sum_range, one_pow, mul_one, ← Finset.sum_mul, mul_neg, Finset.sum_neg_distrib]
  have ψF : aeval (pz (t ^ N)) P (I O (v₀ ^ p ^ n)) ∈ PowerFixedForms p t O := ⟨hψ, N, N0, funext fun y => zC_injective (by
    have := congrFun (eo _ (isForm_padicComplex_comp hy)) y
    rw [← zC_comp_aeval_pz, map_mul, map_sub, aeval_X, map_one] at this
    exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans this))⟩
  generalize aeval (pz (t ^ N)) P (I O (v₀ ^ p ^ n)) = ψ at hψ ψw ψF
  let ρ : Module.End ℤ_[p] (Y.Q → ℤ_[p]) := ⟨⟨Set.indicator O, fun _ _ => Set.indicator_add' ..⟩, fun r f => Set.indicator_const_smul _ r f⟩
  obtain ⟨a, a0, l', m', e'⟩ := m0_rk ρ ((nm U cr.1).trans (by simp)) ((nm O co.1).trans (by simp)) (fun f b => by
    obtain ⟨b1, r, r0, b2⟩ := mem_powerFixedForms_of_mem_span b
    obtain ⟨f', ⟨c1, c2, -⟩, c3⟩ := exists_isFixedAnnihilatedForm_div (S := 0) (σ := 1) ⟨b1, b2, by simp⟩ OU (Ke_of_Cr co (continuous_coe_pow ht.1 r)) (Ke_of_Cr co continuous_id) one_ne_zero fun _ _ => one_dvd _
    rw [show ρ f = f' from funext fun y => (em (y ∈ O)).elim (fun o => (Set.indicator_of_mem o f).trans ((c3 y o).trans (one_mul _))) fun o => (Set.indicator_of_notMem o f).trans (c1.2.1 y o).symm]
    exact Submodule.subset_span ⟨c1, r, r0, c2⟩) (fun f b o => form_eq_zero_of_eq_zero_on_open (mem_powerFixedForms_of_mem_span b).1 co.1 OU fun y q => (Set.indicator_of_mem q f).symm.trans (congrFun o y)) (Submodule.subset_span ψF)
  replace e' y (o : y ∈ O) : a * ψ y = l' y := (congrFun e' y).trans (Set.indicator_of_mem o l')
  have hl := (mem_powerFixedForms_of_mem_span m').1
  obtain ⟨w', -, rfl⟩ := (K1 _).1 hl
  have no := normal_of_Cr co
  obtain ⟨c1, -, c2⟩ := K4 O OU co.1 w wO
  have key : (p : ℤ_[p]) ^ n • I U w - (O.relIndex U : ℤ_[p]) • I U v = 0 := form_eq_zero_of_eq_zero_on_open (Ho_of_mem_span (sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span c1)) (Submodule.smul_mem _ _ (Submodule.subset_span hφ)))) co.1 OU fun y o => by
    have := O.quotient_finite_of_isOpen co.1
    have := O.finiteIndex_of_finite_quotient
    have := Fintype.ofFinite (U ⧸ O.subgroupOf U)
    have b (z : Y.Q) : z⁻¹ * y * z ∈ O := by simpa using no.conj_mem y o z⁻¹
    rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, c2 y fun z _ => b z, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype, smul_eq_mul, Finset.mul_sum,
      Finset.sum_congr rfl fun z _ => (f3 _ (b _)).symm.trans (by simpa using congrFun (form_comp_conj hφ (inv_mem z.out.2)) y), Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    exact sub_self _
  have k1 : (p : ℤ_[p]) ^ n * I U w w' = O.relIndex U * I U v w' := sub_eq_zero.1 (congrFun key w')
  have k2 := e' _ (pO v vU)
  rw [Ho_apply_pow hl vU, Nat.cast_pow] at k2
  rw [K2 w, K2 v, ← e' w wO, ψw] at k1
  have k3 : (p : ℤ_[p]) ^ n * (p ^ n * (P.eval 1 * I U v v₀)) = -(O.relIndex U * ψ (v ^ p ^ n)) := mul_left_cancel₀ a0 (by linear_combination p ^ n * k1 + O.relIndex U * k2)
  obtain ⟨r, hr⟩ := pow_card_dvd_relIndex_of_dual_basis B (O := O) (n := n) fun y a i => a.2 _ (B.1 i).1
  have k4 := congrArg norm k3
  simp only [hr, norm_neg, norm_mul, Nat.cast_mul, Nat.cast_pow, norm_pow, PadicInt.norm_p, Fintype.card_sum, Fintype.card_fin] at k4 P2
  have k5 : (p : ℝ)⁻¹ ^ n * ((p : ℝ)⁻¹ ^ n * (((p : ℝ)⁻¹ ^ (n + c) * δ) ^ (g + g) * ‖I U v v₀‖)) ≤ ((p : ℝ)⁻¹ ^ n) ^ (2 * g + 3) :=
    calc _ ≤ _ := by gcongr
      _ = _ := k4
      _ ≤ ((p : ℝ)⁻¹ ^ n) ^ (h + h) := by
        rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (PadicInt.norm_le_one _) (norm_nonneg _) (PadicInt.norm_le_one _))
      _ ≤ _ := pow_le_pow_of_le_one (by positivity) (pow_le_one₀ p0.le p1.le) (by omega)
  refine hn.not_ge (le_of_mul_le_mul_left (a := ((p : ℝ)⁻¹ ^ n) ^ (2 * g + 2)) ?_ (by positivity))
  calc _ = _ := by ring
    _ ≤ _ := k5
    _ = _ := by ring
end ProPGrothendieck.SO.C
