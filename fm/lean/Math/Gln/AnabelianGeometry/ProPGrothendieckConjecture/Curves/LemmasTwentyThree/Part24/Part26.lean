import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter Topology
open ProPGrothendieck.CurveTowers.A.H hiding IsUnramifiedOrdinaryGenusOne TowerRootsFormsAndMaps ForAllCurvesWithFunction ForAllCurvesWithPlaces
open scoped Pointwise
theorem xi_of (p1 : P1) (p2 : P2) (x1 : X1) (x2 : X2) (x3 : X3) (x5 : X5) (x6 : X6) (x8 : X8) : CuspidalLeadsInCharP := by
  classical
  intro p X _ hp ok r S o2 gv g ω cg f o
  have := Fact.mk hp
  have h := xK_of_P1_P2_X1 p1 p2 x1 hp ok
  have w := (gv.1 0).1
  have fr := ok.2.2.2.2.2.2.2.1
  obtain ⟨l, lc, γ, lγ⟩ : ∃ l : X.F →* Multiplicative (ZMod p), IsLocallyConstant l ∧ ∃ γ, l γ ≠ 1 := by
    obtain ⟨n, n2, e, -⟩ := ok.2.2.2.2.2.2.2.2 ⊤
    have := Nat.finite_of_card_ne_zero (e.trans_ne (pow_ne_zero _ hp.ne_zero))
    obtain ⟨⟨l, lc⟩, q⟩ := @exists_ne _ (Finite.one_lt_card_iff_nontrivial.1 ((one_lt_pow₀ hp.one_lt (by omega)).trans_eq e.symm)) ⟨1, .const 1⟩
    exact ⟨l.comp ((MonoidHom.id _).codRestrict _ fun _ => trivial), lc.comp_continuous (continuous_id.subtype_mk _), by_contra fun z => q (Subtype.ext (MonoidHom.ext fun a => not_not.1 fun t => z ⟨a, t⟩))⟩
  have l2 : l (γ * γ) ≠ 1 := fun e => lγ (by
    rw [map_mul, ← sq, ← orderOf_dvd_iff_pow_eq_one] at e
    exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes ((Nat.coprime_primes Nat.prime_two hp).2 o2.symm) e (by simpa using orderOf_dvd_card (x := l γ))))
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero fun z : g = 0 => lγ (DFunLike.congr_fun (congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 (by simpa [z] using cg)).1.elim (⟨l, lc⟩ : {l : X.F →* _ // IsLocallyConstant l}) ⟨1, .const 1⟩)) γ)
  let V : OpenNormalSubgroup X.F := ⟨⟨l.ker, lc.isOpen_fiber 1⟩, inferInstance⟩
  have od : ∀ s, X.IsParameterAtPlace (S 0) s → HasOrderAt₂ X (S 0) (ω / X.d s) (2 * g : ℕ) := fun s u => by convert (x1 p X ⊤ hp ok).2.2 _ _ s ω cg u f o using 1; push_cast; ring
  obtain ⟨U, M, F, c, c0, M0, D⟩ := charPLeads_dat h o2 x1 x5 x6 gv V ⟨γ, lγ⟩ f o od
  replace od : ∀ s, X.IsParameterAtPlace (S 0) s → HasOrderAt₂ X (S 0) (c • ω / X.d s) (2 * g : ℕ) := fun s u t v => by rw [smul_div_assoc, Algebra.smul_def, map_mul, valuation_eq_one_of_mem_of_inv_mem₇ ((map_ne_zero _).2 c0) (algebraMap_mem_of_place w c) (map_inv₀ (algebraMap X.k X.E) c ▸ algebraMap_mem_of_place w _), one_mul, od s u t v]
  generalize c • ω = ω at D od
  have g0 : HasTwoPoleForms X ![S 0] := ⟨Fin.forall_fin_one.2 ⟨w, fun _ _ _ _ => Subsingleton.elim _ _⟩, fun U => Fin.forall_fin_one.2 (Fin.forall_fin_one.2 (gv.2 U 0 0))⟩
  have nt : ∀ T : OpenSubgroup X.F, T.toSubgroup ≤ l.ker → T ≠ ⊤ := fun T q e => lγ (q (e.ge trivial : γ ∈ T))
  have fi := (x2 p X U.toOpenSubgroup hp ok r S o2 gv).1
  obtain ⟨y, M', nM, eM⟩ := Nat.exists_eq_pow_mul_and_not_dvd M0 p hp.ne_one
  obtain ⟨μ, a1, a2⟩ := exists_logForm_pair_not_isRegularFormAt h gv U (γ := 1) (δ := γ) (i := 0) (j := 0) fun _ q => lγ (show γ ∈ V.toOpenSubgroup by simpa using D.le q)
  obtain ⟨ν, b1, b2⟩ := exists_logForm_pair_not_isRegularFormAt h gv U (γ := 1) (δ := γ⁻¹) (i := 0) (j := 0) fun _ q => lγ (show γ ∈ V.toOpenSubgroup by simpa using D.le q)
  have a3 := mem_logForms_of_single_place_of_le (mem_Lf_top_of_le (S' := ![S 0]) a1 le_rfl (Fin.forall_fin_two.2 ⟨⟨0, _, rfl⟩, 0, _, rfl⟩)) le_rfl
  have b3 := mem_logForms_of_single_place_of_le (mem_Lf_top_of_le (S' := ![S 0]) b1 le_rfl (Fin.forall_fin_two.2 ⟨⟨0, _, rfl⟩, 0, _, rfl⟩)) le_rfl
  rw [one_smul] at a2 b2
  refine ⟨U, fun e ne => ?_⟩
  have cp := (hp.coprime_iff_not_dvd.2 (hp.not_dvd_mul ne nM))
  have t0 := Nat.totient_pos.2 (Nat.pos_of_ne_zero fun z : e * M' = 0 => hp.not_dvd_mul ne nM (by simp [z]))
  refine frequently_atTop.2 fun n => ⟨(e * M').totient * (n + 1), (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ t0), ?_⟩
  have md := (Nat.ModEq.pow_totient cp).pow (n + 1)
  have x0 := mul_ne_zero t0.ne' n.succ_ne_zero
  rw [← pow_mul, one_pow] at md
  generalize (e * M').totient * (n + 1) = x at md x0
  refine ⟨md.of_mul_right _, fun k k0 => ?_⟩
  have q1 := one_lt_pow₀ hp.one_lt x0
  obtain ⟨d, ed⟩ := (Nat.modEq_iff_dvd' q1.le).1 (md.of_mul_left _).symm
  have he : M * d = (p ^ x - 1) * p ^ y := by rw [ed, eM]; ring
  have A := fun W W' σ z₀ => D.all (W := W) (W' := W') (σ := σ) (z₀ := z₀) x0 ((hp.two_le.lt_of_ne' o2).trans_le (Nat.le_self_pow k0 p)) he (x3 p X V.toOpenSubgroup hp ok 0 _ o2 g0 (nt _ le_rfl)).2.1
  have R : ∀ {W W' σ z₀} (w : IsPlaceTrivialOnConstants X.k W) (w' : IsPlaceTrivialOnConstants X.k W'), (∀ z ∈ PowersOfMeans X U.toSubgroup S 0 x, z / z₀ ∈ W) → (∀ z ∈ PowersOfMeans X U.toSubgroup S 0 x, ∀ a, X.HasValueAtPlace₈ W (z / z₀) a → X.HasValueAtPlace₈ W' (z / z₀) (σ a)) → ∀ z ∈ PowersOfMeans X U.toSubgroup S 0 x, z / z₀ ∈ valueAgreementSubring w w' σ :=
    fun w w' a b z q => (h.ev _ w _ (a z q)).imp fun c t => ⟨t, b z q c t⟩
  have ag : ∀ j a, (∀ W W' σ (w : IsPlaceTrivialOnConstants X.k W) (w' : IsPlaceTrivialOnConstants X.k W'), ∀ z₀ ∈ PowersOfMeans X U.toSubgroup S 0 x, z₀ ≠ 0 → (∀ z ∈ PowersOfMeans X U.toSubgroup S 0 x, z / z₀ ∈ valueAgreementSubring w w' σ) → a / z₀ ^ p ^ j ∈ valueAgreementSubring w w' σ) → IsGluedSection X (PowersOfMeans X U.toSubgroup S 0 x) j a :=
    fun j a H W w z q n t => ⟨(mem_and_mem_of_mem_valueAgreement (H W W (.refl _) w w z q n (R w w t fun _ _ _ => id))).1, fun W' σ w' b _ => hasValueAt_map_of_mem_valueAgreement (H W W' σ w w' z q n (R w w' t b))⟩
  have fG : (PowersOfMeans X U.toSubgroup S 0 x).Finite := (((fi.prod fi).prod (Set.finite_le_nat x)).image fun t => (t.1.1 ^ (p ^ t.2 - 1) * t.1.2) ^ p ^ (x - t.2)).subset (by
    rintro _ ⟨m, q, m', q', b, t, rfl⟩; exact ⟨((m, m'), b), ⟨⟨q, (mem_logForms_of_single_place_of_le q' le_rfl).2⟩, t⟩, rfl⟩)
  have fh : X.IsFixedBySubgroup₆ ⊤ (ω ^ p ^ (x + y) / (∏ j, F j) ^ d) := (levelSubfield X ⊤).div_mem (pow_mem D.o1 _) (pow_mem (prod_mem fun j _ => (D.f1 j).1.1) _)
  have B := fun (G' : Set X.E) k fG' a (b : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ z ∈ PowersOfMeans X U.toSubgroup S 0 x, z ≠ 0 → (∀ t ∈ PowersOfMeans X U.toSubgroup S 0 x, t / z ∈ W) → W.valuation (ω ^ p ^ (x + y) / (∏ j, F j) ^ d / z ^ p ^ y) = 1 → ∃ t ∈ G', W.valuation (t / z ^ p ^ k) = 1) => x8 p X U.toOpenSubgroup hp ok inferInstance _ G' _ y k fG fG' (by
    rintro _ ⟨m, q, m', q', b, t, rfl⟩
    exact ⟨(levelSubfield X _).pow_mem (mul_mem (pow_mem (h.fl q) _) (h.fl q')) _, fun δ => ⟨_, h.ls q δ, _, h.ls q' δ, b, t, by simp only [smul_pow', smul_mul']⟩⟩) (by
    obtain ⟨s, u⟩ := h.pa _ w
    obtain ⟨m, q, n⟩ := h.nz u
    exact ⟨_, pow_mul_mem_Ga a3.2 a3.1, _, pow_mul_mem_Ga a3.2 (mem_logForms_of_mem_forms_top q), fun z => a2 (h.rm (q.2 _) (fun z => by simp [z] at n) (mul_div_mul_left μ m (pow_ne_zero (p ^ x - 1) (ne_zero_of_not_isRegularFormAt a2)) ▸ w.2 _ z))⟩) fh
    (ag _ _ fun W W' σ w w' z q n H => (A W W' σ z w w' q n H).1) a fun W w z q n t v => ⟨b W w z q n t v, fun δ H => by
      have w' := place_smul_group_element δ⁻¹ w
      have E : ∀ a ∈ PowersOfMeans X U.toSubgroup S 0 x, ∀ c : X.k, hasValueAt₂ W (a / z) c → hasValueAt₂ W (δ • a / z) c := fun a m c e => by simpa [← add_div] using hasValueAt_add (a := (δ • a - a) / z) (c := 0) (by simpa only [hasValueAt₂, map_zero, sub_zero] using H a m) e
      have E1 := E z q 1 (by simp [hasValueAt₂, n])
      obtain ⟨ε, m, e⟩ := (x3 p X U.toOpenSubgroup hp ok 0 _ o2 g0 (nt _ D.le)).1 _ _ ((A W _ (.refl _) z w w' q n (R w w' t fun a m c e => by
        have := hasValueAt_mul (algebraMap_mem_of_place w) (E a m c e) (hasValueAt_inv (algebraMap_mem_of_place w) E1 one_ne_zero)
        rw [inv_div, div_mul_div_cancel₀ n, ← smul_div₀', inv_one, mul_one] at this
        simpa using ev_smul₂ δ⁻¹ this)).2.2 v).1
      exact eq_inv_of_mul_eq_one_left (fr W (δ * ε) w (by rw [mul_smul, ← e, smul_inv_smul])) ▸ inv_mem m⟩
  obtain ⟨c₁, C1⟩ := B _ 0 fG (fun z q => ag _ _ fun _ _ _ _ _ _ _ _ H => by simpa using H z q) fun W _ z q n _ _ => ⟨z, q, by simp [n]⟩
  have up : ∀ {m}, m ∈ LogFormsWithPolesInOrbits X V.toSubgroup S ⊤ → m ∈ LogFormsWithPolesInOrbits X U.toSubgroup S ⊤ := fun l => mem_Lf_top_of_le l D.le fun i => ⟨i, 1, (one_smul _ _).symm⟩
  obtain ⟨c₂, C2⟩ := B (AuxiliaryCharPSubset X V.toSubgroup S 0 x k) k (((fi.prod (fi.prod fi)).image fun t => t.1 ^ ((p ^ x - 1) * p ^ k) * t.2.1 ^ (p ^ k - 3) * wr X t.2.1 t.2.2).subset (by
    rintro _ ⟨m, q, m', q', b, t, rfl⟩; exact ⟨(m, m', b), ⟨up q, (mem_logForms_of_single_place_of_le q' D.le).2, (mem_logForms_of_single_place_of_le t D.le).2⟩, rfl⟩)) (fun z q => ag _ _ fun W W' σ w w' z₀ g n H => (A W W' σ z₀ w w' g n H).2.1 z q)
    fun W w z q n t v => ((A W W (.refl _) z w w q n (R w w t fun _ _ _ => id)).2.2 v).2
  obtain ⟨a, ⟨⟨P, m1, e1⟩, P', m2, e2⟩, la⟩ := ((C1.and C2).and (eventually_ge_atTop (c₁ + (k + c₂)))).exists
  have oh : ∀ s, X.IsParameterAtPlace (S 0) s → HasOrderAt₂ X (S 0) ((ω ^ p ^ (x + y) / (∏ j, F j) ^ d) ^ p ^ a / X.d s ^ p ^ (x + (y + a))) (p ^ (y + a) * (p ^ x * (2 * (g + 1 : ℕ) - 2) + (p ^ x - 1) * r)) := fun s u t v => by
    have t0 : (S 0).valuation t ≠ 0 := by simpa using h.s0 v
    have := congrArg (Nat.cast : ℕ → ℤ) he
    rw [← add_assoc, pow_add p _ a, pow_mul, ← div_pow, div_right_comm, ← div_pow, map_pow, map_div₀, map_pow, map_pow, map_prod, od s u t v, Finset.prod_congr rfl fun j _ => show (S 0).valuation (F j) = (S 0).valuation t ^ (-M : ℤ) from (D.f1 j).1.2.1 1 t v, Finset.prod_const]
    have zz : ∀ (m : ℤ) (n : ℕ), ((S 0).valuation t ^ m) ^ n = (S 0).valuation t ^ (m * n) := fun m n => by rw [zpow_mul, zpow_natCast]
    rw [Finset.card_univ, Fintype.card_fin, zz, zz, zz, ← zpow_sub₀ t0, zz]
    refine congrArg ((S 0).valuation t ^ · : ℤ → _) ?_
    push_cast [q1.le] at this ⊢
    linear_combination (r * p ^ a : ℤ) * this
  refine ⟨c₂, y + a, fun n en => ⟨⟨Nat.zero_le _, P, AddSubgroup.closure_mono ?_ m1, en ▸ e1 ▸ oh⟩, ⟨by omega, P', AddSubgroup.closure_mono ?_ m2, en ▸ e2 ▸ oh⟩, Nat.zero_le _, (μ ^ (p ^ x - 1) * ν) ^ p ^ (y + a),
    AddSubgroup.subset_closure ⟨_, pow_mul_mem_Ga a3.2 b3.1, fun _ => _, fun _ => pow_mul_mem_Ga a3.2 b3.1, by rw [Fin.prod_const, pow_zero, pow_one, mul_pow_sub_one (pow_ne_zero _ hp.ne_zero)]⟩, fun s u t v => ?_⟩⟩
  · rintro _ ⟨z, q, u, k, rfl⟩
    have i := Nat.pow_le_pow_right hp.pos (show 0 + c₁ ≤ y + a by omega)
    have j := Nat.one_le_pow (0 + c₁) p hp.pos
    rw [show p ^ (y + a) - p ^ (0 + 0) = p ^ (0 + c₁) - 1 + (p ^ (y + a) - p ^ (0 + c₁)) by simp only [add_zero, pow_zero]; omega]
    exact ⟨z, q, Fin.append (fun _ => z) u, fun i => i.addCases (by simpa using fun _ => q) (by simpa using k), by simp [Fin.prod_univ_add, ← mul_assoc, mul_pow_sub_one (pow_ne_zero _ hp.ne_zero)]⟩
  · rintro _ ⟨_, ⟨m, q, m', q', m'', q'', rfl⟩, t⟩
    exact ⟨_, ⟨m, up q, m', (mem_logForms_of_single_place_of_le q' D.le).1, m'', (mem_logForms_of_single_place_of_le q'' D.le).1, x, le_rfl, by simp⟩, t⟩
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := Fintype.ofFinite (X.F ⧸ U.toSubgroup)
  have P0 := pow_ne_zero (p ^ (y + a)) (mul_ne_zero (pow_ne_zero (p ^ x - 1) (ne_zero_of_not_isRegularFormAt a2)) (ne_zero_of_not_isRegularFormAt b2))
  have k : ∀ {m} {ε δ : X.F}, m ∈ LogFormsWithPolesInOrbits X U.toSubgroup ![(1 : X.F) • S 0, ε • S 0] U.toSubgroup → δ ∉ U.toSubgroup → δ * ε ∉ U.toSubgroup → IsRegularFormAt X (S 0) (δ • m) := fun {m ε δ} q i j => by
    have n : ∀ ε, δ * ε ∉ U.toSubgroup → ∀ κ ∈ U.toSubgroup, κ • ε • S 0 ≠ δ⁻¹ • S 0 := fun ε i κ z e => i (by
      have := fr _ (δ * κ * ε) w (by rw [mul_smul, mul_smul, e, smul_inv_smul])
      simpa [eq_inv_of_mul_eq_one_right this, mul_assoc] using U.isNormal'.conj_mem _ (inv_mem z) δ)
    simpa using (h.rs (γ := δ) (place_smul_group_element _ w)).2 (q.2 (δ⁻¹ • S 0) ⟨place_smul_group_element _ w, Fin.forall_fin_two.2 ⟨n 1 (by simpa), n ε j⟩⟩)
  have s0 := h.s0 u
  have d0 := h.d0 u
  rw [finsum_eq_sum_of_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), (levelSubfield X _).pow_mem (mul_mem (pow_mem (h.fl a1) _) (h.fl b1)) _ _ ((QuotientGroup.eq_one_iff _).1 (QuotientGroup.out_eq' 1)), ← mul_div_cancel₀ (_ + _) P0, add_div, div_self P0, mul_div_right_comm, map_mul,
    Valuation.map_one_add_of_lt _ (by
      rw [Finset.sum_div]
      refine Valuation.map_sum_lt _ one_ne_zero fun q m => ?_
      have i : q.out ∉ U.toSubgroup := fun z => Finset.ne_of_mem_erase m (q.out_eq'.symm.trans ((QuotientGroup.eq_one_iff _).2 z))
      rw [smul_pow', smul_mul', smul_pow', ← div_pow, mul_div_mul_comm, ← div_pow, map_pow]
      refine pow_lt_one' ?_ (pow_ne_zero _ hp.ne_zero)
      by_cases j : q.out * γ ∈ U.toSubgroup
      · rw [mul_comm]; exact valuation_mul_lt_one_of_lt_one_of_mem₂ (h.pv w b2 (k b1 i fun z => l2 (D.le (by simpa [mul_assoc] using mul_mem (inv_mem z) j : γ * γ ∈ U.toSubgroup)))) (pow_mem (h.pd w a1 a2 (h.ls a3.2 _)) _)
      · exact valuation_mul_lt_one_of_lt_one_of_mem₂ (by rw [map_pow]; exact pow_lt_one' (h.pv w a2 (k a1 i j)) (Nat.sub_ne_zero_of_lt q1)) (h.pd w b1 b2 (h.ls b3.2 _))), mul_one, pow_add p x, pow_mul, ← div_pow,
    show μ ^ (p ^ x - 1) * ν / X.d s ^ p ^ x = (μ / (X.d s / s)) ^ (p ^ x - 1) * (ν / (X.d s / s)) * s⁻¹ ^ p ^ x by
      rw [← pow_sub_one_mul (pow_ne_zero x hp.ne_zero) (X.d s), ← pow_sub_one_mul (pow_ne_zero x hp.ne_zero) s⁻¹]; simp only [div_pow, inv_pow]; field_simp,
    map_pow, map_mul, map_mul, map_pow, h.po u a1 a2, h.po u b1 b2, one_pow, one_mul, one_mul, map_pow, map_inv₀, le_antisymm (v.2.2.2 s u.2.2.1) (u.2.2.2 t v.2.2.1), ← pow_mul, ← pow_add, inv_pow, zpow_neg, ← Nat.cast_pow, zpow_natCast]
end ProPGrothendieck.CurveTowers.W.X
