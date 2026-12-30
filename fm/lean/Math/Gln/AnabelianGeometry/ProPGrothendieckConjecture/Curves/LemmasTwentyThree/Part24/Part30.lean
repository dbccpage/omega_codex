import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part32

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter Topology
open ProPGrothendieck.CurveTowers.A.H hiding IsUnramifiedOrdinaryGenusOne TowerRootsFormsAndMaps ForAllCurvesWithFunction ForAllCurvesWithPlaces
open scoped Pointwise
theorem residueFreeLeads_of_lemmas (p1 : P1) (p2 : P2) (x1 : X1) (x2 : X2) (x3 : X3) (x5 : X5) (x6 : X6) (x8 : X8) (x9 : X9) : ResidueFreeLeads := by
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
  obtain ⟨U₀, M, F, c, c0, M0, D⟩ := charPLeads_dat h o2 x1 x5 x6 gv V ⟨γ, lγ⟩ f o od
  replace od : ∀ s, X.IsParameterAtPlace (S 0) s → HasOrderAt₂ X (S 0) (c • ω / X.d s) (2 * g : ℕ) := fun s u t v => by rw [smul_div_assoc, Algebra.smul_def, map_mul, valuation_eq_one_of_mem_of_inv_mem₇ ((map_ne_zero _).2 c0) (algebraMap_mem_of_place w c) (map_inv₀ (algebraMap X.k X.E) c ▸ algebraMap_mem_of_place w _), one_mul, od s u t v]
  generalize c • ω = ω at D od
  have g0 : HasTwoPoleForms X ![S 0] := ⟨Fin.forall_fin_one.2 ⟨w, fun _ _ _ _ => Subsingleton.elim _ _⟩, fun U => Fin.forall_fin_one.2 (Fin.forall_fin_one.2 (gv.2 U 0 0))⟩
  have nt : ∀ T : OpenSubgroup X.F, T.toSubgroup ≤ l.ker → T ≠ ⊤ := fun T q e => lγ (q (e.ge trivial : γ ∈ T))
  obtain ⟨T, g2⟩ := smallNormalSubgroup_g h o2 x5 x6 x9 gv V (nt _ le_rfl)
  obtain ⟨U, lU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U₀.toOpenSubgroup ⊓ T).isOpen (one_mem _)
  replace D := D.mo (T := U) fun _ m => (lU m).1
  replace g2 := g2 U fun _ m => (lU m).2
  have fi := (x2 p X U.toOpenSubgroup hp ok r S o2 gv).1
  obtain ⟨y, M', nM, eM⟩ := Nat.exists_eq_pow_mul_and_not_dvd M0 p hp.ne_one
  obtain ⟨μ, a1, a2⟩ := exists_logForm_pair_not_isRegularFormAt h gv U (γ := 1) (δ := γ) (i := 0) (j := 0) fun _ q => lγ (show γ ∈ V.toOpenSubgroup by simpa using D.le q)
  have a3 := mem_logForms_of_single_place_of_le (mem_Lf_top_of_le (S' := ![S 0]) a1 le_rfl (Fin.forall_fin_two.2 ⟨⟨0, _, rfl⟩, 0, _, rfl⟩)) le_rfl
  rw [one_smul] at a2
  refine ⟨U, fun e ne => ?_⟩
  have cp := (hp.coprime_iff_not_dvd.2 (hp.not_dvd_mul ne nM))
  have t0 := Nat.totient_pos.2 (Nat.pos_of_ne_zero fun z : e * M' = 0 => hp.not_dvd_mul ne nM (by simp [z]))
  refine frequently_atTop.2 fun n => ⟨(e * M').totient * (n + 1), (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ t0), ?_⟩
  have md := (Nat.ModEq.pow_totient cp).pow (n + 1)
  have x0 := mul_ne_zero t0.ne' n.succ_ne_zero
  rw [← pow_mul, one_pow] at md
  generalize (e * M').totient * (n + 1) = x at md x0
  refine ⟨md.of_mul_right _, fun j k _ => ?_⟩
  have q1 := one_lt_pow₀ hp.one_lt x0
  obtain ⟨d, ed⟩ := (Nat.modEq_iff_dvd' q1.le).1 (md.of_mul_left _).symm
  have he : M * d = (p ^ x - 1) * p ^ y := by rw [ed, eM]; ring
  have A := fun W W' σ z₀ => D.al2 (W := W) (W' := W') (σ := σ) (z₀ := z₀) (k := k) (γ := γ) g2 x0 ((hp.two_le.lt_of_ne' o2).trans_le (Nat.le_self_pow k.succ_ne_zero p)) he l2 (x9 p X V.toOpenSubgroup hp ok o2 (nt _ le_rfl) inferInstance).1
  have R : ∀ {W W' σ z₀} (w : IsPlaceTrivialOnConstants X.k W) (w' : IsPlaceTrivialOnConstants X.k W'), (∀ z ∈ MarkedFormSet X U.toSubgroup S x, z / z₀ ∈ W) → (∀ z ∈ MarkedFormSet X U.toSubgroup S x, ∀ a, X.HasValueAtPlace₈ W (z / z₀) a → X.HasValueAtPlace₈ W' (z / z₀) (σ a)) → ∀ z ∈ MarkedFormSet X U.toSubgroup S x, z / z₀ ∈ valueAgreementSubring w w' σ :=
    fun w w' a b z q => (h.ev _ w _ (a z q)).imp fun c t => ⟨t, b z q c t⟩
  have ag : ∀ j a, (∀ W W' σ (w : IsPlaceTrivialOnConstants X.k W) (w' : IsPlaceTrivialOnConstants X.k W'), ∀ z₀ ∈ MarkedFormSet X U.toSubgroup S x, z₀ ≠ 0 → (∀ z ∈ MarkedFormSet X U.toSubgroup S x, z / z₀ ∈ valueAgreementSubring w w' σ) → a / z₀ ^ p ^ j ∈ valueAgreementSubring w w' σ) → IsGluedSection X (MarkedFormSet X U.toSubgroup S x) j a :=
    fun j a H W w z q n t => ⟨(mem_and_mem_of_mem_valueAgreement (H W W (.refl _) w w z q n (R w w t fun _ _ _ => id))).1, fun W' σ w' b _ => hasValueAt_map_of_mem_valueAgreement (H W W' σ w w' z q n (R w w' t b))⟩
  have up : ∀ {b m}, HasPolesAtMarksOnly X U.toSubgroup S x b m → m ∈ LogFormsWithPolesInOrbits X U.toSubgroup S ⊤ := fun q => mem_Lf_top_of_le q.2.1 le_rfl fun i => ⟨_, 1, (one_smul _ _).symm⟩
  have f4 := (fi.prod (fi.prod fi)).prod (Set.finite_le_nat x)
  have fG : (MarkedFormSet X U.toSubgroup S x).Finite := (f4.image fun t => (t.1.1 ^ ((p ^ t.2 - 1) * p) * t.1.2.1 ^ (p - 1) * t.1.2.2) ^ p ^ (x - t.2)).subset (by
    rintro _ ⟨b, m, q, m', q', η, t, -, rfl⟩; exact ⟨((m, m', η), b), ⟨⟨up q, (mem_logForms_of_single_place_of_le q' le_rfl).2, (mem_forms_and_logForms_of_le t le_rfl).2⟩, q.1⟩, rfl⟩)
  have fC : (CuspidalFormSet X U.toSubgroup V.toSubgroup S x k).Finite := (f4.image fun t => (t.1.1 ^ ((p ^ t.2 - 1) * p ^ (k + 1)) * t.1.2.1 ^ (p ^ (k + 1) - 3) * wr X t.1.2.1 t.1.2.2) ^ p ^ (x - t.2)).subset (by
    rintro _ ⟨b, m, q, m', q', η, t, rfl⟩; exact ⟨((m, m', η), b), ⟨⟨up q, (mem_forms_and_logForms_of_le q' D.le).2, (mem_forms_and_logForms_of_le t D.le).2⟩, q.1⟩, rfl⟩)
  have ms : ∀ (δ : X.F), ∀ m ∈ X.M U.toSubgroup, δ • m ∈ X.M U.toSubgroup := fun δ m q => ⟨(h.ls (mem_forms_and_logForms_of_le (S := S) q le_rfl).2 δ).1, fun W s u => by
    have := (h.rs (γ := δ) (place_smul_group_element δ⁻¹ u.1)).2 (q.2 _)
    rw [smul_inv_smul] at this; exact this s u⟩
  have mn : ∀ (δ : X.F) m, m ∉ X.M U.toSubgroup → δ • m ∉ X.M U.toSubgroup := fun δ m n q => n (inv_smul_smul δ m ▸ ms δ⁻¹ _ q)
  obtain ⟨s₀, u₀⟩ := h.pa _ w
  obtain ⟨m₀, l₀, n₀⟩ := h.nz u₀
  have m0 : m₀ ≠ 0 := fun z => by simp [z] at n₀
  have L0 := (mem_forms_and_logForms_of_le (S := S) (U' := ⊤) l₀ (le_top (a := U.toSubgroup))).1
  have P0 : HasPolesAtMarksOnly X U.toSubgroup S x 0 m₀ := ⟨x.zero_le, mem_logForms_of_mem_forms_top l₀, .inl rfl⟩
  have fh : X.IsFixedBySubgroup₆ ⊤ ((ω ^ p ^ (x + y) / (∏ j, F j) ^ d) ^ p) := (levelSubfield X ⊤).pow_mem (div_mem (pow_mem D.o1 _) (pow_mem (prod_mem fun j _ => (D.f1 j).1.1) _)) _
  have B := fun (G' : Set X.E) k fG' a (b : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ z ∈ MarkedFormSet X U.toSubgroup S x, z ≠ 0 → (∀ t ∈ MarkedFormSet X U.toSubgroup S x, t / z ∈ W) → W.valuation ((ω ^ p ^ (x + y) / (∏ j, F j) ^ d) ^ p / z ^ p ^ y) = 1 → ∃ t ∈ G', W.valuation (t / z ^ p ^ k) = 1) => x8 p X U.toOpenSubgroup hp ok inferInstance _ G' _ y k fG fG' (by
    rintro _ ⟨b, m, q, m', q', η, t, c, rfl⟩
    exact ⟨(levelSubfield X _).pow_mem (mul_mem (mul_mem (pow_mem (h.fl q.2.1) _) (pow_mem (h.fl q') _)) (h.fl (mem_forms_and_logForms_of_le (S := S) (U' := ⊤) t le_rfl).2)) _, fun δ => ⟨b, _, ⟨q.1, h.ls q.2.1 δ, q.2.2.imp_right (mn δ m)⟩, _, h.ls q' δ, _, ms δ η t, c.imp (congrArg _) (mn δ m'), by simp only [smul_pow', smul_mul']⟩⟩)
    ⟨_, ⟨0, m₀, P0, μ, a3.1, m₀, L0, .inr fun q => a2 (q.2 _), rfl⟩, _, ⟨0, m₀, P0, m₀, mem_logForms_of_mem_forms_top l₀, m₀, L0, .inl rfl, rfl⟩, fun z => a2 (h.rm (l₀.2 _) m0 (by
      have := w.2 _ z
      rw [← div_pow, mul_div_mul_right _ _ m0, mul_div_mul_left _ _ (pow_ne_zero _ m0), ← div_pow] at this
      exact mem_valuationSubring_of_pow_mem (Nat.sub_ne_zero_of_lt hp.one_lt) (mem_valuationSubring_of_pow_mem (pow_ne_zero _ hp.ne_zero) this)))⟩ fh
    (ag _ _ fun W W' σ w w' z q n H => (A W W' σ z w w' q n H).1) a fun W w z q n t v => ⟨b W w z q n t v, fun δ H => by
      have w' := place_smul_group_element δ⁻¹ w
      have E : ∀ a ∈ MarkedFormSet X U.toSubgroup S x, ∀ c : X.k, hasValueAt₂ W (a / z) c → hasValueAt₂ W (δ • a / z) c := fun a m c e => by simpa [← add_div] using hasValueAt_add (a := (δ • a - a) / z) (c := 0) (by simpa only [hasValueAt₂, map_zero, sub_zero] using H a m) e
      have E1 := E z q 1 (by simp [hasValueAt₂, n])
      obtain ⟨ε, m, e⟩ := (x3 p X U.toOpenSubgroup hp ok 0 _ o2 g0 (nt _ D.le)).1 _ _ ((A W _ (.refl _) z w w' q n (R w w' t fun a m c e => by
        have := hasValueAt_mul (algebraMap_mem_of_place w) (E a m c e) (hasValueAt_inv (algebraMap_mem_of_place w) E1 one_ne_zero)
        rw [inv_div, div_mul_div_cancel₀ n, ← smul_div₀', inv_one, mul_one] at this
        simpa using ev_smul₂ δ⁻¹ this)).2.2 v).1
      exact eq_inv_of_mul_eq_one_left (fr W (δ * ε) w (by rw [mul_smul, ← e, smul_inv_smul])) ▸ inv_mem m⟩
  obtain ⟨c₁, C1⟩ := B _ 0 fG (fun z q => ag _ _ fun _ _ _ _ _ _ _ _ H => by simpa using H z q) fun W _ z q n _ _ => ⟨z, q, by simp [n]⟩
  have jk : j * p ^ k ≤ p ^ (j + k) := pow_add p j k ▸ Nat.mul_le_mul_right _ (Nat.lt_pow_self hp.one_lt).le
  have sp : ∀ z u t : X.E, z ^ j * u ^ (p ^ (j + k) - j * p ^ k) / t ^ p ^ (j + k) = (z / t ^ p ^ k) ^ j * (u / t) ^ (p ^ (j + k) - j * p ^ k) := fun z u t => by rw [div_pow, div_pow, div_mul_div_comm, ← pow_mul', pow_mul_pow_sub t jk]
  obtain ⟨c₂, C2⟩ := B _ (j + k) (fC.image2 (fun z u => z ^ j * u ^ (p ^ (j + k) - j * p ^ k)) fG) (by
    rintro _ ⟨z, q, u, q', rfl⟩
    exact ag _ _ fun W W' σ w w' z₀ g n H => by rw [sp]; exact mul_mem (pow_mem ((A W W' σ z₀ w w' g n H).2.1 z q) _) (pow_mem (H u q') _))
    fun W w z q n t v => ((A W W (.refl _) z w w q n (R w w t fun _ _ _ => id)).2.2 v).2.elim fun a o => ⟨_, ⟨a, o.1, z, q, rfl⟩, by rw [sp, map_mul, map_pow, o.2, div_self n]; simp⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((C1.and C2).and (eventually_ge_atTop (c₁ + (j + k + c₂))))
  refine ⟨c₂, eventually_atTop.2 ⟨y + N, fun a' l' => ?_⟩⟩
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right y N).trans l')
  obtain ⟨⟨⟨P, m1, e1⟩, P', m2, e2⟩, la⟩ := hN a (by omega)
  rw [← pow_mul, ← pow_succ'] at e1 e2
  have oh : ∀ a s, X.IsParameterAtPlace (S 0) s → HasOrderAt₂ X (S 0) ((ω ^ p ^ (x + y) / (∏ j, F j) ^ d) ^ p ^ a / X.d s ^ p ^ (x + (y + a))) (p ^ (y + a) * (p ^ x * (2 * (g + 1 : ℕ) - 2) + (p ^ x - 1) * r)) := fun a s u t v => by
    have t0 : (S 0).valuation t ≠ 0 := by simpa using h.s0 v
    have := congrArg (Nat.cast : ℕ → ℤ) he
    rw [← add_assoc, pow_add p _ a, pow_mul, ← div_pow, div_right_comm, ← div_pow, map_pow, map_div₀, map_pow, map_pow, map_prod, od s u t v, Finset.prod_congr rfl fun j _ => show (S 0).valuation (F j) = (S 0).valuation t ^ (-M : ℤ) from (D.f1 j).1.2.1 1 t v, Finset.prod_const]
    have zz : ∀ (m : ℤ) (n : ℕ), ((S 0).valuation t ^ m) ^ n = (S 0).valuation t ^ (m * n) := fun m n => by rw [zpow_mul, zpow_natCast]
    rw [Finset.card_univ, Fintype.card_fin, zz, zz, zz, ← zpow_sub₀ t0, zz]
    refine congrArg ((S 0).valuation t ^ · : ℤ → _) ?_
    push_cast [q1.le] at this ⊢
    linear_combination (r * p ^ a : ℤ) * this
  replace oh := oh (a + 1)
  rw [show x + (y + (a + 1)) = x + 1 + (y + a) by omega, ← add_assoc y] at oh
  have ap : ∀ n m N, n + m = N → ∀ t ∈ MarkedFormSet X U.toSubgroup S x, ∀ u : Fin m → X.E, (∀ i, u i ∈ MarkedFormSet X U.toSubgroup S x) → ∃ u' : Fin N → X.E, (∀ i, u' i ∈ MarkedFormSet X U.toSubgroup S x) ∧ t ^ n * ∏ i, u i = ∏ i, u' i := by
    rintro n m _ rfl t q u k
    exact ⟨Fin.append (fun _ => t) u, fun i => i.addCases (by simpa using fun _ => q) (by simpa using k), by simp [Fin.prod_univ_add]⟩
  have i2 := Nat.pow_le_pow_right hp.pos (show j + k + c₂ ≤ y + a by omega)
  have i3 := Nat.mul_le_mul_right (p ^ c₂) jk
  rw [← pow_add, mul_right_comm] at i3
  rintro _ (rfl | rfl)
  · refine ⟨by simp, P, AddSubgroup.closure_mono ?_ m1, e1 ▸ oh⟩
    rintro _ ⟨z, q, u, t, rfl⟩
    exact ⟨_, ⟨0, m₀, P0, m₀, L0, m₀, L0, rfl⟩, (ap (p ^ c₁) _ _ (by have := Nat.pow_le_pow_right hp.pos (show c₁ ≤ y + a by omega); rw [zero_add, zero_mul]; omega) z q u t).imp fun _ o => ⟨o.1, by rw [pow_zero (_ ^ _), one_mul, o.2]⟩⟩
  refine ⟨i3.trans i2, P', AddSubgroup.closure_mono ?_ m2, e2 ▸ oh⟩
  rintro _ ⟨_, ⟨_, ⟨b, m, q, η, t, η', t', rfl⟩, z, q', rfl⟩, u, v, rfl⟩
  exact ⟨_, ⟨b, m, q, η, (mem_forms_and_logForms_of_le (S := S) (U' := ⊤) t D.le).1, η', (mem_forms_and_logForms_of_le (S := S) (U' := ⊤) t' D.le).1, rfl⟩, (ap ((p ^ (j + k) - j * p ^ k) * p ^ c₂) _ _ (by rw [Nat.sub_mul, ← pow_add, mul_right_comm]; omega) z q' u v).imp fun _ o => ⟨o.1, by rw [← o.2, mul_pow _ (z ^ _), ← pow_mul _ j, ← pow_mul z, mul_assoc _ (z ^ _)]⟩⟩
end ProPGrothendieck.CurveTowers.W.X
