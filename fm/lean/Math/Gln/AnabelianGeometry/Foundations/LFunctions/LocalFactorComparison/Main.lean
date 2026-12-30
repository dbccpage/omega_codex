import Gln.AnabelianGeometry.Foundations.LFunctions.LocalFactorComparison.GaloisCharacter
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ConjugateBounds
noncomputable section
open Classical Polynomial Filter
namespace PadicSections.G.FunctionFieldLanglands
open ConverseTheoremTwists _root_.PadicSections.G.FunctionFieldLanglands.Cv TwoCharacters Cv.GodementJacquetCoefficient B2 Supercuspidality

private theorem prod_zpow {F I : Type} [Field F] {u : F} (h : u ≠ 0) (s : Finset I) (f : I → ℤ) : ∏ x ∈ s, u ^ f x = u ^ ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ h]

theorem functionalEquationFrameImplication_holds : FunctionalEquationFrameImplication := by
  intro oc ks kf kl kc pf gt _ w12 l _ ka K _ _ _ C _ S j sq ok hl hs W k v c1 hd hf hv vp dv
  have := ok.2.2.1
  have hι := nonempty_padicAlgCl_ringEquiv_complex₂ oc j
  have hs' : sq ^ 2 = Nat.card ka := by rw [hs, ok.2.1]
  choose t ht using (FunctionFieldLFunctionRoots.base_holds ka K ok.2.2.2.1).1
  let pi : P ka K → Kˣ := fun V => Units.mk0 (t V) fun h => B.Voc_unif_ne_zero V (ht V) (by simp [h])
  obtain ⟨M, hM'⟩ := (ok.2.2.2.2.1.preimage (f := fun V : P ka K => V.1) Subtype.val_injective.injOn).exists_finset_coe
  have hM : ∀ V, V ∈ M ↔ V.1 ∈ S := fun V => by rw [← Finset.mem_coe, hM']; rfl
  obtain ⟨m₁, hF⟩ := kc.2.2.2 l ka K C S j sq ok hl hs M pi hM ht
  have ex : ∀ n : ℕ, ∃ (F : AdditiveCharacterFrame ka K (PadicAlgCl l)) (ch : Sys C l S), IsFrameWithGaloisCharacter m₁ F ch ∧ F.pi = pi ∧ F.S = M ∧ F.v = v ∧ F.sq = sq ∧ n ≤ F.m := fun n => by
    obtain ⟨m, hm, ch, D, as, Dv⟩ := kc.2.1 l ka K C S j sq ok hl hs {v} (n + m₁ (tr0 l C S) + 1) (by simpa using hv)
    obtain ⟨gen, om, ψ, be, hF⟩ := hF m ch D (by omega) as
    have E := FunctionalEquationPowerSeries.ev_of kf kl be
    have M0 : M.Nonempty := (s_ne E ok v).imp fun V a => (hM V).2 a
    have DM : ∀ z ∈ M, D z = 0 := fun z a => by
      obtain ⟨-, -, -, _, _, _, -, -, -, as⟩ := as
      exact ((as z _ (ht z)).1 ((hM z).1 a)).1
    have wl : ∀ mu : Sys C l S, mu.c = 1 → mu.d = 1 → (Set.range mu.ρ).Finite → m₁ mu ≤ m → ∃ ch', IsSplitPlaceCharacterData (D - (2 * m) • FunctionFieldLFunctionRoots.fD M) om ψ pi M m ch' ∧
        ∀ V ∉ M, (ch.sat ka).mul (mu.sat ka) V = chS pi ch' V := fun mu a b c d => by
      obtain ⟨c', u, x, w⟩ := hF mu a b c d
      exact ⟨c', FunctionalEquationPowerSeries.divisor_condition_of_character_eq E.hp M0 (by omega) DM u w, x⟩
    obtain ⟨c₀, W₀, v0⟩ := wl _ rfl rfl fin0 (by omega)
    exact ⟨⟨gen, D, om, ψ, pi, M, m, v, c₀, sq⟩, ch, ⟨⟨E.fr, E.hp, M0, W₀.2.1, (hM v).not.2 hv, Dv v (by simp), DM, hs', W₀.2.2.2.1, W₀.2.2.2.2⟩, as,
      fun V a => by simpa [mul_of _ (satake_trivial_system_eq_singleton_one ok V)] using v0 V a, wl⟩, rfl, rfl, rfl, rfl, by dsimp only; omega⟩
  clear hF
  clear_value pi
  obtain ⟨F₀, _, ⟨fo₀, -⟩, -, eS, -⟩ := ex 0
  have E₀ : IsTwistedFormulaFrame F₀ := ⟨kf, kl, fo₀.1, fo₀.2.1⟩
  have s0 := E₀.sq_ne hs'
  have dg := E₀.deg_ne
  have : Finite (Lo.κ v.1) := (E₀.loc v).2.choose_spec.1.1
  obtain ⟨κ, hκ⟩ := pigeon (Set.Finite.pi' fun _ : Lo.κ v.1 => pow_fin (1 : PadicAlgCl l) (Nat.card_pos (α := ka)).ne')
    (fun (n : ℕ) κ => ∃ (F : AdditiveCharacterFrame ka K (PadicAlgCl l)) (ch : Sys C l S), IsFrameWithGaloisCharacter m₁ F ch ∧ F.pi = pi ∧ F.S = M ∧ F.v = v ∧ F.sq = sq ∧ n ≤ F.m ∧ residueAdditiveCharacter F v = κ)
    (fun _ _ _ h ⟨F, ch, a, b, c, d, e, f, g⟩ => ⟨F, ch, a, b, c, d, e, h.trans f, g⟩) fun n => by
      obtain ⟨F, ch, a, b, c, d, e, f⟩ := ex n
      exact ⟨_, fun y => (F.ψ.map_nsmul_eq_pow _ _).symm.trans (by rw [card_nsmul_eq_zero', F.ψ.map_zero_eq_one]), F, ch, a, b, c, d, e, f, rfl⟩
  obtain ⟨m₀, pa⟩ := exists_localFactorClauses s0 dg (pf l ka K C S j sq ok hl hs) hM (eS ▸ fo₀.2.2.1)
  obtain ⟨U, cU, dU, hU⟩ := cst_tw ok hl (ks.2.1 l ka K C S j sq ok hl hs) (ks.2.2.1 l ka K C S j sq ok hl hs) dg
  obtain ⟨F, ch, fr, rfl, e1, rfl, rfl, hm, rfl⟩ := hκ (m₀ W + m₀ (tr0 l C S) + m₀ U)
  clear eS
  subst e1
  obtain ⟨fo, as, hc, -⟩ := fr
  have E : IsTwistedFormulaFrame F := ⟨kf, kl, fo.1, fo.2.1⟩
  have cW : ∀ V, (W.sat ka V).card = k + 2 := fun V => (sat_card ok W c1 V).trans hd
  have p0 : ∀ V, (W.sat ka V).prod ≠ 0 := fun V => Multiset.prod_ne_zero (zero_not_mem_sat W V)
  obtain ⟨N, dt, hk, hdt⟩ := exists_heckeCharacter_satake_prod kc.1 ok hl W c1 hf E.hp E.un hM
  obtain ⟨ε₀, ε0, h12⟩ := w12 ka K _ F k fo hι
  have g1 := (h12 F.ch fo).1
  clear h12
  have ε1 := mul_ne_zero ε0 (F.ch (FunctionFieldLFunctionRoots.piE F.pi ((k + 1) • F.D + Finsupp.single F.v (k + 2 : ℤ)))).ne_zero
  dsimp only at g1
  generalize ε₀ * _ = ε at g1 ε1
  refine ⟨F, fo, rfl, rfl, hM, ⟨N, dt, hk, fun V a => ⟨cW V, hdt V a⟩⟩, ε, ε ^ (k + 2) * ((F.D.prod fun x i => (W.sat ka x).prod ^ ((k + 1 : ℕ) * i)) * (W.sat ka F.v).prod ^ (k + 2 : ℤ)), ε1,
    mul_ne_zero (pow_ne_zero _ ε1) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun x _ => zpow_ne_zero _ (p0 x)) (zpow_ne_zero _ (p0 _))), fun x xS _ A η φ φ0 hφ => ?_⟩
  have eg := hφ.2.1.resolve_left φ0
  have η0 := (dat_ne hφ φ0).1
  have vR : F.v ∈ ({F.v, x} : Finset _) := by simp
  have RS : ∀ y ∈ ({F.v, x} : Finset _), y ∉ F.S := by simp [xS, fo.2.2.2.2.1]
  obtain ⟨m', t', ok'⟩ := FunctionalEquationPowerSeries.chart ks.1 ok (S₁ := pl {F.v, x}) ((Finset.finite_toSet _).image fun V : P ka K => V.1) ⟨F.v, val_mem_sS_iff_mem.2 vR⟩
  obtain ⟨S', σ', -, e, σ1, hσ⟩ := @gt l _ ka K _ _ _ ⟨C.p, C.f, m', t'⟩ ‹_› _ j F.sq ok' hl hs k A
    ⟨φ, F.v, val_mem_sS_iff_mem.2 vR, vp.two_le, Nat.coprime_of_lt_prime (by omega) (by omega) vp, eg, sc_of E fo hφ⟩
  obtain rfl := e rfl
  let σ : Sys C l (pl {F.v, x}) := FunctionalEquationPowerSeries.mv σ' C.m C.t _ σ'.unr
  have hσ' : ∀ V ∉ ({F.v, x} : Finset _), σ.sat ka V = A V := fun V a => hσ V (val_mem_sS_iff_mem.not.2 a)
  have σd : σ.d = k + 1 := by
    obtain ⟨z, hz⟩ := fo.2.2.1
    have : z ∉ ({F.v, x} : Finset _) := fun a => RS z a hz
    rw [← sat_card ok σ σ1 z, hσ' z this, (eg.choose_spec.2.2 z (val_mem_sS_iff_mem.not.2 this)).2.1]
  obtain ⟨a, Y, Y', pa⟩ := pa _ σ A ⟨_, vR⟩ RS σ1 hσ'
  rw [σd] at pa
  obtain ⟨yv, av⟩ : Y F.v = Y' F.v ∧ a F.v = k + 2 := by
    set i := (Y F.v).card + (Y' F.v).card + (a F.v).natAbs + k + 2 with hi
    have p0 := pow_ne_zero i ok.1.ne_zero
    have : NeZero (C.p ^ i) := ⟨p0⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl l) (C.p ^ i)
    obtain ⟨μ, a2, b2, d2, e2⟩ := kc.2.2.1 l ka K C _ j F.sq ok hl hs {F.v, x} i (fun y => if y = F.v then ζ else 1) fun y a =>
      ⟨(hM y).not.1 (RS y a), by split_ifs <;> simp [hζ.pow_eq_one]⟩
    obtain ⟨⟨gen', D', om', ψ', pi', S', m', v', ch', sq'⟩, c', fr', rfl, rfl, rfl, rfl, hm', hp⟩ := hκ (m₀ (tr0 l C S) + m₀ μ + m₁ μ)
    refine aux kf kl hι ok fr' vR RS pa eg (fun c b g ag => ?_) a2 b2 (FunctionalEquationPowerSeries.fin_range b2 p0 _ d2) (by omega) (by omega) (by omega) hζ (Nat.lt_pow_self ok.1.one_lt) e2
    obtain ⟨o, ho, -, e⟩ := ell_eq E b
    have q1 := psb_red_eq_ps_div E (HeckeRootBoundMain.k0 fo.2.2.2.2.1 fo.2.2.2.2.2.1) ho
    have q2 := psb_red_eq_ps_div ⟨kf, kl, fr'.1.1, fr'.1.2.1⟩ (HeckeRootBoundMain.k0 fr'.1.2.2.2.2.1 fr'.1.2.2.2.2.2.1) ho
    have := (hasLatticeTypeAtPlace_of_dat E hφ).2 c b g ag
    rw [e, ← q1, ← hp, q2, ← e] at this
    exact this
  have hT : ∀ V, V ∈ insert x F.T ↔ V ∈ F.S ∨ V ∈ ({F.v, x} : Finset _) := fun V => by simp only [AdditiveCharacterFrame.T, Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨Y0, B₀, L0, B₁, D₁, L1, L1', -, -, d1, e1⟩ := pa (tr0 l C S) rfl _ (by omega) ch _ as _ (chS F.pi F.ch) _ hT hc fun V a => by simp [mul_of _ (satake_trivial_system_eq_singleton_one ok V), hc V a]
  obtain rfl := isLFunction_unique E L0 L1
  obtain ⟨-, B₀', L0', B₂, D₂, L2, L2', k2, p2, d2, e2⟩ := pa _ c1 _ (by omega) ch _ as _ ((W.sat ka).mul (chS F.pi F.ch)) _ hT hc fun V a => by
    rw [mul_chS_apply_eq_map, Sat.mul, hc V a, chS, Multiset.singleton_bind]
  obtain rfl := isLFunction_unique E L0 L0'
  have u0 : (C.p : PadicAlgCl l) ≠ 0 := Nat.cast_ne_zero.2 ok.1.ne_zero
  have b0 := Multiset.prod_ne_zero L0.1
  have hN : (B₀.card : ℤ) = (k + 1) * F.D.deg + ∑ y ∈ ({F.v, x} : Finset _), a y * y.deg := by
    obtain ⟨-, B₀', L0', B₃, -, L3, -, -, p3, -⟩ := pa _ cU _ (by omega) ch _ as _ ((chS F.pi F.ch).tw C.p) _ hT hc fun V a => by
      rw [mul_of _ (hU V ((hM V).not.1 a)), hc V a]; rfl
    obtain rfl := isLFunction_unique E L0 L0'
    obtain rfl := isLFunction_unique E (isLFunction_congr (isLFunction_twist L0 u0) (fun _ => Iff.rfl) fun V _ => by
      simp [Sat.tw, Sat.mul, chS, Multiset.bind_singleton, mul_left_comm]) L3
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', dU, pow_one, mul_comm, Finsupp.prod,
      Finset.prod_congr rfl (g := fun y => (C.p : PadicAlgCl l) ^ ((k + 1 : ℤ) * (F.D y * y.deg))) fun y b => by
        rw [hU y ((hM y).not.1 fun c => Finsupp.mem_support_iff.1 b (fo.2.2.2.2.2.2.1 y c)), Multiset.prod_singleton, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring,
      Finset.prod_congr (s₁ := {F.v, x}) rfl (g := fun y => (C.p : PadicAlgCl l) ^ (a y * y.deg)) fun y b => by
        rw [hU y ((hM y).not.1 (RS y b)), Multiset.prod_singleton, ← zpow_natCast, ← zpow_mul, mul_comm],
      prod_zpow u0, prod_zpow u0, ← zpow_add₀ u0, ← zpow_natCast, ← Finset.mul_sum] at p3
    have := mul_left_cancel₀ b0 p3
    refine zpow_right_injective₀ (a := (C.p : ℚ)) (by exact_mod_cast ok.1.pos) (by exact_mod_cast ok.1.ne_one) (Rat.cast_injective (α := PadicAlgCl l) ?_)
    simp only [Rat.cast_zpow, Rat.cast_natCast]
    exact this
  have cw : ((W.sat ka).mul (chS F.pi F.ch) x).card = k + 2 := by rw [mul_chS_apply_eq_map, Multiset.card_map, cW]
  rw [hd] at k2 p2
  rw [k2, ← cw] at e2
  set χ : PadicAlgCl l := (F.ch (FunctionFieldLFunctionRoots.piE F.pi (Finsupp.single x 1))).val with hχ
  have χ0 : χ ≠ 0 := Units.ne_zero _
  have w0 : 0 ∉ (W.sat ka).mul (chS F.pi F.ch) x := mul_ne (zero_not_mem_sat W x) (by simpa [chS] using χ0.symm)
  by_cases xv : x = F.v
  · subst xv
    have i1 : insert F.v F.T = F.T := Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)
    rw [Finset.pair_eq_singleton] at hφ hN p2 e1 e2
    rw [i1] at L0 L1' L2 L2' ⊢
    have g2 := g1 A η φ φ0 hφ
    refine ⟨1, 1, one_ne_zero, one_ne_zero, fun _ => ⟨rfl, rfl⟩, g2, B₂, D₂, L2, L2', functional_equation_prod_eval (Y := 0) (Y' := 0) (κ := 1) (ρ := 1) (i := 0) (ax := 0) (Q := InverseRootPolynomial 1 B₂) (N := B₀.card) w0 one_ne_zero
      (by simp [InverseLocalEulerFactorValue]) (fun t _ => ⟨1, by simp [InverseRootProduct]⟩) (fun T => by rw [Lp_eval]; simp [InverseLocalEulerFactorValue]) (fun T hT => by simpa [InverseRootProduct] using e2 ∅ (by simp) (by simpa using yv) T hT) (by simpa [av] using hN) ?_⟩
    obtain ⟨B, B', M1, M2, -, fe⟩ := g2
    obtain rfl := isLFunction_unique E L0 M1
    obtain rfl := isLFunction_unique E L1' M2
    obtain ⟨T, hT, n1⟩ := ((eventually_cofinite_ne 0).and (eventually_cofinite_Lv_inv_ne_zero D₁ (F.sq ^ 2))).exists
    have a1 := fe T hT
    have a2 := e1 ∅ (by simp) (by simpa using yv) T hT
    rw [Finset.sum_singleton, av] at hN
    simp only [chS, Multiset.map_singleton, Multiset.prod_singleton, eval_one, mul_one, Multiset.card_singleton, pow_one, ← hN, zpow_natCast, Finset.prod_empty] at a1 a2
    rw [a1, neg_pow T, ← mul_assoc, ← mul_assoc] at a2
    have a3 := mul_right_cancel₀ (pow_ne_zero _ hT) (mul_right_cancel₀ n1 a2)
    rw [p2, cw, Finset.prod_singleton, av, mul_right_comm, ← mul_pow, ← a3, zpow_zero]; ring
  have vx : F.v ≠ x := Ne.symm xv
  rw [Finset.sum_pair vx, av, ← add_assoc] at hN
  rw [Finset.prod_pair vx, av] at p2
  have z0 := zpow_ne_zero (a x) χ0
  obtain ⟨n, d, κ, i, n0, d0, κ0, hn, hs⟩ := exists_numerator_denominator_localFactor (Y0 x).1 (Y0 x).2 (ρ := B₀.prod * (-1) ^ B₀.card / (ε * η * χ ^ a x)) (by simp [b0, ε1, η0, z0]) (a x)
  have yy : ∀ y ∈ ({F.v, x} : Finset _), y ∉ ({x} : Finset _) → Y y = Y' y := by simp [yv]
  obtain ⟨Q1, q1⟩ := d1 x (by simp)
  obtain ⟨Q2, q2⟩ := d2 x (by simp)
  refine ⟨n, d, n0, d0, fun a => (xv a).elim, ⟨B₀, D₁, L0, L1', functional_equation_prod_eval (by simpa [chS] using χ0.symm) κ0 hn hs q1 (fun T hT => by simpa [chS] using e1 {x} (by simp) yy T hT) hN ?_⟩,
    B₂, D₂, L2, L2', functional_equation_prod_eval w0 κ0 hn hs q2 (fun T hT => by simpa only [Finset.prod_singleton] using e2 {x} (by simp) yy T hT) hN ?_⟩
  · simp only [chS, Multiset.card_singleton, Multiset.prod_singleton, pow_one, ← hχ]
    field_simp
  · rw [p2, cw, mul_chS_apply_eq_map, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', cW, ← hχ, mul_zpow, ← zpow_natCast χ, ← zpow_mul, mul_comm _ (a x), zpow_mul, zpow_natCast]
    simp only [mul_pow, div_pow]
    field_simp
end PadicSections.G.FunctionFieldLanglands
