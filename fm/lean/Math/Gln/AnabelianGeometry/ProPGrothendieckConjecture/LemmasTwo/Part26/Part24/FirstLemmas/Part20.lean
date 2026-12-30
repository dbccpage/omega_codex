import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.AuxiliaryLemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.MotivicMarkedExtensions.T1.M
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
def powersDeterminant {K : Type} [Field K] (θ : K) (j : ℕ) : K := (Matrix.vandermonde fun i : Fin (j + 1) => θ ^ i.1).det
theorem powersDeterminant_succ_pow {K : Type} [Field K] {θ : K} {q : ℕ} (h : θ ^ q = 1) (j : ℕ) : powersDeterminant θ (j + 1) ^ q = powersDeterminant θ j ^ q * ∏ k : Fin (j + 1), (θ ^ (k.1 + 1) - 1) ^ q := by
  rw [powersDeterminant, powersDeterminant, Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero, mul_pow, mul_comm]
  simp only [Fin.prod_Ioi_succ, ← Finset.prod_pow, Fin.val_succ, Fin.val_zero, pow_zero]
  simp only [pow_succ, ← sub_mul, mul_pow, h, mul_one]
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p}
section
variable {k E : Type} [Field k] [Field E] [Algebra k E] {ρ : Qb p → k} {δ : Derivation k E E} {r : X.T.KK → E} {L : IntermediateField (Qb p) X.T.KK} (re : CurvesPositiveChar.IsResidueFieldOf X.v X.D L ρ δ r) {a b : X.T.KK}
  (aL : a ∈ L) (a1 : X.v a ≤ 1) (bL : b ∈ L)
include re aL a1
theorem levelReduction_pow (n : ℕ) : r (a ^ n) = r a ^ n := by
  induction n with
  | zero =>
    obtain ⟨-, u, w, -⟩ := re.1 1 L.one_mem 1 L.one_mem (by simp) (by simp)
    rw [mul_one] at u
    simpa using (mul_eq_left₀ fun o => by simpa using w.1 o).1 u.symm
  | succ n ih => rw [pow_succ, (re.1 _ (pow_mem aL n) a aL (by simpa using pow_le_one₀ (X.v.nonneg a) a1) a1).2.1, ih, pow_succ]
include bL
theorem hasBoundedLeadingTerm_of_reduction_eq (b1 : X.v b ≤ 1) (e : r a = r b) : HasBoundedLeadingTerm X.v 1 a b := by
  obtain ⟨u, -, w, -⟩ := re.1 _ (sub_mem aL bL) b bL ((T1.H.val_sub_le_max tower_value_normalized a b).trans (max_le a1 b1)) b1
  rw [sub_add_cancel, e] at u
  exact ⟨w.1 (by simpa using u), b1⟩
theorem levelReduction_div (b1 : X.v b = 1) : X.v (a / b) ≤ 1 ∧ r (a / b) = r a / r b := by
  have l : X.v (a / b) ≤ 1 := by rwa [map_div₀, b1, div_one]
  obtain ⟨-, u, w, -⟩ := re.1 b bL _ (div_mem aL bL) b1.le l
  rw [mul_div_cancel₀ _ fun o => by simp [o] at b1] at u
  exact ⟨l, by rw [u, mul_div_cancel_left₀ _ fun o => (w.1 o).ne b1]⟩
end
theorem logForm_mem_fixedField_of_pow_eq_one {V : OpenSubgroup X.P} (sm : IsSmoothWithCoordinate X.v X.D (fx (Qb p) X.T.af V.toSubgroup) X.x) {z : Qb p} (hz : z ^ p = 1) {E ξ} (h : IsFormOfClassModP X z V.toSubgroup E ξ) : ξ ∈ fx (Qb p) X.T.af V.toSubgroup ∧ X.v ξ ≤ 1 := by
  obtain ⟨y, y0, a, rfl⟩ := h
  have m : y ^ p ∈ fx (Qb p) X.T.af V.toSubgroup := (tower_mem_fixedField_iff X.T _ _).2 fun d o => by rw [map_pow, a ⟨d, o⟩, smul_pow, ← pow_mul, mul_comm, pow_mul, hz, one_pow, one_smul]
  rw [← logDeriv_pow_prime₂ y0, map_div₀]
  exact ⟨div_mem (u1_D sm m).1 m, div_le_one_of_le₀ (u1_D sm m).2 (X.v.nonneg _)⟩
theorem exists_hasBoundedLeadingTerm_powersDeterminant {M : Submodule ℤ X.T.KK} (M1 : 1 ∈ M) {θ : Qb p} {q i J : ℕ} (h : θ ^ q = 1) {x : ℕ → X.T.KK} {y w R : X.T.KK} (xM : ∀ k, x k ∈ M)
    (xA : ∀ k < J, HasBoundedLeadingTerm X.v (‖θ ^ (k + 1) - 1‖ ^ q) (x k ^ q) ((θ ^ (k + 1) - 1) ^ q • y)) (RM : R ∈ M ^ ((i + 1) * (i + 1))) (RA : HasBoundedLeadingTerm X.v (‖powersDeterminant θ i‖ ^ q) (R ^ q) (powersDeterminant θ i ^ q • (y ^ (i + 1).choose 2 * w))) (l : i ≤ J) :
    ∃ R ∈ M ^ ((J + 1) * (J + 1)), HasBoundedLeadingTerm X.v (‖powersDeterminant θ J‖ ^ q) (R ^ q) (powersDeterminant θ J ^ q • (y ^ (J + 1).choose 2 * w)) := by
  induction J, l using Nat.le_induction with
  | base => exact ⟨R, RM, RA⟩
  | succ J l ih =>
    obtain ⟨R, a, b⟩ := ih fun k o => xA k (by omega)
    refine ⟨R * ∏ k : Fin (J + 1), x k, u1_up M1 (a := (J + 1) * (J + 1) + (J + 1)) (by nlinarith) ?_, ?_⟩
    · rw [pow_add]
      exact Submodule.mul_mem_mul a (by simpa using finset_prod_mem_submodule_pow_mul_card (M := M) (E := 1) Finset.univ fun k : Fin (J + 1) => by simpa using xM k)
    convert u1_mul X.gd.1 b (u1_prod X.gd.1 Finset.univ fun (k : Fin (J + 1)) _ => xA k k.2) using 1
    · rw [← norm_pow, powersDeterminant_succ_pow h]
      simp
    · rw [mul_pow, Finset.prod_pow]
    · rw [powersDeterminant_succ_pow h, Nat.choose_succ_succ' (J + 1) 1, Nat.choose_one_right]
      simp only [Algebra.smul_def, map_mul, map_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
theorem aux_statement_of_towersOfRatios (_ : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (_ : B.ST) (ff : NormsInFreeQuotient) (tw : TowersOfRatios) (dd : DD) (xa : FrameAuxiliaryStatement) (gm : SectionAuxiliaryStatement) : MM := by
  rintro p hp X _ V hz hV k _ ρ rc ζ K N₁ Λ N z rfl la NV fq kd on Y δ r K' re - M hM J
  obtain ⟨c₁, c1, tw⟩ := tw p
  replace tw := tw p X _ V hz hV k ρ rc ζ K N₁ Λ N z rfl la NV fq kd on rfl
  have sm : IsSmoothWithCoordinate X.v X.D (fx (Qb p) X.T.af V.toOpenSubgroup.toSubgroup) X.x := ((tl p X _ V hz hV).2 _ le_rfl).1.1
  have an : ∀ {R}, ForallFrameAtFinitelyManyValues R → ∀ s > (0 : ℝ), R p X Unit (fun _ => X.v) ζ (fun _ => s) N V.toSubgroup := fun h s o =>
    h p X Unit _ ζ _ N V.toOpenSubgroup z (proPKernel_le_of_top_le_subgroupOf fq.2.2.1) NV fq.1 (ff p _ V.toOpenSubgroup N NV fq).1 fun _ => ⟨tower_value_normalized, o, ⟨_, sm⟩, on⟩
  have na := X.gd.1
  have t1 := (z 1).1
  have t0 := u1_t0 t1
  have pp : ∀ i, 0 < p ^ i := pow_pos hp.out.pos
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have vd : ∀ j, ∃ B, ∀ᶠ n in atTop, ∀ θ : Qb p, IsPrimitiveRoot θ (p ^ n) → ‖powersDeterminant θ j‖ ^ p ^ n = ‖ζ 1 - 1‖ ^ (p * ((j + 1).choose 2 + B)) ∧ (p : ℝ)⁻¹ < ‖powersDeterminant θ j‖ := fun j => by
    obtain ⟨B, B1, B2⟩ := eventually_norm_vandermonde_det_primitiveRoot_pow t1 one_ne_zero j
    obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le B1
    simp only [pow_one] at B2
    exact ⟨B, (B2.and (u1_ev (p := p) (by positivity) p1 (pow_pos t0 (p * ((j + 1).choose 2 + B))))).mono fun n o θ u =>
      ⟨o.1 θ u, lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) (o.2.trans_eq (o.1 θ u).symm)⟩⟩
  choose B hB using vd
  refine ⟨B J, (eventually_ge_atTop ((J + 1).choose 2)).mono fun A o => ?_⟩
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le o
  obtain ⟨i, hi⟩ : ∃ i, (J + 1) * (J + 1) + A ≤ p ^ i := ⟨_, (Nat.lt_pow_self hp.out.one_lt).le⟩
  have c2 : 0 < max c₁ 2⁻¹ := by positivity
  obtain ⟨c, c0, c3, G⟩ := u1_gm xa gm p i c2 (max_lt c1 (by norm_num))
  obtain ⟨n₀, hn⟩ := eventually_atTop.1 ((((Finset.range (J + 1)).eventually_all.2 fun j _ => hB j).and (eventually_ge_atTop (J + 1))).and
    (u1_ev (p := p) (pow_nonneg c0 (p ^ i)) (pow_lt_one₀ c0 c3 (pp i).ne') (pow_pos t0 (p * ((J + 1).choose 2 + A + B J)))))
  refine (eventually_ge_atTop (i + n₀ + 1)).mono fun a o => ?_
  obtain ⟨n, rfl⟩ : ∃ n, a = i + (n + 1) := ⟨a - i - 1, by omega⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ := hn (n + 1) (by omega)
  have pr := isPrimitiveRoot_pow_appr_of_not_dvd (z (n + 1)).1 (x := 1) (PadicInt.prime_p.not_dvd_one)
  generalize hθ : ζ (n + 1) ^ (1 : ℤ_[p]).appr (n + 1) = θ at pr
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (powersDeterminant θ J * (θ - 1) ^ A) (pp i)
  have e4 : κ ^ p ^ (i + (n + 1)) = powersDeterminant θ J ^ p ^ (n + 1) * ((θ - 1) ^ p ^ (n + 1)) ^ A := by rw [pow_add p, pow_mul, hκ]; ring
  have e5 : ‖κ‖ ^ p ^ (i + (n + 1)) = ‖powersDeterminant θ J‖ ^ p ^ (n + 1) * (‖θ - 1‖ ^ p ^ (n + 1)) ^ A := by rw [← norm_pow, e4]; simp
  have e6 : ‖κ‖ ^ p ^ (i + (n + 1)) = ‖ζ 1 - 1‖ ^ (p * ((J + 1).choose 2 + A + B J)) := by rw [e5, (e1 J (by simp) θ pr).1, u1_z t1 pr]; ring
  have ck : c * 1 < ‖κ‖ := lt_of_pow_lt_pow_left₀ (p ^ (i + (n + 1))) (norm_nonneg _) (by rwa [e6, mul_one, pow_add p, pow_mul])
  have k0 : 0 < ‖κ‖ := (mul_nonneg c0 zero_le_one).trans_lt ck
  refine ⟨κ, (pow_left_inj₀ (norm_nonneg _) (by positivity) (pp (i + (n + 1))).ne').1 ?_, fun h hL h1 ⟨m₀, m₁, g, g', t, j, jJ, m₂, m₃, ty, e⟩ => ?_⟩
  · rw [e6, pow_right_comm, pow_mul, ← u1_z t1 (s := i + n) (z _).1, add_assoc i]
  have sc : ∀ y, HasBoundedLeadingTerm X.v 1 y h → HasBoundedLeadingTerm X.v (‖κ‖ ^ p ^ (i + (n + 1))) (κ ^ p ^ (i + (n + 1)) • y) (κ ^ p ^ (i + (n + 1)) • h) := fun y o => by
    simpa using u1_sc o (pow_ne_zero (p ^ (i + (n + 1))) (norm_pos_iff.1 k0))
  obtain ⟨m, ⟨E, EΛ, lm⟩, rfl⟩ := hM.le m₁
  obtain ⟨m', ⟨E', E'Λ, lm'⟩, r'⟩ := hM.le m₂
  obtain ⟨m'', ⟨E'', E''Λ, lm''⟩, r''⟩ := hM.le m₃
  obtain ⟨mL, m1⟩ := logForm_mem_fixedField_of_pow_eq_one (V := V.toOpenSubgroup) sm hz.1 lm
  by_cases r0 : r m = 0
  · rw [r0, zero_pow (pp _).ne', zero_mul, zero_mul] at e
    refine ⟨0, (an xa _ k0 1 one_pos _ rfl).1, ?_⟩
    rw [zero_pow (pp _).ne']
    simpa using (sc 0 ⟨by simpa using (re.1 h hL h hL h1 h1).2.2.1.1 e, h1⟩).1
  replace m1 : X.v m = 1 := le_antisymm m1 (not_lt.1 fun o => r0 ((re.1 m mL m mL m1 m1).2.2.1.2 o))
  have m0 : m ≠ 0 := fun o => by simp [o] at m1
  obtain ⟨hE, kE⟩ := (kd E).1 EΛ
  obtain ⟨τ, ct, rfl⟩ : ∃ τ : V.toOpenSubgroup.toSubgroup →* Multiplicative ℤ_[p], Continuous τ ∧ toAdd ∘ τ = E := ⟨.mk' (fun d => ofAdd (E d)) (mem_homClassModule_iff.1 hE).2, (mem_homClassModule_iff.1 hE).1, rfl⟩
  obtain ⟨ld, ⟨T, TI, hT⟩, tw⟩ := tw τ m EΛ lm m1
  obtain ⟨S, hS, G⟩ := an G 1 one_pos rfl m
  have S1 : 1 ∈ S := (hS 1).2 ⟨V.toOpenSubgroup, τ, NV, le_rfl, ⟨NV, ct, kE⟩, fun _ => by rw [mul_one, mul_one]; exact ⟨m1.le, leafData_mono_radius ld (le_max_left _ _)⟩⟩
  have up : ∀ E ∈ Λ, ∀ μ, IsFormOfClassModP X (ζ 1) V.toSubgroup E μ → ∃ G, (∀ d ∈ LevelSubgroupAt τ (n + 1), X.T.af d.1 G = G) ∧ HasBoundedLeadingTerm X.v 1 (G ^ p ^ (n + 1)) (μ / m) ∧ ∀ l : ℕ, X.T.af (T.1 ^ l) G ∈ S := fun E o μ u => by
    obtain ⟨e, g, -, -, g0, w⟩ := tw E o μ T u hT
    obtain ⟨W, WV, hW, -⟩ := T1.H.exists_continuous_hom_toAdd_eq_on_level ct (n + 1)
    obtain ⟨w1, w2, w3, -, l, w4, w5⟩ := w (n + 1) W.toSubgroup (Subgroup.ext fun d => ⟨fun o => ⟨⟨d, WV o⟩, (hW _).1 o, rfl⟩, by rintro ⟨d, o, rfl⟩; exact (hW d).2 o⟩)
    have NW : N ≤ W := fun d o => (hW ⟨d, NV o⟩).2 ((T1.H.mem_level_iff_pow_dvd₂ _ _ _).2 ⟨0, (kE ⟨d, NV o⟩ o).trans (mul_zero _).symm⟩)
    refine ⟨g (n + 1), fun d o => (tower_mem_fixedField_iff X.T _ _).1 w2 _ ((hW d).2 o), g0 ▸ (hasBoundedLeadingTerm_pow_of_approx_roots na hp.out.ne_zero (w 0 _ rfl).2.2.1 (fun a _ => (w a _ rfl).2.2.2.1.trans_lt c1) _).2, fun a => (hS _).2 ?_⟩
    rw [← (tower_mem_fixedField_iff X.T _ _).1 mL _ (pow_mem T.2 a), ← map_mul]
    refine ((an xa 1 one_pos _ c2 _ rfl).2 _ ⟨W, l, NW, WV, ⟨NW, w5.1, fun d o => ?_⟩, fun _ => ?_⟩).2.2.1 _ (pow_mem T.2 a) fun _ => X.towerDecompositionSubgroup.pow_mem (X.mem_decompositionSet_of_mem_inertia TI) a
    · exact (w4 ⟨d, NV o⟩ d rfl).trans (by rw [w1 _ o, mul_zero]; rfl)
    · rw [mul_one, map_mul, m1, one_mul]
      exact ⟨w3, leafData_mono_radius w5 (le_max_left _ _)⟩
  obtain ⟨G₁, f1, a1, s1⟩ := up _ E'Λ _ lm'
  obtain ⟨G₂, f2, a2, s2⟩ := up _ E''Λ _ lm''
  obtain ⟨L', v'⟩ := logForm_mem_fixedField_of_pow_eq_one (V := V.toOpenSubgroup) sm hz.1 lm'
  obtain ⟨L'', v''⟩ := logForm_mem_fixedField_of_pow_eq_one (V := V.toOpenSubgroup) sm hz.1 lm''
  obtain rfl : r (m' / m) = g := by rw [(levelReduction_div re L' v' mL m1).2, r', mul_div_cancel_right₀ _ r0]
  obtain rfl : r (m'' / m) = g' := by rw [(levelReduction_div re L'' v'' mL m1).2, r'', mul_div_cancel_right₀ _ r0]
  obtain ⟨w, wL, w1, rw⟩ := re.2.2 (PowerSeries.coeff j (t (r (m'' / m))))
  obtain ⟨y, y0, ky, hm⟩ := lm
  have gL := div_mem L' mL
  have D := fun d θ e => leadingTerm_det_conjugate_powers_on_level (τ := τ) z sm ⟨y0, ky⟩ hm m1 ct dd rc re n d (θ := θ) e gL f1 a1
  have ch : ∀ l, ζ (n + 1) ^ (τ (T ^ l)).toAdd.appr (n + 1) = θ ^ l := fun l => by rw [rootOfUnity_pow_appr_character_pow z, hT, toAdd_ofAdd, hθ]
  have A1 := fun l (o : l < J + 1) => (D _ _ (ch (l + 1))).1 (pr.pow_ne_one_of_pos_of_lt l.succ_ne_zero (lt_of_le_of_lt (by omega) (Nat.lt_pow_self hp.out.one_lt)))
  have A2 := (D T θ (by rw [hT, toAdd_ofAdd, hθ])).2 j (powersDeterminant θ j) 1 t G₂ _ w rfl (e1 j (by simpa using Nat.lt_succ_of_le jJ) θ pr).2 ty f2 (div_mem L'' mL) wL a2.2 w1 (by simpa using a2.1) rw
  have xS : ∀ l, X.T.af (T ^ (l + 1)).1 G₁ - G₁ ∈ S := fun l => sub_mem (s1 _) (by simpa using s1 0)
  rw [one_pow, norm_one, one_mul, one_mul] at A2
  obtain ⟨R, RS, A3⟩ := exists_hasBoundedLeadingTerm_powersDeterminant S1 pr.1 xS (fun l o => A1 l (by omega)) (u1_det fun a l => by
    rw [Matrix.of_apply]
    split_ifs
    · exact u1_up S1 (a := 1) (by omega) (by simpa using s2 _)
    · rw [map_pow (X.T.af _)]
      exact u1_up S1 l.2.le (S.pow_mem_pow (s1 _) _)) A2 jJ
  have A4 := u1_mul na (hasBoundedLeadingTerm_refl (y := m ^ p ^ (i + (n + 1))) (by simp [m1]) one_pos) (u1_mul na A3 (u1_pow na (A1 0 (by omega)) A))
  obtain ⟨dL, d1⟩ := u1_D sm gL
  obtain ⟨d2, d3⟩ := levelReduction_div re dL (d1.trans a1.2) mL m1
  have qL := div_mem dL mL
  have b1 : X.v (m ^ p ^ (i + (n + 1))) ≤ 1 := by simp [m1]
  have b2 : X.v ((X.D (m' / m) / m) ^ ((J + 1).choose 2 + A)) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ (X.v.nonneg _) d2
  have b3 := mul_le_one₀ b1 (X.v.nonneg _) b2
  rw [← map_mul] at b3
  have b4 := mul_le_one₀ b3 (X.v.nonneg _) w1
  rw [← map_mul] at b4
  have bL := mul_mem (pow_mem mL (p ^ (i + (n + 1)))) (pow_mem qL ((J + 1).choose 2 + A))
  have A5 := sc _ (hasBoundedLeadingTerm_of_reduction_eq re (mul_mem bL wL) b4 hL h1 (by
    rw [e, (re.1 _ bL w wL b3 w1).2.1, (re.1 _ (pow_mem mL _) _ (pow_mem qL _) b1 b2).2.1, levelReduction_pow re mL m1.le, levelReduction_pow re qL d2, d3, rw, (re.1 _ gL _ gL a1.2 a1.2).2.2.2]))
  obtain ⟨μ, u1, u2⟩ := G (R * (X.T.af (T ^ (0 + 1)).1 G₁ - G₁) ^ A) (u1_up S1 hi (by rw [pow_add]; exact Submodule.mul_mem_mul RS (S.pow_mem_pow (xS 0) A))) ‖κ‖ (n + 1) _ fun _ => ⟨ck, u1_tr na (by
    convert A4 using 1
    · rw [e5, one_mul, zero_add, pow_one]
    · rw [pow_add p]; ring
    · rw [e4, zero_add, pow_one]
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring) A5⟩
  exact ⟨μ, u1, u2 ()⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
