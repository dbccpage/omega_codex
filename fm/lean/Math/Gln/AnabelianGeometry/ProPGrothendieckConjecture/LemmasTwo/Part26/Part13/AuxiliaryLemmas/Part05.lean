import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.AuxiliaryLemmas.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.M
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt)
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm ClassKillsSubgroup KillingClassForms)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel SetSubgroupPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {ζ : ℕ → Qb p}
theorem u1_nf {W : Subgroup X.P} (n : W.Normal) {a} (h : a ∈ fx (Qb p) X.T.af W) (d : X.P) : X.T.af d a ∈ fx (Qb p) X.T.af W := (tower_mem_fixedField_iff X.T _ _).2 fun u m => by
  rw [← towerAction_mul_apply, show u * d = d * (d⁻¹ * u * d) by group, towerAction_mul_apply, (tower_mem_fixedField_iff X.T _ _).1 h _ (n.conj_mem' u m d)]
theorem hasBoundedLeadingTerm_conjValuation {W : Subgroup X.P} (o : SetSubgroupPairCondition (X.DecompositionSet₂ X.v) W ⊤) {K x y} (a : x ∈ fx (Qb p) X.T.af W) (b : y ∈ fx (Qb p) X.T.af W) (h : HasBoundedLeadingTerm X.v K x y) (s : X.P) : HasBoundedLeadingTerm (cv X s) K x y :=
  ⟨(conjValuation_eq_of_mem_fixedField o (sub_mem a b) s).trans_lt h.1, (conjValuation_eq_of_mem_fixedField o b s).trans_le h.2⟩
theorem u1_sc {K x y} (h : HasBoundedLeadingTerm X.v K x y) {c : Qb p} (c0 : c ≠ 0) : HasBoundedLeadingTerm X.v (‖c‖ * K) (c • x) (c • y) := by
  simpa only [Algebra.smul_def] using u1_mul X.gd.1 (hasBoundedLeadingTerm_refl (X.gd.2.1 c).le (norm_pos_iff.2 c0)) h
theorem logDeriv_pow_prime₂ {a : X.T.KK} (a0 : a ≠ 0) : X.D (a ^ p) / a ^ p = p * X.D a / a := by
  obtain ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
  have : a ^ p = a ^ (p - 1) * a := by rw [← pow_succ]; congr 1; omega
  rw [X.D.leibniz_pow, this, smul_eq_mul, nsmul_eq_mul]
  field_simp
theorem isPrimitiveRoot_pow_appr_of_not_dvd {θ : Qb p} {n : ℕ} (h : IsPrimitiveRoot θ (p ^ (n + 1))) {x : ℤ_[p]} (o : ¬ (p : ℤ_[p]) ∣ x) : IsPrimitiveRoot (θ ^ x.appr (n + 1)) (p ^ (n + 1)) :=
  h.pow_of_coprime _ ((hp.out.coprime_iff_not_dvd.2 fun e => o (by
    simpa using dvd_add ((dvd_pow_self _ n.succ_ne_zero).trans (g2_as x (n + 1))) (Nat.cast_dvd_cast (α := ℤ_[p]) e))).symm.pow_right _)
variable (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {V : OpenSubgroup X.P} {τ : V.toSubgroup →* Multiplicative ℤ_[p]} {m y : X.T.KK}
  (sm : IsSmoothWithCoordinate X.v X.D (fx (Qb p) X.T.af V.toSubgroup) X.x) (km : Km X.T ζ τ 1 y) (hm : m = p * X.D y / y) (m1 : X.v m = 1) (ct : Continuous τ)
include sm in
theorem u1_D {a} (h : a ∈ fx (Qb p) X.T.af V.toSubgroup) : X.D a ∈ fx (Qb p) X.T.af V.toSubgroup ∧ X.v (X.D a) ≤ X.v a := by
  simpa [X.gd.2.2.1] using sm.2.2.2.2 a h
include z
theorem rootOfUnity_succ_pow_eq_first (n : ℕ) : ζ (n + 1) ^ p ^ n = ζ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, (z _).2, ih]
theorem rootOfUnity_pow_appr_character_pow (n N : ℕ) (d : V.toSubgroup) : ζ n ^ (τ (d ^ N)).toAdd.appr n = (ζ n ^ (τ d).toAdd.appr n) ^ N := by
  rw [map_pow]
  exact map_pow (g2c (z n).1.1) _ N
include sm km hm ct
theorem exists_root_generating_level_succ (n : ℕ) : ∃ u f, Km X.T ζ τ (n + 1) u ∧ u ^ p ^ (n + 1) = f ∧ f ∈ fx (Qb p) X.T.af V.toSubgroup ∧ X.v (X.D f / f - m) < 1 ∧
    ∀ G, (∀ d ∈ LevelSubgroupAt τ (n + 1), X.T.af d.1 G = G) → G ∈ (fx (Qb p) X.T.af V.toSubgroup)⟮u⟯ := by
  obtain ⟨u, k⟩ := H.exists_kummer_root_of_isPrimitiveRoot z ct (n + 1)
  refine ⟨u, _, k, rfl, (tower_mem_fixedField_iff X.T _ _).2 fun d o => ?_, ?_, fun G h => ?_⟩
  · rw [map_pow, k.2 ⟨d, o⟩, smul_pow, ← pow_mul, mul_comm, pow_mul, (z _).1.1, one_pow, one_smul]
  · have c : u ^ p ^ n / y ∈ fx (Qb p) X.T.af V.toSubgroup := (tower_mem_fixedField_iff X.T _ _).2 fun d o => by
      rw [map_div₀, map_pow, k.2 ⟨d, o⟩, km.2 ⟨d, o⟩, smul_pow, ← pow_mul, mul_comm, pow_mul, rootOfUnity_succ_pow_eq_first z,
        g2_ap (z 1).1.1 ((pow_dvd_pow _ (Nat.le_add_left 1 n)).trans (g2_as _ (n + 1))), Algebra.smul_def, Algebra.smul_def, mul_div_mul_left]
      exact (map_ne_zero _).2 (pow_ne_zero _ ((z 1).1.ne_zero (pow_pos hp.out.pos 1).ne'))
    have c0 : u ^ p ^ n / y ≠ 0 := div_ne_zero (pow_ne_zero _ k.1) km.1
    have y0 := km.1
    have e : u ^ p ^ (n + 1) = (u ^ p ^ n / y * y) ^ p := by rw [div_mul_cancel₀ _ y0, pow_succ, pow_mul]
    rw [e]
    generalize u ^ p ^ n / y = b at c c0
    rw [logDeriv_pow_prime₂ (mul_ne_zero c0 y0), hm, X.D.leibniz, show p * (b • X.D y + y • X.D b) / (b * y) - p * X.D y / y = p * (X.D b / b) by
      simp only [smul_eq_mul]; field_simp; ring, map_mul, map_div₀]
    exact mul_lt_one_of_nonneg_of_lt_one_left (X.v.nonneg _) (H.val_prime_pos_and_lt_one tower_value_normalized).2 (div_le_one_of_le₀ (u1_D sm c).2 (X.v.nonneg _))
  · obtain ⟨-, -, -, _, a, -⟩ := Z.towerLayersStatement_holds p X V _ rfl
    rw [← InfiniteGalois.fixedField_fixingSubgroup _⟮u⟯]
    refine (mem_fixedField_iff _ _).2 fun σ o => ?_
    obtain ⟨d, b, e⟩ := a σ
    have w := (IntermediateField.mem_fixingSubgroup_iff _ _).1 o u (mem_adjoin_simple_self _ u)
    rw [e, k.2 ⟨d, b⟩, Algebra.smul_def, mul_eq_right₀ k.1, map_eq_one_iff _ (RingHom.injective _)] at w
    exact (e G).trans (h ⟨d, b⟩ ((H.mem_level_iff_pow_dvd₂ _ _ _).2 ((g2_c1 (z _).1 _).1 w)))
include m1
theorem leadingTerm_det_conjugate_powers_on_level (dd : GoodReductionTowerFrames.DD) {k E : Type} [Field k] [Field E] [Algebra k E] {ρ : Qb p → k} {δ : Derivation k E E} {r : X.T.KK → E} (rc : CurvesPositiveChar.IsConstantResidueMap ρ) (re : CurvesPositiveChar.IsResidueFieldOf X.v X.D (fx (Qb p) X.T.af V.toSubgroup) ρ δ r)
    (n : ℕ) (d : V.toSubgroup) {θ : Qb p} (e : ζ (n + 1) ^ (τ d).toAdd.appr (n + 1) = θ) {g G} (gL : g ∈ fx (Qb p) X.T.af V.toSubgroup) (fG : ∀ d ∈ LevelSubgroupAt τ (n + 1), X.T.af d.1 G = G) (aG : HasBoundedLeadingTerm X.v 1 (G ^ p ^ (n + 1)) g) :
    (θ ≠ 1 → HasBoundedLeadingTerm X.v (‖θ - 1‖ ^ p ^ (n + 1)) ((X.T.af d.1 G - G) ^ p ^ (n + 1)) ((θ - 1) ^ p ^ (n + 1) • (X.D g / m))) ∧
    ∀ (j : ℕ) (κ b : Qb p) (t : E →ₐ[k] PowerSeries E) H h w, κ = (Matrix.vandermonde fun i : Fin (j + 1) => θ ^ i.1).det → (p : ℝ)⁻¹ < ‖κ‖ → CurvesPositiveChar.IsDiagonalExpansion (r g) t → (∀ d ∈ LevelSubgroupAt τ (n + 1), X.T.af d.1 H = H) →
      h ∈ fx (Qb p) X.T.af V.toSubgroup → w ∈ fx (Qb p) X.T.af V.toSubgroup → X.v h ≤ 1 → X.v w ≤ 1 → X.v (H ^ p ^ (n + 1) - b ^ p ^ (n + 1) • h) < ‖b ^ p ^ (n + 1)‖ → r w = PowerSeries.coeff j (t (r h)) →
      HasBoundedLeadingTerm X.v (‖b ^ p ^ (n + 1)‖ * ‖κ‖ ^ p ^ (n + 1)) ((Matrix.of fun i l : Fin (j + 1) => X.T.af (d.1 ^ i.1) (if l = Fin.last j then H else G ^ l.1)).det ^ p ^ (n + 1))
        ((b * κ) ^ p ^ (n + 1) • ((X.D g / m) ^ (j + 1).choose 2 * w)) := by
  obtain ⟨u, f, ku, uf, fL, fm, ad⟩ := exists_root_generating_level_succ z sm km hm ct n
  have na := X.gd.1
  obtain ⟨i, hi⟩ : ∃ i : V.toSubgroup →* (X.T.KK ≃ₐ[fx (Qb p) X.T.af V.toSubgroup] X.T.KK), ∀ q a, i q a = X.T.af q.1 a :=
    ⟨.mk' (fun q => .ofRingEquiv (f := X.T.af q.1) fun a => (tower_mem_fixedField_iff X.T _ _).1 a.2 _ q.2) fun q r => AlgEquiv.ext fun a => towerAction_mul_apply _ _ a, fun _ _ => rfl⟩
  obtain ⟨f1, f2⟩ := u1_inv na fm m1
  have a1 : HasBoundedLeadingTerm X.v 1 (X.D g / (X.D f / f)) (X.D g / m) := by
    simpa only [mul_one, div_eq_mul_inv] using u1_mul na (hasBoundedLeadingTerm_refl ((u1_D sm gL).2.trans aG.2) one_pos) f2
  obtain ⟨d1, d2⟩ := dd p _ X.v X.D _ X.odd na X.gd.2.1 X.x k E ρ δ r (n + 1) _ u f (i d) θ g sm X.gd.2.2.1 rc re rfl uf fL f1 (by rw [hi, ku.2, e]) gL aG.2 G (ad G fG) aG.1
  generalize hq : p ^ (n + 1) = q at *
  have q0 : q ≠ 0 := hq ▸ (pow_pos hp.out.pos _).ne'
  refine ⟨fun o => ?_, fun j κ b t H h w e1 e2 ty fH hL wL h1 w1 aH rw => ?_⟩
  · have := u1_sc a1 (pow_ne_zero q (sub_ne_zero.2 o))
    rw [mul_one, norm_pow] at this
    exact u1_tr na ⟨hi d G ▸ d1 o, u1_le na this⟩ this
  have b0 : b ^ q ≠ 0 := norm_pos_iff.1 ((X.v.nonneg _).trans_lt aH)
  have b1 : b ≠ 0 := fun o => b0 (by rw [o, zero_pow q0])
  have k0 : κ ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by positivity) e2)
  have a2 := u1_sc (u1_mul na (u1_pow na a1 ((j + 1).choose 2)) (hasBoundedLeadingTerm_refl w1 one_pos)) (pow_ne_zero q k0)
  rw [one_pow, mul_one, mul_one, norm_pow] at a2
  have a3 := d2 j κ t e1 e2 ty (b⁻¹ • H) (ad _ fun d o => by rw [towerAction_smul, fH d o]) h hL w wL h1 w1 (by
    rw [show (b⁻¹ • H) ^ q - h = (b ^ q)⁻¹ • (H ^ q - b ^ q • h) by rw [smul_sub, inv_smul_smul₀ b0, smul_pow, inv_pow], Algebra.smul_def, map_mul, X.gd.2.1, norm_inv]
    exact inv_mul_lt_one₀ (norm_pos_iff.2 b0) |>.2 aH) rw
  convert u1_sc (u1_tr na ⟨a3, u1_le na a2⟩ a2) b0 using 1
  · rw [← smul_pow, Algebra.smul_def, show algebraMap _ X.T.KK b = ∏ l : Fin (j + 1), if l = Fin.last j then algebraMap _ X.T.KK b else 1 by simp, ← Matrix.det_mul_row]
    congr 2
    ext a l
    simp only [Matrix.of_apply, ← map_pow i, hi]
    split_ifs
    · rw [towerAction_smul, ← Algebra.smul_def, smul_inv_smul₀ b1]; rfl
    · rw [one_mul]; rfl
  · rw [mul_pow, mul_smul]
end ProPGrothendieck.MotivicMarkedExtensions.T1.M
