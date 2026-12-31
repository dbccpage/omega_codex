import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part43

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Subgroup ProPGrothendieck.CurveTowers.T.K
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {b c : ℝ} {ζ : ℕ → Qb p}
theorem af_eq_of_af_eq_of_stabilizer_le {U : Subgroup Y.Q} {y f : T.KK} (h : ∀ d ∈ U, T.af d y = y → T.af d f = f) {a a' : Y.Q} (m : a ∈ U) (m' : a' ∈ U) (e : T.af a y = T.af a' y) : T.af a f = T.af a' f := by
  have k : ∀ x, T.af (a⁻¹ * a') x = x ↔ T.af a' x = T.af a x := fun x => by rw [map_mul, map_inv]; exact (T.af a).symm_apply_eq
  exact ((k f).1 (h _ (mul_mem (inv_mem m) m') ((k y).2 e.symm))).symm
theorem prod_af_mem_fixedField {U : Subgroup Y.Q} {y f : T.KK} (h : ∀ d ∈ U, T.af d y = y → T.af d f = f) {ι : Type} [Fintype ι] {t : ι → Y.Q} (m : ∀ i, t i ∈ U) (su : ∀ u ∈ U, ∃ i, T.af (t i) y = T.af u y)
    (ij : ∀ i j, T.af (t i) y = T.af (t j) y → i = j) : ∏ i, T.af (t i) f ∈ fx (Qb p) T.af U := (tower_mem_fixedField_iff T _ _).2 fun d o => by
  choose φ k using fun i => su _ (mul_mem o (m i))
  rw [map_prod]
  refine Fintype.prod_bijective φ (Finite.injective_iff_bijective.1 fun i j e => ij i j ((T.af d).injective ?_)) _ _ fun i => ?_
  · have := (k i).symm.trans ((congrArg (fun i => T.af (t i) y) e).trans (k j))
    rwa [map_mul, map_mul] at this
  · rw [af_eq_of_af_eq_of_stabilizer_le h (m _) (mul_mem o (m i)) (k i), map_mul]; rfl
theorem af_pow_eq_pow_smul {d : Y.Q} {θ : Qb p} {y : T.KK} (e : T.af d y = θ • y) (n : ℕ) : T.af (d ^ n) y = θ ^ n • y := by
  induction n with
  | zero => simp
  | succ n o => rw [pow_succ, map_mul, RingAut.mul_apply, e, m2_lin, o, smul_smul, pow_succ']
theorem exists_action_eq_primitiveRoot_pow_smul {U : Subgroup Y.Q} {y : T.KK} (y0 : y ≠ 0) (h : y ^ p ∈ fx (Qb p) T.af U) {θ : Qb p} (t : IsPrimitiveRoot θ p) {a} (o : a ∈ U) : ∃ i < p, T.af a y = θ ^ i • y := by
  obtain ⟨i, l, e⟩ := (t.map_of_injective (algebraMap _ T.KK).injective).eq_pow_of_pow_eq_one (ξ := T.af a y / y) (by
    rw [div_pow, ← map_pow, (tower_mem_fixedField_iff T _ _).1 h a o, div_self (pow_ne_zero _ y0)])
  exact ⟨i, l, by rw [Algebra.smul_def, map_pow, e, div_mul_cancel₀ _ y0]⟩
variable (lu : SmoothLayersFormModPower) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (c0 : 99 / 100 ≤ c) (c1 : c ≤ 1) (b0 : 0 ≤ b) (bc : b < c)
  (mp : ∀ (L : IntermediateField (Qb p) T.KK) θ η G y z σ (r : ℝ), IsRadicialStep v D L θ η G y z σ → v (D G) ^ 20 * ‖θ - 1‖ ^ 20 ≤ r ^ 20 * p → ∀ f ∈ L⟮y⟯, ∀ n, n = ∏ i ∈ Finset.range p, (σ ^ i) f →
    v (D n / n) ≤ r → v (p * D y / y) ≤ r → v ((p * D f / f) ^ p - (p * D y / y) ^ (p - 1) * (D n / n)) ≤ (b * r) ^ p)
include lu na vc z c0 c1 b0 bc mp
theorem logDeriv_pow_sub_norm_lt_radicial_tower {y : T.KK} (y0 : y ≠ 0) (a : ℕ) : ∀ (U : OpenSubgroup Y.Q) s ξ, IsSmoothWithCoordinate v D (fx _ T.af U) s → y ^ p ^ a ∈ fx (Qb p) T.af U → ξ = p ^ a * D y / y → c * ‖ζ 1 - 1‖ * v (D s) ≤ v ξ →
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Y.Q), Fintype.card ι = p ^ a ∧ (∀ i, t i ∈ U.toSubgroup ∧ t i ∈ DistinguishedElements T v) ∧ (∀ u ∈ U.toSubgroup, ∃ i, T.af (t i) y = T.af u y) ∧ (∀ i j, T.af (t i) y = T.af (t j) y → i = j) ∧
      ∀ ρ > 0, c * ρ ≤ v ξ → c * v ξ ≤ ρ → ∀ f n, (∀ d ∈ U.toSubgroup, T.af d y = y → T.af d f = f) → n = ∏ i, T.af (t i) f → v (D n / n) ≤ ρ →
        v ((p ^ a * D f / f) ^ p ^ a - ξ ^ (p ^ a - 1) * (D n / n)) < v ξ ^ (p ^ a - 1) * ρ := by
  have pp := hp.out
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  obtain ⟨p0, -⟩ := absoluteValue_prime_pos_le_half vc
  induction a with
  | zero =>
    refine fun U s ξ _ h _ _ => ⟨Unit, inferInstance, fun _ => 1, by simp, fun _ => ⟨one_mem _, fun x _ => by simp⟩, fun u o => ⟨(), ?_⟩, fun _ _ _ => rfl, fun ρ r0 _ _ f n _ e _ => by simpa [e] using r0⟩
    simpa using ((tower_mem_fixedField_iff T _ _).1 h u o).symm
  | succ a ih =>
    intro U s ξ sm yU hξ lo
    obtain ⟨⟨I, eI, -, -⟩, -, ls, -⟩ := lu p Y T v D ζ U s na vc z sm
    obtain ⟨ξ₁, h1⟩ : ∃ ξ₁, ξ₁ = p ^ a * D y / y := ⟨_, rfl⟩
    obtain rfl : ξ = p * ξ₁ := by rw [hξ, h1]; ring
    obtain ⟨x, hx⟩ : ∃ x, x = y ^ p ^ a := ⟨_, rfl⟩
    have x0 : x ≠ 0 := hx ▸ pow_ne_zero _ y0
    have dx : D x / x = ξ₁ := by rw [hx, m2_dp D y (pow_ne_zero _ pp.ne_zero), Nat.cast_pow, h1]
    have xy : ∀ u u', T.af u y = T.af u' y → T.af u x = T.af u' x := fun u u' e => by rw [hx, map_pow, map_pow, e]
    rw [pow_succ, pow_mul, ← hx] at yU
    obtain ⟨W, hW⟩ : ∃ W : OpenSubgroup Y.Q, ∀ d, d ∈ W.toSubgroup ↔ d ∈ U.toSubgroup ∧ T.af d x = x := ⟨U ⊓ ⟨(MulAction.stabilizer _ x).comap T.af, T.lin.2 _⟩, fun _ => Iff.rfl⟩
    have le : W.toSubgroup ≤ U.toSubgroup := fun d o => ((hW d).1 o).1
    have xW : x ∈ fx (Qb p) T.af W := (tower_mem_fixedField_iff T _ _).2 fun d o => ((hW d).1 o).2
    obtain ⟨d, dI, dU, e⟩ : ∃ d ∈ I, d ∈ U.toSubgroup ∧ T.af d x = ζ 1 • x := by
      obtain ⟨d, dI, dU, n⟩ : ∃ d ∈ I, d ∈ U.toSubgroup ∧ T.af d x ≠ x := by
        by_contra! o
        have := abv_mul_logDeriv_le_abv_mul_deriv ((ls W le).2 fun d m => (hW d).2 ⟨m.2, o d (eI.ge m.1) m.2⟩) xW p
        rw [dx, map_mul _ _ (D s)] at this
        exact ((mul_lt_mul_of_pos_right (val_prime_eq_norm_sub_one_pow_and_lt vc z1 c0).2 (v.pos sm.2.2.2.1)).trans_le lo).not_ge this
      obtain ⟨i, l, e⟩ := exists_action_eq_primitiveRoot_pow_smul x0 yU z1 dU
      obtain ⟨j, -, q⟩ := (z1.pow_of_coprime i (Nat.coprime_of_lt_prime (fun o => n (by simp [e, o])) l pp).symm).eq_pow_of_pow_eq_one z1.pow_eq_one
      exact ⟨d ^ j, pow_mem dI j, pow_mem dU j, q ▸ af_pow_eq_pow_smul e j⟩
    have dn := af_pow_eq_pow_smul e
    obtain ⟨σ, hσ⟩ : ∃ σ : T.KK ≃ₐ[fx (Qb p) T.af U] T.KK, ∀ a, σ a = T.af d a := ⟨AlgEquiv.ofRingEquiv (f := T.af d) fun a => (tower_mem_fixedField_iff T _ _).1 a.2 _ dU, fun _ => rfl⟩
    have sn : ∀ (n : ℕ) a, (σ ^ n) a = T.af (d ^ n) a := fun n => by
      induction n with
      | zero => simp
      | succ n o => exact fun a => by rw [pow_succ, pow_succ, map_mul, RingAut.mul_apply, AlgEquiv.mul_apply, o, hσ]
    obtain ⟨-, -, -, -, -, -, ad, -⟩ := m2_grp z U W yU (fun o => z1.ne_one pp.one_lt (smul_left_injective _ x0 ((e.symm.trans ((tower_mem_fixedField_iff T _ _).1 o d dU)).trans (one_smul _ x).symm)))
      (fun d => (hW d).trans (and_iff_right d.2)) le
    obtain ⟨w, w1, w2, w3⟩ := logDeriv_pow_sub_norm_lt_radicial_step na vc z1 c0 c1 sm ((hσ x).trans e) x0 yU (by rwa [mul_div_assoc, dx]) ad b0 bc fun η G y z r => mp _ _ η G y z σ r
    rw [mul_div_assoc, dx] at w3
    obtain ⟨ι, _, t, cd, tm, su, ij, es⟩ := ih W w ξ₁ w1 (hx ▸ xW) h1 (le_of_mul_le_mul_left (by
      rw [mul_left_comm, ← map_mul v _ ξ₁]
      exact (mul_le_mul_of_nonneg_left w2 (by positivity)).trans lo) p0)
    have tx : ∀ (i : ℕ) j, T.af (d ^ i * t j) x = ζ 1 ^ i • x := fun i j => by rw [map_mul, RingAut.mul_apply, ((hW _).1 (tm j).1).2, dn]
    refine ⟨Fin p × ι, inferInstance, fun i => d ^ i.1.1 * t i.2, by simp [cd, pow_succ'], fun i => ⟨mul_mem (pow_mem dU _) (le (tm _).1), eI.le (mul_mem (pow_mem dI _) (eI.ge (tm _).2))⟩, fun u o => ?_, fun i j q => ?_,
      fun ρ r0 l1 l2 f n hf hn nr => ?_⟩
    · obtain ⟨i, l, q⟩ := exists_action_eq_primitiveRoot_pow_smul x0 yU z1 o
      obtain ⟨j, k⟩ := su ((d ^ i)⁻¹ * u) ((hW _).2 ⟨mul_mem (inv_mem (pow_mem dU i)) o, by rw [map_mul, map_inv]; exact (T.af _).symm_apply_eq.2 (q.trans (dn i).symm)⟩)
      refine ⟨(⟨i, l⟩, j), ?_⟩
      rw [map_mul, RingAut.mul_apply, k, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
    · have e1 : i.1 = j.1 := Fin.ext (z1.pow_inj i.1.2 j.1.2 (smul_left_injective _ x0 ((tx _ _).symm.trans ((xy _ _ q).trans (tx _ _)))))
      refine Prod.ext e1 (ij _ _ ((T.af (d ^ j.1.1)).injective ?_))
      simpa only [e1, map_mul, RingAut.mul_apply] using q
    have hf' : ∀ u ∈ W.toSubgroup, T.af u y = y → T.af u f = f := fun u o => hf u (le o)
    obtain ⟨g, hg⟩ : ∃ g, g = ∏ j, T.af (t j) f := ⟨_, rfl⟩
    have E := w3 ρ r0 l1 l2 g (hg ▸ prod_af_mem_fixedField hf' (fun j => (tm j).1) su ij) n (by
      rw [hn, Fintype.prod_prod_type, Finset.prod_range]
      simp only [sn, hg, map_prod, map_mul, RingAut.mul_apply]) nr
    have c2 : 0 < c := by linarith
    have R0 : 0 < v (p * ξ₁) := (mul_pos c2 r0).trans_le l1
    obtain ⟨κ, k0, hk⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ^ p = v (p * ξ₁) ^ (p - 1) * ρ := ⟨_, Real.rpow_pos_of_pos (by positivity) _, Real.rpow_inv_natCast_pow (by positivity) pp.ne_zero⟩
    have cp : c ^ p ≤ c := pow_le_of_le_one c2.le c1 pp.ne_zero
    have g1 : v (p * D g / g) ≤ κ := le_of_pow_le_pow_left₀ pp.ne_zero k0.le (by
      rw [← map_pow, hk]
      exact absoluteValue_le_of_sub_le na E.le (by rw [map_mul v _ (D n / n), map_pow]; gcongr))
    have a1 : c * κ ≤ v (p * ξ₁) := le_of_pow_le_pow_left₀ pp.ne_zero R0.le (by
      rw [mul_pow, hk, mul_left_comm, ← pow_sub_one_mul pp.ne_zero (v _)]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right cp r0.le).trans l1) (by positivity))
    have a2 : c * v (p * ξ₁) ≤ κ := le_of_pow_le_pow_left₀ pp.ne_zero k0.le (by
      rw [mul_pow, hk, ← pow_sub_one_mul pp.ne_zero (v _), mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right cp R0.le).trans l2) (by positivity))
    have E1 := mul_lt_mul_of_pos_left (es (κ / v p) (div_pos k0 p0) (by rwa [← mul_div_assoc, div_le_iff₀' p0, ← map_mul]) (by rwa [le_div_iff₀' p0, mul_left_comm, ← map_mul]) f g hf' hg
      (by rwa [le_div_iff₀' p0, ← map_mul, ← mul_div_assoc])) (pow_pos p0 (p ^ a))
    obtain ⟨k, hk'⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_ne_zero a pp.ne_zero)
    have ek : p ^ (a + 1) - 1 = k * p + (p - 1) := by have := pp.pos; rw [pow_succ, hk', add_mul, one_mul]; omega
    rw [show (p : T.KK) ^ (a + 1) * D f / f = p * (p ^ a * D f / f) by ring, ek, pow_succ p a, pow_mul]
    generalize (p : T.KK) ^ a * D f / f = μ at E1 ⊢
    rw [hk'] at E1 ⊢
    rw [add_tsub_cancel_right, ← map_pow, ← map_mul, show (p : T.KK) ^ (k + 1) * (μ ^ (k + 1) - ξ₁ ^ k * (D g / g)) = (p * μ) ^ (k + 1) - (p * ξ₁) ^ k * (p * D g / g) by ring,
      show v (p ^ (k + 1)) * (v ξ₁ ^ k * (κ / v p)) = v (p * ξ₁) ^ k * κ by rw [map_pow, map_mul]; field_simp; ring] at E1
    have E2 := val_pow_sub_pow_lt_pow na E1 (by rw [map_mul v _ (_ / g), map_pow]; gcongr) (n := p)
    rw [mul_pow _ (_ / g), mul_pow _ κ, hk, ← pow_mul (p * ξ₁) k p, ← pow_mul (v _) k p] at E2
    rw [pow_add (p * ξ₁) (k * p), pow_add (v _) (k * p), mul_assoc ((p * ξ₁) ^ (k * p)), mul_assoc (v _ ^ (k * p)), ← sub_add_sub_cancel _ ((p * ξ₁) ^ (k * p) * (p * D g / g) ^ p), ← mul_sub]
    refine et_alt na E2 ?_
    rw [map_mul v (_ ^ _), map_pow]
    exact mul_lt_mul_of_pos_left E (pow_pos R0 _)
omit lu na vc z c0 c1 b0 bc mp hp
theorem normLiftsInCyclicLayer_of (lu : ProPGrothendieck.CurveTowers.T.K.SmoothLayersFormModPower) (mp : ProPGrothendieck.CurveTowers.T.K.MeanOfTwoForms) : NormLiftsInCyclicLayer := by
  intro q
  obtain ⟨b, b1, mp⟩ := mp q
  obtain ⟨c, bc, c1⟩ := exists_between (max_lt (max_lt b1 one_pos) (by norm_num : (99 / 100 : ℝ) < 1))
  refine ⟨c, c1, ?_⟩
  intro p hp Y T v D ζ U s na vc z sm pq N a e ξ ξ' ρ ρ' O _ y yN fk yU hξ hO kl ld x1 l1 l2 l3 r0 hr
  have pp := hp.out
  have c0 := (le_max_right _ _).trans bc.le
  obtain ⟨p0, p1⟩ := absoluteValue_prime_pos_le_half vc
  have R0 : 0 < v ξ := lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (norm_sub_one_pos_and_lt_one (by simpa using (z 1).1 : IsPrimitiveRoot (ζ 1) p)).1) (v.pos sm.2.2.2.1)) l3
  have ρ0 : 0 < ρ := lt_of_lt_of_le (mul_pos (by linarith) R0) l2
  have y0 : y ≠ 0 := fun o => R0.ne' (by simp [hξ, o])
  obtain ⟨ι, _, t, cd, tm, su, ij, es⟩ := logDeriv_pow_sub_norm_lt_radicial_tower (b := max b 0) lu na vc z c0 c1.le (le_max_right _ _) ((le_max_left _ _).trans_lt bc) (fun L θ η G y w σ r h1 h2 f m n hn h3 h4 =>
    (mp p _ v D L Y.odd na vc pq θ η G y w σ r h1 h2 f m n hn h3 h4).trans ((pp.odd_of_ne_two Y.odd).strictMono_pow.monotone (mul_le_mul_of_nonneg_right (le_max_left _ _) ((v.nonneg _).trans h3)))) y0 a U s ξ sm yU hξ l3
  obtain ⟨⟨I, eI, -, -⟩, -, ls, -⟩ := lu p Y T v D ζ U s na vc z sm
  have qe : ∀ a b : U.toSubgroup, (a : U.toSubgroup ⧸ O) = b ↔ T.af b y = T.af a y := fun a b => by
    rw [QuotientGroup.eq, hO, coe_mul, map_mul, coe_inv, map_inv]
    exact (T.af a).symm_apply_eq
  have bj : Function.Bijective fun i => ((⟨t i, (tm i).1⟩ : U.toSubgroup) : U.toSubgroup ⧸ O) :=
    ⟨fun i j o => ij _ _ ((qe _ _).1 o).symm, QuotientGroup.mk_surjective.forall.2 fun u => (su u u.2).imp fun i o => (qe _ _).2 o.symm⟩
  have mO : ∀ d, d ∈ O.map U.toSubgroup.subtype ↔ d ∈ U.toSubgroup ∧ T.af d y = y := fun d => ⟨fun ⟨u, m, o⟩ => o ▸ ⟨u.2, (hO u).1 m⟩, fun o => ⟨⟨d, o.1⟩, (hO _).2 o.2, rfl⟩⟩
  have oO : IsOpen (O.map U.toSubgroup.subtype : Set Y.Q) := (Set.ext mO : (O.map U.toSubgroup.subtype : Set Y.Q) = (U : Set Y.Q) ∩ {d | T.af d y = y}) ▸ U.isOpen.inter (T.lin.2 y)
  have nO : ∀ d ∈ N, T.af d y = y := (tower_mem_fixedField_iff T _ _).1 yN
  refine ⟨by rw [index, ← Nat.card_eq_of_bijective _ bj, Nat.card_eq_fintype_card, cd], fun u m => ?_, ?_⟩
  · obtain ⟨i, o⟩ := su u⁻¹ (inv_mem m)
    refine ⟨(t i)⁻¹, eI.le (inv_mem (eI.ge (tm i).2)), (mO _).2 ⟨mul_mem m (inv_mem (inv_mem (tm i).1)), ?_⟩⟩
    rw [inv_inv, map_mul, RingAut.mul_apply, o, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply]
  obtain ⟨l, lc, lN, rfl⟩ := fk _ le_rfl O e U.isOpen ((Set.ext hO : (O : Set U.toSubgroup) = Subtype.val ⁻¹' {d | T.af d y = y}) ▸ (T.lin.2 y).preimage continuous_subtype_val) (fun d o => (hO d).2 (nO _ o)) kl
  obtain ⟨e', he⟩ : ∃ e' : O.map U.toSubgroup.subtype →* Multiplicative ℤ_[p], ∀ d, e' d = l ⟨⟨d.1, ((mO _).1 d.2).1⟩, (hO _).2 ((mO _).1 d.2).2⟩ := ⟨⟨⟨_, l.map_one⟩, fun a b => l.map_mul ⟨⟨a.1, _⟩, _⟩ ⟨⟨b.1, _⟩, _⟩⟩, fun _ => rfl⟩
  have ec : Continuous e' := (funext he : ⇑e' = _) ▸ lc.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)
  obtain ⟨s', sm'⟩ := (ls ⟨_, oO⟩ (map_subtype_le O)).1
  have lO := (lu p Y T v D ζ ⟨_, oO⟩ s' na vc z sm').2.2.2 e'
  have r1 := div_pos r0 (pow_pos p0 a)
  obtain ⟨M, h1, h2⟩ := ((eventually_pow_mul_lt (p1.trans_lt (by norm_num)) (D s') r1).and ld.2).exists
  obtain ⟨⟨g, kg⟩, lg⟩ := lO M ec
  have tf := act_prod_eq_transfer_mul_prod (T.af.comp U.toSubgroup.subtype) O l ((algebraMap _ T.KK).toMonoidHom.comp (g2c (z M).1.1)) (fun a b => T.lin.1 _ _) (w := g)
    (fun a => (kg.2 ⟨a.1.1, mem_map_of_mem _ a.2⟩).trans (by rw [he]; exact Algebra.smul_def _ _)) _ (bj.comp (Fintype.equivFin ι).symm.bijective)
  have ep : ∏ i, T.af (t ((Fintype.equivFin ι).symm i)) g = ∏ i, T.af (t i) g := Equiv.prod_comp (Fintype.equivFin ι).symm fun i => T.af (t i) g
  have kn : Km T ζ l.transfer M (∏ i, T.af (t i) g) := ⟨Finset.prod_ne_zero_iff.2 fun n _ => (map_ne_zero _).2 kg.1, fun a => ep ▸ (tf a).trans (Algebra.smul_def _ _).symm⟩
  have h3 := h2 _ kn
  generalize hn : ∏ i, T.af (t i) g = n at h3
  have P0 := pow_ne_zero M pp.ne_zero
  have E := es ρ ρ0 l1 l2 (g ^ p ^ M) (n ^ p ^ M) (fun d o k => (tower_mem_fixedField_iff T _ _).1 (pow_mem_fixedField_of_kummerRoot z kg) d ((mO d).2 ⟨o, k⟩)) (by rw [← hn, ← Finset.prod_pow]; simp only [map_pow])
    (by rw [m2_dp D n P0, Nat.cast_pow]; exact absoluteValue_le_of_sub_le na h3.le x1)
  rw [mul_div_assoc, m2_dp D n P0, m2_dp D g P0, Nat.cast_pow] at E
  refine ⟨l, e', p ^ a * (p ^ M * D g / g), rfl, fun d d' o => ?_, ⟨fun d o => (mO d).2 ⟨kl.1 o, nO d o⟩, ec, fun d o => (he d).trans (lN _ o)⟩, ?_, ?_⟩
  · rw [he]
    exact congrArg l (Subtype.ext (Subtype.ext o))
  · have := (lead_pow_prime_pow_iff vc z (O := ⟨_, oO⟩) a).2 (lg _ g kg h1)
    rwa [mul_div_cancel₀ _ (pow_pos p0 a).ne'] at this
  · rw [hr, ← sub_add_sub_cancel _ (ξ ^ (p ^ a - 1) * (p ^ M * D n / n)), ← mul_sub]
    refine et_alt na E ?_
    rw [map_mul, map_pow]
    exact mul_lt_mul_of_pos_left h3 (pow_pos R0 _)
end ProPGrothendieck.CurveTowers.W
