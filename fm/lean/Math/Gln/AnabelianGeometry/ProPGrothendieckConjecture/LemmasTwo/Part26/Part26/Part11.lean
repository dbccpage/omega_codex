import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_prime_pow_dvd_of_norm_zpow_eq {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (ne : l ≠ p) {g : padicAbsGaloisGroup p} {π : ℝ} (h : ∀ e ≠ 0, g e = e → ∃ (k : ℕ) (n : ℤ), ‖e‖ ^ p ^ k = π ^ n) (π0 : 0 ≤ π) {c : Qb p} (c0 : c ≠ 0) (c1 : ‖c‖ < 1) {r R : ℕ} (r0 : r ≠ 0) (hr : (g ^ r) c = c)
    (R0 : R ≠ 0) (k : ℕ) : ∃ j : ℕ, ∀ (a : ℤ) (m : ℕ) d, (g ^ (R * m)) d = d → ‖c‖ ^ a = ‖d‖ ^ l ^ j → (l : ℤ) ^ k ∣ a * m := by
  have vl : ∀ r (e : Qb p), e ≠ 0 → (g ^ r) e = e → ∃ (k : ℕ) (n : ℤ), ‖e‖ ^ (r * p ^ k) = π ^ n := fun r e e0 o => by
    obtain ⟨k, n, q⟩ := h (∏ i ∈ Finset.range r, (g ^ i) e) (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 e0) (mul_right_cancel₀ e0 (by
      have := Finset.prod_range_succ' (fun i => (g ^ i) e) r
      rw [Finset.prod_range_succ, o] at this
      rw [this, map_prod]; simp [pow_succ']))
    refine ⟨k, n, by rw [pow_mul, ← q, norm_prod, Finset.prod_congr rfl fun i _ => show ‖(g ^ i) e‖ = ‖e‖ from (spectralNorm_eq_of_equiv (g ^ i) e).symm, Finset.prod_const, Finset.card_range]⟩
  obtain ⟨k₀, n₀, q₀⟩ := vl r c c0 hr
  have cp := norm_pos_iff.2 c0
  have lt : π ^ n₀ < 1 := q₀ ▸ pow_lt_one₀ cp.le c1 (mul_ne_zero r0 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have n0 : n₀ ≠ 0 := fun e => by simp [e] at lt
  have π1 : π ≠ 1 := fun e => by simp [e] at lt
  have π2 : 0 < π := π0.lt_of_ne' fun e => (pow_pos cp _).ne' (by rw [q₀, e, zero_zpow _ n0])
  obtain ⟨j, hj⟩ := exists_prime_pow_dvd_of_dvd_mul_pow hl Fact.out ne (mul_ne_zero n0 (Int.natCast_ne_zero.2 R0)) k
  refine ⟨j, fun a m d o e => ?_⟩
  obtain ⟨t, n, q⟩ := vl _ d (fun z => (zpow_pos cp a).ne' (by rw [e, z, norm_zero, zero_pow (pow_ne_zero _ hl.ne_zero)])) o
  refine hj _ t ⟨n * (r * p ^ k₀ : ℕ), zpow_right_injective₀ π2 π1 ?_⟩
  calc π ^ (n₀ * R * (a * m) * p ^ t) = (π ^ n₀) ^ (a * (R * m * p ^ t : ℕ)) := by rw [← zpow_mul]; congr 1; push_cast; ring
    _ = (‖c‖ ^ a) ^ ((R * m * p ^ t * (r * p ^ k₀) : ℕ) : ℤ) := by rw [← q₀, ← zpow_natCast, ← zpow_mul, ← zpow_mul]; congr 1; push_cast; ring
    _ = (π ^ n) ^ (l ^ j * (r * p ^ k₀) : ℕ) := by rw [e, ← q, zpow_natCast, ← pow_mul, ← pow_mul]; congr 1; ring
    _ = _ := by rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
theorem aux_statement_of_ramifiedPointExists (mz : FixedClassOrdersAtSpecialPoint) (km : TowerLayersStatement) (zi : RamifiedPointExists) (h9 : H9) : ZB' := by
  intro p _ X N θ c U l ⟨_, ⟨B, hB⟩, ad, nm⟩ ⟨⟨tN, _, tc, _⟩, th⟩ wl cU hl ne m m0 d
  by_contra! H
  obtain ⟨O, W, s, k, le, ⟨M, lq, lM⟩, pt, un, hy⟩ := zi p X U l wl hl ne
  obtain ⟨cv, gw, -, -, -, fL, ur, -⟩ := km p X O _ rfl
  obtain ⟨-, -, -, -, -, fT, -⟩ := km p X ⊤ _ rfl
  obtain ⟨γ, J, γ0, γ1, mz⟩ := mz p _ _ _ W s cv gw pt un
  obtain ⟨na, vc, -, sm, -⟩ := X.gd
  have NT : ∀ a ∈ N, a ∈ fx (Qb p) X.T.af ⊤ := fun a o => ad ▸ IntermediateField.subset_adjoin _ _ o
  obtain ⟨g, hg⟩ := exists_padicAbsGaloisGroup_pow_apply_algebraMap (θ := θ) fun c => tN _ (hB.ge (Subfield.subset_closure (Or.inr ⟨c, rfl⟩)))
  classical
  obtain ⟨N', ϖ, -, b1, -, b2⟩ := sm.2.1 (B.subtype (· ∈ fx (Qb p) X.T.af ⊤))
  have ij := (algebraMap (Qb p) X.T.KK).injective
  have vl : ∀ e ≠ 0, g e = e → ∃ (k : ℕ) (n : ℤ), ‖e‖ ^ p ^ k = ‖ϖ‖ ^ n := fun e e0 o => by
    obtain ⟨k, b, u, w⟩ := (th (algebraMap _ _ e)).2 (by rw [show θ _ = _ from by simpa [o] using hg 1 e, sub_self, map_zero, vc]; exact norm_pos_iff.2 e0)
    obtain ⟨x, x1, x2⟩ := exists_mem_value_eq_of_mem_closure na vc (N := N') (fun a o => b1 ⟨a, NT a (hB.ge (Subfield.subset_closure (Or.inl o)))⟩ (Finset.mem_subtype.2 o)) (hB.le u)
    rw [vc, x2] at w
    exact ⟨k, ((b2 x x1).1 fun z => (pow_pos (norm_pos_iff.2 e0) _).ne' (by rw [w, z, map_zero])).imp fun _ => w.trans⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = X.T.af d.1⁻¹ * θ ^ m := ⟨_, rfl⟩
  have pw : ∀ (τ : RingAut X.T.KK) z, τ z = z → ∀ n : ℕ, (τ ^ n) z = z := fun τ z o n => n.rec rfl fun n q => by rw [pow_succ]; exact (congrArg _ o).trans q
  have fin := exists_pow_apply_eq_self_of_isAlgebraic N (σ := σ) fun a o => by rw [hσ]; exact (congrArg _ (pw θ a (tN a o) m)).trans ((fT a).1 (NT a o) _ trivial)
  have sc : ∀ (n : ℕ) e, (σ ^ n) (algebraMap _ _ e) = algebraMap _ _ ((g ^ (m * n)) e) := fun n => n.rec (fun _ => rfl) fun n o e => by
    rw [pow_succ, Nat.mul_succ, pow_add]
    exact (congrArg _ (show σ _ = _ from by rw [hσ]; exact (congrArg _ (hg m e)).trans (X.T.lin.1 _ _))).trans (o _)
  have cm : ∀ (n : ℕ) x, θ ^ n * X.T.af x = X.T.af ((c ^ n) x) * θ ^ n ∧ ((c ^ n) x ∈ U ↔ x ∈ U) := fun n => n.rec (by simp) fun n o x =>
    ⟨by rw [pow_succ, mul_assoc, tc, ← mul_assoc, (o _).1, mul_assoc, pow_succ c]; rfl, by rw [pow_succ]; exact (o _).2.trans (cU x)⟩
  have key : ∀ x : U.toSubgroup, ∃ x' : U.toSubgroup, (∀ a, X.T.af x (σ a) = σ (X.T.af x' a)) ∧ ∀ Q, IsOpenNormalOfPrimePowerIndex l Q → x⁻¹ * x' ∈ Q := fun x => by
    obtain ⟨x', e⟩ := (c ^ m).surjective (d * x * d⁻¹ : U.toSubgroup).1
    have u : x' ∈ U := (cm m x').2.1 (e ▸ Subtype.prop _)
    refine ⟨⟨x', u⟩, fun a => DFunLike.congr_fun (show X.T.af x * σ = σ * X.T.af x' by
      rw [hσ, mul_assoc, (cm m x').1, e, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]; simp [mul_assoc]) a, fun Q q => ?_⟩
    simpa [mul_assoc] using q.2.1.conj_mem _ (H Q ⟨x', u⟩ _ q e.symm) d⁻¹
  have kO : ∀ x x' : U.toSubgroup, x.1 ∈ O → x⁻¹ * x' ∈ M → x'.1 ∈ O := fun x x' a b => by simpa using O.toSubgroup.mul_mem a (lM b)
  have sL : ∀ a ∈ fx (Qb p) X.T.af O, σ a ∈ fx (Qb p) X.T.af O := fun a o => (fL _).2 fun x u => (key ⟨x, le u⟩).elim fun x' q => (q.1 a).trans (congrArg σ ((fL a).1 o _ (kO _ _ u (q.2 M lq))))
  choose r r0 hr using fin
  obtain ⟨R, R0, hR⟩ : ∃ R ≠ 0, ∀ z ∈ J, (σ ^ R) z = z := ⟨∏ z ∈ J, r z, Finset.prod_ne_zero_iff.2 fun z _ => r0 z, fun z o => by rw [← Finset.mul_prod_erase _ _ o, pow_mul]; exact pw _ _ (hr z) _⟩
  have U1 := fun R => exists_prime_pow_dvd_of_norm_zpow_eq (R := R) hl ne vl (norm_nonneg ϖ) γ0 γ1 (mul_ne_zero m0 (r0 _)) (ij ((sc _ γ).symm.trans (hr _)))
  obtain ⟨j, hj⟩ := U1 _ (mul_ne_zero m0 R0) k
  obtain ⟨y, a, e, yL, ya, na'⟩ := hy j
  have n0 := pow_ne_zero j hl.ne_zero
  have s0 : W.valuation s ≠ 0 := fun z => γ0 (ij (by
    have := un.2.2 _ (IntermediateField.algebraMap_mem _ γ) (lt_of_not_ge fun q => (pt.1 _ ((W.valuation_le_one_iff _).1 ((map_inv₀ W.valuation _).trans_le (inv_le_one_of_one_le₀ q)))).not_gt (by
      rw [map_inv₀, vc]; exact (one_lt_inv₀ (norm_pos_iff.2 γ0)).2 γ1))
    simpa [z] using this))
  have y0 : y ≠ 0 := fun z => zpow_ne_zero a s0 (by rw [← ya, z, zero_pow n0, smul_zero, map_zero])
  have om : ∀ x ∈ O, ∃ ω, X.T.af x y = ω * y ∧ ω ^ l ^ j = 1 ∧ ∀ x, X.T.af x ω = ω := fun x o => by
    have : (X.T.af x y / y) ^ l ^ j = 1 := by rw [div_pow, ← map_pow, (fL _).1 yL x o, div_self (pow_ne_zero _ y0)]
    obtain ⟨w, q⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Qb p) (K := integralClosure (Qb p) X.T.KK) |>.2 ⟨_, IsIntegral.of_pow n0.bot_lt (this ▸ isIntegral_one)⟩
    exact ⟨_, (div_mul_cancel₀ _ y0).symm, this, fun _ => by rw [← show algebraMap _ _ w = X.T.af x y / y from congrArg Subtype.val q]; exact X.T.lin.1 _ _⟩
  let S : Subgroup U.toSubgroup := (MulAction.stabilizer (RingAut X.T.KK) y).comap (X.T.af.comp U.toSubgroup.subtype)
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.toOpenSubgroup.isClosed.isCompact
  have := lq.2.1
  obtain ⟨e', he'⟩ := lq.2.2
  obtain ⟨q1, q2⟩ := isOpen_normalCore_and_index_eq_prime_pow (S := S) (j := j) hl lq.1 he' ((X.T.lin.2 y).preimage continuous_subtype_val) fun x o => by
    obtain ⟨ω, w1, w2, w3⟩ := om _ (lM o)
    have : ∀ n : ℕ, X.T.af (x ^ n).1 y = ω ^ n * y := fun n => n.rec (by simp) fun n q => by
      rw [pow_succ, Subgroup.coe_mul, map_mul, pow_succ', mul_assoc, ← q]
      exact (congrArg (X.T.af (x ^ n).1) w1).trans (by rw [map_mul, w3])
    exact (this _).trans (by rw [w2, one_mul])
  obtain ⟨u, uL, u0, hu⟩ := h9 _ (fx (Qb p) X.T.af O).toSubfield σ l j y hl (fun z => ⟨_, r0 z, hr z⟩) sL y0 yL ((fL _).2 fun x o => by
      obtain ⟨x', a1, a2⟩ := key ⟨x, le o⟩
      obtain ⟨ω, w1, w2, w3⟩ := om x o
      have : X.T.af x' y = ω * y := by
        rw [← w1, ← mul_inv_cancel_left x x'.1, map_mul]
        exact congrArg _ (S.normalCore_le (a2 _ ⟨q1, inferInstance, q2⟩))
      rw [map_div₀, a1, this, w1, map_mul, show σ ω = ω by rw [hσ]; exact (congrArg _ (pw θ ω (inertia_fixes_prime_pow_root_of_unity na vc hl ne (fun a => (th a).1) w2) m)).trans (w3 _),
        mul_div_mul_left _ _ fun z => zero_ne_one ((zero_pow n0).symm.trans (z ▸ w2))]) fun k => by
    obtain ⟨j, hj⟩ := U1 m m0 k
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq γ (pow_pos hl.pos j)
    exact ⟨_, IntermediateField.algebraMap_mem _ z, fun n o => by exact_mod_cast (hj 1 n z (ij ((sc n z).symm.trans o)) (by rw [zpow_one, ← hz, norm_pow])).trans (one_mul _).dvd⟩
  obtain ⟨δ, d1, d2⟩ := mz (σ ^ R) (g ^ (m * R)) (l ^ j) a e ((u * y) ^ l ^ j) (by rw [mul_pow]; exact mul_mem (pow_mem uL _) yL) u⁻¹ (inv_mem uL) (sc R) hR (by rw [map_pow, pw σ _ hu]) n0
    (fun V o => (ur V o (u * y)).imp fun _ q => ⟨q.1, by rw [map_pow, q.2]⟩) (by rw [← ya, smul_mul_assoc, ← mul_pow, mul_right_comm, mul_inv_cancel₀ u0, one_mul])
  exact na' (by simpa using hj a 1 δ (by rwa [mul_one]) d2)
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
