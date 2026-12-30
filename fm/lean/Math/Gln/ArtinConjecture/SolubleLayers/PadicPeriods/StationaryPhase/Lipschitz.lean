import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Operators

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  {F G : (d → L.X) → R} {ρ : d → T} {g : Matrix d d (WittVector p κ)} {b : d → WittVector p κ}
  {t : Idx p d → R} {U U' : Set (d → L.X)}

variable (L τ) in
def Lip (U : Set (d → L.X)) (F : (d → L.X) → R) : Prop :=
  ∃ M r : ℝ, 0 < r ∧ ∀ k : ℕ, ∀ x ∈ U, ∀ y ∈ U, (∀ i, ‖x i - y i‖ ≤ r ^ p ^ (f * k)) → ‖F x - F y‖ ≤ M * τ.ε ^ k

theorem Lip.const (r : R) : L.Lip τ U fun _ => r := ⟨0, 1, by simp⟩

theorem Lip.mul (hF : L.Lip τ U F) (hG : L.Lip τ U G) (bF : ∃ M, ∀ x ∈ U, ‖F x‖ ≤ M) (bG : ∃ M, ∀ x ∈ U, ‖G x‖ ≤ M) :
    L.Lip τ U fun x => F x * G x := by
  obtain ⟨⟨M, r, hr, h⟩, M', r', hr', h'⟩ := And.intro hF hG
  obtain ⟨⟨A, a⟩, A', a'⟩ := And.intro bF bG
  refine ⟨A * M' + A' * M, min r r', lt_min hr hr', fun k x hx y hy H => ?_⟩
  rw [show F x * G x - F y * G y = F x * (G x - G y) + G y * (F x - F y) by ring, add_mul, mul_assoc, mul_assoc]
  exact norm_add_le_of_le (norm_mul_le_of_le (a x hx) (h' k x hx y hy fun i => (H i).trans (by gcongr; simp)))
    (norm_mul_le_of_le (a' y hy) (h k x hx y hy fun i => (H i).trans (by gcongr; simp)))

theorem lin_sub_le (a : d → WittVector p κ) (z : L.X) {x y : d → L.X} {r : ℝ} (h0 : 0 ≤ r) (h : ∀ i, ‖x i - y i‖ ≤ r) :
    ‖∑ j, a j • x j + z - (∑ j, a j • y j + z)‖ ≤ r := by
  simp only [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← smul_sub]
  exact norm_sum_le_of_le_ultrametric h0 fun i _ => (L.norm_smul _ _).trans (h i)

theorem Lip.comp (hF : L.Lip τ U' F) (hm : Set.MapsTo (L.aff g b) U U') : L.Lip τ U fun x => F (L.aff g b x) :=
  let ⟨M, r, hr, h⟩ := hF
  ⟨M, r, hr, fun k _ hx _ hy H => h k _ (hm hx) _ (hm hy) fun _ => lin_sub_le _ _ (by positivity) H⟩

variable (L) in
theorem E_small (k : ℕ) {r : ℝ} (hr : ‖L.ξ‖ ^ (4 / 5 : ℝ) ≤ r) {x : L.X} (h : ‖x‖ ≤ r ^ p ^ (f * k)) :
    ‖L.E x - 1‖ ≤ r ^ p ^ k := by
  obtain ⟨y, rfl⟩ := L.div k x
  rw [norm_ppow] at h
  rw [E_ppow, ← map_one (frobeniusZPow p k), ← map_sub, frobeniusIterate_natCast, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((L.E_le y).trans (max_le hr
    (le_of_pow_le_pow_left₀ (pow_ne_zero _ hp.1.ne_zero) (le_trans (by positivity) hr) h))) _

theorem small_pow {r c : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, r ^ p ^ n < c :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)).eventually (gt_mem_nhds hc)

theorem Lip.E (a : d → WittVector p κ) (z : L.X) : L.Lip τ U fun x => τ.tm (L.E (∑ j, a j • x j + z)) := by
  obtain ⟨c, hc, H⟩ := τ.cont
  have := L.ξ_pos
  obtain ⟨n, hn⟩ := (small_pow (p := p) (r := ‖L.ξ‖ ^ (4 / 5 : ℝ)) (by positivity)
    (Real.rpow_lt_one this.le (L.norm_lt _) (by norm_num)) hc).exists
  refine ⟨1, (‖L.ξ‖ ^ (4 / 5 : ℝ)) ^ p ^ (f * n), by positivity, fun k x _ y _ h => ?_⟩
  have h1 := lin_sub_le a z (by positivity) h
  rw [← pow_mul, ← pow_add, ← mul_add] at h1
  rw [one_mul]
  refine H k _ _ (by simp) (by simp) ?_
  have e (u v) : L.E u - L.E v = L.E v * (L.E (u - v) - 1) := by rw [mul_sub, ← AddChar.map_add_eq_mul]; simp
  rw [e]
  refine nmul (by simp) ((L.E_small _ le_rfl h1).trans ?_)
  rw [pow_add, pow_mul]; gcongr

theorem exists_near (L : LT p T f κ) {r : ℝ} (h0 : 0 ≤ r) (h : r < 1) : ∃ s : T, r < ‖s‖ ∧ ‖s‖ < 1 := by
  obtain ⟨n, hn⟩ := (small_pow (p := p) h0 h L.ξ_pos).exists
  obtain ⟨s, hs⟩ := (frobeniusZPow p n).surjective (L.c L.ξ)
  have e : ‖s‖ ^ p ^ n = ‖L.ξ‖ := by rw [← norm_pow, ← frobeniusIterate_natCast, hs, norm_c]
  exact ⟨s, lt_of_pow_lt_pow_left₀ _ (norm_nonneg _) (e ▸ hn),
    lt_of_pow_lt_pow_left₀ (p ^ n) zero_le_one (by simpa [e] using L.norm_lt _)⟩

theorem zpow_lin {w : T} (h : ‖w‖ = 1) (m : ℤ) : ‖w ^ m - 1 - m * (w - 1)‖ ≤ ‖w - 1‖ ^ 2 := by
  have w0 : w ≠ 0 := by rintro rfl; simp at h
  have k (m : ℤ) : ‖w ^ (m + 1) - 1 - ↑(m + 1) * (w - 1) - (w ^ m - 1 - m * (w - 1))‖ ≤ ‖w - 1‖ ^ 2 := by
    rw [sq]
    refine le_of_eq_of_le (congrArg _ ?_) (norm_mul_le_of_le (nzpow h m) (le_refl ‖w - 1‖))
    rw [zpow_add_one₀ w0]; push_cast; ring
  induction m with
  | zero => simp
  | succ m ih => exact nle (k m) ih
  | pred m ih => exact nle (by rw [norm_sub_rev]; simpa only [sub_add_cancel] using k (-m - 1)) ih

theorem norm_int {m : ℤ} (h : ¬ (p : ℤ) ∣ m) : ‖(m : T)‖ = 1 := by
  rw [← map_intCast (ZMod.castHom (dvd_refl p) T)]
  exact norm_emb _ (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd])

open Classical in
def _root_.ArtinSoluble.P.Phase.lev (a : IntAwayPrime p) : ℕ := Nat.find (a.2 : ∃ (n : ℕ) (m : ℤ), (a : ℚ) * p ^ n = m)

open Classical in
theorem lev_le {a : IntAwayPrime p} {n : ℕ} : lev a ≤ n ↔ ∃ m : ℤ, (a : ℚ) * p ^ n = m := by
  refine ⟨fun h => ?_, fun h => Nat.find_le h⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (a : ℚ) * p ^ lev a = m := Nat.find_spec (a.2 : ∃ (n : ℕ) (m : ℤ), (a : ℚ) * p ^ n = m)
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  exact ⟨m * p ^ k, by push_cast; rw [← hm]; ring⟩

theorem lev_le' {a : IntAwayPrime p} {n : ℕ} : lev a ≤ n ↔ ∃ m : ℤ, (a : ℚ) = m * p ^ (-n : ℤ) := by
  simp [lev_le, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n (pQ (p := p)))]

theorem lev_spec {a : IntAwayPrime p} (h : lev a ≠ 0) : ∃ m : ℤ, ¬ (p : ℤ) ∣ m ∧ (a : ℚ) = m * p ^ (-lev a : ℤ) := by
  obtain ⟨m, hm⟩ := lev_le'.1 (le_refl (lev a))
  refine ⟨m, ?_, hm⟩
  rintro ⟨k, rfl⟩
  have : lev a ≤ lev a - 1 := lev_le'.2 ⟨k, by
    rw [hm, show (-(lev a - 1 : ℕ) : ℤ) = -lev a + 1 by omega, zpow_add_one₀ pQ]; push_cast; ring⟩
  omega

variable [CompleteSpace R]

theorem principalPart_decay_of_lipschitz (hρ : Rad ρ) (hF : L.IsLaurentAnalyticOn τ .univ (L.torus ρ) F) (h : L.Lip τ (L.torus ρ) F) :
    τ.Decay f ρ (L.pp τ.tm ρ F) := by
  obtain ⟨M, r, hr, h⟩ := h
  obtain ⟨A, hA⟩ := hF.bdd hρ.dom
  have A0 := bound_nonneg hρ hA
  have ε0 := τ.ε_pos
  obtain ⟨s, s1, s2⟩ := L.exists_near (r := τ.ε ^ τ.e⁻¹) (by positivity) (Real.rpow_lt_one ε0.le τ.ε_lt (inv_pos.2 τ.e_pos))
  have s0 : 0 < ‖s‖ := lt_trans (by positivity) s1
  rw [Real.rpow_inv_lt_iff_of_pos ε0.le s0.le τ.e_pos] at s1
  obtain ⟨n, hn⟩ := eventually_atTop.1 (small_pow (p := p) s0.le s2 hr)
  refine ⟨max A (M / ‖s‖ ^ τ.e) / τ.ε ^ n, fun k β hk => ?_⟩
  rcases le_total k n with c | c
  · refine (norm_principalPart_mul_le₂ hρ hF hA β).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul (by simp) (pow_le_pow_of_le_one ε0.le τ.ε_lt.le c) (by positivity) (by positivity)
  obtain ⟨k, rfl⟩ := Nat.le.dest c
  simp only [← lev_le, not_forall, not_le] at hk
  obtain ⟨i, hi⟩ := hk
  obtain ⟨m, m1, m2⟩ := lev_spec (a := β.1 i) (by omega)
  let u : d → T := fun j => if j = i then frobeniusZPow p (lev (β.1 i)) (1 + s) else 1
  have u1 (j) : ‖u j - 1‖ ≤ ‖s‖ ^ p ^ lev (β.1 i) := by
    simp only [u]; split_ifs
    · rw [map_add]; simp [frobeniusIterate_natCast]
    · simp
  have u2 (j) : ‖u j‖ = 1 := none ((u1 j).trans_lt (pow_lt_one₀ s0.le s2 (pow_ne_zero _ hp.1.ne_zero)))
  let S : (d → L.X) → d → L.X := fun x j => L.pt (u j * L.c (x j))
  have S1 (x j) : L.c (S x j) = u j * L.c (x j) := L.c_pt _ (by simpa [u2] using L.norm_lt _)
  have S2 {x} (hx : x ∈ L.torus ρ) : S x ∈ L.torus ρ := fun j => by rw [← norm_c, S1]; simp [u2, hx j]
  have S3 (r x α) : r * τ.tm (L.mono (S x) α) = r * τ.tm (mon u α) * τ.tm (L.mono x α) := by
    simp only [mono, S1, mul_mon, map_mul, mul_assoc]
  have S4 {F} (hF : L.IsLaurentAnalyticOn τ .univ (L.torus ρ) F) : L.IsLaurentAnalyticOn τ .univ (L.torus ρ) fun x => F (S x) := by
    induction hF with
    | term r α k => simp only [S3]; exact .term _ _ k
    | add _ _ a b => exact a.add b
    | lim G _ k ih => exact .lim _ ih fun δ hδ x hx => k δ hδ _ (S2 hx)
  have u3 : ‖mon u (-β.1)‖ ≤ 1 := by simp [norm_mon, u2]
  have S5 := sub_eq_zero.1 <| hF.ext hρ.dom
    (fun F => L.pp τ.tm ρ (fun x => F (S x)) β - τ.tm (mon u (-β.1)) * L.pp τ.tm ρ F β) ‖τ.tm (mon ρ β.1)‖
    (fun F G a b => by rw [principalPart_add₂ hρ a b, principalPart_add₂ hρ (S4 a) (S4 b)]; ring)
    (fun F δ _ a b => norm_sub_le_of_le_ultrametric₂ (norm_principalPart_le₃ hρ (S4 a) (fun x hx => b _ (S2 hx)) β) (nmul (τ.le_one u3) (norm_principalPart_le₃ hρ a b β)))
    (fun r α _ => by
      simp only [S3, principalPart_monomial hρ]; split_ifs with e
      · simp [e, mul_comm]
      · simp)
  have u4 : ‖τ.tm (mon u (-β.1) - 1)‖ = ‖s‖ ^ τ.e := by
    rw [τ.normTeichmuller₂, mon, Fintype.prod_eq_single i fun j h => by simp [u, h],
      fracPow_eq_frobenius_zpow (m := -m) (l := -lev (β.1 i)) _ (by rw [Pi.neg_apply, Subring.coe_neg, m2]; simp)]
    simp only [u, if_true, frobenius_frobenius, neg_add_cancel, frobeniusIterate_zero]
    rw [neq ((zpow_lin (w := 1 + s) (none (by simpa)) (-m)).trans_lt _)]
    · simp [norm_int m1]
    · simpa [norm_int m1] using pow_lt_self_of_lt_one₀ s0 s2 one_lt_two
  have := norm_principalPart_mul_le₂ hρ ((S4 hF).sub hρ.dom hF) (fun x hx => h k _ (S2 hx) x hx fun j => by
    rw [← L.norm_sub, S1, ← sub_one_mul]
    refine nmul' ((u1 j).trans ((pow_le_pow_of_le_one s0.le s2.le (Nat.pow_le_pow_right hp.1.pos hi.le)).trans ?_))
      (by simpa using (L.norm_lt _).le)
    rw [mul_add, pow_add, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (hn _ (by nlinarith [L.two_le])).le _) β
  rw [principalPart_sub₂ hρ (S4 hF) hF, S5, ← sub_one_mul, τ.norm_sub_one_mul u3 (u4 ▸ s1), u4, mul_assoc,
    ← le_div_iff₀' (by positivity), mul_div_right_comm] at this
  refine this.trans ?_
  rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  gcongr; simp

theorem fn_lip (hρ : Rad ρ) (ht : τ.Conv ρ t) (h : τ.Decay f ρ t) : L.Lip τ (L.torus ρ) (L.fn τ t) := by
  obtain ⟨M, h⟩ := h
  obtain ⟨A, hA⟩ := Tendsto.bddAbove_range_of_cofinite ht
  obtain ⟨c, hc, H⟩ := τ.cont
  obtain ⟨a, a0, ha⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => 0) fun i => norm_pos_iff.2 (hρ.1 i)
  have ε0 := τ.ε_pos
  refine ⟨max 0 (max (max A (M / τ.ε)) M), c * a, by positivity, fun k x hx y hy e => ?_⟩
  have su {x} (hx : x ∈ L.torus ρ) : Summable fun β : Idx p d => t β * τ.tm (L.mono x (-β.1)) :=
    summable_of_le ht fun _ => norm_mul_le_of_le le_rfl (norm_mono hx _).le
  rw [fn, fn, ← (su hx).tsum_sub (su hy)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun β => ?_
  rw [← mul_sub]
  by_cases hk : ∀ i, ∃ m : ℤ, (β.1 i : ℚ) * p ^ (f * k) = m
  swap
  · exact ((norm_mul_le_of_le le_rfl (norm_sub_le_of_le_ultrametric₂ (norm_mono hx _).le (norm_mono hy _).le)).trans (h k β hk)).trans (by gcongr; simp)
  have y0 := hρ.dom.ne hy
  obtain ⟨j, hj, j1, j2⟩ : ∃ j ≤ k, (∀ i, ∃ m : ℤ, (β.1 i : ℚ) * p ^ (f * j) = m) ∧
      ‖t β‖ * ‖τ.tm (mon ρ (-β.1))‖ ≤ max A (M / τ.ε) * τ.ε ^ j := by
    clear e
    induction k with
    | zero => exact ⟨0, le_rfl, hk, (hA ⟨β, rfl⟩).trans (by simp)⟩
    | succ k ih =>
      by_cases c : ∀ i, ∃ m : ℤ, (β.1 i : ℚ) * p ^ (f * k) = m
      · exact (ih c).imp fun j h => ⟨by omega, h.2⟩
      refine ⟨_, le_rfl, hk, (h k β c).trans ?_⟩
      rw [show M * τ.ε ^ k = M / τ.ε * τ.ε ^ (k + 1) by field_simp; ring]; gcongr; simp
  obtain ⟨l, rfl⟩ := Nat.le.dest hj
  have := nprod Finset.univ (x := fun i => pw (L.c (x i) / L.c (y i)) ((-β.1) i)) (r := c ^ p ^ (f * l)) (by positivity) fun i _ => by
    have w1 : ‖L.c (x i) / L.c (y i)‖ = 1 := by simp [hx i, hy i, hρ.1 i]
    refine ⟨by rw [norm_fracPow, w1, Real.one_rpow], ?_⟩
    obtain ⟨m, hm⟩ := lev_le'.1 (lev_le.2 (j1 i))
    rw [fracPow_eq_frobenius_zpow (m := -m) (l := -(f * j : ℕ)) _ (by rw [Pi.neg_apply, Subring.coe_neg, hm]; simp)]
    refine (nzpow (by rw [norm_frobeniusIterate, w1, Real.one_rpow]) _).trans
      (le_of_pow_le_pow_left₀ (pow_ne_zero (f * j) hp.1.ne_zero) (by positivity) ?_)
    rw [← norm_pow, ← frobeniusIterate_natCast, map_sub, frobenius_frobenius, add_neg_cancel, frobeniusIterate_zero, map_one, div_sub_one (y0 i), norm_div, L.norm_sub,
      div_le_iff₀ (norm_pos_iff.2 (y0 i)), ← pow_mul, ← pow_add, ← mul_add, add_comm l, norm_c, hy i]
    refine (e i).trans ?_
    have := ha i
    have := hρ.2 i
    rw [mul_pow]; gcongr
    exact (pow_le_of_le_one a0.le (by linarith) (pow_ne_zero _ hp.1.ne_zero)).trans (by linarith)
  have := (H _ _ 1 this.1 (by simp) this.2).trans (pow_le_pow_of_le_one ε0.le τ.ε_lt.le (show l ≤ f * l by nlinarith [L.two_le]))
  have e : L.mono x (-β.1) = L.mono y (-β.1) * mon (fun i => L.c (x i) / L.c (y i)) (-β.1) := by
    simp only [mono, ← mul_mon, mul_div_cancel₀ _ (y0 _)]
  rw [map_one] at this
  rw [e, map_mul, ← mul_sub_one, ← mul_assoc, pow_add, ← mul_assoc]
  exact norm_mul_le_of_le (((norm_mul_le_of_le le_rfl (norm_mono hy _).le).trans j2).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (by positivity))) this

theorem op_decay {m : (d → L.X) → T} (h : L.Adm ρ g b) (hm : L.IsMul m) (hl : L.Lip τ (L.torus ρ) fun x => τ.tm (m x))
    (ht : τ.Conv ρ t) (hd : τ.Decay f ρ t) : τ.Decay f ρ (L.op τ.tm ρ (L.aff g b) m t) := by
  rw [op_fn h hm ht]
  exact principalPart_decay_of_lipschitz h.rad (isLaurentAnalyticOn_mul_comp_affine h hm (isLaurentAnalyticOn_fn_of_converges ht)) (hl.mul ((fn_lip h.rad ht hd).comp h.mapsTo) ⟨1, fun x _ => τ.le_one (hm.2 x)⟩
    (((isLaurentAnalyticOn_fn_of_converges ht).comp h.rad.dom h.near h.mapsTo).bdd h.rad.dom))

end
end ArtinSoluble.P.Phase.LT
