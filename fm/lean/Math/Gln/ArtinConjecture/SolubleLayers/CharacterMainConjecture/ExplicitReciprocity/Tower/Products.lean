import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.StandardCovers
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed pow_tendsto exists_lim_pow shift_mono q_ne)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
  {U : Unif p K} {j d : ℕ} [NeZero d] {G : Cover p K κ}

theorem size_nonneg (G : Cover p K κ) (x) : 0 ≤ G.size x := sz_nonneg (norm_nonneg _) (G.D.rad_lt x)
variable (p K κ) in
theorem slope_pos [Nonempty κ] : (0 : ℝ) < Fintype.card κ / Module.finrank ℚ_[p] K := div_pos (by positivity) (Nat.cast_pos.2 Module.finrank_pos)

theorem Homog.pos (h : Homog G) : ∃ B > 0, ∀ (a : K) x, G.size (a • x) ≤ B * ‖a‖ * G.size x :=
  h.elim fun B h => ⟨max B 1, by positivity, fun a x => (h a x).trans (by have := size_nonneg G x; gcongr; simp)⟩

theorem Homog.normalise [Nonempty κ] (h : Homog G) : ∃ C > 0, ∀ x : G.X, ∃ (a : K) (y : G.X), a • y = x ∧ G.D.rad y ≤ 1 / 2 ∧ ‖a‖ ≤ C * G.size x := by
  obtain ⟨B, B0, hB⟩ := h.pos
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ y, G.size y ≤ m → G.D.rad y ≤ 1 / 2 := ⟨_, sz_pos one_half_pos one_half_lt_one,
    fun y => ((sz_strict (slope_pos p K κ)).le_iff_le ⟨norm_nonneg _, G.D.rad_lt y⟩ ⟨one_half_pos.le, one_half_lt_one⟩).1⟩
  have p0 := hp.1.pos
  refine ⟨p * (B / m), by positivity, fun x => ?_⟩
  obtain rfl | x0 := eq_or_ne x 0
  · exact ⟨0, 0, by simp, by simp [G.rad_zero], by rw [norm_zero]; have := size_nonneg G 0; positivity⟩
  have s0 : 0 < G.size x := sz_pos (by rw [rad_eq, norm_pos_iff, ← co_zero G]; exact co_inj.ne x0) (G.D.rad_lt x)
  obtain ⟨i, i1, i2⟩ := exists_mem_Ico_zpow (x := B / m * G.size x) (by positivity) (pR (p := p))
  obtain ⟨a, ha⟩ : ∃ a : K, ‖a‖ = p ^ (i + 1) := ⟨(p : K)⁻¹ ^ (i + 1), by rw [norm_zpow, norm_inv, LF.norm_p, inv_inv]⟩
  refine ⟨a, a⁻¹ • x, smul_inv_smul₀ (norm_pos_iff.1 (ha ▸ by positivity)) x, hm _ ((hB _ x).trans ?_), ?_⟩
  · rw [norm_inv, ha]; grw [← i2.le]; exact le_of_eq (by field_simp)
  · rw [ha, zpow_add_one₀ pR0.ne', mul_comm, mul_assoc]; gcongr

theorem Homog.up [Nonempty κ] (h : Homog G) (τ) : ∃ C ≥ 0, ∀ x, ‖G.q τ x‖ ≤ C * G.size x := by
  obtain ⟨C, C0, hC⟩ := h.normalise
  obtain ⟨B, B0, hB⟩ := Ser.approx_bound (Disc.mem_holIn.1 (G.q_mem τ)) one_half_lt_one
  refine ⟨B * C, by positivity, fun x => ?_⟩
  obtain ⟨a, y, rfl, hy, ha⟩ := hC x
  rw [G.q_smul, norm_mul, LF.norm_emb, mul_comm, mul_assoc]; gcongr; exact hB y hy

theorem im_lam_mul (h0 : j ≠ 0) (h : HasCurve G (lam U (U.π ^ (j + d)))) {s t : X → TiltCp p} (hs : Hol K D s) (ht : Hol K D t)
    (ls : ∀ x, ‖s x‖ < 1) (lt : ∀ x, ‖t x‖ < 1) : Im D G fun τ x => lam U (U.π ^ d) τ (s x) * lam U (U.π ^ j) τ (t x) := by
  have key {t} (ht : Hol K D t) (lt : ∀ x, ‖t x‖ < 1) {ρ ε : ℝ} (hρ : ρ < 1) (hε : 0 < ε) :
      ∃ n : ℕ, ∀ k : ℤ, n ≤ k → ∀ x, D.rad x ≤ ρ → ‖frobeniusZPow p (U.f * k) (t x)‖ ≤ ε := by
    obtain ⟨r, r0, r1, hr⟩ := ht.bound lt hρ
    refine (eventually_atTop.1 ((pow_tendsto r0.le r1 (pow_right_strictMono₀ hp.1.one_lt)).eventually_le_const hε)).imp fun n hn k hk x hx => ?_
    lift k to ℕ using by omega
    rw [← Nat.cast_mul, frobeniusIterate_natCast, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hr x hx) _).trans (hn _ (le_trans (by omega) (Nat.le_mul_of_pos_left k (LF.f_pos U))))
  choose f hf S using fun c : Fin (j + d) => h.hasSum (D := D) (Denumerable.eqv ℤ).symm
    (t := fun k x => frobeniusZPow p (U.f * (j * k + c.1)) (s x) * frobeniusZPow p (U.f * (d * -k)) (t x)) (fun _ => (hs.frob _).mul (ht.frob _))
    (fun _ x => (nmul (norm_frobenius_le_one (ls x).le _) le_rfl).trans_lt (norm_frobenius_lt_one (lt x) _)) fun ρ hρ ε hε => by
      obtain ⟨m, hm⟩ := key hs ls hρ hε
      obtain ⟨n, hn⟩ := key ht lt hρ hε
      rw [Int.cofinite_eq, eventually_sup]
      exact ⟨(eventually_le_atBot (-n : ℤ)).mono fun k hk x hx => nmul (norm_frobenius_le_one (ls x).le _) (hn _ (le_trans (by omega)
          (le_mul_of_one_le_left (by omega) (by have := NeZero.ne d; omega))) x hx),
        (eventually_ge_atTop (m : ℤ)).mono fun k hk x hx => nmul' (hm _ (by
          have : k ≤ j * k := le_mul_of_one_le_left (by omega) (by omega); omega) x hx) (norm_frobenius_le_one (lt x).le _)⟩
  refine (Im.sum .univ fun c => (hf c).smul (U.π ^ (-(d * c.1) : ℤ))).congr fun τ x => ?_
  let e (z : Fin (j + d) × ℤ × ℤ) : ℤ × ℤ := (z.2.2 + (j * z.2.1 + z.1.1), z.2.2 - d * z.2.1)
  have he : Function.Bijective e := by
    refine ⟨fun ⟨c, k, i⟩ ⟨c', k', i'⟩ q => ?_, fun ⟨a, b⟩ => ?_⟩
    · simp only [e, Prod.mk.injEq] at q ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((Int.divModEquiv (j + d)).symm.injective (a₁ := (k, c)) (a₂ := (k', c')) (by simp; linarith [q.1, q.2]))
      simpa using q.2
    · obtain ⟨⟨k, c⟩, q⟩ := (Int.divModEquiv (j + d)).symm.surjective (a - b)
      exact ⟨(c, k, b + d * k), by simp [e] at q ⊢; linarith⟩
  have : NonarchimedeanRing ℂ_[p] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  have H := (Equiv.ofBijective e he).hasSum_iff.2 ((hasSum_lam U (pow_ne_zero d U.ne)
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) U.lt (NeZero.ne d)) τ (ls x)).mul_of_nonarchimedean
    (hasSum_lam U (pow_ne_zero j U.ne) (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) U.lt h0) τ (lt x)))
  rw [← H.tsum_eq, H.summable.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [(H.summable.prod_factor c).tsum_prod, ← (S c τ x).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun k => tsum_mul_left.symm.trans (tsum_congr fun i => ?_)
  simp only [Function.comp, Equiv.ofBijective_apply, e, term, ← zpow_natCast, map_zpow₀, ← zpow_mul, map_mul, frobenius_frobenius]
  conv_rhs => rw [mul_mul_mul_comm]
  rw [← mul_assoc]
  simp only [← zpow_add₀ ((map_ne_zero τ).2 U.ne)]
  push_cast; ring_nf

theorem nonempty_mul [Nonempty κ] (h0 : j ≠ 0) (hj : j + d ≤ Module.finrank ℚ_[p] K) {G₁ : Cover p K (Fin d)} {G₂ : Cover p K (Fin j)}
    (s1 : G₁.IsStd U) (s2 : G₂.IsStd U) (n1 : Homog G₁) (n2 : Homog G₂) (n : Homog G) (r : Rigid G) (h : HasCurve G (lam U (U.π ^ (j + d)))) :
    Nonempty (Rec.Mul G₁ G₂ G) := by
  have : NeZero j := ⟨h0⟩
  have l1 := slope U (NeZero.ne d) (by omega)
  have l2 := slope U h0 (by have := NeZero.ne d; omega)
  obtain ⟨m, (hm : Disc.IsMor _ _ _ m), q⟩ : Im (G₁.D.prod G₂.D) G fun τ x => G₁.q τ x.1 * G₂.q τ x.2 :=
    (Im.sum .univ fun c : Fin j => Im.sum .univ fun b : Fin d => (im_lam_mul h0 h (Hol.coord (D := G₁.D.prod G₂.D) (.inl b)) (Hol.coord (D := G₁.D.prod G₂.D) (.inr c))
      (co_lt (G₁.D.prod G₂.D) · (.inl b)) (co_lt (G₁.D.prod G₂.D) · (.inr c))).smul (U.π ^ b.1 * U.π ^ c.1)).congr
      fun τ ⟨x, y⟩ => by
        rw [l1.isStd_iff.1 s1, l2.isStd_iff.1 s2, LL, LL, Finset.sum_mul_sum, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [map_mul]; exact mul_mul_mul_comm ..
  have L {ι X : Type} [Fintype ι] {D : Disc p ι X} {φ} (h : D.IsMor G₁.D (CompletedUnramifiedIntegers p K) φ) : (fun x => m (φ x.1, x.2)) ∈ discToCoverMaps (D.prod G₂.D) G :=
    hm.comp ((h.comp Disc.isMor_fst).prod Disc.isMor_snd)
  have R {ι X : Type} [Fintype ι] {D : Disc p ι X} {φ} (h : D.IsMor G₂.D (CompletedUnramifiedIntegers p K) φ) : (fun x => m (x.1, φ x.2)) ∈ discToCoverMaps (G₁.D.prod D) G :=
    hm.comp (Disc.isMor_fst.prod (h.comp Disc.isMor_snd))
  have sl (a : K) x y : m (a • x, y) = a • m (x, y) := Rigid.ext r (L (G₁.smul_mor a)) (Submodule.smul_mem _ a hm) (by simp [q, Cover.q_smul, mul_assoc]) (x, y)
  have sr (a : K) x y : m (x, a • y) = a • m (x, y) := Rigid.ext r (R (G₂.smul_mor a)) (Submodule.smul_mem _ a hm) (by simp [q, Cover.q_smul, mul_left_comm]) (x, y)
  refine ⟨LinearMap.mk₂ K (fun x y => m (x, y))
    (fun x y z => Rigid.ext r (L G₁.add_mor) (add_mem (L Disc.isMor_fst) (L Disc.isMor_snd)) (by simp [q, Cover.q_add, add_mul]) ((x, y), z)) sl
    (fun x y z => Rigid.ext r (R G₂.add_mor) (add_mem (R Disc.isMor_fst) (R Disc.isMor_snd)) (by simp [q, Cover.q_add, mul_add]) (x, y, z)) sr,
    hm, fun τ x y => q τ (x, y), ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, ∀ x : G₁.X × G₂.X, G₁.size x.1 * G₂.size x.2 ≤ A * G.size (m x) := by
    obtain ⟨τ⟩ := LF.nonempty_emb p K
    obtain ⟨C1, p1, h1⟩ := l1.low G₁.D τ
    obtain ⟨C2, p2, h2⟩ := l2.low G₂.D τ
    obtain ⟨C, p3, h3⟩ := n.up τ
    refine ⟨C1 * C2 * C, le_of_scaled (slope_pos p K κ) hm (fun x => (tendsto_sz (K := K) (slope_pos p K _) Disc.isMor_fst x).mul
      (tendsto_sz (K := K) (slope_pos p K _) Disc.isMor_snd x)) (by positivity) fun x => ?_⟩
    filter_upwards [h1 x.1, h2 x.2] with e h1 h2 y hy
    have := mul_le_mul (h1 y.1 fun c => hy _ ((Hol.coord (D := G₁.D) c).comp Disc.isMor_fst))
      (h2 y.2 fun c => hy _ ((Hol.coord (D := G₂.D) c).comp Disc.isMor_snd))
      (sz_nonneg (norm_nonneg _) (Disc.rad_lt ..)) (by positivity)
    rw [mul_mul_mul_comm, ← l1.isStd_iff.1 s1, ← l2.isStd_iff.1 s2, ← norm_mul, ← show G.q τ (m y) = _ * _ from q τ y] at this
    grw [h3, ← mul_assoc] at this
    simpa only [Cover.size, sz, Fintype.card_fin] using this
  obtain ⟨B, B0, hB⟩ : ∃ B > 0, ∀ x y, G.size (m (x, y)) ≤ B * (G₁.size x * G₂.size y) := by
    obtain ⟨C1, p1, h1⟩ := n1.normalise
    obtain ⟨C2, p2, h2⟩ := n2.normalise
    obtain ⟨C, p3, h3⟩ := n.pos
    obtain ⟨ρ, ρ1, hρ⟩ := hm.rad_le one_half_lt_one
    obtain ⟨M, M0, hM⟩ : ∃ M > 0, ∀ z, G.D.rad z ≤ ρ → G.size z ≤ M :=
      ⟨_, lt_max_of_lt_right one_pos, fun z h => le_max_of_le_left (sz_mono (slope_pos p K κ) (norm_nonneg _) h ρ1)⟩
    refine ⟨C * C1 * C2 * M, by positivity, fun x y => ?_⟩
    have := size_nonneg G₁ x
    obtain ⟨a, x, rfl, hx, ha⟩ := h1 x
    obtain ⟨b, y, rfl, hy, hb⟩ := h2 y
    rw [sl, sr, smul_smul]
    grw [h3, hM _ (hρ _ (rad_prod_le hx hy)), norm_mul, ha, hb]
    exact le_of_eq (by ring)
  exact ⟨max A B, by positivity, fun x y => ⟨(hA (x, y)).trans (mul_le_mul_of_nonneg_right le_sup_left (size_nonneg ..)),
    (hB x y).trans (mul_le_mul_of_nonneg_right le_sup_right (mul_nonneg (size_nonneg ..) (size_nonneg ..)))⟩⟩

variable {N : ℕ}

def legs {G : ∀ j ≤ N, Cover p K (Fin (j + 1))} (m : ∀ j (h : j < N), Rec.Mul (G 0 N.zero_le) (G j h.le) (G (j + 1) h)) :
    ∀ j (h : j ≤ N), (Fin (j + 1) → (G 0 N.zero_le).X) → (G j h).X
  | 0, _, x => x 0
  | j + 1, h, x => (m j h).map (x 0) (legs m j (Nat.le_of_lt h) fun i => x i.succ)

theorem nonempty_tower (hn : Module.finrank ℚ_[p] K = N + 1) (hN : 0 < N) {T : Cover p K (Fin (N + 1))} {w c} (hT : T.IsMult w c)
    (n : Homog T) (r : Rigid T) (h : HasCurve T (lam U (U.π ^ (N + 1)))) :
    ∃ T : Tower U N, ∀ i j (e : i + j + 1 = N), Nonempty (Rec.Mul (T.G i (by omega)) (T.G j (by omega)) (T.G N le_rfl)) := by
  have ex : ∀ j ≤ N, ∃ G : Cover p K (Fin (j + 1)), Homog G ∧ Rigid G ∧ HasCurve G (lam U (U.π ^ (j + 1))) ∧
      (j < N → G.IsStd U) ∧ (j = N → ∃ w c, G.IsMult w c) := fun j hj => by
    obtain rfl | hj := hj.eq_or_lt
    · exact ⟨T, n, r, h, by simp, fun _ => ⟨w, c, hT⟩⟩
    have l := slope U j.add_one_ne_zero (by omega)
    obtain ⟨G, a, b⟩ := exists_std U j.add_one_ne_zero (by omega)
    exact ⟨G, b, l.rigid a, l.hasCurve a, fun _ => a, fun e => (hj.ne e).elim⟩
  choose G n r h s t using ex
  obtain ⟨w, c, t⟩ := t N le_rfl rfl
  have m j (hj : j < N) : Rec.Mul (G 0 N.zero_le) (G j hj.le) (G (j + 1) hj) :=
    (nonempty_mul j.add_one_ne_zero (by omega) (s 0 _ hN) (s j _ hj) (n _ _) (n _ _) (n _ _) (r _ _) (h _ _)).some
  refine ⟨{ rank := hn, G := G, pos := hN, isStd := fun j h => s j _ h, w := w, c := c, isMult := t, mul := m, prod := legs m
            prod_zero := fun _ => rfl, prod_succ := fun j hj x i => ?_ }, fun i j e => nonempty_mul (U := U) j.add_one_ne_zero (by omega)
    (s i _ (by omega)) (s j _ (by omega)) (n _ _) (n _ _) (n _ _) (r _ _) (by rw [show j + 1 + (i + 1) = N + 1 by omega]; exact h _ _)⟩
  let D := std p (Fin (j + 1 + 1))
  have hq τ j hj x : (G j hj).q τ (legs m j hj x) = ∏ i, (G 0 _).q τ (x i) := by
    induction j with
    | zero => simp [legs]
    | succ j ih => rw [legs, (m j hj).q_map, ih, Fin.prod_univ_succ (n := j + 1)]
  have hm k hk (φ : Fin (k + 1) → _) (h : ∀ i, D.IsMor (G 0 N.zero_le).D (CompletedUnramifiedIntegers p K) (φ i)) : D.IsMor (G k hk).D (CompletedUnramifiedIntegers p K) fun v => legs m k hk (φ · v) := by
    induction k with
    | zero => exact h 0
    | succ k ih => exact (m k hk).mor.comp ((h 0).prod (ih _ _ fun i => h i.succ))
  choose φ hφ e using fun i => exists_mor (K := K) (D := D) (G 0 N.zero_le).D (fun _ => .coord i) fun _ _ => co_lt ..
  obtain ⟨v, hv⟩ := co_surj D fun i => co_lt (G 0 _).D (x i) 0
  obtain rfl : (φ · v) = x := funext fun i => co_inj (D := (G 0 _).D) (funext fun c => by rw [e, hv, Fin.fin_one_eq_zero c])
  refine Rigid.ext (r _ hj) (hm _ hj φ hφ) ((m j hj).mor.comp ((hφ i).prod (hm j _ _ fun k => hφ (i.succAbove k)))) (fun τ v => ?_) v
  simp only [Function.comp, (m j hj).q_map, hq]
  exact Fin.prod_univ_succAbove _ i
end ArtinSoluble.C.Rec.Tower₄
