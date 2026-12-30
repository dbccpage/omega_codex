import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section15.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter Polynomial Finset ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N
variable {p : ℕ} [hp : Fact p.Prime] {c : ℝ}
def o2S (pc : ‖(p : PadicAlgCl p)‖ ≤ c) (b : ℕ) : Subsemiring (ℕ → PadicAlgCl p) where
  carrier := {a | ∀ n ≥ b, ‖a n‖ ≤ 1 ∧ ‖a (n + 1) ^ p - a n‖ ≤ c}
  mul_mem' {u v} h k n o := ⟨o2_mul (h n o).1 (k n o).1, by
    rw [Pi.mul_apply, Pi.mul_apply, show (u (n + 1) * v (n + 1)) ^ p - u n * v n = (u (n + 1) ^ p - u n) * v (n + 1) ^ p + (v (n + 1) ^ p - v n) * u n by ring]
    exact o2_add (o2_mul (h n o).2 (norm_pow_le_one_of_norm_le_one₄ (k _ (Nat.le_succ_of_le o)).1 p)) (o2_mul (k n o).2 (h n o).1)⟩
  one_mem' n _ := ⟨norm_one.le, by simpa using (norm_nonneg _).trans pc⟩
  add_mem' {u v} h k n o := ⟨o2_add (h n o).1 (k n o).1, by
    have := o2_add (o2_fr hp.out (h _ (Nat.le_succ_of_le o)).1 (k _ (Nat.le_succ_of_le o)).1 pc 1) (o2_add (h n o).2 (k n o).2)
    rw [pow_one] at this
    convert this using 2
    simp only [Pi.add_apply]
    ring⟩
  zero_mem' n _ := ⟨by simp, by simpa [hp.out.ne_zero] using (norm_nonneg _).trans pc⟩
theorem norm_shift_pow_prime_pow_sub_le {pc : ‖(p : PadicAlgCl p)‖ ≤ c} {b s : ℕ} {a} (h : a ∈ o2S pc b) (o : b ≤ s) (N : ℕ) : ‖a (s + N) ^ p ^ N - a s‖ ≤ c := by
  induction N with
  | zero => simpa using (norm_nonneg _).trans pc
  | succ N i =>
    have k := h (s + N) (le_add_right o)
    have := o2_add (o2_cg (norm_pow_le_one_of_norm_le_one₄ (h (s + N + 1) (by omega)).1 p) k.1 k.2 (p ^ N)) i
    rwa [sub_add_sub_cancel, ← pow_mul, ← pow_succ'] at this
theorem norm_prime_padicAlgCl_eq_inv₂ : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
theorem finiteIndex_of_isOpen_padic_galois {U : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} (o : IsOpen (U : Set (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))) : U.FiniteIndex :=
  have := U.quotient_finite_of_isOpen o
  U.finiteIndex_of_finite_quotient
theorem exists_fixed_pow_prime_pow_approx (pf : RootsModuloP) {H} {l : ℕ → PadicAlgCl p} {ρ : ℝ} (st : LimitFieldCondition H) (fx : SequenceCondition H l) (r0 : 0 < ρ) (r1 : ρ < 1) (e : ∀ᶠ n in atTop, ‖l n‖ ^ p ^ n = ρ) (J) {a n} (a1 : ‖a‖ ≤ 1) (h : ∀ σ ∈ H n ⊓ J, σ a = a) (N : ℕ) :
    ∃ z m, ‖z‖ ≤ 1 ∧ (∀ σ ∈ H m ⊓ J, σ z = z) ∧ ‖z ^ p ^ N - a‖ ≤ (p : ℝ)⁻¹ := by
  induction N with
  | zero => exact ⟨a, n, a1, h, by simp⟩
  | succ N i =>
    obtain ⟨z, m, z1, f, g⟩ := i
    obtain ⟨w, k, u, v⟩ := pf p (fun n => H n ⊓ J) l ρ (fun n => ⟨inf_le_inf_right _ (st n).1, by
      have := finiteIndex_of_isOpen_padic_galois (H (n + 1)).isOpen
      refine le_trans (le_of_eq ?_) ((Subgroup.relIndex_le_of_le_right (K := (H n).toSubgroup ⊓ J.toSubgroup) inf_le_left Subgroup.FiniteIndex.index_ne_zero).trans (st n).2)
      rw [← Subgroup.inf_relIndex_right (H (n + 1)).toSubgroup, ← inf_assoc, inf_eq_left.2 (show (H (n + 1)).toSubgroup ≤ (H n).toSubgroup from (st n).1)]
      rfl⟩) ⟨fx.1, fx.2.mono fun n o σ q => o σ q.1⟩ r0 r1 e z m z1 f
    have w1 : ‖w ^ p‖ ≤ 1 := by simpa using o2_add (v.trans (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hp.out.pos))) z1
    refine ⟨w, k, (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (norm_pow w p ▸ w1), u, ?_⟩
    have := o2_add (o2_cg w1 z1 v (p ^ N)) g
    rwa [sub_add_sub_cancel, ← pow_mul, ← pow_succ'] at this
variable {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] {v : AbsoluteValue Ω ℝ} (L : LimitField₂ p v)
def sequenceLimitSubsemiring : Subsemiring ((ℕ → PadicAlgCl p) × L.K) where
  carrier := {z | L.Lc z.1 z.2}
  mul_mem' := fun ⟨h, e⟩ ⟨k, f⟩ => by
    simp only [Set.mem_ofPred_eq, LimitField₂.Lc, Prod.fst_mul, Pi.mul_apply, map_mul]
    exact ⟨mul_mem h k, (L.r.map_mul ⟨_, h⟩ ⟨_, k⟩).trans (congrArg₂ _ e f)⟩
  one_mem' := by
    simp only [Set.mem_ofPred_eq, LimitField₂.Lc, Prod.fst_one, Pi.one_apply, map_one]
    exact ⟨one_mem L.A, L.r.map_one⟩
  add_mem' := fun ⟨h, e⟩ ⟨k, f⟩ => by
    simp only [Set.mem_ofPred_eq, LimitField₂.Lc, Prod.fst_add, Pi.add_apply, map_add]
    exact ⟨add_mem h k, (L.r.map_add ⟨_, h⟩ ⟨_, k⟩).trans (congrArg₂ _ e f)⟩
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, LimitField₂.Lc, Prod.fst_zero, Pi.zero_apply, map_zero]
    exact ⟨zero_mem L.A, L.r.map_zero⟩
variable {L}
theorem o2_eq {a b k k'} (h : L.Lc a k) (h' : L.Lc b k') (e : a =ᶠ[atTop] b) : k = k' := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', rfl⟩ := h'
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  exact tendsto_nhds_unique (L.nrm _) (tendsto_const_nhds.congr' ((e.filter_mono L.le).mono fun n o => by simp [o, hp.out.ne_zero]))
theorem o2_lim (hv : ∀ c : PadicAlgCl p, v (algebraMap _ Ω c) = ‖c‖) {pc : ‖(p : PadicAlgCl p)‖ ≤ c} {b s : ℕ} {a k} (h : a ∈ o2S pc b) (o : b ≤ s) (e : L.Lc a k) {θ : ℝ} (t : ‖a s‖ ≤ θ) (t' : c ≤ θ) : ‖k‖ ≤ θ ^ p ^ s := by
  obtain ⟨m, rfl⟩ := e
  refine le_of_tendsto (L.nrm _) (((eventually_ge_atTop s).filter_mono L.le).mono fun n q => ?_)
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le q
  have := o2_add ((norm_shift_pow_prime_pow_sub_le h o N).trans t') t
  rw [sub_add_cancel, norm_pow] at this
  show v (algebraMap _ Ω _) ^ _ ≤ _
  rw [hv, pow_add, pow_mul']
  exact pow_le_pow_left₀ (by positivity) this _
omit hp in
theorem o2_E {K : Type} [NontriviallyNormedField K] {l : K} (k : ℕ) : ∀ {a : K}, a ^ p ^ k = l → a ∈ AuxiliarySubfieldHull p {l} := by
  induction k with
  | zero => exact fun e => Subfield.mem_sInf.2 fun E h => h.1 (by simpa using e)
  | succ k i => exact fun e => Subfield.mem_sInf.2 fun E h => h.2.2 _ (Subfield.mem_sInf.1 (i (by rwa [← pow_mul, ← pow_succ'])) E h)
set_option maxHeartbeats 800000 in
theorem o2_core (pf : RootsModuloP) (hv : ∀ c : PadicAlgCl p, v (algebraMap _ Ω c) = ‖c‖) (uc : ∀ a, IsCompatibleSequence a → ∃ k, L.Lc a k ∧ ∀ s, L.Lc (fun n => a (n - s)) (k ^ p ^ s)) {H J l x l' x'} {C : ℕ} (st : LimitFieldCondition H) (_an : Antitone J)
    (bd : ∀ s n, s ≤ n → (J s).toSubgroup.relIndex (H n).toSubgroup ≤ C * p ^ s) (fl : SequenceCondition H l) (fx : SequenceCondition (H ⊓ J) x) (ll : L.Lc l l') (xx : L.Lc x x') (r0 : 0 < ‖l'‖) (r1 : ‖l'‖ < 1)
    (lr : ∀ᶠ n in atTop, ‖l n‖ ^ p ^ n = ‖l'‖) (x1 : ∀ᶠ n in atTop, ‖x n‖ ≤ 1) (x2 : ‖x'‖ ≤ 1) : IsThinOver (AuxiliarySubfieldHull p {l'}) x' := by
  classical
  intro δ' d'
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ δ' := ⟨min δ' 2⁻¹, lt_min d' (by norm_num), min_lt_of_right_lt (by norm_num), min_le_left ..⟩
  have p1 := hp.out.one_lt
  have pn := fun n => pow_ne_zero n hp.out.ne_zero
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
  have ah : Antitone H := antitone_nat_of_succ_le fun n => (st n).1
  have fH := fun n => finiteIndex_of_isOpen_padic_galois (H n).isOpen
  have fJ := fun n => finiteIndex_of_isOpen_padic_galois (J n).isOpen
  have C0 : C ≠ 0 := fun e => Subgroup.FiniteIndex.index_ne_zero (Nat.le_zero.1 ((bd 0 0 le_rfl).trans_eq (by rw [e, zero_mul])))
  have ix : ∀ n, (H n).toSubgroup.index ≤ (H 0).toSubgroup.index * p ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n i => rw [← Subgroup.relIndex_mul_index (show (H (n + 1)).toSubgroup ≤ (H n).toSubgroup from (st n).1), pow_succ', mul_left_comm]; exact Nat.mul_le_mul (st n).2 i
  obtain ⟨c₁, u1, v1⟩ := fl.1
  obtain ⟨c₂, u2, v2⟩ := fx.1
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((v1.and v2).and ((fl.2.and fx.2).and ((x1.and lr).and (((tendsto_pow_atTop_nhds_zero_of_lt_one p0.le (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 p1))).comp
    (tendsto_pow_atTop_atTop_of_one_lt p1)).eventually (gt_mem_nhds r0)))))
  have l1 : ∀ n ≥ b, ‖l n‖ < 1 := fun n o => (pow_lt_one_iff_of_nonneg (norm_nonneg _) (pn n)).1 ((hb n o).2.2.1.2.trans_lt r1)
  have lb : (p : ℝ)⁻¹ < ‖l b‖ := lt_of_pow_lt_pow_left₀ (p ^ b) (norm_nonneg _) ((hb b le_rfl).2.2.2.trans_eq (hb b le_rfl).2.2.1.2.symm)
  obtain ⟨c, c1, c2, c3, c4⟩ : ∃ c < 1, c₁ ≤ c ∧ c₂ ≤ c ∧ (p : ℝ)⁻¹ / ‖l b‖ ≤ c := ⟨max (max c₁ c₂) _, max_lt (max_lt u1 u2) ((div_lt_one (p0.trans lb)).2 lb), le_max_of_le_left (le_max_left ..),
    le_max_of_le_left (le_max_right ..), le_max_right ..⟩
  have c0 : 0 < c := (div_pos p0 (p0.trans lb)).trans_le c4
  rw [div_le_iff₀ (p0.trans lb)] at c4
  have c5 := c4.trans (mul_le_of_le_one_right c0.le (l1 b le_rfl).le)
  have pc := norm_prime_padicAlgCl_eq_inv₂.trans_le c5
  have xs : x ∈ o2S pc b := fun n o => ⟨(hb n o).2.2.1.1, (hb n o).1.2.trans c3⟩
  generalize hr : (H 0).toSubgroup.index * p ^ b = r
  have r2 : r ≠ 0 := hr ▸ mul_ne_zero Subgroup.FiniteIndex.index_ne_zero (pn b)
  obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (pow_pos d0 (r * (2 * C))) c1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos d0 (r * (C * p ^ (b + i)))) c1
  obtain ⟨z, k, z1, z2, z3⟩ := exists_fixed_pow_prime_pow_approx pf st fl r0 r1 lr (J (b + i)) (xs (b + i) le_self_add).1 (hb (b + i) le_self_add).2.1.2 N
  have ls : (fun n => l (n + k)) ∈ o2S pc b := fun n o => ⟨(l1 _ (le_add_right o)).le, by
    have := (hb (n + k) (le_add_right o)).1.1.trans c2
    rwa [Nat.add_right_comm] at this⟩
  obtain ⟨μ, m1, m2⟩ := uc (fun n => l (n + k)) ⟨c, c1, (eventually_ge_atTop b).mono fun n o => (ls n o).2⟩
  replace m2 := o2_eq (m2 k) ll ((eventually_ge_atTop k).mono fun n o => congrArg l (Nat.sub_add_cancel o))
  have y1 := (xs (b + i + N) (by omega)).1
  have yz : ‖x (b + i + N) - z‖ ^ p ^ N ≤ c := norm_sub_pow_prime_pow_le₂ hp.out y1 z1 pc (by
    have := o2_sub (norm_shift_pow_prime_pow_sub_le xs (s := b + i) le_self_add N) (z3.trans c5)
    rwa [sub_sub_sub_cancel_right] at this)
  have up : ∀ {u : ℝ} {s t M : ℕ}, 0 ≤ u → u ^ p ^ M ≤ c → s ≤ t → u ^ p ^ (t + M) ≤ c ^ p ^ s := fun u0 h o => by
    rw [pow_add, pow_mul']
    exact (pow_le_pow_left₀ (pow_nonneg u0 _) h _).trans (pow_le_pow_of_le_one c0.le c1.le (Nat.pow_le_pow_right p1.le o))
  have io : ∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) a, ‖g a‖ = ‖a‖ := fun g a => (spectralNorm_eq_of_equiv g a).symm
  have oT := stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) z
  have fT := finiteIndex_of_isOpen_padic_galois oT
  have fin := fun A : Subgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) => Set.finite_of_ncard_ne_zero ((ncard_orbit_eq_relIndex_stabilizer z A).trans_ne Subgroup.FiniteIndex.index_ne_zero)
  have cd := fun A => (Set.ncard_eq_toFinset_card _ (fin A)).symm.trans (ncard_orbit_eq_relIndex_stabilizer z A)
  have me : ∀ A w, w ∈ (fin A).toFinset ↔ ∃ g ∈ A, g z = w := fun A w => (fin A).mem_toFinset.trans ⟨fun ⟨g, e⟩ => ⟨g.1, g.2, e⟩, fun ⟨g, a, e⟩ => ⟨⟨g, a⟩, e⟩⟩
  generalize hm : b + i + N + k = m
  have pr := prod_pow_le_pow_card_mul_card (C := C) p1 c0.le c1.le (Z := (fin (H m).toSubgroup).toFinset) (S := Ico b (b + i)) (W := fun s => (fin ((J s).toSubgroup ⊓ (H m).toSubgroup)).toFinset)
    (f := fun w => ‖x (b + i + N) - w‖ ^ p ^ (b + i + N)) (fun w q => by
      obtain ⟨g, -, rfl⟩ := (me _ _).1 q
      exact ⟨by positivity, pow_le_one₀ (norm_nonneg _) (o2_sub y1 ((io g z).trans_le z1))⟩) fun s q => by
    obtain ⟨q1, q2⟩ := mem_Ico.1 q
    refine ⟨fun w o => (me _ _).2 (((me _ _).1 o).imp fun g a => ⟨a.1.2, a.2⟩), ?_, fun w o => ?_⟩
    · rw [cd, cd]
      exact (relIndex_le_relIndex_mul_relIndex_inf _ _ _).trans (Nat.mul_le_mul_right _ (bd s m (by omega)))
    obtain ⟨g, a, rfl⟩ := (me _ _).1 o
    rw [← sub_add_sub_cancel _ (g (x (b + i + N))), ← map_sub]
    refine (le_max_iff.1 (IsUltrametricDist.norm_add_le_max _ _)).elim (fun e => (pow_le_pow_left₀ (norm_nonneg _) e _).trans ?_)
      fun e => (pow_le_pow_left₀ (norm_nonneg _) (e.trans_eq (io _ _)) _).trans (up (norm_nonneg _) yz q2.le)
    obtain ⟨M, e⟩ := Nat.exists_eq_add_of_le (show s ≤ b + i + N by omega)
    rw [e] at y1 ⊢
    refine up (norm_nonneg _) (norm_sub_pow_prime_pow_le₂ hp.out y1 ((io _ _).trans_le y1) pc ?_) le_rfl
    have := o2_sub (norm_shift_pow_prime_pow_sub_le xs q1 M) ((io g _).trans_le (norm_shift_pow_prime_pow_sub_le xs q1 M))
    rwa [map_sub, map_pow, (hb s q1).2.1.2 g ⟨ah (show s ≤ m by omega) a.2, a.1⟩, sub_sub_sub_cancel_right] at this
  rw [prod_pow, Nat.card_Ico, Nat.add_sub_cancel_left, cd] at pr
  have d3 : (MulAction.stabilizer _ z).relIndex (H m).toSubgroup ≤ C * p ^ (b + i) := (Subgroup.relIndex_le_of_le_left (H := (J (b + i)).toSubgroup ⊓ (H m).toSubgroup)
    (fun g a => z2 g ⟨ah (show k ≤ m by omega) a.2, a.1⟩) Subgroup.FiniteIndex.index_ne_zero).trans ((Subgroup.inf_relIndex_right _ _).trans_le (bd _ m (by omega)))
  have d4 : (MulAction.stabilizer _ z).relIndex (H m).toSubgroup ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have d5 := Subgroup.relIndex_mul_index (inf_le_right : MulAction.stabilizer _ z ⊓ (H m).toSubgroup ≤ _)
  rw [Subgroup.inf_relIndex_right] at d5
  generalize (MulAction.stabilizer _ z).relIndex (H m).toSubgroup = d at pr d3 d4 d5
  have mb : m = b + (i + N + k) := by omega
  have lm := (hb m (by omega)).2.1.1
  obtain ⟨a, a1, a2⟩ := o2_rel (⟨_, oT⟩ ⊓ H m) (fun s : Fin (p ^ (i + N + k)) × Fin (r * d + 1) => l m ^ s.1.1 * z ^ s.2.1)
    (fun s g q => by rw [map_mul, map_pow, map_pow, lm g q.2, show g z = z from q.1]) (d5.symm.trans_lt ((Nat.mul_le_mul_left d (ix m)).trans_lt (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mb, pow_add, ← mul_assoc (Subgroup.index _), hr, ← mul_assoc, mul_comm, mul_comm d]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (pn _).bot_lt)))
  obtain ⟨n, e, t, j, n1, n2, n3⟩ := o2_int (Z := (fin (H m).toSubgroup).toFinset) (l1 m (by omega)) c1 (c4.trans_eq (congrArg (c * ·) ((pow_left_inj₀ (norm_nonneg _) (by positivity) (pn b)).1 (by
      rw [← pow_mul', ← pow_add, ← mb, (hb m (by omega)).2.2.1.2, (hb b le_rfl).2.2.1.2])))) y1 a2 fun w q => by
    obtain ⟨g, o, rfl⟩ := (me _ _).1 q
    exact ⟨(io g z).trans_le z1, by simpa only [map_sum, map_mul, map_pow, AlgEquiv.commutes, lm g o, map_zero] using congrArg g a1⟩
  have w1 : (∑ s, n s * ((fun n => l (n + k), μ) : _ × L.K) ^ e s.1 * (x, x') ^ s.2.1) ∈ sequenceLimitSubsemiring L := sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ _) (pow_mem m1 _)) (pow_mem xx _)
  have w2 := o2_lim hv (s := b + i + N) (pc := pc) (b := b) (by
    simp only [Prod.fst_sum]
    exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ _) (pow_mem ls _)) (pow_mem xs _)) (by omega) w1 (by
      simpa only [Prod.fst_sum, Finset.sum_apply, Prod.fst_mul, Prod.pow_fst, Prod.fst_natCast, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, hm] using n3) (le_max_right _ c)
  simp only [Prod.snd_sum, Prod.snd_mul, Prod.pow_snd, Prod.snd_natCast] at w2
  obtain ⟨P, P1, P2, P3, P4⟩ := exists_monic_coeff_mem_norm_eval_le hp.out (o2_E k m2) ((pow_lt_one_iff_of_nonneg (norm_nonneg _) (pn k)).1 (by rwa [← norm_pow, m2])) x2 n e n1 n2 (pow_pos d0 (r * d)) (w2.trans (by
    refine max_rec' (fun u : ℝ => u ^ _ ≤ _) (le_of_pow_le_pow_left₀ (mul_ne_zero two_ne_zero C0) (pow_pos d0 _).le (pr.trans ?_))
      ((pow_le_pow_of_le_one c0.le c1.le (le_add_self.trans (Nat.lt_pow_self p1).le)).trans (hN.le.trans (pow_le_pow_of_le_one d0.le d1.le (Nat.mul_le_mul_left r d3))))
    rw [← pow_mul, mul_right_comm, pow_mul, pow_mul _ _ d]
    exact pow_le_pow_left₀ (pow_pos c0 _).le hi.le d))
  refine ⟨P, P1, fun o => ?_, P3, P4.trans ((pow_le_pow_of_le_one d0.le d1.le P2).trans (pow_le_pow_left₀ d0.le d2 _))⟩
  rw [P1.natDegree_eq_zero.1 o, eval_one, norm_one] at P4
  exact P4.not_gt (pow_lt_one₀ d0.le d1 (mul_ne_zero r2 d4))
theorem o2_of (uc : ConstantsAndShiftsAreRoots) (pf : RootsModuloP) : O2 := by
  intro p hp Ω _ _ _ v p2 na hv L H J l x l' x' C st an bd fl fx ll xx l0 r1
  replace uc := (uc p Ω v p2 na hv L).2
  have nr : ∀ a k, IsCompatibleSequence a → L.Lc a k → k ≠ 0 → ∀ᶠ n in atTop, ‖a n‖ ^ p ^ n = ‖k‖ := fun a k m q n => by
    obtain ⟨k', e, -, f, -⟩ := uc a m
    obtain rfl := o2_eq e q .rfl
    exact (f n).choose_spec.2
  have lr := nr l l' fl.1 ll l0
  have r0 := norm_pos_iff.2 l0
  have pn := fun n => pow_ne_zero n hp.out.ne_zero
  obtain rfl | x0 := eq_or_ne x' 0
  · exact fun δ d => ⟨X, monic_X, by simp, fun m => by rw [coeff_X]; split_ifs; exacts [one_mem _, zero_mem _], by simpa using d.le⟩
  have st' : ∀ e : ℕ, SequenceCondition (H ⊓ J) (l ^ e * x) ∧ L.Lc (l ^ e * x) (l' ^ e * x') := fun e => by
    induction e with
    | zero => simpa using ⟨fx, xx⟩
    | succ e i =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      have n := nr _ _ i.1.1 i.2 (mul_ne_zero (pow_ne_zero _ l0) x0)
      generalize l ^ e * x = w at i n
      obtain ⟨c₁, u1, v1⟩ := fl.1
      obtain ⟨c₂, u2, v2⟩ := i.1.1
      obtain ⟨θ, t1, t2⟩ : ∃ θ > 1, max c₁ 0 * θ < 1 := (((continuous_const_mul (max c₁ 0)).tendsto' 1 _ (mul_one _)).eventually (gt_mem_nhds (max_lt u1 one_pos))).exists_gt
      refine ⟨⟨⟨_, max_lt u2 t2, ?_⟩, (fl.2.and i.1.2).mono fun n o σ q => by rw [Pi.mul_apply, map_mul, o.1 σ q.1, o.2 σ q]⟩, (sequenceLimitSubsemiring L).mul_mem (x := (l, l')) (y := (w, _)) ll i.2⟩
      filter_upwards [v1, v2, n, (tendsto_add_atTop_nat 1).eventually lr, ((tendsto_pow_atTop_atTop_of_one_lt t1).comp (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)).eventually_ge_atTop ‖l' ^ e * x'‖] with n a b c d f
      rw [Pi.mul_apply, Pi.mul_apply, show (l (n + 1) * w (n + 1)) ^ p - l n * w n = (w (n + 1) ^ p - w n) * l (n + 1) ^ p + (l (n + 1) ^ p - l n) * w n by ring]
      refine o2_add ((o2_mul b (norm_pow_le_one_of_norm_le_one₄ ((pow_le_one_iff_of_nonneg (norm_nonneg _) (pn _)).1 (d.trans_le r1.le)) p)).trans (le_max_left ..)) (le_max_of_le_right ?_)
      rw [norm_mul]
      exact mul_le_mul (le_max_of_le_left a) (le_of_pow_le_pow_left₀ (pn n) (one_pos.trans t1).le (c.trans_le f)) (norm_nonneg _) (le_max_right ..)
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 x0)) r1
  have x2 : ‖l' ^ e * x'‖ ≤ 1 := by rw [norm_mul, norm_pow]; exact ((lt_inv_mul_iff₀' (norm_pos_iff.2 x0)).1 (by rwa [mul_one])).le
  have u0 := pow_ne_zero e l0
  intro δ d
  obtain ⟨P, a, b, f, g⟩ := o2_core pf hv (fun a m => (uc a m).imp fun _ o => ⟨o.1, o.2.1⟩) st an bd fl (st' e).1 ll (st' e).2 r0 r1 lr ((nr _ _ (st' e).1.1 (st' e).2 (mul_ne_zero u0 x0)).mono fun n o =>
    (pow_le_one_iff_of_nonneg (norm_nonneg _) (pn n)).1 (o.trans_le x2)) x2 _ (mul_pos (norm_pos_iff.2 u0) d)
  refine ⟨P.scaleRoots (l' ^ e)⁻¹, (monic_scaleRoots_iff _).2 a, by rwa [natDegree_scaleRoots], fun m => ?_, ?_⟩
  · rw [coeff_scaleRoots]
    exact mul_mem (f m) (pow_mem (inv_mem (pow_mem (o2_E 0 (pow_one _)) _)) _)
  · rw [← inv_mul_cancel_left₀ u0 x', scaleRoots_eval_mul, natDegree_scaleRoots, norm_mul, norm_pow, norm_inv, inv_pow, inv_mul_le_iff₀ (pow_pos (norm_pos_iff.2 u0) _), ← mul_pow]
    exact g
end ProPGrothendieck.CurveTowers.U
