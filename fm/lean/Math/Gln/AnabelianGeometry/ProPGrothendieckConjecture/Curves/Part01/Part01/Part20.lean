import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part21

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Multiplicative ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) (τ φ : Y.Q →* Multiplicative ℤ_[p])
def K1b (E : Y.Q → ℤ_[p]) : Prop := Continuous E ∧ (∀ g h, (p : ℤ_[p]) ∣ E (g * h) - (E g + E h - 2 * toAdd (φ g) * toAdd (τ h))) ∧ (∀ g ∈ ({S.a 0, S.b 0} : Set _), (p : ℤ_[p]) ∣ E g + toAdd (τ g) * toAdd (φ g)) ∧
  ∀ d ∈ MarkPowerSubgroup S 0, E d = 0
variable {τ φ}
theorem cusp_conj_mem_markPowerSubgroup_zero (i : Fin r) (q) : cu S i.succ q ∈ MarkPowerSubgroup S 0 := Subgroup.le_topologicalClosure _ (Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (by exact ⟨i, by simp⟩)) q)
theorem k1_k1 (i : Fin r) : S.c i.succ (ofAdd 1) ∈ MarkPowerSubgroup S 0 := by simpa [cu] using cusp_conj_mem_markPowerSubgroup_zero S i 1
theorem mem_levelSubgroup_iff_pow_dvd₂ {k d} : d ∈ OrdinaryCyclicTowerLevel τ k ↔ (p : ℤ_[p]) ^ k ∣ toAdd (τ d) := Ideal.mem_span_singleton
theorem exists_classes_killing_markPowerSubgroup (c : Continuous τ) (c' : Continuous φ) (z : ∀ i q, τ (cu S i q) = 1 ∧ φ (cu S i q) = 1) (U : OpenSubgroup Y.Q) (u : ∀ d, d ∈ U.toSubgroup ↔ (p : ℤ_[p]) ^ 1 ∣ toAdd (φ d)) {T₀} (t : τ T₀ = ofAdd 1) (t' : φ T₀ = 1) :
    ∃ (e : ∀ k, ↥(OrdinaryCyclicTowerLevel τ k ⊓ U.toSubgroup) →* Multiplicative ℤ_[p]) (E : _), K1b S τ φ E ∧ (∀ d, toAdd (e 0 d) = E d) ∧ ∀ k, (Continuous (e k) ∧
      ∀ (d : ↥(OrdinaryCyclicTowerLevel τ k ⊓ U.toSubgroup)) (d' : Fin p → ↥(OrdinaryCyclicTowerLevel τ (k + 1) ⊓ U.toSubgroup)), (∀ i, (d' i).1 = (T₀ ^ (i * p ^ k))⁻¹ * d * T₀ ^ (i * p ^ k)) → e k d = ∏ i, e (k + 1) (d' i)) ∧
        KillsSubgroup (MarkPowerSubgroup S 0) (e k) ∧ ∀ a, ∃ w, IsPowerDifferenceModP τ T₀ a (e k) w ∧ KillsSubgroup (MarkPowerSubgroup S 0) w := by
  let ρ : Y.Q → ℤ_[p] × ℤ_[p] := fun g => (toAdd (τ g), toAdd (φ g))
  have cρ : Continuous ρ := (continuous_toAdd.comp c).prodMk (continuous_toAdd.comp c')
  have z' : ∀ (i : Fin r) q, ρ (cu S i.succ q) = 0 := fun i q => by simp [ρ, z]
  have tn : ∀ n : ℕ, ρ (T₀ ^ n) = ((n : ℤ_[p]), 0) := fun n => by simp [ρ, t, t']
  obtain ⟨F, f, f1, f2⟩ := k1_grp S (ρ := ρ) (fun g h => by simp [ρ]) cρ fun i => by simpa [cu] using z' i 1
  have m : ∀ k d, d ∈ OrdinaryCyclicTowerLevel τ k ⊓ U.toSubgroup ↔ ρ d ∈ padicPairSubgroup p k 1 := fun k d => (and_congr mem_levelSubgroup_iff_pow_dvd₂ (u d)).trans (k1_m (z := ρ d)).symm
  have m' : ∀ k d, d ∈ OrdinaryCyclicTowerLevel τ k ↔ ρ d ∈ padicPairSubgroup p k 0 := fun k d => by simp [mem_levelSubgroup_iff_pow_dvd₂, k1_m, ρ]
  choose e e1 e2 e3 using fun k => k1_cl (f k).1 _ (by convert (k1_o k 1).preimage cρ using 1; exact Set.ext (m k)) (m k) z'
  refine ⟨e, (F 0 · 0), ⟨(f 0).1.2.1 0, f1, f2, fun d o => (e3 0 ⟨d, (e2 0).1 o⟩).symm.trans (congrArg toAdd ((e2 0).2 _ o))⟩, e3 0, fun k => ⟨⟨e1 k, fun d d' h => toAdd.injective ?_⟩, e2 k, fun a => ?_⟩⟩
  · rw [toAdd_prod, e3, (f k).2.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e3, h, cocycle_conj_eq_translate (f _).1 (by simpa [h, ρ] using (m _ _).1 (d' i).2), tn]
  · obtain ⟨W, w, h⟩ := (f k).2.2 a
    obtain ⟨w', w1, w2, w3⟩ := k1_cl w _ (by convert (k1_o k 0).preimage cρ using 1; exact Set.ext (m' k)) (m' k) z'
    refine ⟨w', ⟨w1, fun d d₁ d₂ h1 h2 => ?_⟩, w2⟩
    have o := (m _ _).1 d₁.2
    rw [h1] at o
    rw [w3, e3, e3, h1, h2, cocycle_conj_eq_translate (f _).1 o, tn]
    exact h _ o
variable {S} {E E' : Y.Q → ℤ_[p]}
theorem prime_dvd_conj_sub_add_two_mul (b : K1b S τ φ E) {d} (o : (p : ℤ_[p]) ∣ toAdd (φ d)) (g) : (p : ℤ_[p]) ∣ E (g⁻¹ * d * g) - (E d + 2 * toAdd (φ g) * toAdd (τ d)) := by
  have := b.2.1 g (g⁻¹ * d * g)
  rw [← mul_assoc, mul_inv_cancel_left, show τ (g⁻¹ * d * g) = τ d by simp] at this
  convert dvd_sub (dvd_sub (b.2.1 d g) this) (o.mul_left (2 * toAdd (τ g))) using 1
  ring
theorem k1_2 (Y : Su p) {x : ℤ_[p]} (h : (p : ℤ_[p]) ∣ 2 * x) : (p : ℤ_[p]) ∣ x := (PadicInt.prime_p.dvd_or_dvd h).resolve_left fun o =>
  Y.odd ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 (Int.natCast_dvd_natCast.1 (by simpa using (PadicInt.pow_p_dvd_int_iff (p := p) 1 2).1 (by simpa using o))))
theorem padicInt_isUnit_of_not_prime_dvd {x : ℤ_[p]} (h : ¬ (p : ℤ_[p]) ∣ x) : IsUnit x := by rwa [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, IsLocalRing.notMem_maximalIdeal] at h
theorem k1_res (c : Continuous τ) (c' : Continuous φ) (z : ∀ i q, τ (cu S i q) = 1 ∧ φ (cu S i q) = 1) (b : K1b S τ φ E) {T₀ g₀} (t : τ T₀ = ofAdd 1) (t' : φ T₀ = 1) (n : ¬ (p : ℤ_[p]) ∣ toAdd (φ g₀)) (q) :
    ¬ (p : ℤ_[p]) ∣ E (cu S 0 q) := fun o => n (by
  have z : ∀ i, τ (S.c i (ofAdd 1)) = 1 ∧ φ (S.c i (ofAdd 1)) = 1 := fun i => by simpa [cu] using z i 1
  have e := (m2_rel _ _ _).1 S.one
  have k0 := b.2.2.2 _ (list_prod_mem (List.forall_mem_ofFn_iff.2 (k1_k1 S)))
  have k1 := prime_dvd_conj_sub_add_two_mul b (d := S.c 0 (ofAdd 1)) (by simp [z]) q⁻¹
  rw [inv_inv] at k1
  generalize (List.ofFn fun i : Fin r => S.c i.succ (ofAdd 1)).prod = C at e k0
  have k2 := b.2.1 (S.c 0 (ofAdd 1)) C
  have k3 := b.2.1 (S.c 0 (ofAdd 1) * C) (S.a 0 * S.b 0)
  rw [show S.c 0 (ofAdd 1) * C * (S.a 0 * S.b 0) = S.b 0 * S.a 0 by rw [e]; group, show φ (S.c 0 (ofAdd 1) * C) = 1 by rw [e]; simp] at k3
  have k : (p : ℤ_[p]) ∣ toAdd (φ (S.a 0)) * toAdd (τ (S.b 0)) - toAdd (φ (S.b 0)) * toAdd (τ (S.a 0)) := k1_2 Y (by
    convert dvd_sub (dvd_add (dvd_add (dvd_add k3 k2) (b.2.1 (S.a 0) (S.b 0))) (dvd_sub o k1)) (b.2.1 (S.b 0) (S.a 0)) using 1
    simp only [z, k0, cu, toAdd_one]
    ring)
  refine k1_hom S (E := fun g => toAdd (φ g)) (by simp) (continuous_toAdd.comp c') (fun g m => ?_) (by simp [z]) g₀
  simpa [t, t'] using k1_hom S (E := fun h => toAdd (φ g) * toAdd (τ h) - toAdd (φ h) * toAdd (τ g)) (fun _ _ => ⟨0, by simp; ring⟩) (by fun_prop) (by
    rcases m with rfl | rfl <;> rintro _ (rfl | rfl)
    exacts [by simp, k, dvd_sub_comm.1 k, by simp]) (by simp [z]) T₀)
theorem k1_cmp {l : Y.Q →* Multiplicative ℤ_[p]} (c' : Continuous φ) (z : ∀ i, φ (S.c i (ofAdd 1)) = 1) (b : K1b S τ φ E) (b' : K1b S l φ E') {c} (h : ∀ g, toAdd (τ g) = toAdd (l g) - c * toAdd (φ g)) (g) :
    (p : ℤ_[p]) ∣ E g - E' g - c * toAdd (φ g) ^ 2 := by
  have := b.1
  have := b'.1
  refine k1_hom S (E := fun g => E g - E' g - c * toAdd (φ g) ^ 2) (fun g g' => ?_) (by fun_prop) (fun g m => ?_) (fun i => by simp [z, b.2.2.2 _ (k1_k1 S i), b'.2.2.2 _ (k1_k1 S i)]) g
  · convert dvd_sub (b.2.1 g g') (b'.2.1 g g') using 1
    simp only [h, map_mul, toAdd_mul]
    ring
  · convert dvd_sub (b.2.2.1 g m) (b'.2.2.1 g m) using 1
    simp only [h]
    ring
theorem exists_dvd_apply_retraction_rank_one {t : Y.Q →* Y.Q} (h : IsRetractionOfRank 1 t) : ∃ z, ∀ (n : ℤ_[p]) (E : Y.Q → ℤ_[p]), Continuous E → (∀ g h, E (g * h) = E g + E h) → n ∣ E z → ∀ g, n ∣ E (t g) := by
  obtain ⟨z, e⟩ := h.2.2
  refine ⟨z 0, fun n E c m a g => ?_⟩
  obtain ⟨H, k, o⟩ := exists_closed_subgroup_mem_iff_forall_dvd (n := n) (ρ := fun _ => (0 : ℤ)) (F := fun g _ => E g) (fun g h _ => by simp [m]) fun _ => c
  exact (o _).1 (closure_minimal ((Subgroup.closure_le H).2 (Set.range_subset_iff.2 fun i => (o _).2 fun _ => Subsingleton.elim 0 i ▸ a)) k (e.le ⟨g, rfl⟩)) 0
theorem k1_of (ls : P.LayersAreSmooth) (ku : P.OrdinaryKummerFormExists) (_ : P.OrdinaryDiscs) (_ : P.A0) (_ : P.A1) (_ : P.A3) (_ : P.A4) (_ : P.D1) (_ : B0) (rc : ClassesWithTwoPoles) (bf : MarkedFrameLemma) : K1 := by
  intro p _ Y T v D x fl na cv xm dx ζ r S z mk m vm ⟨_, l₀, ⟨y, ky, hm⟩, ld, cl⟩
  obtain ⟨oy, ci, -, cd⟩ := bf p Y T v D x fl na cv xm dx ζ r S z mk
  obtain ⟨t₀, rt, tk, -⟩ := oy.2.2.2.1 ⊤ fun q => ⟨q, trivial, fun a _ => by simp⟩
  have pp : p.Prime := Fact.out
  have vp := g2_v1 cv (z 1).1
  have vx : v (p ^ 1 * D x) < 1 := by rwa [dx, mul_one, pow_one]
  have ht : ∀ d, t₀ d = 1 ↔ d ∈ DistinguishedElements T v := Set.ext_iff.1 tk
  have rd := lead_comp_inclusion ls ku p Y T v D ζ t₀ x na cv z rt oy.2.1 ht oy.1.1 dx
  have sb := gh_sub ls ku p Y T v D ζ t₀ x na cv z rt oy.2.1 ht oy.1.1 dx ⊤
  replace ku := ku p Y T v D ζ t₀ x na cv z rt oy.2.1 ht oy.1.1 dx
  replace ls := (ls p Y T v D ζ t₀ x na cv z rt oy.2.1 ht oy.1.1 dx).1
  rw [mk.1] at rt
  let ι := (MonoidHom.id Y.Q).codRestrict (⊤ : OpenSubgroup Y.Q).toSubgroup fun _ => trivial
  have cι : Continuous ι := continuous_id.subtype_mk _
  let l := l₀.comp ι
  have lc : Continuous l := ld.1.comp cι
  have lz : ∀ i q, l (cu S i q) = 1 := fun i q => (cl i q _ rfl).2 id
  replace ky : ∀ O : Subgroup Y.Q, Km T ζ (l.comp O.subtype) 1 y := fun O => ⟨ky.1, fun d => ky.2 (ι d)⟩
  have iv : ∀ {t : Y.Q →* Y.Q}, IsRetractionOfRank 1 t → (t.ker : Set Y.Q) = DistinguishedElements T v → ∀ g, g⁻¹ * t g ∈ DistinguishedElements T v := fun a b g => b.le (show _ = _ by rw [map_mul, map_inv, a.2.1, inv_mul_cancel])
  have lt : ∀ t : Y.Q →* Y.Q, IsRetractionOfRank 1 t → (t.ker : Set Y.Q) = DistinguishedElements T v → IsLeadApproximation T v D ζ ((l / l.comp t).comp (⊤ : Subgroup _).subtype) m 1 := fun t a b => by
    have := sb l₀ ((l.comp t).comp (Subgroup.subtype _)) m 0 ld (((ku ⊤ _ x 0 ((lc.comp a.1).comp continuous_subtype_val) oy.1.1).2 1).2
      (fun d o => (congrArg l (b.ge ((ht _).1 o))).trans l.map_one) one_pos)
    rwa [sub_zero] at this
  clear_value l
  have kc : ∀ {a b : ℤ_[p]}, (p : ℤ_[p]) ∣ a - b → ζ 1 ^ a.appr 1 = ζ 1 ^ b.appr 1 := fun {a b} o => g2_ap (z 1).1.1 (by rw [← sub_add_sub_cancel _ b]; exact dvd_add ((pow_one _).dvd.trans o) (g2_as b 1))
  obtain ⟨T₀, i₀, l1⟩ : ∃ T₀ ∈ DistinguishedElements T v, l T₀ = ofAdd 1 := by
    obtain ⟨d, a, b⟩ : ∃ d ∈ DistinguishedElements T v, ¬ (p : ℤ_[p]) ∣ toAdd (l d) := by
      by_contra! o
      have := (rd ⊤ ⊤ le_rfl _ m (lt t₀ rt tk)).1 x 1 1 oy.1.1 vx ⟨one_ne_zero, fun d => by
        rw [map_one, (g2_c1 (z 1).1 _).2, one_smul]
        simpa [neg_add_eq_sub, dvd_sub_comm] using o _ (iv rt tk d)⟩
      simp [vm] at this
    obtain ⟨c, hc⟩ := (padicInt_isUnit_of_not_prime_dvd b).exists_left_inv
    rw [← hc, ← tk]
    refine PadicInt.denseRange_natCast.induction_on (p := fun c => ofAdd (c * toAdd (l d)) ∈ l '' t₀.ker) c (IsClosed.preimage (t := l '' t₀.ker) (by fun_prop) ?_) fun n => ⟨d ^ n, pow_mem (tk.ge a) n, toAdd.injective (by simp)⟩
    exact ((isClosed_eq rt.1 continuous_const).isCompact.image lc).isClosed
  obtain ⟨φ, c', φi, g₀, n⟩ : ∃ φ : Y.Q →* Multiplicative ℤ_[p], Continuous φ ∧ (∀ d ∈ DistinguishedElements T v, φ d = 1) ∧ ∃ g, ¬ (p : ℤ_[p]) ∣ toAdd (φ g) := by
    have k := (cd ⊤ fun _ _ => trivial).2.2
    have := Nat.finite_of_card_ne_zero (k.trans_ne pp.ne_zero)
    obtain ⟨f, o⟩ := @exists_ne _ (Finite.one_lt_card_iff_nontrivial.1 (pp.one_lt.trans_eq k.symm)) ⟨1, continuous_const, fun _ _ => rfl⟩
    obtain ⟨e, ec, he⟩ := ((rc p Y r S ⊤).2 fun _ _ => trivial).1 f.1 f.2.1
    refine ⟨(e.comp ι).comp t₀, (ec.comp cι).comp rt.1, fun d a => (congrArg (e.comp ι) ((ht d).2 a)).trans (map_one _), not_forall.1 fun a => o (Subtype.ext (MonoidHom.ext fun g => ?_))⟩
    have b := f.2.2 (g⁻¹ * ι (t₀ g)) (iv rt tk g)
    obtain ⟨s, c : toAdd (e _) = _⟩ := a g
    rw [map_mul, map_inv, inv_mul_eq_one] at b
    refine b.trans (toAdd_eq_zero.1 ((he _).1.symm.trans ?_))
    simpa using congrArg PadicInt.toZMod c
  obtain ⟨U₀, uo, u⟩ := g2_op c' 1
  obtain ⟨U, rfl⟩ : ∃ U : OpenSubgroup Y.Q, U.toSubgroup = U₀ := ⟨⟨U₀, uo⟩, rfl⟩
  have iU : DistinguishedElements T v ⊆ U := fun d a => (u d).2 (by simp [φi d a])
  have sx := (oy.2.2.1 U iU).1
  have zz := fun i q => And.intro (lz i q) (φi _ (ci i q))
  obtain ⟨e', E', b', e0, e1⟩ := exists_classes_killing_markPowerSubgroup S lc c' zz U u l1 (φi _ i₀)
  obtain ⟨l', lc', hl⟩ : ∃ l' : U.toSubgroup →* Multiplicative ℤ_[p], Continuous l' ∧ ∀ d, toAdd (l' d) = E' d :=
    ⟨(e' 0).comp (Subgroup.inclusion fun d a => ⟨mem_levelSubgroup_iff_pow_dvd₂.2 (by simp), a⟩), (e1 0).1.1.comp (continuous_subtype_val.subtype_mk _), fun d => e0 _⟩
  clear e0 e1 e'
  obtain ⟨y', ky'⟩ := (ku U l' x 1 lc' sx).1
  have fU : y' ^ p ∈ fx (Qb p) T.af U.toSubgroup := (tower_mem_fixedField_iff T _ _).2 fun d a => (g2_kf z (isKummerRoot_pow z ky' _) ⟨d, a⟩).2 (by simp)
  have cj : ∀ d, v (T.af d (p * D y' / y') - p * D y' / y' - (2 * toAdd (φ d)).appr 1 * m) < 1 := fun d => by
    have k := isKummerRoot_mul z ky' (isKummerRoot_pow z (ky U.toSubgroup) ((2 * toAdd (φ d)).appr 1))
    have := (rd U U le_rfl _ _ (((ku U _ x 1 (lc'.mul ((lc.comp continuous_subtype_val).pow _)) sx).2 1).1 _ k vx)).1 x 1 (T.af d y') sx vx ⟨(map_ne_zero _).2 ky'.1, fun g => by
      have o := (u _).1 g.2
      rw [← m2_ap, show g * d = d * (d⁻¹ * g * d) by group, m2_ap, ky'.2 ⟨d⁻¹ * g * d, (u _).2 (by simpa using o)⟩, m2_lin, hl]
      refine congrArg (· • _) (kc ?_)
      rw [pow_one] at o
      convert dvd_add (prime_dvd_conj_sub_add_two_mul b' o d) ((pow_one (p : ℤ_[p]) ▸ g2_as (2 * toAdd (φ d)) 1).mul_right (toAdd (l g))) using 1
      simp [hl]
      ring⟩
    rw [pow_one, mul_div_assoc _ (D (_ * _)), derivation_mul_div_mul_eq_add D ky'.1 (pow_ne_zero _ (ky ⊤).1), g2_dp D (ky ⊤).1, ls] at this
    convert this using 2
    simp only [hm, map_div₀, map_mul, map_natCast]
    ring
  have v1 : v (p * D y' / y') = 1 := by
    have : v (p * D y' / y') ≤ 1 := by simpa [dx, g2_dp D ky'.1, mul_div_assoc, -Derivation.leibniz_pow, -map_div₀, -map_mul] using abv_mul_logDeriv_le_abv_mul_deriv sx fU 1
    refine this.eq_of_not_lt fun o => not_abv_intCast_lt_one_of_not_dvd na vp (n := (2 * toAdd (φ g₀)).appr 1) (fun a => n (k1_2 Y ?_)) ?_
    · rw [← sub_add_cancel (2 * _) ((2 * toAdd (φ g₀)).appr 1 : ℤ_[p])]
      exact dvd_add (pow_one (p : ℤ_[p]) ▸ g2_as (2 * toAdd (φ g₀)) 1) (Nat.cast_dvd_cast (Int.natCast_dvd_natCast.1 a))
    · have := abv_sub_lt_one_of_lt_one na (abv_sub_lt_one_of_lt_one na ((oy.2.1 g₀ _).trans_lt o) o) (cj g₀)
      rwa [sub_sub_cancel, map_mul, vm, mul_one, ← Int.cast_natCast] at this
  refine ⟨U, p * D y' / y', ⟨iU, l', ⟨y', ky', rfl⟩, by simpa using ((ku U l' x 1 lc' sx).2 1).1 _ ky' vx, fun i q d a => ⟨fun o => padicInt_isUnit_of_not_prime_dvd ?_, fun o => toAdd_eq_zero.1 ?_⟩⟩, fun d => ⟨_, cj d⟩, fun t a b => ?_⟩
  · rw [hl, a, o]
    exact k1_res lc c' zz b' l1 (φi _ i₀) n q
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 o
    rw [hl, a, b'.2.2.2 _ (cusp_conj_mem_markPowerSubgroup_zero S i q)]
  have tc : Continuous (l / l.comp t : _ →* _) := lc.div' (lc.comp a.1)
  have ti : ∀ d ∈ DistinguishedElements T v, (l / l.comp t : _ →* _) d = l d := fun d o => by simp [show t d = 1 from b.ge o]
  have φt : ∀ g, φ (t g) = φ g := fun g => Eq.symm (by simpa [inv_mul_eq_one] using φi _ (iv a b g))
  obtain ⟨s, hs⟩ := exists_dvd_apply_retraction_rank_one (p := p) a
  obtain ⟨c, hc⟩ := (padicInt_isUnit_of_not_prime_dvd fun o => n (φt g₀ ▸ hs _ (fun g => toAdd (φ g)) (by fun_prop) (by simp) o g₀)).exists_left_inv
  obtain ⟨e, E, b₁, e0, e1⟩ := exists_classes_killing_markPowerSubgroup S tc c' (fun i q => ⟨(ti _ (ci i q)).trans (lz i q), (zz i q).2⟩) U u ((ti _ i₀).trans l1) (φi _ i₀)
  have cm := k1_cmp c' (fun i => by simpa [cu] using (zz i 1).2) b₁ b' (c := toAdd (l s) * c) fun g => by
    have := zero_dvd_iff.1 (hs 0 (fun g => toAdd (l g) - toAdd (l s) * c * toAdd (φ g)) (by fun_prop) (fun _ _ => by simp; ring) (by simp [mul_assoc, hc]) g)
    simp only [φt] at this
    simp [sub_eq_zero.1 this]
  refine ⟨_, T₀, e, sup_le (by rintro _ ⟨g, rfl⟩; simp [a.2.1]) (Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_) (isClosed_eq tc continuous_const)), lt t a b, i₀, (ti _ i₀).trans l1,
    ⟨iU, v1, ⟨y', fU, rfl⟩, ?_, fun k => (e1 k).1⟩, fun k => ⟨(e1 k).2.1, fun a _ => (e1 k).2.2 a⟩⟩
  · rintro _ ⟨i, rfl⟩
    exact pow_mem (MonoidHom.mem_ker.2 (by simpa only [cu, one_mul, inv_one, mul_one] using (ti _ (ci i.succ 1)).trans (lz _ 1))) _
  · let O : OpenSubgroup Y.Q := ⟨OrdinaryCyclicTowerLevel (l / l.comp t) 0 ⊓ U.toSubgroup, Subgroup.isOpen_mono (le_inf (fun _ _ => mem_levelSubgroup_iff_pow_dvd₂.2 (by simp)) le_rfl) U.isOpen⟩
    have := ((ku O (e 0) x 1 (e1 0).1.1 (oy.2.2.1 O fun d o => ⟨mem_levelSubgroup_iff_pow_dvd₂.2 (by simp), iU o⟩).1).2 1).1 y' ⟨ky'.1, fun d => (ky'.2 ⟨d, d.2.2⟩).trans (congrArg (· • _) (kc (by
      rw [hl, e0, dvd_sub_comm, ← sub_add_cancel (_ - _) (toAdd (l s) * c * toAdd (φ d) ^ 2)]
      exact dvd_add (cm d) ((dvd_pow (pow_one (p : ℤ_[p]) ▸ (u _).1 d.2.2) two_ne_zero).mul_left (toAdd (l s) * c)))))⟩ vx
    rwa [pow_one] at this
end ProPGrothendieck.CurveTowers.A.P
