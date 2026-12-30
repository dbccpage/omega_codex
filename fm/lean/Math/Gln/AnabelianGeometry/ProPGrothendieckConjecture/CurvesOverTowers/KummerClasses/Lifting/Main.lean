import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Lifting.AllZeros
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.LocalForms.SmallSheets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.LocalLemma

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PadicInt Topology
open scoped Pointwise
section
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {t b : X.Ω} {V : X.ValuationRings} {ρ : Qb p} {g : X.Au} {η : ℕ → Qb p} {e₀ : X.Au → ℤ_[p]} {f : X.Au → ℤ_[l]} {τ : ℕ → X.Ω}
theorem k1_val (hp : p ≠ 2) (hτ : k1_R τ) {c : ℤ_[p]ˣ} {ψ} (h0 : A.Lo (τ 1) V ρ b e₀ c ψ) {e : Fin 2 → _} {a : Fin 2 → _} (av : ∀ i, A.HasValueAtPlace₅ (τ 1) V (e i) (a i)) (gV : g • V = V) {u : ℤ_[p]} (k : HasKummerExponent X.ζ (X.res g) (a 0 / a 1) u)
    {n v K : ℕ} {d : Fin 2 → SheetWithZero l X} {x : Fin 2 → _} {y : Fin 2 → _} (h : ∀ i, (d i).τ = τ ∧ (d i).V = V ∧ (d i).c = p ^ v * c ∧ k1_N (X.res g) c n v (a i) (d i).z (ser (d i).φ (d i).z))
    (vl : ∀ i, HasValuesAtZero A η (e i + (p ^ v : ℤ_[p]) • e₀) f (d i) (g ^ K) (x i) (y i)) : ∃ w : ℤ_[p], x 1 - x 0 = K * p ^ v * (p ^ n * w - c.1 * u) := by
  choose s j α β _ bs k1 k2 _ q _ using vl
  simp only [SheetWithZero.FixesPlaceAndRoots, (h _).1, (h _).2.1] at bs
  rw [map_pow] at k1 k2
  obtain ⟨w, o⟩ := k1_side hp X.ep k (fun i => (h i).2.2.2) k1 k2
  have z i : e i (s i) = 0 := by
    obtain ⟨_, _, _, L, -⟩ := av i
    have := (bs i).1
    rw [mul_smul, show g ^ K • V = V from pow_mem (show g ∈ MulAction.stabilizer _ V from gV) K, inv_smul_eq_iff] at this
    exact (l1_z X.ep L.2).1.1 rfl _ (j i) this.symm
  refine ⟨w, ?_⟩
  simp only [q, Pi.add_apply, Pi.smul_apply, z, (h _).2.2.1, class_apply_eq_of_fixes_place_and_roots X.ep hτ h0.2 (j 0) (j 1) (bs 0) (bs 1), ← o]
  ring
theorem exists_mul_res_eq_smul_eq_fixesParameterAndClasses (h : FixesParameterAndClasses A t V g) (J : A.J ≤ X.PointwiseFixingSubgroup {t}) : ∃ k ∈ A.K, X.res (k * g) = X.res g ∧ (k * g) • V = V ∧ (A.NormalisesGroupAndCusps (k * g) → FixesParameterAndClasses A t V (k * g)) := by
  obtain ⟨k, m, q⟩ := h.2.1
  have j := kernel_le_curveGroup_roots m
  exact ⟨k, m, by rw [map_mul, res_eq_one_iff_fixes_Cs.2 ((l1_cs A).1 j), one_mul], q, fun n => ⟨n, ⟨1, one_mem _, by rwa [one_mul]⟩, by rw [AlgEquiv.mul_apply, h.2.2.1, mem_Fx_singleton_iff.1 (J j)],
    fun e o => (k1_C e).mul_mem (curveGroup_le_of_class o j) (h.2.2.2 e o)⟩⟩
theorem k1_two {G : Type} [Group G] {N N₁ N₂ : Subgroup G} (a : N₁.relIndex N ≠ 0) (c : N₂.relIndex N ≠ 0) {x : G} (m : x ∈ N) : ∃ K ≠ 0, x ^ K ∈ N₁ ∧ x ^ K ∈ N₂ :=
  (Subgroup.exists_pow_mem_of_relIndex_ne_zero (Subgroup.relIndex_inf_ne_zero a c) m).imp fun _ o => ⟨o.1.ne', o.2.2.1⟩
end
theorem k1_min (EU : EulerRankExistsUnique) (sb : TransportAlongGraphCoverings) (ba : ClassBasesAndAction) (pa : ZerosHavePartners) : K1 := by
  rintro p _ X hp A X' A' n₀ R P l _ f t t' ρ ρ' b b' r V v V' v' _ ⟨γ, mγ, rfl⟩ ne γ1 γ2 lim nk fs ph c4 c4' eu sh sh' dc
  obtain ⟨ka, hn, l1, l2⟩ : KummerExponentsExist ∧ HenselSimpleZeros ∧ L1 ∧ L2 := ⟨kummerExponentsExist_holds, henselSimpleZeros_holds, l1_holds, l2_holds⟩
  obtain ⟨τ, hτ, rfl⟩ := exists_root_system_apply_one_eq t
  obtain ⟨τ', hτ', rfl⟩ := exists_root_system_apply_one_eq t'
  obtain ⟨η, z⟩ := (ka p hp l).1
  have nt {r : ℕ} [Fact r.Prime] : 𝓝 (0 : ℤ_[r]) ≠ ⊥ := nhds_neBot.ne
  obtain ⟨e₀, z0, s, j, sV, s1⟩ := k1_e0 (r := p) EU hp c4 v
  obtain ⟨e₀', ⟨z0', m0⟩, -⟩ := (sb p X hp A X' A' n₀ R P).2.1 _ _ e₀ nt z0 (k1_K z0)
  obtain ⟨f', ⟨zf', mf⟩, -⟩ := (sb p X hp A X' A' n₀ R P).2.1 _ _ f nt ph.1 (k1_K ph.1)
  obtain ⟨c, ψ, h0⟩ := (l1 p X hp A _ _ _ _ sh).1.2 e₀ z0
  obtain ⟨c', ψ', h0'⟩ := (l1 p X' hp A' _ _ _ _ sh').1.2 e₀' z0'
  obtain ⟨c, rfl⟩ := isUnit_of_class_apply_eq_one X.ep h0.2 j sV s1
  obtain ⟨c', rfl⟩ : IsUnit c' := by
    obtain ⟨s', m⟩ := P.1.su s j
    have j' : s' ∈ A'.J := ((P.1.nm _ m).2 (res_eq_one_iff_fixes_Cs.2 ((l1_cs A).1 j))).2
    obtain ⟨k, mk, q⟩ := (dc _ m).1 ⟨1, one_mem _, by rwa [one_mul]⟩
    exact isUnit_of_class_apply_eq_one X'.ep h0'.2 (mul_mem (kernel_le_curveGroup_roots mk) j') q (by rw [z0'.1 _ (kernel_le_curveGroup_roots mk) _ j', k1_K z0' k mk, zero_add, ← m0 _ m j, s1])
  let N : Subgroup (X.Au × X'.Au) := R ⊓ ((k1_H X ⊓ (k1_C f ⊓ ⨅ e : {e // A.IsPadicClass p e}, k1_C e.1)).prod (k1_H X'))
  have iw e e' (a : A.IsPadicClass p e) (a' : A'.IsPadicClass p e') (m : MatchAlongGraph A R e e') g (q : g ∈ N) : IsInertiaFixingClasses A e f g.1 ∧ IsInertiaFixingClasses A' e' f' g.2 :=
    have o := Subgroup.mem_iInf.1 q.2.1.2.2 ⟨e, a⟩
    ⟨⟨(P.1.nm g q.1).1, (mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.1 q.2.1.1).1, (mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.1 q.2.1.1).2, o, q.2.1.2.1⟩, (P.2.1.nm _ ⟨g, q.1, rfl⟩).1, (mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.1 q.2.2).1, (mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.1 q.2.2).2, k1_tr P q.1 a' m o, k1_tr P q.1 zf' mf q.2.1.2.1⟩
  have pw g (m : g ∈ R) (a : g.1 (τ 1) = τ 1) (q : g.1 ∈ k1_H X) (q' : g.2 ∈ k1_H X') (o : ∀ e, A.IsPadicClass p e → g.1 ∈ k1_C e) : ∃ K ≠ 0, g ^ K ∈ N := by
    obtain ⟨K, K0, k⟩ := exists_pow_mul_of_Nr hp sh.1 a ph.2.2
    exact ⟨K * 1, by simpa using K0, pow_mem m _, ⟨pow_mem q _, k 1 (mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.1 (pow_mem q _)).1, Subgroup.mem_iInf.2 fun e => pow_mem (o _ e.2) _⟩, pow_mem q' _⟩
  obtain ⟨h, hN, J, J0, hJ⟩ : ∃ h ∈ N, ∃ J ≠ 0, X.res h.1 = X.res γ.1 ^ J := by
    obtain ⟨i, i0, i1, g, g1, g2⟩ := k1_lift ba hp ne c4 v sh (γ := X.res γ.1) ((continuous_fst.tendsto _).comp lim)
    obtain ⟨i', i0', i1', -⟩ := k1_lift ba hp ne c4' v' sh' (γ := X'.res γ.2) ((continuous_snd.tendsto _).comp lim)
    obtain ⟨k, k0, hk⟩ := exists_pow_mul_of_Nr hp sh.1 g2.2.2.1 P.1.nr
    have q : X.res (γ ^ (i * (k * i'))).1 = X.res (g ^ (k * i')) := by rw [map_pow _ g, g1, ← pow_mul, ← map_pow]; rfl
    obtain ⟨s', m⟩ := hk i' ⟨_, pow_mem mγ _, q⟩
    have := (l1_cs A').1 ((P.1.nm _ (mul_mem (inv_mem (pow_mem mγ (i * (k * i')))) m)).2 (by rw [Prod.fst_mul, Prod.fst_inv, map_mul, map_inv, q, inv_mul_cancel])).2
    rw [← res_eq_one_iff_fixes_Cs, Prod.snd_mul, Prod.snd_inv, map_mul, map_inv, inv_mul_eq_one] at this
    have o : (γ.2 ^ i') ^ (i * k) ∈ k1_H X' := pow_mem (mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.2 (by rw [map_pow]; exact ⟨pow_mem γ2 _, i1'⟩)) _
    rw [← pow_mul, mul_comm, mul_assoc] at o
    obtain ⟨K, K0, a⟩ := pw _ m (pow_mem (show g ∈ MulAction.stabilizer _ (τ 1) from g2.2.2.1) _) (pow_mem (mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.2 (by rw [g1]; exact ⟨pow_mem γ1 _, i1⟩)) _)
      (mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.2 (this ▸ mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.1 o)) fun e a => pow_mem (show g ∈ k1_C e from g2.2.2.2 e a) _
    exact ⟨_, a, i * (k * i') * K, by positivity, by rw [Prod.pow_fst, map_pow, map_pow, g1, ← pow_mul, ← pow_mul, mul_assoc i]⟩
  refine ⟨c⁻¹ * c', fun g₀ m₀ i1 i2 tv tv' e e' a a' u u' H ku ku' => ?_⟩
  obtain ⟨k, mk, r1, gV, tv⟩ := exists_mul_res_eq_smul_eq_fixesParameterAndClasses tv sh.2.1
  obtain ⟨k', mk', r2, gV', tv'⟩ := exists_mul_res_eq_smul_eq_fixesParameterAndClasses tv' sh'.2.1
  have m : (k * g₀.1, k' * g₀.2) ∈ R := by
    obtain ⟨y, q, w⟩ := (P.2.1.k k').2 mk'
    obtain rfl : y = (1, k') := congrArg Prod.swap w
    simpa [Prod.mul_def] using mul_mem (mul_mem ((P.1.k k).2 mk) q) m₀
  replace tv := tv (P.1.nm _ m).1
  replace tv' := tv' (P.2.1.nm _ ⟨_, m, rfl⟩).1
  rw [← r1] at i1 ku
  rw [← r2] at i2 ku'
  generalize k * g₀.1 = g at *
  generalize k' * g₀.2 = g' at *
  have gz := mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.2 ⟨i1, k1_fz X.ep ku⟩
  have gz' := mem_iff_res_mem_padicInertiaSubgroup_and_fixes_zeta.2 ⟨i2, k1_fz X'.ep ku'⟩
  obtain ⟨K, K0, gN⟩ := pw _ m tv.2.2.1 gz gz' tv.2.2.2
  have key n i : ∀ᶠ v in atTop, ∃ (d : SheetWithZero l X) (d' : SheetWithZero l X') (N₁ : Subgroup _), (d.τ = τ ∧ d.V = V ∧ d.c = p ^ v * c ∧ k1_N (X.res g) c n v (a i) d.z (ser d.φ d.z)) ∧
      (d'.τ = τ' ∧ d'.V = V' ∧ d'.c = p ^ v * c' ∧ k1_N (X'.res g') c' n v (a' i) d'.z (ser d'.φ d'.z)) ∧ N₁.relIndex N ≠ 0 ∧
      ∀ w ∈ N₁, ∃ x y, HasValuesAtZero A η (e i + (p ^ v : ℤ_[p]) • e₀) f d w.1 x y ∧ HasValuesAtZero A' η (e' i + (p ^ v : ℤ_[p]) • e₀') f' d' w.2 x y := by
    obtain ⟨mt, sj, av, av', gd, gd'⟩ := H i
    obtain ⟨T, W, cl, rfl, rfl, -, E⟩ := k1_fam l2 hn hp hτ l1 z sh ph.1 h0 av gd n tv gV gz
    obtain ⟨T', W', cl', rfl, rfl, c0, E'⟩ := k1_fam l2 hn hp hτ' l1 z sh' zf' h0' av' gd' n tv' gV' gz'
    let S j : Set ℕ := {v | ∃ (d : SheetWithZero l X) (d' : SheetWithZero l X') (N₁ : Subgroup _), IsZeroSheetForClasses A η (e i + (p ^ v : ℤ_[p]) • e₀) f d ∧ IsZeroSheetForClasses A' η (e' i + (p ^ v : ℤ_[p]) • e₀') f' d' ∧ (d.τ = T 0 ∧ d.V = W 0 ∧ d.cl = cl 0) ∧
      (d'.τ = T' j ∧ d'.V = W' j ∧ d'.cl = 0) ∧ ‖d.z * a i‖ * p ^ v = 1 ∧ N₁.relIndex N ≠ 0 ∧
      ∀ w ∈ N₁, ∃ x y, HasValuesAtZero A η (e i + (p ^ v : ℤ_[p]) • e₀) f d w.1 x y ∧ HasValuesAtZero A' η (e' i + (p ^ v : ℤ_[p]) • e₀') f' d' w.2 x y}
    have lt j v k : v ∈ S j → v + k + 1 ∉ S j := by
      rintro ⟨d, d', N₁, o, o', q, q', n1, r1, w1⟩ ⟨D, D', N₂, -, -, Q, Q', n2, r2, w2⟩
      obtain ⟨L, L0, m1, m2⟩ := k1_two r1 r2 hN
      obtain ⟨_, _, ⟨s, j, _, _, α, bs, -, -, k1, -, rfl⟩, s', j', _, _, _, bs', -, -, -, -, y1⟩ := w1 _ m1
      obtain ⟨_, _, ⟨S, I, _, _, β, Bs, -, -, k2, -, rfl⟩, S', I', _, _, _, Bs', -, -, -, -, y2⟩ := w2 _ m2
      rw [SheetWithZero.FixesPlaceAndRoots, Q.1, Q.2.1, ← q.1, ← q.2.1] at Bs
      rw [SheetWithZero.FixesPlaceAndRoots, Q'.1, Q'.2.1, ← q'.1, ← q'.2.1] at Bs'
      rw [class_apply_eq_of_fixes_place_and_roots z ⟨o.1, o.2.1⟩ o.2.2.2.1 j I bs Bs, class_apply_eq_of_fixes_place_and_roots z ⟨o'.1, o'.2.1⟩ o'.2.2.2.1 j' I' bs' Bs', q'.2.2, zero_mul] at y1
      rw [Q'.2.2, zero_mul, ← y1, sub_right_inj, Q.2.2, ← q.2.2] at y2
      obtain rfl := mul_left_cancel₀ (fun x => ph.2.1 (q.2.1 ▸ (l1_z z o.2.2.2.1).1.1 x)) y2
      rw [Prod.pow_fst, map_pow, hJ, ← pow_mul] at k1 k2
      refine nk (k1_tame hp z ne γ1 (n := k) (mul_ne_zero J0 L0) k2 k1 ?_)
      have p0 : (p : ℝ) ≠ 0 := NeZero.ne _
      have a0 : ‖a i‖ ≠ 0 := fun x => by simp [x] at n1
      rw [norm_mul] at n1 n2
      rw [norm_mul, norm_pow, padicComplex_norm_prime₄, inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ p0)]
      refine mul_right_cancel₀ (mul_ne_zero a0 (pow_ne_zero v p0)) ?_
      linear_combination n2 - n1
    have fin j : ∀ᶠ v in atTop, v ∉ S j := by
      by_cases o : ∃ v, v ∈ S j
      · obtain ⟨v, o⟩ := o
        filter_upwards [eventually_gt_atTop v] with w q
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt q
        exact lt j v k o
      · exact .of_forall (not_exists.1 o)
    filter_upwards [E, E', eventually_all.2 fin, k1_ev (p := p) 1 one_pos] with w ⟨d, zr, q⟩ ⟨d', zr', q'⟩ fin sm
    have mt' : MatchAlongGraph A R (e i + (p ^ w : ℤ_[p]) • e₀) (e' i + (p ^ w : ℤ_[p]) • e₀') := fun y o j => by simp only [Pi.add_apply, Pi.smul_apply, mt y o j, m0 y o j]
    have hz := (zr.2 0).1.2.2.1.2.2.1
    obtain ⟨j, N₁, -, r1, w1⟩ := pa p X hp A X' A' n₀ R P l η _ _ f f' _ d d' N ne ⟨_, v⟩ ⟨_, v'⟩ eu zr zr' mt' mf (by
      obtain ⟨s, o⟩ := sj 1
      obtain ⟨_, _, _, L, -⟩ := av
      refine class_surjective_of_isUnit_apply hp hz (by_contra fun x => one_ne_zero (o.symm.trans (L.2.2.1.2.1 s x))) (isUnit_iff.2 ?_)
      have : ‖(p ^ w : ℤ_[p]) * e₀ s‖ < ‖(1 : ℤ_[p])‖ := by
        rw [norm_mul, norm_one]
        exact (mul_le_mul_of_nonneg_left (norm_le_one _) (norm_nonneg _)).trans_lt sm
      rw [Pi.add_apply, Pi.smul_apply, o, smul_eq_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne', max_eq_left this.le, norm_one]) fs inf_le_left (iw _ _ hz (zr'.2 0).1.2.2.1.2.2.1 mt') 0
    obtain rfl : j = 0 := by_contra fun x => fin j ⟨d 0, d' j, N₁, (zr.2 0).1, (zr'.2 j).1, ⟨(q 0).1, (q 0).2.1, (q 0).2.2.1⟩, ⟨(q' j).1, (q' j).2.1, (q' j).2.2.1.trans (c0 j x)⟩,
      norm_mul_pow_eq_one_of_norm_add_unit_le ((q 0).2.2.2 rfl).2.2.2.2.1, r1, w1⟩
    exact ⟨d 0, d' 0, N₁, ⟨(q 0).1, (q 0).2.1, (q 0).2.2.2 rfl⟩, ⟨(q' 0).1, (q' 0).2.1, (q' 0).2.2.2 rfl⟩, r1, w1⟩
  have : c.1 * u = c'.1 * u' := ext_of_toZModPow.1 fun n => by
    obtain ⟨w, o⟩ := (eventually_all.2 (key n)).exists
    choose d d' N₁ q q' r1 w1 using o
    obtain ⟨L, L0, m1⟩ := k1_two (r1 0) (r1 1) gN
    choose x y v1 v2 using fun i => w1 i _ (Fin.forall_fin_two (p := fun i => _ ∈ N₁ i).2 m1 i)
    rw [← pow_mul] at v1 v2
    obtain ⟨α, a1⟩ := k1_val hp hτ h0 (fun i => (H i).2.2.1) gV ku q v1
    obtain ⟨β, a2⟩ := k1_val hp hτ' h0' (fun i => (H i).2.2.2.1) gV' ku' q' v2
    have := mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 (mul_ne_zero K0 L0)) (pow_ne_zero w (NeZero.ne (p : ℤ_[p])))) (a1.symm.trans a2)
    rw [← sub_eq_zero, ← map_sub]
    exact (ker_toZModPow n).ge (Ideal.mem_span_singleton.2 ⟨α - β, by linear_combination -this⟩)
  rw [Units.val_mul, mul_assoc, ← this, Units.inv_mul_cancel_left]
theorem k1_of (B : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) (_ : L1) (_ : L2) (sb : TransportAlongGraphCoverings) (ba : ClassBasesAndAction) (_ : VH) (pa : ZerosHavePartners) : K1 := k1_min B.2.1 sb ba pa
end ProPGrothendieck.CurvesOverTowers
