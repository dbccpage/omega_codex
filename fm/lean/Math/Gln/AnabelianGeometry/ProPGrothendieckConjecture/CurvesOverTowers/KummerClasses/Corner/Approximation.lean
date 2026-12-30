import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Corner.KummerClass

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [hq : Fact p.Prime] {X : ClosedCurveField p} {t b y : X.Ω} {r α : Qb p} {W : X.ValuationRings} {J : Subgroup X.Au} {B : Set (Qb p)} {e : X.Au → ℤ_[p]} {m : ℕ}
theorem norm_corner_sub_le_of_near_kummerClass (hp : p ≠ 2) (h : IsUnramifiedContinuousRep X t B J fun s => !![1, zC p (e s); 0, 1]) (Jt : J ≤ X.PointwiseFixingSubgroup {t}) (sh : IsSheetOverDisc X t ∅ J W r b) (av : ∀ z ∈ closedBall (X.ev W t) ‖r‖, z ∉ B) (α0 : α ≠ 0) (αr : ‖α‖ * ‖r‖ < 1)
    (ky : ∀ s ∈ J, s y = X.c (rootOfUnityPadicPow X m (e s)) * y) (F0 : X.ev W (y ^ p ^ m) ≠ 0)
    (hF : ∀ U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t W r b, y ^ p ^ m ∈ U ∧ ‖X.ev U (y ^ p ^ m) - X.ev W (y ^ p ^ m) * (1 + α * (X.ev U t - X.ev W t))‖ * p ^ (m + 1) ≤ ‖X.ev W (y ^ p ^ m)‖) :
    ‖r‖ * ‖cr X t 1 (fun s => zC p (e s)) W - α‖ * p ^ m ≤ p ^ 12 := by
  have le : J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := Fx_insert_eq_inf t _ ▸ le_inf Jt h.2.2.1
  have R0 := inv_ne_zero α0
  have p0 : (0 : ℝ) < p := by exact_mod_cast hq.out.pos
  obtain ⟨c, g, ec⟩ := (circle_charts_with_derivation_of_base padicSimpson_w0 p X hp t h.1).2.1 (X.ev W t - α⁻¹) α⁻¹ R0
  have w := sh.2.1
  have n1 z (k : z ∈ closedBall (X.ev W t) ‖r‖) : ‖1 + α * (z - X.ev W t)‖ = 1 := HyperbolicCurves.s0_one (by
    rw [add_sub_cancel_left, norm_mul]; exact (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 k) (norm_nonneg _)).trans_lt αr)
  have n0 z k : 1 + α * (z - X.ev W t) ≠ 0 := norm_ne_zero_iff.1 ((n1 z k).trans_ne one_ne_zero)
  have q U (u : U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t W r b) : y / c.τ m ∈ U ∧ X.ev U (y / c.τ m) ^ p ^ m = X.ev U (y ^ p ^ m) / (1 + α * (X.ev U t - X.ev W t)) := by
    obtain ⟨a1, a2⟩ := root_mem_and_ev_pow_eq_sub_div c ec R0 u.1.1 u.1.2.1 m
    rw [show (X.ev U t - (X.ev W t - α⁻¹)) / α⁻¹ = 1 + α * (X.ev U t - X.ev W t) by field_simp; ring] at a2
    have a3 := mem_place_of_pow_mem (prime_pow_ne_zero₂ m) (hF U u).1
    have := div_mem_and_ev_div u.1.1 a3 a1 fun z => n0 _ u.1.2.2 (by rw [← a2, z, zero_pow (prime_pow_ne_zero₂ m)])
    exact ⟨this.1, by rw [this.2, div_pow, a2, place_ev_pow u.1.1 a3]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = X.ev W (y / c.τ m) := ⟨_, rfl⟩
  have γN : γ ^ p ^ m = X.ev W (y ^ p ^ m) := by rw [hγ, (q W w).2]; simp
  have γ0 : γ ≠ 0 := fun z => F0 (by rw [← γN, z, zero_pow (prime_pow_ne_zero₂ m)])
  obtain ⟨x, hx⟩ : ∃ x, x = X.c γ⁻¹ * (y / c.τ m) := ⟨_, rfl⟩
  have x1 : X.ev W x = 1 := by rw [hx, place_ev_c_mul w.1.1 _ (q W w).1, ← hγ, inv_mul_cancel₀ γ0]
  have x0 : x ≠ 0 := fun z => by simp [z, place_ev_zero w.1.1] at x1
  have kx s (a : s ∈ J) : s x = X.c (rootOfUnityPadicPow X m (e s) / rootOfUnityPadicPow X m (c.κ s)) * x := by
    rw [hx, map_mul, map_div₀, ky s a, (Km_iff_apply_tau_eq_rootOfUnity_mul c).1 (kummerCocycle_spec c (kummerCorner_G c ec R0 (le a))), (mem_Fx_insert_Cs_iff.1 (le a)).2, map_div₀]; ring
  have eN a : rootOfUnityPadicPow X m a ^ p ^ m = 1 := by rw [rootOfUnityPadicPow, pow_right_comm, (X.ep m).1.pow_eq_one, one_pow]
  obtain ⟨b', s', -⟩ := sl_holds p X hp J ⟨t, b, x ^ p ^ m, W, r⟩ h.1 le (gm_mem_of_rc h) sh (fun s a => by
    rw [map_pow, kx s a, mul_pow, ← map_pow, div_pow, eN, eN, div_one, map_one, one_mul]) x _ (prime_pow_ne_zero₂ m) rfl x1 fun U u => by
    have xU : x ∈ U := hx ▸ mul_mem (c_mem_valuationSubring u.1.1 _) (q U u).1
    refine ⟨pow_mem xU _, .inl ?_⟩
    have := n0 _ u.1.2.2
    have k := (hF U u).2
    dsimp only at this ⊢
    rw [place_ev_pow u.1.1 xU, hx, place_ev_c_mul u.1.1 _ (q U u).1, mul_pow, (q U u).2, inv_pow, γN, inv_mul_eq_div, div_div, div_sub_one (mul_ne_zero this F0), norm_div, norm_mul, n1 (X.ev U t) u.1.2.2, one_mul,
      Nat.cast_pow, norm_pow, norm_prime_padicAlgClosure, inv_pow, div_mul_eq_mul_div, div_le_iff₀ (norm_pos_iff.2 F0), le_inv_mul_iff₀ (by positivity), mul_comm _ (X.ev W (y ^ p ^ m))]
    exact k.trans_eq' (by ring)
  rw [show {s ∈ J | s x = x} = ((J ⊓ X.PointwiseFixingSubgroup {x} : Subgroup X.Au) : Set X.Au) from Set.ext fun s => and_congr_right' mem_Fx_singleton_iff.symm] at s'
  have h' : IsUnramifiedContinuousRep X t (insert (X.ev W t - α⁻¹) B) (J ⊓ X.PointwiseFixingSubgroup {x}) fun s => !![1, zC p (e s); 0, 1] := ⟨h.1, h.2.1.insert _, inf_le_left.trans h.2.2.1, h.2.2.2.1, fun s a s' a' => h.2.2.2.2.1 s a.1 s' a'.1,
    fun ε ε0 => gm_and_germ (gm_and_germ (gm_mem_of_rc h) ⟨{x}, Set.finite_singleton x, fun _ a => Fx_le_Fx_of_subset Set.subset_union_left a⟩) (tendsto_germFilter_one_iff.1 (tendsto_germFilter_one_of_rc h) ε ε0), fun U u s a f => by
      obtain ⟨j, k⟩ := h.2.2.2.2.2.2 U ⟨u.1, u.2.1, fun z => u.2.2 (.inr z)⟩ s a f
      have e0 : e s = 0 := norm_eq_zero.1 (by rw [← norm_zC₂, norm_eq_zero]; simpa using congrFun (congrFun k 0) 1)
      exact ⟨⟨j, mem_Fx_singleton_iff.2 (by rw [kx s j, e0, kappa_eq_zero_of_smul_place_eq c ec R0 ⟨u.1, u.2.1, fun z => u.2.2 (.inl z)⟩ a f, div_self (rootOfUnityPadicPow_ne _ _), map_one, one_mul])⟩, k⟩⟩
  have av' z (k : z ∈ closedBall (X.ev W t) ‖r‖) : z ∉ insert (X.ev W t - α⁻¹) B := fun o => o.elim (fun o => n0 z k (by rw [o]; field_simp; ring)) (av z k)
  have pp U (u : U ∈ X.PP t (closedBall (X.ev W t) ‖r‖)) : U ∈ X.PP t (insert (X.ev W t - α⁻¹) B)ᶜ := PP_mono av' u
  obtain ⟨rk, ck⟩ := corner_of_kummerClass (W := W) hp c g ec R0 h' (inf_le_left.trans Jt) (Set.mem_insert _ _)
  replace ck := ck (pp W w.1) (sub_sub_cancel _ _)
  have np : ‖((p : ℂ_[p]) ^ m)⁻¹‖ = p ^ m := by rw [norm_inv, norm_pow, ← map_natCast (zC p), norm_zC₂, PadicInt.norm_p, inv_pow, inv_inv]
  have G := gg_holds₂ p X hp t _ _ W r b' 1 _ ⟨s'.1, s'.2.1, s'.2.2.1, fun z k => ⟨av' z k, (s'.2.2.2.1 z k).2⟩, s'.2.2.2.2⟩ (inf_le_left.trans Jt)
    (rc_affine_linear_combination (ψ := 1) h' rk ((p : ℂ_[p]) ^ m)⁻¹ (-((p : ℂ_[p]) ^ m)⁻¹)) (fun s a => by
      have := (kx s a.1).symm.trans (mem_Fx_singleton_iff.1 a.2)
      rw [mul_eq_right₀ x0, map_eq_one_iff _ X.c.injective, div_eq_one_iff_eq (rootOfUnityPadicPow_ne _ _), rootOfUnityPadicPow, rootOfUnityPadicPow, primitiveRoot_pow_eq_pow_iff_zmod₃ (X.ep m).1 (prime_pow_ne_zero₂ m), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast] at this
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← map_sub, norm_mul, np, norm_zC₂]
      exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity)))
    (fun U u => by rw [th_eq_zero_of_germ_one fieldNaturality_holds hp (pp U u.1) h' (gm_of_forall fun _ => by ext i j; fin_cases i; fin_cases j; rfl)]; simp) W s'.2.1
  have ca : cr X t 1 (fun s => zC p (c.κ s)) W = α := by
    rw [eq_inv_of_mul_eq_one_right ck]
    exact ((map_inv₀ (algebraMap (Qb p) ℂ_[p]) _).symm.trans (congrArg _ (inv_inv α)))
  rw [cr_linear_combination fieldNaturality_holds hp (pp W w.1) (ψ := 1) h' rk, ca, neg_mul, ← sub_eq_add_neg, ← mul_sub, norm_mul, np] at G
  exact G.trans_eq' (by ring)
theorem kummerCorner_main (l1 : L1) : LocalExpansionComparison := by
  rintro p hq X hp A t a V ρ b e c φ B ⟨bd, lr⟩ rc W w wB
  have c0 := (((l1 p X hp A _ V ρ b lr.1).2 p X.ζ e X.ep lr.2.1).2 c _ lr).1.2
  obtain ⟨⟨-, Jt, v0, sh, -⟩, -, lo⟩ := lr
  obtain ⟨es, sh⟩ := sheet_of_sheet_sub_const sh
  rw [es] at w lo
  replace Jt : A.J ≤ X.PointwiseFixingSubgroup {t} := fun s k => mem_Fx_singleton_iff.2 (sub_left_injective (b := X.c a) (by
    simpa only [map_sub, mem_Fx_Cs_iff.1 (rc.2.2.1 k)] using mem_Fx_singleton_iff.1 (Jt k)))
  have v := sh.2.1.1
  rw [(sub_const_mem_iff_and_ev_sub_const v.1).2 v.2.1, sub_eq_zero] at v0
  have ρ0 := norm_pos_iff.2 sh.1
  have p1 : (1 : ℝ) < p := by exact_mod_cast hq.out.one_lt
  have pi := inv_lt_one_of_one_lt₀ p1
  let i := algebraMap (Qb p) ℂ_[p]
  have ni x : ‖i x‖ = ‖x‖ := norm_algebraMap' _ _
  have nz U (u : U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : ‖i (X.ev U t - a)‖ ≤ ‖ρ‖ := by rw [ni, ← v0]; exact mem_closedBall_iff_norm.1 u.1.2.2
  replace c0 : X.ev W t - a = 0 → c = 0 := fun z => c0 fun s k f => norm_eq_zero.1 (by
    have := (rc.2.2.2.2.2.2 V ⟨v.1, v.2.1, by rwa [v0, ← sub_eq_zero.1 z]⟩ s (l1_le Jt k) f).2
    rw [← norm_zC₂, norm_eq_zero]; simpa using congrFun (congrFun this 0) 1)
  obtain ⟨z, hz⟩ : ∃ z, z = X.ev W t - a := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = zC p c / i z + ∑' j, φ j * (j * i z ^ (j - 1)) := ⟨_, rfl⟩
  suffices k : cr X t 1 (fun s => zC p (e s)) W = D by
    rw [k, ← hz, hD]
    refine ⟨?_, fun o => ?_⟩
    · change i z * _ = _ + ser _ (i z)
      rw [mul_add, ser, ← tsum_mul_left]
      congr 1
      · by_cases o : z = 0
        · simp [c0 (hz ▸ o)]
        · exact mul_div_cancel₀ _ ((map_ne_zero i).2 o)
      · exact tsum_congr fun j => by cases j <;> simp [th, pow_succ, mul_comm, mul_left_comm, mul_assoc]
    · rw [hz, o, v0, sub_self, map_zero, div_zero, zero_add, tsum_eq_single 1 fun j n => ?_]
      · simp
      · rcases j with _ | _ | j <;> simp at n ⊢
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 rc.2.1.isClosed.isOpen_compl _ wB
  obtain ⟨r₀, r0, hr⟩ := NormedField.exists_norm_lt (Qb p) (r := min (min ε ‖ρ‖) (min (‖D‖ + 1)⁻¹ (‖z⁻¹‖ + 1)⁻¹)) (by positivity)
  simp only [lt_min_iff] at hr
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := hr
  rw [lt_inv_comm₀ r0 (by positivity), ← one_div ‖r₀‖, lt_div_iff₀ r0] at r3 r4
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (mul_zero ((p : ℝ) ^ 13 / ‖r₀‖ + 1) ▸ ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) pi).comp (tendsto_add_atTop_nat 1)).const_mul _) fun n => ?_))
  obtain ⟨η, hη⟩ : ∃ η, η = (p : ℝ)⁻¹ ^ (n + 1) := ⟨_, rfl⟩
  change _ ≤ _ * (p : ℝ)⁻¹ ^ (n + 1)
  rw [← hη]
  have η0 : 0 < η := by rw [hη]; positivity
  have η1 : η < 1 := hη ▸ pow_lt_one₀ (by positivity) pi n.succ_ne_zero
  have η2 : η * η * p ^ (2 * n + 1 + 1) = 1 := by rw [hη, inv_pow]; field_simp; ring
  have nη : ‖(p : Qb p) ^ (n + 1)‖ = η := by rw [norm_pow, norm_prime_padicAlgClosure, hη]
  obtain ⟨α, α0, hα⟩ : ∃ α ≠ 0, ‖D - i α‖ ≤ η := by
    obtain ⟨α, o⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt D η0
    replace o : ‖D - i α‖ ≤ η := (dist_eq_norm _ _).symm.trans_le o.le
    by_cases k : α = 0
    · exact ⟨-p ^ (n + 1), neg_ne_zero.2 (norm_pos_iff.1 (nη ▸ η0)), by rw [map_neg, sub_neg_eq_add]; exact padicComplex_norm_add_le_of_le₄ (by simpa [k] using o) ((ni _).trans nη).le⟩
    · exact ⟨α, k, o⟩
  obtain ⟨r, nr⟩ : ∃ r : Qb p, ‖r‖ = η * ‖r₀‖ := ⟨p ^ (n + 1) * r₀, by rw [norm_mul, nη]⟩
  have rr : ‖r‖ < ‖r₀‖ := nr ▸ mul_lt_of_lt_one_left r0 η1
  have sh' := (padicSimpson_areEdgeRepresentatives p X hp).2.2 t _ _ V ρ b sh W w r (norm_pos_iff.1 (nr ▸ mul_pos η0 r0)) (rr.trans r2).le
  have sub U (u : U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t W r b) : U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b := ⟨⟨u.1.1, u.1.2.1, (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le (u.1.2.2.trans (rr.trans r2).le) w.1.2.2)⟩, u.2⟩
  obtain ⟨y, f, e1, -, ky, lo⟩ := lo (2 * n + 1)
  generalize hk : c.appr (2 * n + 1) = k at e1
  have kc : ‖(k : ℂ_[p]) - zC p c‖ ≤ η := by
    rw [← map_natCast (zC p), ← map_sub, norm_zC₂, norm_sub_rev, ← hk, hη, inv_pow]
    refine ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (c.appr_spec _)).trans ?_
    rw [zpow_neg, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ p1.le (by omega))
  have k0 : z = 0 → k = 0 := fun o => by rw [← hk, c0 (hz ▸ o), l1_ap]; simp
  have ev U (u : U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : y ^ p ^ (2 * n + 1) ∈ U ∧ X.ev U (y ^ p ^ (2 * n + 1)) = (X.ev U t - a) ^ k * X.ev U f ∧ ‖i (X.ev U f) - exp (ser φ (i (X.ev U t - a)))‖ ≤ η * η := by
    have m := (sub_const_mem_iff_and_ev_sub_const (a := a) u.1.1).1.2 u.1.2.1
    obtain ⟨o, o'⟩ := lo U u
    rw [(sub_const_mem_iff_and_ev_sub_const u.1.1).2 u.1.2.1] at o'
    exact ⟨e1 ▸ mul_mem (pow_mem m k) o, by rw [e1, place_ev_mul u.1.1 (pow_mem m k) o, place_ev_pow u.1.1 m, (sub_const_mem_iff_and_ev_sub_const u.1.1).2 u.1.2.1], le_of_mul_le_mul_right (o'.trans_eq η2.symm) (by positivity)⟩
  have dl U (u : U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t W r b) : ‖i (X.ev U t - a) - i z‖ ≤ η * ‖r₀‖ := by rw [← map_sub, ni, hz, sub_sub_sub_cancel_right, ← nr]; exact mem_closedBall_iff_norm.1 u.1.2.2
  have an U (u : U ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t W r b) := kummer_class_first_order_estimate hp ρ0 bd (hz ▸ nz W w : ‖i z‖ ≤ _) (nz U (sub U u)) η1 (α := i α)
    (by rw [div_eq_mul_inv, ← map_inv₀]; exact (padicComplex_norm_mul_le_mul (dl U u) (ni _).le).trans (by rw [mul_assoc]; exact mul_le_of_le_one_right η0.le (by linarith)))
    ((div_le_iff₀ ρ0).2 ((dl U u).trans (mul_le_mul_of_nonneg_left r2.le η0.le)))
    (hD ▸ padicComplex_norm_mul_le_mul hα ((dl U u).trans (mul_le_of_le_one_right η0.le (by nlinarith [norm_nonneg D])))) kc (ev U (sub U u)).2.2 (hz ▸ (ev W w).2.2)
  have f1 : ‖X.ev W f‖ = 1 := (ni _).symm.trans (an W sh'.2.1).1
  have zk : z ^ k ≠ 0 := fun o => by simp [k0 (pow_eq_zero_iff'.1 o).1] at o
  have G := norm_corner_sub_le_of_near_kummerClass hp rc Jt sh' (fun x o => hε (closedBall_subset_ball (rr.trans r1) o)) α0 (m := 2 * n + 1) (y := y) (by
      have : ‖α‖ ≤ ‖D‖ + 1 := by
        rw [← ni, ← sub_sub_cancel D (i α)]
        exact (norm_sub_le _ _).trans (by linarith)
      nlinarith [norm_nonneg α])
    (fun s o => by rw [ky s o, l1_ap, rootOfUnityPadicPow, map_pow]) (by rw [(ev W w).2.1, ← hz]; exact mul_ne_zero zk (norm_ne_zero_iff.1 (f1.trans_ne one_ne_zero))) fun U u => by
      refine ⟨(ev U (sub U u)).1, ?_⟩
      have o : (X.ev U t - a) ^ k = z ^ k * (1 + (X.ev U t - a - z) / z) ^ k := by
        by_cases o : z = 0
        · simp [k0 o]
        · rw [← mul_pow]; congr 1; field_simp; ring
      have := (an U u).2
      rw [← map_one i, ← map_sub, ← map_div₀, ← map_mul, ← map_add, ← map_add, ← map_pow, ← map_mul, ← map_mul, ← map_sub, ni] at this
      rw [(ev U (sub U u)).2.1, (ev W w).2.1, ← hz, o, show X.ev U t - X.ev W t = X.ev U t - a - z by rw [hz]; ring, mul_assoc, mul_assoc, ← mul_sub, norm_mul, norm_mul, f1, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right this (by positivity)).trans_eq η2) (norm_nonneg _)
  rw [← sub_add_sub_cancel _ (i α), add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sub_rev _ _).trans_le hα))
  rw [div_mul_eq_mul_div, le_div_iff₀ r0]
  change ‖r‖ * ‖_ - i α‖ * _ ≤ _ at G
  have := mul_le_mul_of_nonneg_right G (show 0 ≤ p * η by positivity)
  rw [nr] at this
  linear_combination this - ‖cr X t 1 (fun s => zC p (e s)) W - i α‖ * ‖r₀‖ * η2
theorem localExpansionComparison_of_sheetSeries (_ : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) (l1 : L1) (_ : L2) : LocalExpansionComparison := kummerCorner_main l1
end ProPGrothendieck.CurvesOverTowers
