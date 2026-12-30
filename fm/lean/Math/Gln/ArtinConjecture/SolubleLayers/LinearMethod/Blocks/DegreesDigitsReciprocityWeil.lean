import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilGroup
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ClassFieldTheory.ArtinMapComparison
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Basic
open Filter Topology
namespace ArtinSoluble.L.Blk.WeilDegreesDigits
variable {p : ℕ} [hp : Fact p.Prime] {x y : PadicAlgCl p} {n : ℕ} {K : PField p}

theorem one_lt : (1 : ℝ) < p := mod_cast hp.1.one_lt

theorem pow_fix (h : x ^ p ^ n = x) (m : ℕ) : x ^ p ^ (n * m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add_one, pow_add, pow_mul x, ih, h]

theorem digit_le : x ∈ digits p → ‖x‖ ≤ 1 := fun ⟨_, n, h⟩ => not_lt.1 fun l =>
  (lt_self_pow₀ l (Nat.one_lt_pow n.ne' hp.1.one_lt)).ne (by rw [← norm_pow, h])

theorem digit_pow (h : x ∈ digits p) (k : ℕ) : x ^ k ∈ digits p := h.imp fun _ h => ⟨h.1, by rw [pow_right_comm, h.2]⟩

theorem digit_eq (a : x ∈ digits p) (b : y ∈ digits p) (l : ‖x - y‖ < 1) : x = y := by
  have u := digit_le a; have v := digit_le b
  obtain ⟨n, n0, a⟩ := a; obtain ⟨m, m0, b⟩ := b
  obtain ⟨k, hk⟩ := dvd_pow_self p (mul_pos n0 m0).ne'
  have := (P.Phase.norm_pow_sub_pow_le₂ (P.Phase.npow u p) (P.Phase.npow v p) k).trans (P.Phase.norm_pow_p_sub hp.1 u v le_sup_left le_sup_right)
  rw [← pow_mul, ← pow_mul, ← hk, pow_fix a, mul_comm n, pow_fix b] at this
  refine by_contra fun h => this.not_gt (mul_lt_of_lt_one_left (norm_sub_pos_iff.2 h)
    (max_lt ?_ (pow_lt_one₀ (norm_nonneg _) l (Nat.sub_ne_zero_of_lt hp.1.one_lt))))
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem exists_digit (h : ‖x‖ ≤ 1) : ∃ y ∈ digits p, ‖x - y‖ < 1 := by
  obtain ⟨a, ha⟩ := PadicHodge.untilt_surj ⟨algebraMap _ ℂ_[p] x, (PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [norm_algebraMap'])⟩
  obtain ⟨r, ⟨n, n0, e⟩, l⟩ := PadicHodge.exists_residue_rep_tiltNorm_sub_lt_one a
  have e : (r.untilt : ℂ_[p]) ^ p ^ n = r.untilt := congrArg Subtype.val ((map_pow PreTilt.untilt r _).symm.trans (congrArg _ e))
  obtain ⟨y, hy⟩ := (IsAlgebraic.isIntegral (K := PadicAlgCl p) (x := (r.untilt : ℂ_[p]))
    ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero _ n0.ne' hp.1.one_lt, by simp [e]⟩).mem_range_algebraMap_of_minpoly_splits
    (K := PadicAlgCl p) (IsAlgClosed.splits _)
  rw [PadicHodge.tiltNorm_sub_lt_one_iff_untilt, ha, ← hy] at l
  exact ⟨y, ⟨n, n0, (algebraMap _ ℂ_[p]).injective (by rwa [map_pow, hy])⟩, by rwa [← norm_algebraMap' ℂ_[p], map_sub]⟩

theorem hasDeg_iff (s : PadicAbsoluteGaloisGroup₂ p) (n : ℕ) : HasDeg s n ↔ ∀ x ∈ digits p, s x ^ p ^ n = x := by
  refine ⟨fun h x d => digit_eq (digit_pow (d.imp fun _ h => ⟨h.1, by rw [← map_pow, h.2]⟩) _) d (h x (digit_le d)), fun h x u => ?_⟩
  obtain ⟨y, d, l⟩ := exists_digit u
  have iso : ∀ x, ‖s x‖ = ‖x‖ := fun x => (spectralNorm_eq_of_equiv s x).symm
  have := P.Phase.norm_pow_sub_pow_le₂ ((iso x).trans_le u) ((iso y).trans_le (digit_le d)) (p ^ n)
  rw [h y d, ← map_sub, iso] at this
  exact (P.Phase.norm_sub_le_trans_ultrametric₂ this (norm_sub_rev _ _).le).trans_lt l

theorem weil_spec (w : Weil p) : ∃ a b : ℕ, deg w = a - b ∧ ∀ x ∈ digits p, gal w x ^ p ^ a = x ^ p ^ b := w.2

theorem weil_iff (s : PadicAbsoluteGaloisGroup₂ p) (n : ℕ) : (∃ w, gal w = s ∧ deg w = n) ↔ ∀ x ∈ digits p, s x ^ p ^ n = x := by
  refine ⟨?_, fun h => ⟨⟨(s, .ofAdd n), n, 0, by simp, by simpa using h⟩, rfl, rfl⟩⟩
  rintro ⟨w, rfl, e⟩ x d
  obtain ⟨a, b, k, h⟩ := weil_spec w
  obtain ⟨m, m0, hm⟩ := id d
  obtain ⟨c, hc⟩ := exists_eq_mul_left_of_dvd (pow_dvd_pow p (Nat.le_mul_of_pos_left b m0))
  have := h _ (digit_pow d c)
  rwa [show a = b + n by omega, pow_add, pow_mul, ← map_pow, ← pow_mul, ← hc, pow_fix hm] at this

theorem even_iff (w : Weil p) : (∀ x, x ^ p ^ 2 = x → gal w x = x) ↔ Even (deg w) := by
  obtain ⟨a, b, k, h⟩ := weil_spec w
  have key : ∀ x, x ^ p ^ 2 = x → gal w x = x ^ p ^ ((b + a) % 2) := fun x e => by
    have := congrArg (· ^ p ^ a) (h x ⟨2, two_pos, e⟩)
    simp only [← pow_mul, ← pow_add] at this
    rwa [← map_pow, ← two_mul, pow_fix e, ← Nat.div_add_mod (b + a) 2, pow_add, pow_mul x, pow_fix e] at this
  rw [Int.even_iff]
  refine ⟨fun f => by_contra fun o => ?_, fun o x e => by simp [key x e, show (b + a) % 2 = 0 by omega]⟩
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p + 1)
  have i : x ^ p = x⁻¹ := eq_inv_of_mul_eq_one_left ((pow_succ _ _).symm.trans hx.1)
  have e : x ^ p ^ 2 = x := by rw [sq, pow_mul, i, inv_pow, i, inv_inv]
  exact hp.1.one_lt.ne (hx.pow_inj (Nat.succ_lt_succ hp.1.pos) p.lt_succ_self (by simpa [f x e, show (b + a) % 2 = 1 by omega] using key x e))

theorem isOpen_deg : IsOpen {w : Weil p | deg w = 0} := (isOpen_discrete {1}).preimage degHom.continuous

theorem isCompact_deg : IsCompact {w : Weil p | deg w = 0} := by
  have : IsClosed (⋂ x ∈ digits p, (MulAction.stabilizer (PadicAbsoluteGaloisGroup₂ p) x : Set (PadicAbsoluteGaloisGroup₂ p))) :=
    isClosed_biInter fun x _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral x)
  have i : IsInducing fun w : Weil p => (gal w, deg w) := ⟨rfl⟩
  rw [i.isCompact_iff]
  convert this.isCompact.prod (isCompact_singleton (x := (0 : ℤ))) using 1
  ext ⟨s, d⟩
  have := weil_iff s 0
  simp only [pow_zero, pow_one] at this
  simp [← this]; grind

theorem mem_bot (w : Weil p) : w ∈ weil ⊥ := by simp [weil]

theorem inv_mul_mem {a b : Weil p} : a⁻¹ * b ∈ weil K ↔ ∀ x : K, gal b x = gal a x :=
  show (∀ x : K, (gal a).symm (gal b x) = x) ↔ _ from forall_congr' fun _ => (gal a).symm_apply_eq

variable [FiniteDimensional ℚ_[p] K]

variable (K) in
theorem isOpen_weil : IsOpen (weil K : Set (Weil p)) := K.fixingSubgroup_isOpen.preimage gal.continuous

theorem inj : Function.Injective (artin K) := by apply ClassFieldTheory₃.artin_injective

theorem exists_unit (w : weil K) : ∃ u, artin K u = QuotientGroup.mk (weilToGalois w) ∧ ‖u.1‖ ^ Module.finrank ℚ_[p] K = (p : ℝ) ^ (-deg w.1) := by
  wlog h : 0 ≤ deg w.1 generalizing w
  · obtain ⟨u, a, b⟩ := this w⁻¹ (by simp; omega)
    exact ⟨u⁻¹, by simp [a], by rw [Units.val_inv_eq_inv_val, norm_inv, inv_pow, b]; simp⟩
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le h
  have d : HasDeg (weilToGalois w).1 n := (hasDeg_iff _ _).2 ((weil_iff _ _).1 ⟨w, rfl, e⟩)
  exact (ClassFieldTheory₃.exists_artin_eq d).imp fun u h => ⟨h, ((ClassFieldTheory₃.hasDeg_iff h n).1 d).trans (by simp [e])⟩

theorem exists_weil {u s} (h : artin K u = QuotientGroup.mk s) : ∃ w, weilToGalois w = s := by
  have key : ∀ {u s} (n : ℕ), artin K u = QuotientGroup.mk s → ‖u.1‖ ^ Module.finrank ℚ_[p] K = ‖(p : ℚ_[p])‖ ^ n → ∃ w, weilToGalois w = s := fun {u s} n h e =>
    let ⟨w, a, _⟩ := (weil_iff _ _).2 ((hasDeg_iff _ _).1 ((ClassFieldTheory₃.hasDeg_iff h n).2 e))
    ⟨⟨w, show gal w ∈ K.fixingSubgroup from a ▸ s.2⟩, Subtype.ext a⟩
  have v := (ClassFieldTheory₃.norm_norm u.1).symm.trans (Padic.norm_eq_zpow_neg_valuation (Algebra.norm_ne_zero_iff.2 u.ne_zero))
  obtain ⟨n, e | e⟩ := (Algebra.norm ℚ_[p] u.1).valuation.eq_nat_or_neg
  · exact key n h (by rw [v, e]; simp)
  obtain ⟨w, k⟩ := key (u := u⁻¹) (s := s⁻¹) n (by rw [map_inv, h]; rfl) (by rw [Units.val_inv_eq_inv_val, norm_inv, inv_pow, v, e]; simp)
  exact ⟨w⁻¹, by simp [k]⟩

theorem spec (w : weil K) : artin K (recip w) = QuotientGroup.mk (weilToGalois w) ∧ ‖(recip w).1‖ ^ Module.finrank ℚ_[p] K = (p : ℝ) ^ (-deg w.1) := by
  choose r a b using exists_unit (K := K)
  suffices ∀ w, artin K (recip w) = QuotientGroup.mk (weilToGalois w) from ⟨this w, by rw [inj ((this w).trans (a w).symm), b]⟩
  let f : weil K →* Kˣ := .mk' r fun v w => inj (by simp only [map_mul, a]; rfl)
  refine Classical.epsilon_spec (p := fun r : weil K →ₜ* Kˣ => ∀ w, artin K (r w) = QuotientGroup.mk (weilToGalois w)) ⟨⟨f, continuous_of_continuousAt_one f ?_⟩, a⟩
  have := FiniteDimensional.proper ℚ_[p] K
  have := (commutator K.fixingSubgroup).isClosed_topologicalClosure
  have c : IsCompact (Units.val ⁻¹' Metric.sphere (0 : K) 1) := Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_sphere _ _)
    fun x h => ⟨.mk0 x (Metric.ne_of_mem_sphere h one_ne_zero), rfl⟩
  refine c.tendsto_nhds_of_unique_mapClusterPt ?_ fun u _ h => inj ?_
  · filter_upwards [(isOpen_deg.preimage continuous_subtype_val).mem_nhds (x := (1 : weil K)) deg_one] with w (h : deg w.1 = 0)
    exact mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne').1 ((b w).trans (by simp [h])))
  have t : Continuous (artin K ∘ f) := (continuous_quot_mk.comp weilToGalois.continuous).congr fun w => (a w).symm
  exact eq_of_nhds_neBot (ClusterPt.mono (h.continuousAt_comp (map_continuous (artin K)).continuousAt) (t.tendsto 1))

theorem eq_iff (w : weil K) (u : Kˣ) : recip w = u ↔ artin K u = QuotientGroup.mk (weilToGalois w) := by rw [← (spec w).1, inj.eq_iff, eq_comm]

theorem surj : Function.Surjective (recip (K := K)) := fun u =>
  (exists_weil (mk_art_eq_artin K u).symm).imp fun w h => by rw [eq_iff, h, mk_art_eq_artin]

variable (K) in
theorem exists_deg : ∃ w : weil K, deg w.1 = Module.finrank ℚ_[p] K := (surj (.mk0 (p : K) (NeZero.ne _))).imp fun w h => by
  rw [← neg_inj, ← zpow_right_inj₀ (one_pos.trans (one_lt (p := p))) one_lt.ne', ← (spec w).2, h, Units.val_mk0,
    ← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']; simp

end ArtinSoluble.L.Blk.WeilDegreesDigits
