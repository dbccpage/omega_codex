import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HodgeTateWeights
noncomputable section
namespace ArtinSoluble.C.Crit.DeepGammaFactors
open Mix Filter Topology Lines
open Z (Twist)
open PadicHodge (Qp Γ epsL)
variable {p : ℕ} [hp : Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S : Set (Place p)} {k : GQ → ℤ} {χ θ : Twist K}
  {X : ℕ → GQ → ℂ_[p]} {g : GQ} {s : Γ p} {n : ℕ}

variable (B χ g) in
def lc (s : Γ p) : (Qp p)ˣ := χ (inK _ (B.dec g s))

theorem lc_of_mem (h : s ∈ B.locSub g K) : lc B χ g s = χ ⟨B.dec g s, h⟩ := congrArg χ (inK_of_mem _)

theorem isChar_lc : P.IsChar (B.locSub g K) (lc B χ g) := by
  refine ⟨fun a ha b hb => ?_, continuousOn_iff_continuous_restrict.2 ?_⟩
  · rw [lc_of_mem ha, lc_of_mem hb, lc_of_mem (mul_mem ha hb), ← map_mul χ]; exact congrArg χ (Subtype.ext (map_mul _ a b))
  · exact (Units.continuous_val.comp ((map_continuous χ).comp (((map_continuous (B.dec g)).comp continuous_subtype_val).subtype_mk
      fun s : B.locSub g K => s.2))).congr fun s => congrArg Units.val (lc_of_mem s.2).symm

theorem conj_mem {a x : 𝔾 p} (h : a ∈ K.toSubgroup) : a⁻¹ * x * a ∈ K.toSubgroup ↔ x ∈ K.toSubgroup := by
  rw [mul_mem_cancel_right h, mul_mem_cancel_left (inv_mem h)]

theorem character_inK_conj {a x : 𝔾 p} (h : a ∈ K.toSubgroup) : χ (inK _ (a⁻¹ * x * a)) = χ (inK _ x) := by
  by_cases m : x ∈ K.toSubgroup
  · rw [inK_of_mem m, inK_of_mem ((conj_mem h).2 m)]
    change χ (⟨a, h⟩⁻¹ * ⟨x, m⟩ * ⟨a, h⟩) = _
    rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  · rw [inK, inK, dif_neg m, dif_neg (mt (conj_mem h).1 m)]

theorem isCyc_lc (h : IsDepth S n θ) : Deep.IsCyc (B.locSub g K) n (lc B θ g) :=
  ⟨isChar_lc, h.finite.imp fun _ e _ _ => e _, (h.cyclotomic _ (B.place_mem g)).imp fun c e => ⟨e.1, fun s m d => by
    rw [lc_of_mem m, e.2 _ ((B.dec_mem_I g s).2 d)]; exact congrArg c (B.eps_dec g s)⟩⟩

theorem wt_cyc {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) {δ μ} (c : P.IsChar H δ) (h : Deep.IsCyc H n μ) :
    P.wt (δ * μ) s = P.wt δ s := by
  obtain ⟨j, e⟩ := h.finite
  rw [P.wt_mul o c h.char, P.wt_of_finOrder (μ := μ) o fun g m => isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos hp.1.pos j, e g m⟩, add_zero]

variable (B g S) in
theorem order_large (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) {N : ℕ} (N0 : 0 < N) :
    ∀ᶠ n in atTop, ∀ θ : Twist K, IsDepth S n θ → ∃ s ∈ B.locSub g K, lc B θ g s ^ N ≠ 1 := by
  have o := B.isOpen_locSub g K
  obtain ⟨s, m, d, ne⟩ : ∃ s ∈ B.locSub g K, PadicHodge.Deg s 0 0 ∧ P.logOf epsL s ≠ 0 := by
    by_contra! h
    exact zero_ne_one (((P.PadicPeriodWeights.isHom_log P.PadicPeriodWeights.isChar_eps o).hasWt_unram (s := 1) o h).unique .eps)
  have u1 := mu (B.dec g s ^ N) (pow_mem (S := K) m N)
  rw [map_pow, B.eps_dec] at u1
  have : cyclotomicCharacter (Qp p) p s.toRingEquiv ^ N ≠ 1 := fun e => ne ((P.padicLogarithm_eq_zero_iff (P.PadicPeriodWeights.norm_eq P.PadicPeriodWeights.isChar_eps o m)).2
    (isOfFinOrder_iff_pow_eq_one.2 ⟨N, N0, by rw [← Units.val_pow_eq_pow_val, epsL, ← map_pow, e]; simp⟩))
  obtain ⟨j, hj⟩ := FiniteMultiplicity.of_prime_left (PadicInt.prime_p (p := p)) (sub_ne_zero.2 (mt Units.val_eq_one.1 this))
  filter_upwards [eventually_ge_atTop (j + 1)] with n hn θ h
  obtain ⟨c, c1, c2⟩ := (isCyc_lc (B := B) (g := g) h).cyc
  refine ⟨s, m, fun e => hj ((pow_dvd_pow _ hn).trans ((c1 _ u1).1 ?_))⟩
  rwa [map_pow, ← c2 s m d]

theorem log_prop {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (χ e : G →ₜ* (Qp p)ˣ)
    (hχ : ∀ g, ‖(χ g).1‖ = 1) (he : ∀ g, ∃ a : ℚ_[p], ‖a‖ = 1 ∧ (e g).1 = algebraMap _ _ a) (h : ∀ g, e g = 1 → IsOfFinOrder (χ g)) (x y : G) :
    P.padicLogarithm (e x).1 * P.padicLogarithm (χ y).1 = P.padicLogarithm (χ x).1 * P.padicLogarithm (e y).1 := by
  wlog le : ‖P.padicLogarithm (e y).1‖ ≤ ‖P.padicLogarithm (e x).1‖ generalizing x y
  · linear_combination -this y x (not_le.1 le).le
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[p], algebraMap ℚ_[p] _ c * P.padicLogarithm (e x).1 + P.padicLogarithm (e y).1 = 0 := by
    obtain ⟨a, a1, a2⟩ := he x
    obtain ⟨b, b1, b2⟩ := he y
    rw [a2, b2, P.padicLog_algebraMap a1, P.padicLog_algebraMap b1] at le ⊢
    rw [norm_algebraMap', norm_algebraMap'] at le
    refine ⟨⟨-P.padicLogarithm b / P.padicLogarithm a, by simpa using div_le_one_of_le₀ le (norm_nonneg _)⟩, ?_⟩
    rw [← map_mul, div_mul_cancel_of_imp fun z => by simpa [z] using le]; simp
  obtain ⟨z, hz⟩ : (algebraMap ℚ_[p] _ c * P.padicLogarithm (e x).1, algebraMap ℚ_[p] _ c * P.padicLogarithm (χ x).1) ∈
      Set.range fun g => (P.padicLogarithm (e g).1, P.padicLogarithm (χ g).1) := by
    have : Continuous fun c : ℤ_[p] => algebraMap ℚ_[p] (Qp p) c := (continuous_algebraMap _ _).comp continuous_subtype_val
    refine PadicInt.denseRange_natCast.induction_on c ((isCompact_range ((P.continuous_padicLog_char₂ e).prodMk
      (P.continuous_padicLog_char₂ χ))).isClosed.preimage ((this.mul_const _).prodMk (this.mul_const _))) fun n => ⟨x ^ n, ?_⟩
    obtain ⟨a, a1, a2⟩ := he x
    simp [P.plog_pow (hχ x), P.plog_pow (x := (e x).1) (by rwa [a2, norm_algebraMap'])]
  obtain ⟨z1, z2⟩ := Prod.mk.inj hz
  obtain ⟨a, a1, a2⟩ := he (z * y)
  obtain ⟨n, n0, hn⟩ := ((P.padicLogarithm_eq_zero_iff (x := (e (z * y)).1) (by rwa [a2, norm_algebraMap'])).1
    (by rwa [P.padicLog_char_mul, z1])).exists_pow_eq_one
  have := h ((z * y) ^ n) (Units.ext (by rwa [map_pow]))
  rw [map_pow] at this
  have := (P.padicLogarithm_eq_zero_iff (hχ (z * y))).2 ((Units.coeHom _).isOfFinOrder (this.of_pow n0.ne'))
  rw [P.padicLog_char_mul, z2] at this
  linear_combination P.padicLogarithm (e x).1 * this - P.padicLogarithm (χ x).1 * hc

theorem toAbsoluteGalois_dec_mul (b : 𝔾 p) : toAbsoluteGalois p (B.dec 1 s * b) = toAbsoluteGalois p b * B.loc (toAbsoluteGalois p b) s := by
  have := B.loc_mul_left 1 (toAbsoluteGalois p b) s
  rw [one_mul] at this; simp [this, mul_assoc]

variable (fixed : IsFixedField K.toSubgroup)
include fixed

theorem decAt_eq (b : 𝔾 p) : ∃ a ∈ K.toSubgroup, ∀ s, decAt B b s = a⁻¹ * B.dec (toAbsoluteGalois p b) s * a := by
  refine ⟨(ofAbsGaloisRat p (toAbsoluteGalois p b))⁻¹ * b, fixed _ (by simp), fun s => ?_⟩
  have := B.dec_mul_left 1 (toAbsoluteGalois p b) s
  rw [one_mul] at this; rw [this, decAt]; group

theorem frame_eq (fr : Frame t K) (i) : fr.H i = B.locSub (toAbsoluteGalois p (fr.base i)) K ∧ ∀ χ, fr.loc χ i = lc B χ (toAbsoluteGalois p (fr.base i)) := by
  obtain ⟨a, m, e⟩ := decAt_eq (B := B) fixed (fr.base i)
  refine ⟨?_, fun χ => funext fun s => by rw [Frame.loc, e, character_inK_conj m, lc]⟩
  ext s; rw [Loc.H_eq]; change decAt B _ s ∈ K.toSubgroup ↔ _; rw [e]; exact conj_mem m

variable (alg : MixedFunctionalEquation.Alg B k χ X)
include alg

theorem lc_eq (g) : ∀ᶠ m in NatHyperfilter, ∀ s ∈ B.locSub g K, algebraMap _ ℂ_[p] (lc B χ g s).1 = X m (B.loc g s) := by
  obtain ⟨χ₀, -, h⟩ := alg.exists_local fixed (B.inducedPlace g)
  filter_upwards [h] with m e s hs
  have mem : B.loc g s ∈ (B.inducedPlace g).D ⊓ fixedGrp K := ⟨(B.mem_D_inducedPlace g).2 ⟨s, rfl⟩, hs⟩
  rw [e _ mem, lc_of_mem hs]
  exact tendsto_nhds_unique (alg.lim (fun _ => B.loc g s) hs) (tendsto_nhds_of_eventually_eq (h.mono fun _ e => e _ mem))

theorem wt_lc (g s) : P.wt (lc B χ g) s = k (g * B.loc g s) := by
  obtain ⟨m, a, e⟩ := (alg.alg.and (lc_eq fixed alg g)).exists
  obtain ⟨μ, h, w⟩ := a.wt
  rw [← w]
  exact P.wt_congr (B.isOpen_locSub g K) fun s hs => Units.ext ((algebraMap _ ℂ_[p]).injective ((e s hs).trans (h _ hs).symm))

theorem k_mul {h} (m : h ∈ fixedGrp K) : k (g * h) = k g := by
  have : lc B χ (g * h) = lc B χ g := funext fun s => by rw [lc, B.dec_mul_left, character_inK_conj m, lc]
  have := congrArg (P.wt · 1) this
  simpa only [wt_lc fixed alg, ← B.locHom_apply, map_one, mul_one, Int.cast_inj] using this

theorem exists_infinite (D : Subgroup (𝔾 p)) (cl : IsClosed (D : Set (𝔾 p))) {b c : 𝔾 p} (hb : ∀ s, decAt B b s ∈ D) (hc : ∀ s, decAt B c s ∈ D)
    {s s'} (ne : k (toAbsoluteGalois p (B.dec 1 s * b)) ≠ k (toAbsoluteGalois p (B.dec 1 s' * c))) :
    ∃ g : K.toSubgroup, ↑g ∈ D ∧ eps p g = 1 ∧ ¬ IsOfFinOrder (χ g) := by
  by_contra! h
  have : CompactSpace ↥(D ⊓ K.toSubgroup) := isCompact_iff_compactSpace.1 (cl.inter K.isClosed).isCompact
  let e : 𝔾 p →ₜ* (Qp p)ˣ := .comp ⟨Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom,
    Continuous.units_map _ ((continuous_algebraMap ℚ_[p] (Qp p)).comp continuous_subtype_val)⟩ (eps p)
  have pr : ∀ x y : K.toSubgroup, ↑x ∈ D → ↑y ∈ D → P.padicLogarithm (e x).1 * P.padicLogarithm (χ y).1 = P.padicLogarithm (χ x).1 * P.padicLogarithm (e y).1 := fun x y hx hy =>
    log_prop (G := ↥(D ⊓ K.toSubgroup)) (χ.comp ⟨Subgroup.inclusion inf_le_right, continuous_inclusion Set.inter_subset_right⟩)
      (e.comp ⟨Subgroup.subtype _, continuous_subtype_val⟩)
      (fun g => by
        have l := alg.pro ⟨g, g.2.2⟩
        have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (y := 1) (l.ne.trans_eq norm_one.symm)
        rwa [sub_add_cancel, norm_one, max_eq_right l.le] at this)
      (fun g => ⟨(eps p g).1, PadicInt.norm_units _, rfl⟩) (fun g z => h _ g.2.1 (Units.ext (Subtype.ext
        ((algebraMap ℚ_[p] (Qp p)).injective ((congrArg Units.val z).trans (map_one _).symm))))) ⟨x, hx, x.2⟩ ⟨y, hy, y.2⟩
  have key : ∀ {b}, (∀ s, decAt B b s ∈ D) → ∀ (s) {u v : Qp p}, (∀ y : K.toSubgroup, ↑y ∈ D → u * P.padicLogarithm (χ y).1 = v * P.padicLogarithm (e y).1) →
      u * k (toAbsoluteGalois p (B.dec 1 s * b)) = v := fun {b} hb s u v H => by
    have o := B.isOpen_locSub (toAbsoluteGalois p b) K
    rw [toAbsoluteGalois_dec_mul, ← wt_lc fixed alg, ← mul_one v]
    refine (((isChar_lc.hasWt o s).const_mul u).congr ?_).unique (P.HasWt.eps.const_mul v)
    filter_upwards [o.mem_nhds (one_mem _)] with r hr
    obtain ⟨a, m, ea⟩ := decAt_eq (B := B) fixed b
    have := H (inK _ (a⁻¹ * B.dec (toAbsoluteGalois p b) r * a))
    rw [character_inK_conj m, inK_of_mem ((conj_mem (x := B.dec (toAbsoluteGalois p b) r) m).2 hr)] at this
    refine (this (ea r ▸ hb r : a⁻¹ * _ * a ∈ D)).trans ?_
    simp only [map_mul, map_inv, inv_mul_cancel_comm]
    rw [P.logOf, epsL, ← B.eps_dec (toAbsoluteGalois p b)]; rfl
  have := key hc s' (u := 1) (v := k (toAbsoluteGalois p (B.dec 1 s * b))) fun x hx => by rw [← key hb s fun y => pr x y hx]; ring
  rw [one_mul] at this; exact ne (Int.cast_injective this.symm)

end ArtinSoluble.C.Crit.DeepGammaFactors
