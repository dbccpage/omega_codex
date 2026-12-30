import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.DivisorInequalitiesCertificate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.SubquotientCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.Poles

noncomputable section
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Wild

open Filter FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders NumberField Real Base Grand.Limit Words
open Grand (Chain Exponent HasField Fld)
open FormsAsCovers.Tests.Hecke (Good link)
open Summit.Hecke (guide)

attribute [-simp] Grand.Chain.val_apply

def Base.Pencils.Cuts {P κ : Type} [Meets 1 P] {X : Model P 2} {Y : X.Over} (L : Pencils Y) (u z : Fn Y) (w : κ → Fn Y) : Prop :=
  ∀ ⦃f⦄ ⦃Z : Boxes.Cross (surface Y ⊤) f⦄, L.Holds Z → ∀ ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃W r D₀ area⦄, Tendsto W l (Z.squared L.degrees r D₀ area) → Lat.IsLayered l W u z w

variable {n M : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero M] [IsGauss (Fld n)] {G : Good n M} {E : AddSubgroup (Exponent (base n))} {s : Option ℝ}

def Witness.IsLayered (W : Witness G E s) : Prop := ∀ ⦃P : Type⦄ [Meets 1 P] ⦃c : P → Chain (base n)⦄, IsChains c → letI deg φ p := -(c p).val φ
  ∃ D ∈ mild c, (∀ φ ∈ insert W.u (insert W.z (Set.range W.w)), deg φ ≤ D) ∧
    ∀ ⦃X : Model P 2⦄ ⦃Y : X.Over⦄ ⦃L : Pencils Y⦄, L.Over (finites c) → L.u = deg (fast G).exponentFieldMirror → L.v = deg (fast G) → D ≤ L.A →
      ∀ ⦃u z⦄ ⦃w : W.κ → _⦄, IsMonomial Y (deg W.u) u → IsMonomial Y (deg W.z) z → (∀ i, IsMonomial Y (deg (W.w i)) (w i)) → L.Cuts u.1 z.1 (w · |>.1)

theorem Witness.isLayered (W : Witness G E s) {ι : Type} [Fintype ι] {k : ℕ} (C : ℕ) (Θ : regular E) (v : ι → regular E) {U : Chain (base n) → ℝ} {ψ : ℝ → ℝ} (profile : 0 ≤ ψ)
    (power : W.u = (k + Fintype.card (ι ⊕ Bool) * 3) • Θ) (products : Set.range W.w = .range fun f : Fin k → ι => ∑ i, v (f i))
    (flat : ∀ ⦃P : Type⦄ [Divisors P] ⦃c : P → _⦄, IsChains c →
      (∃ K H, IsConvex K ∧ IsConvex H ∧ HasPole c K (-ψ) ∧ HasPole c H ψ ∧ ∀ p, IsFinite (c p) → K p = -U (c p) ∧ H p = U (c p)) ∧
      HasPole c (-orders c Θ) (-ψ) ∧ (∀ i, HasPole c (-orders c (v i)) 0) ∧ ∀ p, 0 < (c p).val Θ → 0 < (c p).val W.z → IsFinite (c p))
    (node : ∀ ⦃c : Chain _⦄, c.IsFixed ∧ IsFinite c → U c ∈ Set.Icc 0 (c.val Θ) ∧
      (0 < c.val (fast G).exponentFieldMirror → 0 < c.val (fast G) → min (c.val (fast G).exponentFieldMirror) (c.val (fast G)) ≤ C * U c) ∧
      (0 < c.val W.z → U c ≤ C * c.val W.z ∨ ∃ i, c.val (v i) ≤ c.val Θ + C * c.val W.z)) : W.IsLayered := fun P _ c chains => by
  obtain ⟨⟨K, H, cK, cH, pK, pH, eq⟩, pΘ, pv, apart⟩ := flat chains
  replace node {p} (f) := node ⟨chains.fixed p, f⟩
  let deg : regular E →+ P → ℝ := (-orders c).comp (regular E).subtype
  obtain ⟨V, cV, pV, le, eV⟩ : ∃ V, IsConvex V ∧ HasPole c V (-ψ) ∧ deg Θ ≤ V ∧ ∀ ⦃p⦄, IsFinite (c p) → V p = -U (c p) :=
    ⟨K ⊔ deg Θ, Divisors.sup_mem cK (convex_val chains _).2, pK.sup pΘ, le_sup_right, fun p f => (congrArg (max · _) (eq p f).1).trans (max_eq_left (neg_le_neg (node f).1.2))⟩
  have zero {p} (f : IsFinite (c p)) : V p + H p = 0 := by rw [eV f, (eq p f).2, neg_add_cancel]
  have mem {φ} (h : HasPole c (deg φ) 0) : deg φ ∈ mild c := ⟨(convex_val chains _).2, fun p f => neg_nonpos.2 (φ.2.2 ⟨chains.fixed p, f⟩), h⟩
  have leg : deg W.z ∈ mild c := mem (hasPole_legs G _ (.inr (W.leg.imp (congrArg (-orders c ·)) (congrArg (-orders c ·)))))
  obtain ⟨D, mD, top⟩ := exists_mild (c := c) (S := deg '' insert W.u (insert W.z (.range W.w)) ∪ insert V (insert (V + H) (.range (deg <| v ·)))) (Set.toFinite _) <| by
    rintro _ (⟨_, rfl | rfl | m, rfl⟩ | rfl | rfl | ⟨i, rfl⟩)
    · rw [power, map_nsmul]; exact nsmul_mem (mem (pΘ.mono (neg_nonpos.2 profile))) _
    · exact leg
    · obtain ⟨f, rfl⟩ := products.le m; rw [map_sum]; exact sum_mem fun _ _ => mem (pv _)
    exacts [⟨cV, fun p f => (eV f).trans_le (neg_nonpos.2 (node f).1.1), pV.mono (neg_nonpos.2 profile)⟩, ⟨cV.plus cH, fun _ f => (zero f).le, pV.cancel pH⟩, mem (pv i)]
  refine ⟨D, mD, fun φ m => top _ (.inl ⟨φ, m, rfl⟩), fun X Y L on slow quick poles u z w hu hz hw f Z holds I l _ r D₀ area lim => ?_⟩
  let A : Boxes.Chart (surface Y ⊤) := ⟨L.A, L.chart.1, L.chart.2⟩
  have holo {T} m : T ∈ A.holo := Boxes.Chart.holo_of_le A.poles_holo ((top T m).trans poles)
  have finite {p} (a : V p < 0) (b : deg W.z p < 0) := apart p (neg_lt_zero.1 ((le p).trans_lt a)) (neg_lt_zero.1 b)
  have band : IsBand A (deg Θ) (deg W.z) V (deg <| v ·) := ⟨neg_mem (chains.unit Θ.1.1), le, ⟨cV, holo (.inr (.inl rfl))⟩, holo (.inl ⟨_, .inr (.inl rfl), rfl⟩),
    fun i => ⟨(mem (pv i)).1, holo (.inr (.inr (.inr ⟨i, rfl⟩)))⟩,
    ⟨H, cH, holo (.inr (.inr (.inl rfl))), fun p a b => ⟨on.poles ⟨p, finite a b⟩, (zero (finite a b)).ge⟩⟩, C, fun p a b => ((node (finite a b)).2.2 (neg_lt_zero.1 b)).imp
      (fun l => by rw [eV (finite a b)]; exact (mul_neg ..).trans_le (neg_le_neg l)) (.imp fun i l => show -(c p).val Θ + C * -(c p).val W.z ≤ -(c p).val (v i) by linarith only [l])⟩
  refine (band.certifies (k := k) (by rw [← map_nsmul, ← power]; exact hu) hz fun f => Exists.imp (fun j (e : W.w j = ∑ i, v (f i)) => by rw [← map_sum, ← e]; exact hw j)
    (products.ge ⟨f, rfl⟩)).isLayered ⟨holds.chart, holds.fast, holds.den⟩ (fun D m => ?_) lim
  obtain ⟨t, nil⟩ := holds.nil
  refine ⟨t * (C + 1), fun p a b => ?_⟩
  have neg : max (L.u p) (L.v p) < 0 := not_le.1 fun l => (lt_min a b).not_ge (by simpa only [min_eq_right l, mul_zero, add_zero] using nil p)
  obtain ⟨⟨p, f⟩, rfl⟩ := on.off p (max_lt_iff.1 neg).1 (max_lt_iff.1 neg).2
  suffices (C + 1) * D p ≤ max (L.u p) (L.v p) by grw [← nil p, min_eq_left neg.le, ← this]; push_cast; linarith only
  rw [slow, quick] at neg ⊢
  simp only [max_neg_neg, neg_lt_zero] at neg ⊢
  obtain rfl | rfl := m
  · rw [eV f]; linarith only [(node f).1.1, (node f).2.1 (lt_min_iff.1 neg).1 (lt_min_iff.1 neg).2]
  refine (mul_le_of_one_le_left (leg.2.1 p f) (by simp)).trans (neg_le_neg (?_ : _ ≤ (c p).val W.z))
  obtain e | e := W.leg <;> simp [e]

set_option maxHeartbeats 800000 in
variable (G) in
def guideUnits : Set (Exponent (base n)) :=
  {fast G, (fast G).exponentFieldMirror} ∪ insert (thetaUnit _ 0) (⋃ q : ℚ, .range (exists_units (n := base n) (v := G.v) q G.le_step).choose_spec.choose_spec.choose)

theorem countable_guideUnits : (guideUnits G).Countable := (Set.to_countable _).union <| .insert _ <| Set.countable_iUnion fun q =>
  have := (exists_units (n := base n) (v := G.v) q G.le_step).choose_spec.choose; Set.countable_range _

variable (G s) in
theorem exists_layered (sub : guideUnits G ⊆ E) : ∃ W : Witness G E s, W.IsLayered := by
  have ℓ0 := step_pos (n := n) (v := G.v)
  have legs {E : AddSubgroup _} (sub : {fast G, (fast G).exponentFieldMirror} ⊆ (E : Set (Exponent (base n)))) : ∃ z z' : regular E, z.1 = fast G ∧ z'.1 = (fast G).exponentFieldMirror :=
    ⟨⟨fast G, sub (Or.inl rfl), fun _ h => (mul_nonneg (Chain.zFin_nonneg ..) ℓ0.le).trans (val_legs G h).1.ge⟩,
      ⟨(fast G).exponentFieldMirror, sub (Or.inr rfl), fun _ h => (mul_nonneg (Chain.zFin_nonneg ..) ℓ0.le).trans (val_legs G h).2.ge⟩, rfl, rfl⟩
  obtain _ | σ' := s
  · obtain ⟨z, z', e, e'⟩ := legs (Set.union_subset_iff.1 sub).1
    refine ⟨⟨Unit, 9 • z, z', 0, 1, one_pos, 18, fun _ _ _ => by norm_num [e, guide, val_anomalyExponent, ← mul_assoc], .inr e'⟩,
      Witness.isLayered _ (k := 0) 1 z (0 : Unit → _) (U := (·.val z)) le_rfl rfl (by simp [Pi.zero_def]) (fun P _ c k => ?_) ?_⟩
    · have pole : HasPole c (-orders c z) (-0) := by rw [neg_zero, e]; exact hasPole_legs G _ (.inr (.inl rfl))
      exact ⟨⟨_, _, (convex_val k z).2, (convex_val k z).1, pole, hasPole_legs G _ (.inl (congrArg (orders c) e)), fun _ _ => ⟨rfl, rfl⟩⟩, pole, fun _ _ => ⟨0, by simp⟩,
        fun p a b => finite_of_legs k G (e' ▸ b.le) (e ▸ a.le)⟩
    exact fun c f => ⟨⟨z.2.2 f, le_rfl⟩, by simp [e], fun p => .inr ⟨(), by simpa using add_nonneg (z.2.2 f) p.le⟩⟩
  obtain ⟨q, near⟩ := exists_rat_near σ' (ε := 1 / 240) (by simp)
  have pick := exists_units (n := base n) (v := G.v) q G.le_step
  have key {p : ∀ κ : Type, (κ → Exponent (base n)) → Prop} (h : ∃ (κ : _) (_ : Finite κ) (φ : _), p κ φ) (m : ∀ i, h.choose_spec.choose_spec.choose i ∈ E) :
    ∃ (κ : _) (_ : Finite κ) (φ : _), p κ φ ∧ ∀ i, φ i ∈ E := ⟨_, h.choose_spec.choose, _, h.choose_spec.choose_spec.choose_spec, m⟩
  obtain ⟨κ, _, φ, all, has⟩ := key pick fun i => sub (.inr (.inr (Set.mem_iUnion_of_mem q ⟨i, rfl⟩)))
  obtain ⟨⟨A, pole⟩, units⟩ := all σ' near.le
  clear pick all near key
  generalize (q : ℝ) = σ at units
  have := Fintype.ofFinite κ
  obtain ⟨C, ⟨units, big, (one : (1 : ℝ) ≤ C)⟩, ⟨lk, st⟩, first, second⟩ := ((tendsto_natCast_atTop_atTop.eventually (units.and ((eventually_ge_atTop (exp (σ - step G.v / 2))⁻¹).and
    (eventually_ge_atTop 1)))).and (((eventually_abs_band_le_thetaUnit (n := n) Tests.Hecke.contDiff_link.continuous (Tests.Hecke.hasCompactSupport_link (σ := σ') G.le_step)).and
    (eventually_abs_band_le_thetaUnit (n := n) contDiff_steep.continuous (compact_steep (σ := σ) G.le_step))).and ((tendsto_pow_atTop two_ne_zero).eventually
    ((eventually_theta (n := n) contDiff_steep.continuous (compact_steep (σ := σ) G.le_step)).and ((tendsto_add_atTop_nat 1).eventually
    (eventually_theta (n := n) (Tests.Hecke.contDiff_link.continuous.const_mul A) ((Tests.Hecke.hasCompactSupport_link (σ := σ') G.le_step).mul_left (f := fun _ => A)))))))).exists
  obtain ⟨z, -, e, -⟩ := legs (Set.union_subset_iff.1 sub).1
  have C0 : (0 : ℝ) < C := by positivity
  obtain ⟨Θ, eΘ⟩ : ∃ Θ : regular E, thetaUnit _ 0 = Θ.1 := ⟨⟨_, sub (.inr (.inl rfl)), fun _ h => nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (st h)) C0⟩, rfl⟩
  rw [eΘ] at units lk st first second
  obtain ⟨w, ew⟩ : ∃ w : κ → regular E, ∀ i (c : Chain _), c.val (w i) = (C ^ 2 + 1) * c.val Θ - c.val (φ i) :=
    ⟨fun i => ⟨(C ^ 2 + 1) • Θ.1 - φ i, sub_mem (nsmul_mem Θ.2.1 _) (has i), fun c h => by
      grw [map_sub, map_nsmul, ((units h.1 h.2).1 i).trans (mul_le_mul_of_nonneg_left (abs_le.1 (lk h)).2 C0.le), nsmul_eq_mul]; push_cast; linarith [Θ.2.2 h]⟩, by simp⟩
  obtain ⟨d, ed⟩ : ∃ d, Fintype.card (κ ⊕ Bool) * 3 = d := ⟨_, rfl⟩
  obtain ⟨k, ek⟩ : ∃ k : ℕ, (k : ℝ) = d * C ^ 2 + 1 := ⟨d * C ^ 2 + 1, by simp⟩
  have k1 : (1 : ℝ) ≤ k + d := by rw [ek, add_right_comm]; exact le_add_of_nonneg_left (by positivity)
  have val (c : Chain (base n)) : c.val (C ^ 2 • Θ :) = C ^ 2 * c.val Θ := by simp
  refine ⟨⟨Fin k → κ, (k + d) • C ^ 2 • Θ, z, fun a => ∑ j, w (a j), ((k + d) * C ^ 2 : ℝ)⁻¹, by positivity, k * C, fun c f a => ?_, .inl e⟩,
    Witness.isLayered _ (k := k) (2 * C) (C ^ 2 • Θ) w (U := (band · (steep (step G.v) σ))) (fun _ => steep_nonneg G.le_step) (by rw [ed]) rfl
      (fun P _ c chains => ⟨exists_equations chains contDiff_steep (compact_steep G.le_step), first c, fun i => ?_, fun p a b => ?_⟩)
      fun c f => ⟨⟨band_nonneg _ fun _ => steep_nonneg G.le_step, ?_⟩, ?_, fun p => ?_⟩⟩
  · have l : band c (link (step G.v) σ') ≤ guide G (some σ') c :=
      le_mul_of_one_le_left (band_nonneg _ fun _ => Tests.Hecke.link_nonneg G.le_step) (le_add_of_nonneg_right (by positivity))
    grw [AddSubmonoidClass.coe_finsetSum, map_sum, ← Finset.card_nsmul_le_sum _ _ _ fun j _ => (sub_le_sub_left ((units f.1 f.2).1 _) _).trans (ew (a j) c).ge, ← l]
    refine le_of_eq (b := _) (.trans (b := ((k + d) * C ^ 2 + 1) * c.val Θ) ?_ ?_)
    exacts [by simp; field, by simp [ek]; ring!]
  · convert (second c).cancel (E := orders c (φ i)) fun two => (pole i two).imp fun _ h _ => h _ using 1
    ext; simp [ew]; ring
  · exact by_contra fun no => (pos_of_mul_pos_right (val _ ▸ a) (sq_nonneg _)).not_ge (eΘ ▸ thetaUnit_nonpos (chains.fixed p) (.inl (z_of_fast chains G (e ▸ b.le))) no)
  · grw [val, (abs_le.1 (st f)).2]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ one two_ne_zero) (Θ.2.2 f)
  · rw [(val_legs G f).1, (val_legs G f).2]
    intro a b
    have key : min _ _ ≤ band c (steep (step G.v) σ) :=
      le_tsum_steep G.le_step (isProgression (n := base n) (v := G.v) f.1 (pos_of_mul_pos_left b ℓ0.le) (pos_of_mul_pos_left a ℓ0.le)) b.le
    grw [← key, mul_min_of_nonneg _ _ (by positivity), min_comm, ← mul_assoc]
    refine min_le_min (le_mul_of_one_le_left b.le ?_) (le_mul_of_one_le_left a.le ?_) <;> push_cast
    exacts [by linarith only [(inv_le_iff_one_le_mul₀ (exp_pos _)).1 big], by linarith only [one]]
  have k := (units f.1 f.2).2
  erw [← (val_legs G f).1, ← e] at k
  simp only [val, ew]; push_cast
  exact (le_or_gt ..).imp (fun l : band c (steep (step G.v) σ) ≤ C * c.val z => by linarith only [l, mul_pos C0 p]) fun l => (k p l).imp fun _ l => by linarith only [l]

end FormsAsCovers.Summit.Far.Wild
