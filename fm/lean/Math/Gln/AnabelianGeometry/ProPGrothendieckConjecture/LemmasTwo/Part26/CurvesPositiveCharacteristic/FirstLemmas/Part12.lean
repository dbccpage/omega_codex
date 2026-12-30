import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Finsupp IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {k F E : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
  {ρ : Qb p → k} {d : Derivation k E E} {r : F → E} {x a b : F} {W W' V V' : ValuationSubring F} {c c' : Qb p} {P : Place k E}
theorem valuation_lt_one_iff_of_mem_iff_on_subfield (e : ∀ a ∈ L, a ∈ W ↔ a ∈ W') (m : a ∈ L) : W.valuation a < 1 ↔ W'.valuation a < 1 := by rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, valuation_lt_one_iff_eq_zero_or_inv_notMem, e _ (inv_mem m)]
theorem valuation_eq_one_iff_mem_and_not_lt_one : W.valuation a = 1 ↔ a ∈ W ∧ ¬ W.valuation a < 1 := by rw [← W.valuation_le_one_iff, not_lt, le_antisymm_iff]
theorem valuation_le_valuation_iff_div_mem₃ (b0 : b ≠ 0) : W.valuation a ≤ W.valuation b ↔ a / b ∈ W := by
  rw [← W.valuation_le_one_iff, map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using b0)]
theorem mem_of_eq_or_eq_inv (mx : x ∈ L) {y} (e : y = x ∨ y = x⁻¹) : y ∈ L := e.elim (· ▸ mx) (· ▸ inv_mem mx)
theorem sz_congr_of_mem_iff (mx : x ∈ L) (e : ∀ a ∈ L, a ∈ W ↔ a ∈ W') (e' : ∀ a ∈ L, a ∈ V ↔ a ∈ V') (pl : IsPlaceTrivialOnConstants (Qb p) V') (h : PlaceLiesInResidueDisc L x W V) : PlaceLiesInResidueDisc L x W' V' := ⟨pl, fun a m => by
  obtain ⟨c, c1, c2⟩ := h.2 a (let ⟨y, n, o, b, b1, b2, b3⟩ := m; ⟨y, (e y (mem_of_eq_or_eq_inv mx o)).2 n, o, b, b1, by rwa [valuation_eq_one_iff_mem_and_not_lt_one, e b b1.1, valuation_lt_one_iff_of_mem_iff_on_subfield e b1.1, ← valuation_eq_one_iff_mem_and_not_lt_one], b3⟩)
  exact ⟨c, (valuation_lt_one_iff_of_mem_iff_on_subfield e' (sub_mem (a0_L m) (L.algebraMap_mem c))).1 c1, fun o => c2 ((valuation_lt_one_iff_of_mem_iff_on_subfield e (a0_L m)).2 o)⟩⟩
theorem norm_value_mul_norm_value_inv_eq_one (pl : IsPlaceTrivialOnConstants (Qb p) V) (a0 : a ≠ 0) (h : V.valuation (a - algebraMap _ F c) < 1) (h' : V.valuation (a⁻¹ - algebraMap _ F c') < 1) : ‖c‖ * ‖c'‖ = 1 := by
  rw [← norm_mul, place_residue_unique pl (place_valuation_mul_sub_lt_one pl h h') (d := 1) (by simp [a0]), norm_one]
section
variable (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (gd : Gd v D L x)
include hc gd
theorem exists_ne_zero_abs_smul_eq_one (m : a ∈ L) (a0 : a ≠ 0) : ∃ c : Qb p, c ≠ 0 ∧ v (c • a) = 1 := by
  obtain ⟨N, ϖ, -, h, -, h'⟩ := gd.1.2.1 {⟨a, m⟩}
  obtain ⟨n, hn⟩ := (h' _ (h _ (Finset.mem_singleton_self _))).1 a0
  rw [← norm_zpow] at hn
  have := v.ne_zero a0
  exact ⟨_, inv_ne_zero (norm_ne_zero_iff.1 (hn ▸ this)), by rw [CurveTowers.F.abv_smul_eq_norm_mul hc, norm_inv, ← hn, inv_mul_cancel₀ this]⟩
variable (pt : IsSpecialFibrePoint₂ p v W) (z : PlaceLiesInResidueDisc L x W V)
include pt z
theorem norm_value_le_one_of_mem_lr (m : a ∈ ModelLocalRing L x W) (h : V.valuation (a - algebraMap _ F c) < 1) : ‖c‖ ≤ 1 := not_lt.1 fun l => by
  have : v (c⁻¹ • a) < 1 := by
    rw [CurveTowers.F.abv_smul_eq_norm_mul hc, norm_inv]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ l) (pt.1 _ (a0_W pt m))
  obtain ⟨e, e1, e2⟩ := z.2 _ (a0_sat pt gd m this.le)
  rw [Algebra.smul_def] at e1
  have := e2 (a0_lt pt this)
  rw [place_residue_unique z.1 e1 (place_valuation_mul_sub_lt_one z.1 (c := c⁻¹) (by simp) h), inv_mul_cancel₀ (norm_pos_iff.1 (one_pos.trans l)), norm_one] at this
  exact this.false
theorem valuation_eq_one_iff_norm_value_eq_one (m : a ∈ ModelLocalRing L x W) (h : V.valuation (a - algebraMap _ F c) < 1) : W.valuation a = 1 ↔ ‖c‖ = 1 := by
  refine ⟨fun o => ?_, fun o => valuation_eq_one_iff_mem_and_not_lt_one.2 ⟨a0_W pt m, fun l => ?_⟩⟩
  · obtain ⟨e, e1, -⟩ := z.2 _ (a0_inv m o)
    exact le_antisymm (norm_value_le_one_of_mem_lr hc gd pt z m h) ((norm_value_mul_norm_value_inv_eq_one z.1 (by rintro rfl; simp at o) h e1).ge.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_value_le_one_of_mem_lr hc gd pt z (a0_inv m o) e1)))
  · obtain ⟨e, e1, e2⟩ := z.2 _ m
    exact (e2 l).ne (place_residue_unique z.1 e1 h ▸ o)
theorem mem_of_mem_of_sz_same_place (pt' : IsSpecialFibrePoint₂ p v W') (z' : PlaceLiesInResidueDisc L x W' V) (m : a ∈ L) (h : a ∈ W) : a ∈ W' := by
  have mx := gd.1.1.1
  obtain ⟨b, ⟨y, n, o, e, e1, e2, e3⟩, l⟩ := gd.2.2 W pt a m h
  have n' : y ∈ W' := by
    by_contra q
    have o' : y⁻¹ = x ∨ y⁻¹ = x⁻¹ := o.elim (fun u => .inr (by rw [u])) fun u => .inl (by rw [u, inv_inv])
    have j := a0_lr n o (mem_dsB_of_mem_integralPolynomialRing (mem_of_eq_or_eq_inv mx o) self_mem_integralPolynomialRing)
    obtain ⟨c, c1, -⟩ := z.2 y j
    obtain ⟨c', c2, c3⟩ := z'.2 y⁻¹ (a0_lr ((W'.mem_or_inv_mem y).resolve_left q) o' (mem_dsB_of_mem_integralPolynomialRing (mem_of_eq_or_eq_inv mx o') self_mem_integralPolynomialRing))
    exact (mul_lt_one_of_nonneg_of_lt_one_right (norm_value_le_one_of_mem_lr hc gd pt z j c1) (norm_nonneg _) (c3 ((valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).2 (.inr (by rwa [inv_inv]))))).ne
      (norm_value_mul_norm_value_inv_eq_one z.1 (fun u : y = 0 => q (u ▸ zero_mem _)) c1 c2)
  obtain ⟨c, c1, -⟩ := z.2 e (a0_lr n o e1)
  simpa using add_mem (pt'.2.1 _ l) (a0_W pt' ⟨y, n', o, e, e1, (valuation_eq_one_iff_norm_value_eq_one hc gd pt' z' (a0_lr n' o e1) c1).2 ((valuation_eq_one_iff_norm_value_eq_one hc gd pt z (a0_lr n o e1) c1).1 e2), e3⟩)
end
theorem mem_iff_le_one_and_residue_mem_of_ov (o : ValuationLiesOverPlace v L r W P) (m : a ∈ L) : a ∈ W ↔ v a ≤ 1 ∧ r a ∈ P.1 := ⟨fun h => ⟨o.1.1 a h, (o.2 a m (o.1.1 a h)).1 h⟩, fun h => (o.2 a m h.1).2 h.2⟩
variable (re : IsResidueFieldOf v D L ρ d r)
include re
theorem residue_eq_zero_iff_abs_lt_one (m : a ∈ L) (a1 : v a ≤ 1) : r a = 0 ↔ v a < 1 := (re.1 a m a m a1 a1).2.2.1
theorem residue_ne_zero_of_abs_eq_one (m : a ∈ L) (a1 : v a = 1) : r a ≠ 0 := fun o => ((residue_eq_zero_iff_abs_lt_one re m a1.le).1 o).ne a1
theorem residue_eq_of_abs_sub_lt_one (m : a ∈ L) (n : b ∈ L) (a1 : v a ≤ 1) (l : v (b - a) < 1) : r b = r a := by
  rw [← add_sub_cancel a b, (re.1 a m _ (sub_mem n m) a1 l.le).1, (residue_eq_zero_iff_abs_lt_one re (sub_mem n m) l.le).2 l, add_zero]
theorem residue_div_of_abs_eq_one (m : a ∈ L) (n : b ∈ L) (a1 : v a ≤ 1) (b1 : v b = 1) : r (a / b) = r a / r b := by
  rw [eq_div_iff (residue_ne_zero_of_abs_eq_one re n b1), ← (re.1 _ (div_mem m n) b n (by rwa [map_div₀, b1, div_one]) b1.le).2.1, div_mul_cancel₀ _ (by rintro rfl; simp at b1)]
theorem valuation_lt_one_iff_residue_lt_one_of_ov (o : ValuationLiesOverPlace v L r W P) (m : a ∈ L) (a1 : v a = 1) : W.valuation a < 1 ↔ P.1.valuation (r a) < 1 := by
  have a0 : a ≠ 0 := by rintro rfl; simp at a1
  have := residue_div_of_abs_eq_one re m m a1.le a1
  rw [div_self a0, div_self (residue_ne_zero_of_abs_eq_one re m a1)] at this
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, valuation_lt_one_iff_eq_zero_or_inv_notMem, o.2 _ (inv_mem m) (by simp [a1]), ← one_div, residue_div_of_abs_eq_one re (one_mem _) m (by simp) a1, this, one_div]
  simp [a0, residue_ne_zero_of_abs_eq_one re m a1]
theorem un_of_isUnif_residue (o : ValuationLiesOverPlace v L r W P) (m : b ∈ L) (b1 : v b = 1) (u : IsUnif P (r b)) : IsParameterAt L W b := ⟨m, (valuation_lt_one_iff_residue_lt_one_of_ov re o m b1).2 u.2.1, fun a n l => by
  have a1 := o.1.1 a ((W.valuation_le_one_iff _).1 l.le)
  rw [valuation_le_valuation_iff_div_mem₃ (by rintro rfl; simp at b1), o.2 _ (div_mem n m) (by rwa [map_div₀, b1, div_one]), residue_div_of_abs_eq_one re n m a1 b1, ← valuation_le_valuation_iff_div_mem₃ u.1]
  refine u.2.2 _ (a1.eq_or_lt.elim (fun q => (valuation_lt_one_iff_residue_lt_one_of_ov re o n q).1 l) fun q => ?_)
  simp [(residue_eq_zero_iff_abs_lt_one re n a1).2 q]⟩
omit re in
theorem mem_and_valuation_lt_one_iff_of_comap_eq {U : Place (Qb p) L} (e : V.comap (algebraMap L F) = U.1) (a : L) : (a ∈ U.1 ↔ a.1 ∈ V) ∧ (U.1.valuation a < 1 ↔ V.valuation a.1 < 1) := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem, valuation_lt_one_iff_eq_zero_or_inv_notMem, ← e]
  exact ⟨.rfl, or_congr (by simp) .rfl⟩
omit re in
theorem isUnif_of_un_of_comap_eq {U : Place (Qb p) L} (e : V.comap (algebraMap L F) = U.1) {t : L} (t0 : t ≠ 0) (u : IsParameterAt L V t) : IsUnif U t := ⟨t0, (mem_and_valuation_lt_one_iff_of_comap_eq e t).2.2 u.2.1, fun a l => by
  rw [valuation_le_valuation_iff_div_mem₃ t0, (mem_and_valuation_lt_one_iff_of_comap_eq e _).1]
  exact (valuation_le_valuation_iff_div_mem₃ (by simpa using t0)).1 (u.2.2 a a.2 ((mem_and_valuation_lt_one_iff_of_comap_eq e a).2.1 l))⟩
end
variable {p : ℕ} [hp : Fact p.Prime] {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra (Qb p) F] {Y : Fn k} {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
  {ρ : Qb p → k} {d : Derivation k Y.F Y.F} {r : F → Y.F} {x : F} {W V V' : ValuationSubring F} {c : Qb p} {P : Place k Y.F} {A : Subring F} {s : L} {U U' : Place (Qb p) L}
theorem mapDomain_apply_eq_zero_of_fiber_eq_zero {α β : Type} {σ : α → β} {A : α →₀ ℤ} {P : β} (h : ∀ U, σ U = P → A U = 0) : A.mapDomain σ P = 0 := by
  classical
  rw [mapDomain, Finsupp.sum_apply]
  exact Finset.sum_eq_zero fun U _ => by simp only [single_apply]; split_ifs with e; exacts [h U e, rfl]
variable (v D x ρ d r W P A s) in
structure rdD : Prop where
  hv : IsNonarchimedean v
  hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖
  gd : Gd v D L x
  re : IsResidueFieldOf v D L ρ d r
  valuationLiesOverPlace₂ : ValuationLiesOverPlace v L r W P
  hA : ∀ {a}, a ∈ A ↔ a ∈ ModelLocalRing L x W
  sA : s.1 ∈ A
  s1 : v s = 1
  un : IsUnif P (r s)
  ex : ∃ V, PlaceLiesInResidueDisc L x W V
  divSubMem : ∀ V c, PlaceLiesInResidueDisc L x W V → V.valuation (s - algebraMap (Qb p) F c) < 1 → IsParameterAt L V (s - algebraMap (Qb p) F c) ∧ ∀ a ∈ A, V.valuation a < 1 → a / (s - algebraMap (Qb p) F c) ∈ A
namespace rdD
variable (H : rdD v D ρ d r x W P A s)
include H
omit [IsAlgClosed k] in
theorem sc (z : PlaceLiesInResidueDisc L x W V) (h : V.valuation (s - algebraMap (Qb p) F c) < 1) : v (s - algebraMap (Qb p) F c) = 1 ∧ r (s - algebraMap (Qb p) F c) = r s := by
  obtain ⟨e, e1, e2⟩ := z.2 _ (H.hA.1 H.sA)
  have : v (s - algebraMap (Qb p) F c - s) < 1 := by
    rw [sub_sub_cancel_left, v.map_neg, H.hc, place_residue_unique z.1 h e1]
    exact e2 ((valuation_lt_one_iff_residue_lt_one_of_ov H.re H.valuationLiesOverPlace₂ s.2 H.s1).2 H.un.2.1)
  exact ⟨(CurveTowers.F.abv_eq_of_abv_sub_lt₂ H.hv (this.trans_eq H.s1.symm)).trans H.s1, residue_eq_of_abs_sub_lt_one H.re s.2 (sub_mem s.2 (L.algebraMap_mem c)) H.s1.le this⟩
theorem fac [al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F] (φ : L → ℤ) (m : ∀ a b : L, v a = 1 → v b = 1 → φ (a * b) = φ a + φ b) (h0 : ∀ a : L, a.1 ∈ A → W.valuation a.1 = 1 → φ a = 0)
    (h1 : ∀ V c, PlaceLiesInResidueDisc L x W V → V.valuation (s - algebraMap (Qb p) F c) < 1 → φ (s - algebraMap _ L c) = 0) (f : L) (f1 : v f = 1) : φ f = 0 := by
  have k (n : ℕ) : ∀ a : L, a.1 ∈ A → v a = 1 → ord P (r a) < n → φ a = 0 := by
    induction n with
    | zero => exact fun a o _ l => absurd ((mem_iff_ord _ _).1 ((mem_iff_le_one_and_residue_mem_of_ov H.valuationLiesOverPlace₂ a.2).1 (a0_W H.valuationLiesOverPlace₂.1 (H.hA.1 o))).2) l.not_ge
    | succ n ih =>
      intro a o a1 l
      by_cases u : W.valuation a.1 < 1
      · obtain ⟨V, z, q⟩ := exists_valuation_lt_one_zero_in_disc H.valuationLiesOverPlace₂.1 H.gd H.hA o a1 u
        obtain ⟨c, c1, -⟩ := z.2 _ (H.hA.1 H.sA)
        obtain ⟨t1, t2⟩ := H.sc z c1
        have b1 : v (a / (s - algebraMap (Qb p) F c)) = 1 := by rw [map_div₀, a1, t1, div_one]
        have t0 : s - algebraMap _ L c ≠ 0 := fun e => by rw [show s - algebraMap (Qb p) F c = 0 from congrArg Subtype.val e] at t1; simp at t1
        rw [← mul_div_cancel₀ a t0, m _ _ t1 b1, h1 V c z c1, ih _ ((H.divSubMem V c z c1).2 a o q) b1, add_zero]
        show ord P (r (a / (s - algebraMap (Qb p) F c))) < n
        rw [residue_div_of_abs_eq_one H.re a.2 (sub_mem s.2 (L.algebraMap_mem c)) a1.le t1, t2, ord_div P (residue_ne_zero_of_abs_eq_one H.re a.2 a1) H.un.1, ord_unif P H.un]
        omega
      · exact h0 a o (valuation_eq_one_iff_mem_and_not_lt_one.2 ⟨a0_W H.valuationLiesOverPlace₂.1 (H.hA.1 o), u⟩)
  obtain ⟨b, b1, b0, b2⟩ := a0_fr (W := W) H.gd.1.1.1 f.2 (al.1 _)
  obtain ⟨c, -, c1⟩ := exists_ne_zero_abs_smul_eq_one H.hc H.gd (a0_L b1) b0
  have b3 := a0_sat H.valuationLiesOverPlace₂.1 H.gd b1 c1.le
  have c2 : v (c • b * f) = 1 := by rw [map_mul, c1, f1, one_mul]
  have := m ⟨_, a0_L b3⟩ f c1 f1
  have k' (a : L) (o : a.1 ∈ ModelLocalRing L x W) (a1 : v a = 1) := k ((ord P (r a)).toNat + 1) a (H.hA.2 o) a1 (by omega)
  rw [k' ⟨_, a0_L b3⟩ b3 c1, k' (⟨_, a0_L b3⟩ * f) (show c • b * f ∈ _ by rw [smul_mul_assoc] at c2 ⊢; exact a0_sat H.valuationLiesOverPlace₂.1 H.gd b2 c2.le) c2] at this
  omega
variable [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L] [IsScalarTower (Qb p) (RatFunc (Qb p)) L]
section
variable (z : PlaceLiesInResidueDisc L x W V) (e : V.comap (algebraMap L F) = U.1)
include z e
omit [IsAlgClosed k]
theorem o0 {a : L} (m : a.1 ∈ A) (u : W.valuation a.1 = 1) : ord U a = 0 := by
  have k (b : L) (o : b.1 ∈ ModelLocalRing L x W) : 0 ≤ ord U b := let ⟨_, q, _⟩ := z.2 _ o; (mem_iff_ord _ _).1 ((mem_and_valuation_lt_one_iff_of_comap_eq e b).1.2 (mem_place_of_valuation_sub_lt_one₃ z.1 q))
  have := k a⁻¹ (a0_inv (H.hA.1 m) u)
  have := k a (H.hA.1 m)
  rw [ord_inv] at *
  omega
omit [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L] [IsScalarTower (Qb p) (RatFunc (Qb p)) L] in
theorem u1 (h : V.valuation (s - algebraMap (Qb p) F c) < 1) : IsUnif U (s - algebraMap _ L c) :=
  isUnif_of_un_of_comap_eq e (fun o => by simpa [show s - algebraMap (Qb p) F c = 0 from congrArg Subtype.val o] using (H.sc z h).1) (H.divSubMem V c z h).1
theorem o2 (h : ¬ V.valuation (s - algebraMap (Qb p) F c) < 1) : ord U (s - algebraMap _ L c) = 0 := by
  obtain ⟨_, q, -⟩ := z.2 _ (H.hA.1 H.sA)
  have := (mem_iff_ord _ _).1 ((mem_and_valuation_lt_one_iff_of_comap_eq e (s - algebraMap _ L c)).1.2 (sub_mem (mem_place_of_valuation_sub_lt_one₃ z.1 q) (place_algebraMap_mem z.1 c)))
  have := mt (fun o => (mem_and_valuation_lt_one_iff_of_comap_eq e (s - algebraMap _ L c)).2.1 ((val_lt_one_iff _ _).2 (.inr o))) h
  omega
end
variable [Algebra.IsAlgebraic (Qb p)⟮x⟯ F]
theorem same (z : PlaceLiesInResidueDisc L x W V) (e : V.comap (algebraMap L F) = U.1) (z' : PlaceLiesInResidueDisc L x W V') (e' : V'.comap (algebraMap L F) = U'.1) (h : V.valuation (s - algebraMap (Qb p) F c) < 1)
    (h' : V'.valuation (s - algebraMap (Qb p) F c) < 1) : U = U' := Subtype.ext (SetLike.ext fun a => by
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨b, b0, b1⟩ := exists_ne_zero_abs_smul_eq_one H.hc H.gd a.2 (by simpa using a0)
  have := H.fac (fun f => ord U f - ord U' f) (fun a b a1 b1 => by
    have a0 : a ≠ 0 := by rintro rfl; simp at a1
    have b0 : b ≠ 0 := by rintro rfl; simp at b1
    rw [ord_mul U a0 b0, ord_mul U' a0 b0]; ring) (fun a m u => by rw [H.o0 z e m u, H.o0 z' e' m u, sub_self]) (fun _ c' _ _ => by
    by_cases o : c' = c
    · rw [o, ord_unif U (H.u1 z e h), ord_unif U' (H.u1 z' e' h'), sub_self]
    · rw [H.o2 z e fun q => o (place_residue_unique z.1 q h), H.o2 z' e' fun q => o (place_residue_unique z'.1 q h'), sub_self]) (b • a) b1
  simp only [ord_smul _ b0] at this
  rw [mem_iff_ord, mem_iff_ord, sub_eq_zero.1 this])
theorem sum {σ : Place (Qb p) L → Place k Y.F} (h : ∀ U, σ U = P ↔ ∃ V, V.comap (algebraMap L F) = U.1 ∧ PlaceLiesInResidueDisc L x W V) (res : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ U : Place (Qb p) L, V.comap (algebraMap L F) = U.1)
    (f : L) (f1 : v f = 1) : (dv (Qb p) f).mapDomain σ P = ord P (r f) := by
  refine sub_eq_zero.1 (H.fac (fun f => (dv (Qb p) f).mapDomain σ P - ord P (r f)) (fun a b a1 b1 => ?_) (fun a m u => ?_) (fun V c z q => ?_) f f1)
  · have : dv (Qb p) (a * b) = dv (Qb p) a + dv (Qb p) b := Finsupp.ext fun U => ord_mul U (by rintro rfl; simp at a1) (by rintro rfl; simp at b1)
    rw [this, mapDomain_add, Finsupp.add_apply, MulMemClass.coe_mul, (H.re.1 a a.2 b b.2 a1.le b1.le).2.1, ord_mul P (residue_ne_zero_of_abs_eq_one H.re a.2 a1) (residue_ne_zero_of_abs_eq_one H.re b.2 b1)]
    ring
  · have a1 := a0_v1 H.valuationLiesOverPlace₂.1 u
    have := (mem_iff_ord _ _).1 ((mem_iff_le_one_and_residue_mem_of_ov H.valuationLiesOverPlace₂ a.2).1 (valuation_eq_one_iff_mem_and_not_lt_one.1 u).1).2
    have := mt (fun o => (valuation_lt_one_iff_residue_lt_one_of_ov H.re H.valuationLiesOverPlace₂ a.2 a1).2 ((val_lt_one_iff _ _).2 (.inr o))) (valuation_eq_one_iff_mem_and_not_lt_one.1 u).2
    rw [mapDomain_apply_eq_zero_of_fiber_eq_zero fun U o => let ⟨_, e, z⟩ := (h U).1 o; H.o0 z e m u]
    omega
  · obtain ⟨U, e⟩ := res V z.1
    have := mapDomain_apply_eq_zero_of_fiber_eq_zero (σ := σ) (P := P) (A := dv (Qb p) (s - algebraMap _ L c) - single U 1) fun U' o => by
      obtain ⟨V', e', z'⟩ := (h U').1 o
      rw [Finsupp.sub_apply, principalDivisor_apply₂]
      by_cases n : U' = U
      · rw [n, single_eq_same, ord_unif U (H.u1 z e q), sub_self]
      · rw [single_eq_of_ne n, H.o2 z' e' fun q' => n (H.same z' e' z e q' q), sub_self]
    rw [mapDomain_sub, mapDomain_single, (h U).2 ⟨V, e, z⟩, Finsupp.sub_apply, single_eq_same] at this
    rwa [show r (s - algebraMap _ L c : L) = r s from (H.sc z q).2, ord_unif P H.un]
end rdD
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
