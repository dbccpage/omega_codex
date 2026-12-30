import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part38

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.W Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt mem_level_iff_pow_dvd isOpen_level_of_continuous)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {F : Type} [Field F] [Algebra (Qb p) F] {v w : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L M : IntermediateField (Qb p) F} {W W' : ResidueDisc₂ F} {s a : F} {ρ : ℝ}
variable (p W s) in
def crC (ρ : ℝ) (w : AbsoluteValue F ℝ) : Prop := IsNonarchimedean w ∧ (∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖ ∧ w (s - algebraMap _ _ c) = max ρ ‖c‖) ∧ ∀ a ∈ W.A, w a ≤ 1
variable (p W s) in
def crR (R : AbsoluteValue F ℝ → Prop) : Prop := ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ (ϖ : Qb p) w, ‖ϖ‖ = ρ → crC p W s ρ w → R w
open PowerSeries in
theorem exists_valuation_sub_lt_one_of_circle (o : p ≠ 2) (al' : ∀ y : F, Transcendental (Qb p) y → Algebra.IsAlgebraic (Qb p)⟮y⟯ F) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (sm : IsSmoothWithCoordinate v D L s) (dk : IsDiscParameter₂ v D L W s) {ϖ : Qb p} (ϖ0 : ϖ ≠ 0) (ϖ1 : ‖ϖ‖ < 1) :
    (∃ w, crC p W s ‖ϖ‖ w) ∧ ∀ w X D', crC p W s ‖ϖ‖ w → ϖ • X = s → D' = (D X)⁻¹ • D → IsSmoothWithCoordinate w D' L X ∧ (∀ w', crC p W s ‖ϖ‖ w' → ∀ a ∈ L, w' a = w a) ∧
      ∃ W', IsDiscParameter₂ w D' L W' (X - 1) ∧ ∀ V, CurveTowers.T.L.PlaceLiesInLocalDisc p W' V ↔ CurveTowers.T.L.PlaceLiesInLocalDisc p W V ∧ ∃ c : Qb p, ‖c - 1‖ < 1 ∧ V.valuation (X - algebraMap _ _ c) < 1 := by
  have d0 := sm.2.2.2.1
  have DL : ∀ a ∈ L, D a ∈ L := fun a h => (sm.2.2.2.2 a h).1
  have tr : ∀ y, D y ≠ 0 → Transcendental (Qb p) y := fun y h => CurveTowers.T.B.b1_tr h
  have al : ∀ y, D y ≠ 0 → Algebra.IsAlgebraic (Qb p)⟮y⟯ F := fun y h => al' y (tr y h)
  have em := (B.h0_of p F v D _ o na vc s (al s d0) d0).1 W dk
  have hc := em.2.1
  have aL := em.1
  have fr := em.2.2.1
  obtain ⟨hs, φ, hX, hC, bd, fd, der, dv⟩ := exists_disc_powerSeries_expansion hc dk
  have tr1 := c1_tr hs hX hC dv
  have Dx : ∀ x : F, ϖ • x = s → D x ≠ 0 := fun x e o => d0 (by rw [← e, D.map_smul, o, smul_zero])
  have G : ∀ w : AbsoluteValue F ℝ, crC p W s ‖ϖ‖ w → ∀ x, ϖ • x = s → (∀ a : Qb p, ‖a‖ ≤ 1 → w (x - algebraMap _ _ a) = 1) ∧ ∀ a : W.A, IsGreatest (Set.range fun n => ‖coeff n (φ a)‖ * ‖ϖ‖ ^ n) (w a) :=
    fun w ck x e => by
      have hx := abv_circleCoordinate_sub_const_eq_one (fun c => (ck.2.1 c).1) ϖ0 e fun c => (ck.2.1 c).2
      exact ⟨hx, isGreatest_norm_coeff_mul_pow ck.1 (fun c => (ck.2.1 c).1) hx (tr x (Dx x e)) ϖ1 e ck.2.2 tr1⟩
  refine ⟨?_, fun w x D' ck e hD => ?_⟩
  · have e : ϖ • (ϖ⁻¹ • s) = s := by rw [smul_smul, mul_inv_cancel₀ ϖ0, one_smul]
    obtain ⟨R, g, RA⟩ := c1_ring W.A φ hc hC hs hX bd ϖ0 ϖ1.le e
    obtain ⟨w, naw, vcw, wR⟩ := c1_abs (tr _ (Dx _ e)) (al _ (Dx _ e)) g
    have hx : ∀ a : Qb p, ‖a‖ ≤ 1 → w (ϖ⁻¹ • s - algebraMap _ _ a) = 1 := fun a h => by
      have k := g.2 a h
      refine le_antisymm ((wR _).2 ((R.valuation_le_one_iff _).1 k.le)) ?_
      have := (wR (ϖ⁻¹ • s - algebraMap _ _ a)⁻¹).2 ((R.valuation_le_one_iff _).1 (by rw [map_inv₀, k, inv_one]))
      rwa [map_inv₀, inv_le_one₀ (w.pos (ne_zero_of_valuation_eq_one₂ k))] at this
    exact ⟨w, naw, fun c => ⟨vcw c, c1_lin naw vcw ϖ0 e hx c⟩, fun a h => (wR a).2 (RA a h)⟩
  obtain ⟨hx, gn⟩ := G w ck x e
  obtain ⟨naw, cw, le1⟩ := id ck
  have vcw := fun c => (cw c).1
  have xL : x ∈ L := by
    rw [show x = ϖ⁻¹ • s by rw [← e, smul_smul, inv_mul_cancel₀ ϖ0, one_smul]]
    exact IntermediateField.smul_mem _ (aL s hs)
  have dr := normalized_derivation_abv_le naw vcw e d0 DL xL fr der gn hD
  have wx : w x = 1 := by simpa using hx 0 (by simp)
  obtain ⟨pt, un, -⟩ := id dk
  have vs : v s = 1 := by
    obtain ⟨m, φe, f1, f2⟩ := em.2.2.2
    exact le_antisymm (pt.1 _ (W.W.mem_of_valuation_le_one _ un.2.1.le)) (by simpa [f1] using (f2 ⟨s, m⟩).2.1.2 ⟨1, rfl⟩)
  have ev : W.W.valuation (s - algebraMap _ _ ϖ) = W.W.valuation s := Valuation.map_sub_eq_of_lt_left _ (valuation_lt_valuation_of_abv_lt_one pt (by rw [vc]; exact ϖ1) vs)
  have dkσ := CurveTowers.T.B.disc_reparametrization_holds p F v D _ o na vc s (al s d0) d0 W (s - algebraMap _ _ ϖ) (sub_mem hs (hc ϖ ϖ1.le)) dk
    ⟨sub_mem un.1 (IntermediateField.algebraMap_mem _ ϖ), ev ▸ un.2.1, fun a h l => ev ▸ un.2.2 a h l⟩
  obtain ⟨hs2, φ2, hX2, hC2, -, fd2, -, dv2⟩ := exists_disc_powerSeries_expansion hc dkσ
  have e2 : ϖ • (x - 1) = s - algebraMap _ _ ϖ := by rw [smul_sub, e, Algebra.algebraMap_eq_smul_one]
  have hx2 := abv_circleCoordinate_sub_const_eq_one vcw ϖ0 e2 fun c => by
    rw [show s - algebraMap _ F ϖ - algebraMap _ _ c = s - algebraMap _ _ (ϖ + c) by rw [map_add]; ring, (cw _).2, max_norm_norm_add_eq_max]
  have DX2 : D (x - 1) ≠ 0 := by rw [map_sub, D.map_one_eq_zero, sub_zero]; exact Dx x e
  have gn2 := isGreatest_norm_coeff_mul_pow naw vcw hx2 (tr _ DX2) ϖ1 e2 le1 (c1_tr hs2 hX2 hC2 dv2)
  obtain ⟨A', le, em'⟩ := c1_em vcw ϖ0 ϖ1.le e2 aL hc hC2 hs2 hX2 fr fd2 gn2
  obtain ⟨W', dkw, inc⟩ := (B.h0_of p F w D' _ o naw vcw (x - 1) (al _ DX2) (by rw [map_sub, D'.map_one_eq_zero, sub_zero, dr.1]; exact one_ne_zero)).2 A' em'
  have i : ∀ a ∈ W.A, a ∈ W'.A := fun a h => inc a (le h) (le1 a h)
  refine ⟨⟨residueNotPthPower_of_derivation naw vcw xL wx dr, exists_discrete_subfield_with_pBasis naw vcw ϖ0 ϖ1 e aL hc hC hs hX fr bd fd gn tr1, exists_abv_sub_const_lt_one_of_near_pows naw vcw (fun c h => i _ (hc c h)) dkw, by rw [dr.1]; exact one_ne_zero,
    fun a h => ⟨(dr.2 a h).1, by rw [dr.1, map_one, mul_one]; exact (dr.2 a h).2⟩⟩, fun w' ck' a h => ?_, W', dkw, c1_sz ϖ0 ϖ1 e hc vcw le1 hx dk dkw i⟩
  have eq : ∀ a : W.A, w' a.1 = w a.1 := fun a => ((G w' ck' x e).2 a).unique (gn a)
  obtain ⟨b, bA, b0, eA⟩ := fr a h
  have := eq ⟨_, eA⟩
  rw [show ((⟨a * b, eA⟩ : W.A) : F) = a * b from rfl, map_mul, map_mul, eq ⟨b, bA⟩] at this
  exact mul_right_cancel₀ (w.pos b0).ne' this
theorem orderComparison_ck (h : crC p W s ρ w) (σ : RingAut F) {g : padicAbsGaloisGroup p} (e : ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) (a : σ s = s) (b : σ '' W.A = W.A) : crC p W s ρ (w.comp σ.toRingHom.injective) :=
  ⟨fun x y => (congrArg w (map_add σ x y)).trans_le (h.1 _ _), fun c => ⟨(congrArg w (e c)).trans ((h.2.1 _).1.trans (isom_bar g c)), show w (σ _) = _ by rw [map_sub, a, e, (h.2.1 _).2, isom_bar]⟩, fun x m => h.2.2 _ (b.le ⟨x, m, rfl⟩)⟩
theorem dk_smul₂ (h : IsDiscParameter₂ v D L W s) (c : F) : IsDiscParameter₂ v (c • D) L W s := by
  obtain ⟨h1, h2, h3, h4, h5, m, φ, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, m, φ, h6, fun a => let ⟨k1, k2, k3, b, k4, k5⟩ := h7 a; ⟨k1, k2, k3, b, by rw [Derivation.smul_apply, Derivation.smul_apply, ← k4, smul_eq_mul, smul_eq_mul, mul_left_comm], k5⟩, h8⟩
theorem valuation_eq_one_of_larger_disc (h : IsDiscParameter₂ v D L W s) (h' : IsDiscParameter₂ v D M W' s) (le : W.A ≤ W'.A) (m : a ∈ L) (u : W'.valuation a = 1) : W.valuation a = 1 := by
  have s0 : s ≠ 0 := by simpa using (CurveTowers.T.B.disc_parameter_eq_one_and_ne_algebraMap h).2 0
  have k : ∀ a ∈ L, W.valuation a < 1 → W'.valuation a < 1 := fun a aL t => by
    obtain ⟨b, b1, b2⟩ := (h.2.2.2.2.1 (a / s) (div_mem aL h.2.1.1)).2 ((W.W.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (h.2.1.2.2 a aL t) zero_le))
    rw [show a = s * (a / s - b + b) by field_simp; ring, map_mul]
    exact mul_lt_one_of_lt_of_le h'.2.1.2.1 ((W'.W.valuation_le_one_iff _).2 (add_mem (h'.1.2.1 _ b2) (h'.2.2.2.1 _ (le b1))))
  exact le_antisymm (not_lt.1 fun o => (k _ (inv_mem m) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ o)).ne (by rw [map_inv₀, u, inv_one])) (not_lt.1 fun o => (k a m o).ne u)
theorem circle_inertia_fixes_disc_field (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (h : IsDiscParameter₂ v D L W s) (k : crC p W s ρ w) (r0 : 0 ≤ ρ) (r1 : ρ < 1) (σ : RingAut F) (e : ∀ c : Qb p, σ (algebraMap _ _ c) = algebraMap _ _ c) (f : σ s = s)
    (i : ∀ a, w a ≤ 1 → w (σ a - a) < 1) (m : a ∈ L) : σ a = a := by
  have ws : w s = ρ := by simpa [r0] using (k.2.1 0).2
  have t (n : ℕ) : ∀ a ∈ W.A, w (σ a - a) ≤ ρ ^ n := n.rec (fun a m => (i a (k.2.2 a m)).le) fun n q a m => by
    obtain ⟨b, a, m', rfl⟩ := CurveTowers.T.L.exists_eq_algebraMap_add_mul_of_mem ⟨h, vc⟩ a m
    rw [map_add, map_mul, e, f, add_sub_add_left_eq_sub, ← mul_sub, map_mul, ws, pow_succ']
    exact mul_le_mul_of_nonneg_left (q a m') r0
  have u : ∀ a ∈ W.A, σ a = a := fun a m => sub_eq_zero.1 (w.eq_zero.1 ((ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1) fun n => t n a m).antisymm (w.nonneg _)))
  obtain ⟨b, b1, b0, b2⟩ := (h.2.2.2.2.1 a m).1
  exact mul_right_cancel₀ b0 (by rw [← u _ b2, map_mul, u b b1])
end
section
variable {X : Fr p} {ζ : ℕ → Qb p} {w : AbsoluteValue X.T.KK ℝ} {D : Derivation (Qb p) X.T.KK X.T.KK} {O O' : Subgroup X.P} {e f : O →* Multiplicative ℤ_[p]} {e' : O' →* Multiplicative ℤ_[p]} {ξ ξ' c y : X.T.KK} {r : ℝ}
theorem leafData_smul_iff (c0 : c ≠ 0) : IsLeadApproximation X.T w (c • D) ζ e (c * ξ) (w c * r) ↔ IsLeadApproximation X.T w D ζ e ξ r := by
  refine and_congr_right fun _ => eventually_congr (.of_forall fun m => forall₂_congr fun y _ => ?_)
  rw [show p ^ m * (c • D) y / y - c * ξ = c * (p ^ m * D y / y - ξ) by rw [Derivation.smul_apply, smul_eq_mul]; ring, map_mul, mul_lt_mul_iff_right₀ (w.pos c0)]
variable (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (o : IsOpen (O : Set X.P))
include z o
theorem ld_of_restrict_character (sm : H.InertiaFieldSmooth) (g : H.LiesOverDiscBoundary p w y) (o' : IsOpen (O' : Set X.P)) (c0 : c ≠ 0) (k : ∀ a : O', ∃ m, e ⟨a, m⟩ = e' a) (h : IsLeadApproximation X.T w (c • X.D) ζ e ξ r) : IsLeadApproximation X.T w (c • X.D) ζ e' ξ r := by
  rw [← mul_inv_cancel_left₀ c0 ξ, ← mul_inv_cancel_left₀ (w.pos c0).ne' r, leafData_smul_iff c0] at h ⊢
  exact M.leafData_restrict_open_subgroup z o sm g o' k h
theorem orderComparison_ad (na : IsNonarchimedean w) (h : IsLeadApproximation X.T w D ζ e ξ r) (k : IsLeadApproximation X.T w D ζ f ξ' r) : IsLeadApproximation X.T w D ζ (e * f) (ξ + ξ') r := ⟨h.1.mul k.1, (h.2.and k.2).mono fun m a y b => by
  obtain ⟨x, q⟩ := H.exists_kummer_root_of_isPrimitiveRoot (O := ⟨O, o⟩) z k.1 m
  have x0 := q.1
  obtain ⟨y, rfl⟩ : ∃ u, y = u * x := ⟨_, (div_mul_cancel₀ y x0).symm⟩
  have y0 := left_ne_zero_of_mul b.1
  convert et_alt na (a.1 y ⟨y0, fun d => mul_right_cancel₀ ((map_ne_zero (X.T.af d)).2 x0) (by rw [← map_mul, b.2, q.2, smul_mul_smul_comm, ← xa_appr (z m).1.pow_eq_one]; rfl)⟩) (a.2 x q) using 2
  rw [Derivation.leibniz]; simp only [smul_eq_mul]; field_simp; ring⟩
end
variable {P : Type} [Group P] [TopologicalSpace P] {H V I : Subgroup P}
theorem exists_level_on_all_levels (τ : P →* Multiplicative ℤ_[p]) (le : H ≤ V) : ∃ i, ∀ I : Subgroup P, SetSubgroupPairCondition (I : Set P) (H ⊓ LevelSubgroupAt τ i) V → ∀ j, SetSubgroupPairCondition (I : Set P) (H ⊓ LevelSubgroupAt τ j) V := by
  classical
  have z : H ≤ LevelSubgroupAt τ 0 := fun d _ => mem_level_iff_pow_dvd.2 (by simp)
  by_cases h : ∃ i, ¬ H ≤ LevelSubgroupAt τ (i + 1)
  swap
  · exact ⟨0, fun I o j => M.mk_on o le_rfl (le_inf inf_le_left (inf_le_left.trans (j.casesOn z fun j => not_not.1 fun n => h ⟨j, n⟩))) (inf_le_left.trans le)⟩
  have h0 : H ≤ LevelSubgroupAt τ (Nat.find h) := by
    rcases k : Nat.find h with - | i
    exacts [z, not_not.1 (Nat.find_min h (k ▸ i.lt_succ_self))]
  obtain ⟨x, x1, x2⟩ := SetLike.not_le_iff_exists.1 (Nat.find_spec h)
  generalize Nat.find h = i at h0 x2
  refine ⟨i + 1, fun I o j => ⟨inf_le_left.trans le, fun u m => ?_⟩⟩
  obtain ⟨d, d1, d2⟩ := o.2 x (le x1)
  have d3 : d ∈ H := inv_mem_iff.1 ((mul_mem_cancel_left x1).1 d2.1)
  obtain ⟨a, ha⟩ := mem_level_iff_pow_dvd.1 (h0 d3)
  obtain ⟨a', a1⟩ : ∃ a', a * a' = 1 := isUnit_iff_exists_inv.1 (by_contra fun n => x2 ((mul_mem_cancel_right (inv_mem (mem_level_iff_pow_dvd.2 (by
    rw [ha, pow_succ]; exact mul_dvd_mul_left _ ((PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 n)))))).1 d2.2))
  obtain ⟨g, g1, g2⟩ := o.2 u m
  obtain ⟨b, hb⟩ := mem_level_iff_pow_dvd.1 (h0 g2.1)
  obtain ⟨y, hy⟩ := g2_as (b * a') j
  refine ⟨d ^ (b * a').appr j * g, I.mul_mem (I.pow_mem d1 _) g1, ?_⟩
  rw [mul_inv_rev, ← mul_assoc]
  refine ⟨H.mul_mem g2.1 (H.inv_mem (H.pow_mem d3 _)), mem_level_iff_pow_dvd.2 ⟨p ^ i * a * y, ?_⟩⟩
  rw [map_mul, map_inv, map_pow, toAdd_mul, toAdd_inv, toAdd_pow, ha, hb, nsmul_eq_mul]
  linear_combination p ^ i * a * hy - p ^ i * b * a1
omit hp [TopologicalSpace P] in
theorem index_eq_index_mul_relIndex_of_on (o : SetSubgroupPairCondition (I : Set P) H V) (le : I ≤ V) : H.index = V.index * H.relIndex I := by
  rw [← Subgroup.relIndex_mul_index o.1, mul_comm]
  refine congrArg _ (Nat.card_eq_of_bijective (Subgroup.quotientSubgroupOfEmbeddingOfLE H le) ⟨Function.Embedding.injective _, fun q => QuotientGroup.induction_on q fun u => ?_⟩).symm
  obtain ⟨d, d1, d2⟩ := o.2 _ (V.inv_mem u.2)
  exact ⟨QuotientGroup.mk ⟨d⁻¹, I.inv_mem d1⟩, ((QuotientGroup.eq (s := H.subgroupOf V) (b := ⟨d⁻¹, le (I.inv_mem d1)⟩)).2 d2).symm⟩
theorem exists_continuousOn_additive_extension (e : H →* Multiplicative ℤ_[p]) (c : Continuous e) : ∃ E : P → ℤ_[p], (∀ d, (e d).toAdd = E d) ∧ ContinuousOn E H ∧ ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b :=
  have E (y : H) : (e y).toAdd = Function.extend Subtype.val (toAdd ∘ e) 0 y.1 := (Subtype.val_injective.extend_apply (toAdd ∘ e) 0 y).symm
  ⟨_, E, continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp c).congr E), fun x m y n => (E (⟨x, m⟩ * ⟨y, n⟩)).symm.trans ((map_mul e _ _).trans (congrArg₂ (· + ·) (E ⟨x, m⟩) (E ⟨y, n⟩)))⟩
theorem exists_continuous_monoidHom_of_additive {E : P → ℤ_[p]} (c : ContinuousOn E H) (h : ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b) : ∃ e : H →* Multiplicative ℤ_[p], Continuous e ∧ ∀ d, (e d).toAdd = E d :=
  ⟨.mk' (fun d => ofAdd (E d)) fun a b => h _ a.2 _ b.2, continuous_ofAdd.comp (continuousOn_iff_continuous_domRestrict.1 c), fun _ => rfl⟩
theorem nc_of_other_generator {τ : H →* Multiplicative ℤ_[p]} {t t' e} (h : T1.H.IsNormCompatibleClasses τ t e) (u : τ t' = ofAdd 1) : T1.H.IsNormCompatibleClasses τ t' e := ⟨u, fun k => ⟨(h.2 k).1, (h.2 k).2.1, fun d m => ((h.2 k).2.2 d m).trans (Finset.sum_congr rfl fun i _ => by
  generalize i * p ^ k = n
  have a : (t ^ n)⁻¹ * t' ^ n ∈ LevelSubgroupAt τ (k + 1) := mem_level_iff_pow_dvd.2 (by simp [u, h.1])
  have b (g) : g⁻¹ * d * g ∈ LevelSubgroupAt τ (k + 1) := mem_level_iff_pow_dvd.2 (by simpa using mem_level_iff_pow_dvd.1 m)
  have := (h.2 _).2.1 _ a _ (b (t' ^ n))
  rw [show _ * _ = (t ^ n)⁻¹ * d * t ^ n * ((t ^ n)⁻¹ * t' ^ n) by group, (h.2 _).2.1 _ (b _) _ a, add_comm] at this
  exact add_left_cancel this)⟩⟩
theorem character_eq_one_of_mem_kn [IsTopologicalGroup P] [CompactSpace P] (o : IsOpen (H : Set P)) (e : H →* Multiplicative ℤ_[p]) (c : Continuous e) (d : H) (h : d.1 ∈ ProPQuotientKernel p H) : e d = 1 := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen o).isCompact
  obtain ⟨d, m, rfl⟩ : ∃ x ∈ _, x = d := h.imp fun _ u => ⟨u.1, Subtype.ext u.2⟩
  exact toAdd.injective (padicInt_eq_zero_of_forall_pow_dvd₆ fun j => mem_level_iff_pow_dvd.1 (Subgroup.mem_sInf.1 m _ ⟨isOpen_level_of_continuous c, inferInstance, (isOpenNormalOfPrimePowerIndex_subgroupOf (p := p) (U := ⊤) (isOpen_level_of_continuous (k := j) c) fun u _ => ⟨j, mem_level_iff_pow_dvd.2 (by simp)⟩).2.2.imp fun _ => (Subgroup.relIndex_top_right _).symm.trans⟩))
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
