import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck.L0 (Qb)

theorem a3_eq {R F : Type} [CommRing R] [Field F] [Algebra R F] {a b : F} (h : IsIntegral R a) (e : b = a) : IsIntegral R b := e ▸ h
theorem a3_prim {M : Type} [CommMonoid M] {n : ℕ} [Fact n.Prime] {a : M} (h : a ^ n = 1) (o : a ≠ 1) : IsPrimitiveRoot a n := orderOf_eq_prime h o ▸ IsPrimitiveRoot.orderOf a
theorem a3_away {k F : Type} [Field k] [Field F] [Algebra k F] {t a : F} (t0 : t ≠ 0) (h : IsIntegral (Algebra.adjoin k {t⁻¹}) a) : ∃ n : ℕ, IsIntegral (Algebra.adjoin k {t}) (t ^ n * a) := by
  let s : Algebra.adjoin k {t} := ⟨t, Algebra.self_mem_adjoin_singleton k t⟩
  let f : Localization.Away s →+* F := IsLocalization.Away.lift s (g := algebraMap _ F) (IsUnit.mk0 t t0)
  have hf : ∀ r : Algebra.adjoin k {t}, f (algebraMap _ _ r) = r.1 := IsLocalization.Away.lift_eq s _
  let _ := f.toAlgebra
  have : IsScalarTower (Algebra.adjoin k {t}) (Localization.Away s) F := .of_algebraMap_eq fun r => (hf r).symm
  have i : IsIntegral (Localization.Away s) a := a3_int (fun ⟨r, m⟩ => by
    suffices r ∈ f.range by obtain ⟨u, rfl⟩ := this; exact isIntegral_algebraMap
    induction m using Algebra.adjoin_induction with
    | mem x m => exact ⟨IsLocalization.Away.invSelf s, m ▸ eq_inv_of_mul_eq_one_right (by have := congrArg f (IsLocalization.Away.mul_invSelf s); rwa [map_mul, map_one, hf] at this)⟩
    | algebraMap c => exact ⟨_, hf (algebraMap k _ c)⟩
    | add _ _ _ _ i j => exact add_mem i j
    | mul _ _ _ _ i j => exact mul_mem i j) h
  obtain ⟨⟨_, n, rfl⟩, m⟩ := i.exists_multiple_integral_of_isLocalization (Submonoid.powers s) a
  exact ⟨n, m⟩

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
  {L : IntermediateField (Qb p) F} {W : ValuationSubring F} {x t a : F}

theorem a3_lt (h : IsSpecialFibrePoint₂ p v W) (o : v a < 1) : W.valuation a < 1 := W.mem_nonunits_iff.1 (W.mem_nonunits_iff_or.2 (or_iff_not_imp_left.2 fun a0 m =>
  (h.1 _ m).not_gt (by rwa [map_inv₀, one_lt_inv₀ (v.pos a0)])))
theorem valuation_eq_one_of_mem_of_inv_mem₈ (m : a ∈ W) (m' : a⁻¹ ∈ W) (a0 : a ≠ 0) : W.valuation a = 1 := le_antisymm ((W.valuation_le_one_iff a).2 m) (not_lt.1 fun o =>
  (W.mem_nonunits_iff_or.1 (W.mem_nonunits_iff.2 o)).elim a0 (· m'))
theorem isIntegral_adjoin_of_mem_modelChart (h : a ∈ ModelChart L t) : IsIntegral (Algebra.adjoin (Qb p) {t}) a := a3_int (fun ⟨r, m⟩ => isIntegral_algebraMap (R := Algebra.adjoin (Qb p) {t}) (x := ⟨r, (Subring.closure_le (t := (Algebra.adjoin (Qb p) {t}).toSubring)).2
  (Set.insert_subset (Algebra.self_mem_adjoin_singleton _ t) (by rintro _ ⟨c, -, rfl⟩; exact Subalgebra.algebraMap_mem _ c)) m⟩)) h.2
theorem mem_point_of_mem_chart (hW : IsSpecialFibrePoint₂ p v W) (m : t ∈ W) (h : a ∈ ModelChart L t) : a ∈ W := by
  obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (a3_int (R := W) (fun ⟨r, o⟩ => isIntegral_algebraMap (x := (⟨r, (Subring.closure_le (t := W.toSubring)).2
    (Set.insert_subset m (by rintro _ ⟨c, u, rfl⟩; exact hW.2.2.1 c u)) o⟩ : W))) h.2)
  exact r.2
theorem a3_den (hW : IsSpecialFibrePoint₂ p v W) (m : t ∈ W) (t0 : t ≠ 0) (tL : t ∈ L) (ht : t = x ∨ t = x⁻¹) (h : a ∈ ModelLocalRing L x W) :
    a ∈ W ∧ a ∈ L ∧ ∃ b ∈ L, W.valuation b = 1 ∧ IsIntegral (Algebra.adjoin (Qb p) {t}) b ∧ IsIntegral (Algebra.adjoin (Qb p) {t}) (a * b) := by
  obtain ⟨u, mu, hu, b, hb, b1, hab⟩ := h
  have b0 : b ≠ 0 := fun z => by simp [z] at b1
  refine ⟨?_, by simpa [b0] using div_mem hab.1 hb.1, ?_⟩
  · have := (W.valuation_le_one_iff _).2 (mem_point_of_mem_chart hW mu hab)
    rwa [map_mul, b1, mul_one, W.valuation_le_one_iff] at this
  obtain rfl | rfl : u = t ∨ u = t⁻¹ := by rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;> simp
  · exact ⟨b, hb.1, b1, isIntegral_adjoin_of_mem_modelChart hb, isIntegral_adjoin_of_mem_modelChart hab⟩
  obtain ⟨n, i⟩ := a3_away t0 (isIntegral_adjoin_of_mem_modelChart hb)
  obtain ⟨n', i'⟩ := a3_away t0 (isIntegral_adjoin_of_mem_modelChart hab)
  have it : IsIntegral (Algebra.adjoin (Qb p) {t}) t := isIntegral_algebraMap (R := Algebra.adjoin (Qb p) {t}) (x := ⟨t, Algebra.self_mem_adjoin_singleton _ t⟩)
  refine ⟨t ^ n' * (t ^ n * b), mul_mem (pow_mem tL _) (mul_mem (pow_mem tL _) hb.1), by simp [b1, valuation_eq_one_of_mem_of_inv_mem₈ m mu t0], (it.pow _).mul i, ?_⟩
  refine a3_eq ((it.pow n).mul i') ?_
  ring
include na
theorem a3_pt (B : Subring F) (hB : ∀ b ∈ B, v b ≤ 1) (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → algebraMap _ F c ∈ B) (I : Ideal B) (h1 : ∀ e ∈ I, 1 ≤ v (1 - e.1)) (h2 : ∃ e ∈ I, v e.1 = 1) :
    ∃ W, IsSpecialFibrePoint₂ p v W ∧ (∀ b ∈ B, b ∈ W) ∧ ∀ e ∈ I, W.valuation e.1 < 1 := by
  have mu : ∀ a b a' b', v b ≤ 1 → v b' ≤ 1 → v (a - b) < 1 → v (a' - b') < 1 → v (a * a' - b * b') < 1 := fun a b a' b' i j k l => by
    rw [show a * a' - b * b' = (a - b) * a' + (a' - b') * b by ring]
    refine abv_add_lt_of_lt_of_lt na ?_ ?_ <;> rw [map_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) k (by simpa using abv_add_le_of_le_of_le na l.le j)
    · exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) l i
  have ad : ∀ a b a' b', v (a - b) < 1 → v (a' - b') < 1 → v (a + a' - (b + b')) < 1 := fun a b a' b' k l => by
    rw [add_sub_add_comm]; exact abv_add_lt_of_lt_of_lt na k l
  let R : Subring F :=
    { carrier := {a | ∃ b ∈ B, v (a - b) < 1}
      mul_mem' := fun ⟨b, m, o⟩ ⟨b', m', o'⟩ => ⟨_, mul_mem m m', mu _ _ _ _ (hB _ m) (hB _ m') o o'⟩
      one_mem' := ⟨1, one_mem _, by simp⟩
      add_mem' := fun ⟨b, m, o⟩ ⟨b', m', o'⟩ => ⟨_, add_mem m m', ad _ _ _ _ o o'⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      neg_mem' := fun ⟨b, m, o⟩ => ⟨_, neg_mem m, by rwa [neg_sub_neg, v.map_sub]⟩ }
  let J : Ideal R :=
    { carrier := {a | ∃ e ∈ I, v (a.1 - e.1) < 1}
      add_mem' := fun ⟨b, m, o⟩ ⟨b', m', o'⟩ => ⟨_, add_mem m m', ad _ _ _ _ o o'⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      smul_mem' := fun ⟨_, b, m, o⟩ _ ⟨e, m', o'⟩ => ⟨_, I.mul_mem_left ⟨b, m⟩ m', mu _ _ _ _ (hB _ m) (hB _ e.2) o o'⟩ }
  obtain ⟨W, le, nu⟩ := J.image_subset_nonunits_valuationSubring ((Ideal.ne_top_iff_one J).2 fun ⟨e, m, o⟩ => (h1 e m).not_gt o)
  have BR : ∀ b ∈ B, b ∈ R := fun b m => ⟨b, m, by simp⟩
  have sm : ∀ a, v a < 1 → a ∈ W.nonunits := fun a o => nu ⟨⟨a, 0, zero_mem _, by simpa using o⟩, ⟨0, zero_mem _, by simpa using o⟩, rfl⟩
  have hI : ∀ e ∈ I, e.1 ∈ W.nonunits := fun e m => nu ⟨⟨e, BR _ e.2⟩, ⟨e, m, by simp⟩, rfl⟩
  obtain ⟨e, m, e1⟩ := h2
  refine ⟨W, ⟨fun a o => not_lt.1 fun u => ?_, fun a o => W.nonunits_subset (sm a o), fun c o => le (BR _ (hc c o)), e.1⁻¹, by simp [e1], ?_⟩, fun b m => le (BR b m), hI⟩
  · exact (W.inv_mem_nonunits_iff.1 (sm a⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ u))).elim (fun z => by norm_num [z] at u) (· o)
  · exact (W.mem_nonunits_iff_or.1 (hI e m)).resolve_left fun z => by simp [z] at e1
include vc
theorem a3_nrm {ζ ω : Qb p} (z : IsPrimitiveRoot ζ p) (h : ω ^ p = 1) : ‖(ω - 1) / (ζ - 1)‖ ≤ 1 := by
  obtain ⟨i, -, rfl⟩ := z.eq_pow_of_pow_eq_one h
  have := abv_pow_sub_pow_le_abv_sub na (a := algebraMap _ F ζ) (b := 1) ((pow_eq_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 (by rw [← map_pow, ← map_pow, z.pow_eq_one, map_one, map_one])).le (by simp) i
  rw [norm_div, div_le_one (norm_sub_one_pos_and_lt_one z).1, ← vc, ← vc]
  simpa using this
variable {ζ : Qb p} (z : IsPrimitiveRoot ζ p) {y : F} {I : Type} {ρ : I → F →+* F} {ω : I → Qb p} (hL : ∀ i, ∀ a ∈ L, ρ i a = a) (hy : ∀ i, ρ i y = algebraMap _ F (ω i) * y) (hω : ∀ i, ω i ^ p = 1)
  (sp : ∀ a ∈ L⟮y⟯, (∀ i, v (ρ i a) ≤ 1) → ∃ b ∈ L, v (a - b) < 1) (gd : ∀ W, IsSpecialFibrePoint₂ p v W → ∀ a ∈ L, a ∈ W → ∃ b ∈ ModelLocalRing L x W, v (a - b) < 1)
  (a1 : ∀ W, IsSpecialFibrePoint₂ p v W → ∃ g ∈ L, ∃ G ∈ ModelLocalRing L x W, y ^ p = g ^ p * (1 + (ζ - 1) ^ p • G)) (y0 : y ≠ 0) (tL : t ∈ L) (ht : t = x ∨ t = x⁻¹) {i : I} (hi : ω i ≠ 1)
include z hL hy hω sp gd a1 y0 tL ht hi
theorem a3_loc (hW : IsSpecialFibrePoint₂ p v W) (m : t ∈ W) (t0 : t ≠ 0) : ∃ e ∈ L⟮y⟯, IsIntegral (Algebra.adjoin (Qb p) {t}) e ∧ (∀ j, v (ρ j e) ≤ 1) ∧ W.valuation e = 1 ∧ v (ρ i e) < 1 := by
  obtain ⟨g, gL, G, hG, e⟩ := a1 W hW
  obtain ⟨GW, -, b, bL, b1, ib, iG⟩ := a3_den hW m t0 tL ht hG
  have g0 : g ≠ 0 := fun u => y0 (pow_eq_zero_iff hp.out.ne_zero |>.1 (by simp [e, u, hp.out.ne_zero]))
  have l0 : algebraMap _ F ζ - 1 ≠ 0 := by simpa using (_root_.map_ne_zero (algebraMap _ F)).2 (norm_pos_iff.1 (norm_sub_one_pos_and_lt_one z).1)
  have ic : ∀ c : Qb p, IsIntegral (Algebra.adjoin (Qb p) {t}) (algebraMap _ F c) := fun c => isIntegral_algebraMap (x := algebraMap (Qb p) (Algebra.adjoin (Qb p) {t}) c)
  have mL : ∀ a ∈ L, a ∈ L⟮y⟯ := fun a o => L⟮y⟯.algebraMap_mem ⟨a, o⟩
  rw [Algebra.smul_def, map_pow, map_sub, map_one, mul_comm (g ^ p), ← div_eq_iff (pow_ne_zero p g0), ← div_pow] at e
  set u := (y / g - 1) / (algebraMap _ F ζ - 1) with hu
  have uL : u ∈ L⟮y⟯ := div_mem (sub_mem (div_mem (mem_adjoin_simple_self L y) (mL g gL)) (one_mem _)) (sub_mem (mL _ (L.algebraMap_mem ζ)) (one_mem _))
  have uW : u ∈ W := by
    have q := congrArg (eval (y / g)) (X_pow_sub_C_eq_prod (z.map_of_injective (algebraMap _ F).injective) hp.out.pos (one_pow p))
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, e, mul_one, add_sub_cancel_left] at q
    have q' : G = ∏ j ∈ Finset.range p, (u - algebraMap _ F ((ζ ^ j - 1) / (ζ - 1))) := by
      simp only [hu, map_div₀, map_sub, map_pow, map_one, ← sub_div, sub_sub_sub_cancel_right, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← q]
      rw [mul_div_cancel_left₀ _ (pow_ne_zero p l0)]
    rw [← W.valuation_le_one_iff] at GW ⊢
    refine not_lt.1 fun o => GW.not_gt ?_
    rw [q', map_prod, Finset.prod_congr rfl fun j _ => W.valuation.map_sub_eq_of_lt_left (((W.valuation_le_one_iff _).2 (hW.2.2.1 _ (a3_nrm na vc z
      (by rw [← pow_mul, mul_comm, pow_mul, z.pow_eq_one, one_pow])))).trans_lt o), Finset.prod_const, Finset.card_range]
    exact one_lt_pow₀ o hp.out.ne_zero
  have cj : ∀ j, v (ρ j u - algebraMap _ F ((ω j - 1) / (ζ - 1)) - u) < 1 := fun j => by
    have : ρ j u - algebraMap _ F ((ω j - 1) / (ζ - 1)) - u = algebraMap _ F (ω j - 1) * u := by
      simp only [hu, map_div₀, map_sub, map_one, hy, hL j g gL, hL j _ (L.algebraMap_mem ζ)]
      ring
    rw [this, map_mul, vc]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (AbsoluteGenusZero.norm_sub_one_lt_one_of_pow_prime₂ (by simp [hω])) (hW.1 u uW)
  have gj : ∀ j, v (algebraMap _ F ((ω j - 1) / (ζ - 1))) ≤ 1 := fun j => by rw [vc]; exact a3_nrm na vc z (hω j)
  have uj : ∀ j, v (ρ j u) ≤ 1 := fun j => by simpa only [sub_add_cancel] using abv_add_le_of_le_of_le na (abv_add_le_of_le_of_le na (cj j).le (hW.1 u uW)) (gj j)
  obtain ⟨β₀, m0, d0⟩ := sp u uL uj
  obtain ⟨β, hβ, d1⟩ := gd W hW β₀ m0 (by simpa using sub_mem uW (hW.2.1 _ d0))
  have d : v (u - β) < 1 := by simpa using abv_add_lt_of_lt_of_lt na d0 d1
  obtain ⟨βW, βL, b', bL', b1', ib', iβ⟩ := a3_den hW m t0 tL ht hβ
  set γ := algebraMap _ F ((ω i - 1) / (ζ - 1)) with hγ
  have γ1 : W.valuation γ = 1 := valuation_eq_one_of_mem_of_inv_mem₈ (hW.2.2.1 _ (a3_nrm na vc z (hω i))) (by
    rw [hγ, ← map_inv₀, inv_div]
    exact hW.2.2.1 _ (a3_nrm na vc (a3_prim (hω i) hi) z.pow_eq_one)) (by simpa [hγ, l0, sub_eq_zero] using hi)
  have vb : v (b * b') ≤ 1 := hW.1 _ ((W.valuation_le_one_iff _).1 (by simp [b1, b1']))
  have re : ∀ j, v (ρ j (b * b' * (u - β - γ))) ≤ v (ρ j u - β - γ) := fun j => by
    rw [map_mul, hL j _ (mul_mem bL bL'), map_sub, map_sub, hL j β βL, hL j γ (L.algebraMap_mem _), map_mul]
    exact mul_le_of_le_one_left (v.nonneg _) vb
  refine ⟨b * b' * (u - β - γ), mul_mem (mL _ (mul_mem bL bL')) (sub_mem (sub_mem uL (mL β βL)) (mL γ (L.algebraMap_mem _))), ?_,
    fun j => (re j).trans (abv_sub_le_of_le_of_le na (abv_sub_le_of_le_of_le na (uj j) (hW.1 β βW)) (gj i)), ?_, (re i).trans_lt ?_⟩
  · have iy : IsIntegral (Algebra.adjoin (Qb p) {t}) (b * (y / g)) := .of_pow hp.out.pos (by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hp.out.ne_zero
      refine a3_eq ((ib.pow p).add ((((ic ζ).sub isIntegral_one).pow p).mul ((ib.pow n).mul iG))) ?_
      have : b ^ p = b ^ n * b := by rw [← pow_succ, ← hn]
      rw [mul_pow, e, this]
      ring)
    refine a3_eq (((ib'.mul ((iy.sub ib).mul (ic (ζ - 1)⁻¹))).sub (ib.mul iβ)).sub ((ib.mul ib').mul (ic ((ω i - 1) / (ζ - 1))))) ?_
    rw [map_inv₀, map_sub, map_one, hu, ← hγ]
    ring
  · rw [map_mul, map_mul, b1, b1', W.valuation.map_sub_eq_of_lt_right (γ1 ▸ a3_lt hW d), γ1, one_mul, one_mul]
  · refine (congrArg v ?_).trans_lt (abv_add_lt_of_lt_of_lt na (cj i) d)
    ring
theorem a3_sep (t1 : v t = 1) (g : isGaussNormValuation (Qb p) v t) {o : I} (ho : ∀ a, ρ o a = a) : ∃ e ∈ L⟮y⟯, IsIntegral (Algebra.adjoin (Qb p) {t}) e ∧ (∀ j, v (ρ j e) ≤ 1) ∧ v (1 - e) < 1 ∧ v (ρ i e) < 1 := by
  have t0 : t ≠ 0 := fun u => by simp [u] at t1
  have st := Algebra.self_mem_adjoin_singleton (Qb p) t
  obtain ⟨W₀, h0, le, -⟩ := a3_pt (p := p) na (integralElementsSubring₂ na ⊓ (Algebra.adjoin (Qb p) {t}).toSubring) (fun _ m => m.1) (fun c u => ⟨(vc c).trans_le u, Subalgebra.algebraMap_mem _ c⟩) (Ideal.span {⟨t, t1.le, st⟩})
    (fun e m => by
      obtain ⟨⟨r, -, q⟩, rfl⟩ := Ideal.mem_span_singleton'.1 m
      obtain ⟨P, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval (Qb p) t).le q
      have := g (1 - P * X) 0
      simpa using this) ⟨_, Ideal.mem_span_singleton_self _, t1⟩
  let B : Subring F := L⟮y⟯.toSubring ⊓ (integralClosure (Algebra.adjoin (Qb p) {t}) F).toSubring ⊓ ⨅ j, (integralElementsSubring₂ na).comap (ρ j)
  have mB : ∀ a, a ∈ B ↔ (a ∈ L⟮y⟯ ∧ IsIntegral (Algebra.adjoin (Qb p) {t}) a) ∧ ∀ j, v (ρ j a) ≤ 1 := fun a => and_congr_right' Subring.mem_iInf
  have LB : ∀ a ∈ L, a ∈ Algebra.adjoin (Qb p) {t} → v a ≤ 1 → a ∈ B := fun a m m' u => (mB a).2 ⟨⟨L⟮y⟯.algebraMap_mem ⟨a, m⟩, isIntegral_algebraMap (x := (⟨a, m'⟩ : Algebra.adjoin (Qb p) {t}))⟩, fun j => by rwa [hL j a m]⟩
  let J : Ideal B :=
    { carrier := {e | v (ρ i e) < 1}
      add_mem' := fun u w => by simpa using abv_add_lt_of_lt_of_lt na u w
      zero_mem' := by simp
      smul_mem' := fun b e u => by simpa using mul_lt_one_of_nonneg_of_lt_one_right (((mB b).1 b.2).2 i) (v.nonneg _) u }
  by_contra! n
  obtain ⟨e, m, ie, b, e1, s⟩ := a3_loc na vc z hL hy hω sp gd a1 y0 tL ht hi h0 (le t ⟨t1.le, st⟩) t0
  obtain ⟨W, hW, le', nu⟩ := a3_pt (p := p) na B (fun a m => ho a ▸ ((mB a).1 m).2 o) (fun c u => LB _ (L.algebraMap_mem c) (Subalgebra.algebraMap_mem _ c) ((vc c).trans_le u)) J
    (fun e m => have q := (mB e).1 e.2; not_lt.1 fun u => (n e q.1.1 q.1.2 q.2 u).not_gt m)
    ⟨⟨e, (mB e).2 ⟨⟨m, ie⟩, b⟩⟩, s, le_antisymm (by simpa only [ho] using b o) (not_lt.1 fun u => (a3_lt h0 u).ne e1)⟩
  obtain ⟨e, m, ie, b, e1, s⟩ := a3_loc na vc z hL hy hω sp gd a1 y0 tL ht hi hW (le' t (LB t tL st t1.le)) t0
  exact (nu ⟨e, (mB e).2 ⟨⟨m, ie⟩, b⟩⟩ s).ne e1
end ProPGrothendieck.CurveTowers.G
