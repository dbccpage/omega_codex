import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LogarithmicDifferentialsDlog
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.TraceDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.IntegralForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable (k : Type*) [Field k] [CharZero k] (F : Type*) [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

variable {k F}

theorem dlog_phi_mul_denom (g : RatFunc k) :
    algebraMap (RatFunc k) F g * algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom) =
      algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num) := by
  rw [← map_mul]
  congr 1
  have hD : algebraMap k[X] (RatFunc k) g.denom ≠ 0 := by simpa using g.denom_ne_zero
  exact ((div_eq_iff hD).1 (RatFunc.num_div_denom g)).symm

theorem dlog_mem_iff_fin (V : Place k F) {p : k[X]} (hirr : Irreducible p) (hpV : LiesOver V p)
    (hV : ¬ LiesOverInfty V) (g : RatFunc k) :
    algebraMap (RatFunc k) F g ∈ V.1 ↔ ¬ p ∣ g.denom := by
  have hc := congrArg V.1.valuation (dlog_phi_mul_denom (F := F) g)
  rw [map_mul] at hc
  have hlt := places_lt_iff_dvd V hirr hpV hV
  constructor
  · intro hg hd
    have hn : ¬ p ∣ g.num := fun hn =>
      hirr.not_isUnit ((RatFunc.isCoprime_num_denom g).isUnit_of_dvd' hn hd)
    have hn1 : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.num)) = 1 :=
      le_antisymm (places_val_le_one V hV _) (not_lt.1 fun h => hn ((hlt _).1 h))
    have hd1 := (hlt g.denom).2 hd
    rw [hn1] at hc
    have h1 : V.1.valuation (algebraMap (RatFunc k) F g) ≤ 1 := (V.1.valuation_le_one_iff _).2 hg
    have := mul_le_of_le_one_left' (a := V.1.valuation
      (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom))) h1
    rw [hc] at this
    exact absurd (lt_of_le_of_lt this hd1) (lt_irrefl _)
  · intro hd
    have hd1 : V.1.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) g.denom)) = 1 :=
      le_antisymm (places_val_le_one V hV _) (not_lt.1 fun h => hd ((hlt _).1 h))
    rw [hd1, mul_one] at hc
    rw [← V.1.valuation_le_one_iff, hc]
    exact places_val_le_one V hV _

theorem dlog_mem_iff_infty (V : Place k F) (hV : LiesOverInfty V) (g : RatFunc k) :
    algebraMap (RatFunc k) F g ∈ V.1 ↔ g.num.natDegree ≤ g.denom.natDegree := by
  by_cases hg0 : g = 0
  · subst hg0; simp
  have hc := congrArg V.1.valuation (dlog_phi_mul_denom (F := F) g)
  rw [map_mul, places_val_infty V hV (RatFunc.num_ne_zero hg0),
    places_val_infty V hV g.denom_ne_zero] at hc
  have hX : 1 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := hV
  have hpos : 0 < V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ g.denom.natDegree :=
    zero_lt_iff.2 (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hX)))
  rw [← V.1.valuation_le_one_iff]
  constructor
  · intro h
    have := mul_le_of_le_one_left' (a := V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^
      g.denom.natDegree) h
    rw [hc] at this
    exact (pow_le_pow_iff_right₀ hX).1 this
  · intro h
    by_contra h'
    push Not at h'
    have := lt_mul_of_one_lt_left hpos h'
    rw [hc] at this
    exact absurd ((pow_le_pow_iff_right₀ hX).2 h) (not_le.2 this)

theorem dlog_ratDeriv_mem (V : Place k F) (a : RatFunc k)
    (ha : a ∈ V.1.comap (algebraMap (RatFunc k) F)) :
    ratDeriv a ∈ V.1.comap (algebraMap (RatFunc k) F) := by
  rw [ValuationSubring.mem_comap] at ha ⊢
  by_cases hV : LiesOverInfty V
  · rw [dlog_mem_iff_infty V hV] at ha ⊢
    have h1 : a.intDegree ≤ 0 := by unfold RatFunc.intDegree; omega
    have h2 := char_ratDeriv_intDegree h1
    unfold RatFunc.intDegree at h2
    omega
  · obtain ⟨p, _, hirr, hpV⟩ := places_exists_lt V hV
    rw [dlog_mem_iff_fin V hirr hpV hV] at ha ⊢
    exact char_ratDeriv_denom hirr.prime ha

theorem dlog_resF_eq_zero_of_mem (V : Place k F) {f : F} (hf : f ∈ V.1)
    (hf2 : algebraMap (RatFunc k) F RatFunc.X ^ 2 * f ∈ V.1) : placeResidue V f = 0 := by
  obtain ⟨e, he⟩ := exists_isCut_thm V f
  rw [resF_eq_baseRes_trace_of_isCut V he]
  exact reg_baseRes_trace_eq_zero V he hf hf2

theorem dlog_exists_mul_dx_mem (V : Place k F) :
    ∃ s : F, s ≠ 0 ∧ ∀ z : F, z ∈ V.1 → s * dx k F z ∈ V.1 := by
  have hex : ∃ D : Derivation k F F, ExtendsRatFuncDeriv D := (existsUniqueExtendsRatFuncDeriv_thm (k := k) (F := F)).exists
  obtain ⟨s₀, -, hs₀, hbd⟩ := char_der_bdd (A := V.1.comap (algebraMap (RatFunc k) F))
    (fun a ha => dlog_ratDeriv_mem V a ha) (extendsRatFuncDeriv_dx_of_exists hex)
  have hV : ∀ w : F, char_IntAt (V.1.comap (algebraMap (RatFunc k) F)) w → w ∈ V.1 :=
    fun w hw => hw V.1 fun a ha => ha
  refine ⟨algebraMap (RatFunc k) F s₀, (_root_.map_ne_zero _).2 hs₀, fun z hz => ?_⟩
  obtain ⟨y, hy⟩ := cutex_exists_not_mem_comap V
  set Y := algebraMap (RatFunc k) F y
  have hYW : ∀ W : Place k F,
      W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) →
        1 < W.1.valuation Y := by
    intro W hW
    apply approx_one_lt_of_not_mem
    intro hm
    have hm' : y ∈ W.1.comap (algebraMap (RatFunc k) F) := hm
    rw [hW] at hm'
    exact hy hm'
  obtain ⟨e, he⟩ := approx_finset V {z, Y}
  obtain ⟨hz₁, hz₂⟩ := he z (by simp)
  obtain ⟨hY₁, hY₂⟩ := he Y (by simp)
  have he1 : V.1.valuation (e - 1) < 1 := cutex_lt_one_of_mul_mem _ (hYW V rfl) hY₁
  have heV : V.1.valuation e = 1 := by
    have := Valuation.map_add_eq_of_lt_right V.1.valuation (x := e - 1) (y := 1)
      (by rw [map_one]; exact he1)
    rwa [sub_add_cancel, map_one] at this
  have heW : ∀ W : Place k F, W ≠ V →
      W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) → e ∈ W.1 :=
    fun W hW hc => (W.1.valuation_le_one_iff _).1
      (cutex_lt_one_of_mul_mem _ (hYW W hc) (hY₂ W hW hc)).le
  have heVm : e ∈ V.1 := (V.1.valuation_le_one_iff _).1 heV.le
  have hezV : e * z ∈ V.1 := by
    have : e * z = (e - 1) * z + z := by ring
    rw [this]; exact add_mem hz₁ hz
  have hIe := reg_intAt V heVm heW
  have hIez := reg_intAt V hezV hz₂
  have h1 := hV _ (hbd _ hIe)
  have h2 := hV _ (hbd _ hIez)
  rw [Algebra.smul_def] at h1 h2
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero] at heV; exact zero_ne_one heV
  have heinv : e⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_inv₀, heV, inv_one]
  have key : algebraMap (RatFunc k) F s₀ * dx k F z =
      e⁻¹ * (algebraMap (RatFunc k) F s₀ * dx k F (e * z) -
        z * (algebraMap (RatFunc k) F s₀ * dx k F e)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key]
  exact mul_mem heinv (sub_mem h2 (mul_mem hz h1))

theorem dlog_series (D : Derivation k F F) (m : F) (hm : 1 + m ≠ 0) (N : ℕ) :
    D m / (1 + m) =
      D (∑ j ∈ Finset.range N, algebraMap k F ((-1) ^ j / ((j : k) + 1)) * m ^ (j + 1)) +
        (-m) ^ N * D m / (1 + m) := by
  have hD : D (∑ j ∈ Finset.range N, algebraMap k F ((-1) ^ j / ((j : k) + 1)) * m ^ (j + 1)) =
      (∑ j ∈ Finset.range N, (-m) ^ j) * D m := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Algebra.smul_def, D.map_smul, Derivation.leibniz_pow, Algebra.smul_def,
      Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    have hj : ((j : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
    have hj' : algebraMap k F ((j : k) + 1) ≠ 0 := (_root_.map_ne_zero _).2 hj
    rw [map_add, map_one, map_natCast] at hj'
    rw [map_div₀, map_pow, map_neg, map_one, map_add, map_one, map_natCast, neg_pow m j]
    push_cast
    field_simp
  rw [hD]
  have hg : (∑ j ∈ Finset.range N, (-m) ^ j) = (1 - (-m) ^ N) / (1 + m) := by
    rw [eq_div_iff hm]
    have := geom_sum_mul (-m) N
    linear_combination -this
  rw [hg]
  ring

theorem resF_dlog_unit_eq_zero [IsAlgClosed k] (V : Place k F) {u : F} (hu : V.1.valuation u = 1) :
    placeResidue V (dx k F u / u) = 0 := by
  have huV : u ∈ V.1 := (V.1.valuation_le_one_iff _).1 hu.le
  obtain ⟨c, hc⟩ := exists_value_thm V huV
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, map_zero, sub_zero, hu] at hc; exact lt_irrefl _ hc
  have hcv : V.1.valuation (algebraMap k F c) = 1 := places_val_const V hc0
  have hcF : algebraMap k F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  set m := u / algebraMap k F c - 1 with hmdef
  have hum : u = algebraMap k F c * (1 + m) := by rw [hmdef]; field_simp; ring
  have hmv : V.1.valuation m < 1 := by
    have : m = (u - algebraMap k F c) / algebraMap k F c := by rw [hmdef]; field_simp
    rw [this, map_div₀, hcv, div_one]; exact hc
  have hmV : m ∈ V.1 := (V.1.valuation_le_one_iff _).1 hmv.le
  have h1m : V.1.valuation (1 + m) = 1 := by
    have := Valuation.map_add_eq_of_lt_right V.1.valuation (x := m) (y := 1)
      (by rw [map_one]; exact hmv)
    rwa [add_comm, map_one] at this
  have h1m0 : 1 + m ≠ 0 := fun h0 => by rw [h0, map_zero] at h1m; exact zero_ne_one h1m
  have hdu : dx k F u / u = dx k F m / (1 + m) := by
    rw [hum, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul,
      map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
  obtain ⟨s, hs0, hs⟩ := dlog_exists_mul_dx_mem V
  have hsm := hs m hmV
  have hx0 : algebraMap (RatFunc k) F RatFunc.X ≠ 0 := (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  have hx2 : V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by simpa using hx0)
  obtain ⟨N₁, hN₁⟩ := cutex_arch V m s hmv hs0
  obtain ⟨N₂, hN₂⟩ := cutex_arch V m ((algebraMap (RatFunc k) F RatFunc.X ^ 2)⁻¹ * s) hmv
    (mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hx0)) hs0)
  have hmN₁ : V.1.valuation m ^ (N₁ + N₂) ≤ V.1.valuation s :=
    le_trans (pow_le_pow_right_of_le_one' hmv.le (Nat.le_add_right N₁ N₂)) hN₁
  have hmN₂ : V.1.valuation m ^ (N₁ + N₂) ≤
      (V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2)⁻¹ * V.1.valuation s := by
    have := le_trans (pow_le_pow_right_of_le_one' hmv.le (Nat.le_add_left N₂ N₁)) hN₂
    rwa [map_mul, map_inv₀, map_pow] at this
  have hsd : V.1.valuation s * V.1.valuation (dx k F m) ≤ 1 := by
    rw [← map_mul]; exact (V.1.valuation_le_one_iff _).2 hsm
  rw [hdu, dlog_series (dx k F) m h1m0 (N₁ + N₂), resF_add_eq, resF_dx_eq_zero, zero_add]
  apply dlog_resF_eq_zero_of_mem
  · rw [← V.1.valuation_le_one_iff, map_div₀, h1m, div_one, map_mul, map_pow, Valuation.map_neg]
    exact le_trans (mul_le_mul' hmN₁ le_rfl) hsd
  · rw [← V.1.valuation_le_one_iff, map_mul, map_div₀, h1m, div_one, map_mul]
    simp only [map_pow, Valuation.map_neg]
    calc V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2 *
          (V.1.valuation m ^ (N₁ + N₂) * V.1.valuation (dx k F m))
        ≤ V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2 *
          ((V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2)⁻¹ * V.1.valuation s *
            V.1.valuation (dx k F m)) := mul_le_mul' le_rfl (mul_le_mul' hmN₂ le_rfl)
      _ = V.1.valuation s * V.1.valuation (dx k F m) := by
          rw [mul_assoc, mul_inv_cancel_left₀ hx2]
      _ ≤ 1 := hsd

theorem dlog_expand [IsAlgClosed k] (V : Place k F) {t : F} (ht : IsUnif V t) :
    ∀ (N : ℕ) (h : F), h ∈ V.1 → ∃ G w : F, w ∈ V.1 ∧
      h * dx k F t = dx k F G + t ^ N * w * dx k F t := by
  intro N
  induction N with
  | zero => intro h hh; exact ⟨0, h, hh, by simp⟩
  | succ N ih =>
    intro h hh
    obtain ⟨G, w, hw, hG⟩ := ih h hh
    obtain ⟨c, hc⟩ := exists_value_thm V hw
    have ht0 : t ≠ 0 := ht.1
    have hvt : V.1.valuation t ≠ 0 := by simpa using ht0
    have hw' : (w - algebraMap k F c) / t ∈ V.1 := by
      rw [← V.1.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hvt)]
      exact ht.2.2 _ hc
    refine ⟨G + algebraMap k F (c / ((N : k) + 1)) * t ^ (N + 1), (w - algebraMap k F c) / t, hw',
      ?_⟩
    rw [hG, map_add, ← Algebra.smul_def, (dx k F).map_smul, Derivation.leibniz_pow,
      Algebra.smul_def, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
    have hN : ((N : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero N
    have hN' : algebraMap k F ((N : k) + 1) ≠ 0 := (_root_.map_ne_zero _).2 hN
    rw [map_add, map_one, map_natCast] at hN'
    rw [map_div₀, map_add, map_one, map_natCast]
    push_cast
    field_simp
    ring

theorem dlog_resF_mul_dx_uniformiser_eq_zero [IsAlgClosed k] (V : Place k F) {t h : F} (ht : IsUnif V t)
    (hh : h ∈ V.1) : placeResidue V (h * dx k F t) = 0 := by
  have hdx := dx_ne_zero_of_uniformiser V ht
  have hx0 : algebraMap (RatFunc k) F RatFunc.X ≠ 0 := (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  have hx2 : V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by simpa using hx0)
  have hvd : V.1.valuation (dx k F t) ≠ 0 := by simpa using hdx
  obtain ⟨N₁, hN₁⟩ := cutex_arch V t (dx k F t)⁻¹ ht.2.1 (inv_ne_zero hdx)
  obtain ⟨N₂, hN₂⟩ := cutex_arch V t ((algebraMap (RatFunc k) F RatFunc.X ^ 2)⁻¹ * (dx k F t)⁻¹)
    ht.2.1 (mul_ne_zero (inv_ne_zero (pow_ne_zero 2 hx0)) (inv_ne_zero hdx))
  obtain ⟨G, w, hw, hG⟩ := dlog_expand V ht (N₁ + N₂) h hh
  have hwv : V.1.valuation w ≤ 1 := (V.1.valuation_le_one_iff _).2 hw
  have htN₁ : V.1.valuation t ^ (N₁ + N₂) ≤ (V.1.valuation (dx k F t))⁻¹ := by
    have := le_trans (pow_le_pow_right_of_le_one' ht.2.1.le (Nat.le_add_right N₁ N₂)) hN₁
    rwa [map_inv₀] at this
  have htN₂ : V.1.valuation t ^ (N₁ + N₂) ≤
      (V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2)⁻¹ *
        (V.1.valuation (dx k F t))⁻¹ := by
    have := le_trans (pow_le_pow_right_of_le_one' ht.2.1.le (Nat.le_add_left N₂ N₁)) hN₂
    rwa [map_mul, map_inv₀, map_inv₀, map_pow] at this
  rw [hG, resF_add_eq, resF_dx_eq_zero, zero_add]
  apply dlog_resF_eq_zero_of_mem
  · rw [← V.1.valuation_le_one_iff, map_mul, map_mul, map_pow]
    calc V.1.valuation t ^ (N₁ + N₂) * V.1.valuation w * V.1.valuation (dx k F t)
        ≤ (V.1.valuation (dx k F t))⁻¹ * 1 * V.1.valuation (dx k F t) :=
          mul_le_mul' (mul_le_mul' htN₁ hwv) le_rfl
      _ = 1 := by rw [mul_one, inv_mul_cancel₀ hvd]
  · rw [← V.1.valuation_le_one_iff, map_mul, map_mul, map_mul]
    simp only [map_pow]
    calc V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2 *
          (V.1.valuation t ^ (N₁ + N₂) * V.1.valuation w * V.1.valuation (dx k F t))
        ≤ V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2 *
          ((V.1.valuation (algebraMap (RatFunc k) F RatFunc.X) ^ 2)⁻¹ *
            (V.1.valuation (dx k F t))⁻¹ * 1 * V.1.valuation (dx k F t)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' htN₂ hwv) le_rfl)
      _ = 1 := by
          rw [mul_one, mul_assoc, inv_mul_cancel₀ hvd, mul_one, mul_inv_cancel₀ hx2]

theorem dlog_resF_eq_zero_of_isRegularAt [IsAlgClosed k] (V : Place k F) {f : F} (h : IsRegularAt V f) :
    placeResidue V f = 0 := by
  obtain ⟨t, ht, hdx, hf⟩ := h
  have e : f = f / dx k F t * dx k F t := by field_simp
  rw [e]
  exact dlog_resF_mul_dx_uniformiser_eq_zero V ht hf

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
