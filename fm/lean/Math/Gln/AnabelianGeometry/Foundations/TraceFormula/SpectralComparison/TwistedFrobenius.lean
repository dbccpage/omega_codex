import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.PlaceCycle
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.KernelSum
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Part02
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

theorem valuation_map_le_iff_of_comap_eq₂ {F L : Type} [Field F] [Field L] (f : F →+* L) {A : ValuationSubring L} {B : ValuationSubring F} (h : A.comap f = B)
    (a b : F) : A.valuation (f a) ≤ A.valuation (f b) ↔ B.valuation a ≤ B.valuation b := by
  have : (A.valuation.comap f).IsEquiv B.valuation := Valuation.isEquiv_iff_val_le_one.2 fun {y} => by
    rw [Valuation.comap_apply, A.valuation_le_one_iff, B.valuation_le_one_iff, ← h]; rfl
  exact this a b

theorem valuation_map_lt_one_iff_of_comap_eq₅ {F L : Type} [Field F] [Field L] (f : F →+* L) {A : ValuationSubring L} {B : ValuationSubring F} (h : A.comap f = B)
    (a : F) : A.valuation (f a) < 1 ↔ B.valuation a < 1 := by
  have := valuation_map_le_iff_of_comap_eq₂ f h 1 a
  simp only [map_one] at this
  rw [← not_le, this, not_le]

variable {X : Ce ka K}
theorem pl_eq_comap_theta₂ (h : E0) (hX : X.IsValidConstantExtension) (W) : (pl X W).1 = W.1.comap (X.θ : X.L →+* X.L) := ((h ka K X ℚ 1 hX le_rfl).2.2.2.2.2.1 W).2
theorem one_le_constantExtensionDegree (h : E0) (hX : X.IsValidConstantExtension) : 1 ≤ X.n := (h ka K X ℚ 1 hX le_rfl).2.1
theorem twistedFrobenius_pow_degree_eq_one (h : E0) (hX : X.IsValidConstantExtension) : X.θ ^ X.n = 1 := by
  rw [← (h ka K X ℚ 1 hX le_rfl).2.2.1, pow_orderOf_eq_one]
theorem iterate_pl_degree_eq_self (h : E0) (hX : X.IsValidConstantExtension) (W) : (pl X)^[X.n] W = W :=
  Subtype.ext (by ext a; rw [mem_iterate_placeTwist_iff (pl_eq_comap_theta₂ h hX), twistedFrobenius_pow_degree_eq_one h hX]; rfl)
theorem pl_bijective (h : E0) (hX : X.IsValidConstantExtension) : Bijective (pl X) := by
  have : (pl X)^[X.n - 1 + 1] = id := by rw [Nat.sub_add_cancel (one_le_constantExtensionDegree h hX)]; exact funext (iterate_pl_degree_eq_self h hX)
  exact ⟨Injective.of_comp (f := (pl X)^[X.n - 1]) (by rw [← iterate_succ, this]; exact injective_id),
      Surjective.of_comp (g := (pl X)^[X.n - 1]) (by rw [← iterate_succ', this]; exact surjective_id)⟩

theorem exists_isUnif_pl_theta_eq (h : E0) (hX : X.IsValidConstantExtension) {W t} (ht : B.IsUnif W t) : ∃ s, B.IsUnif (pl X W) s ∧ (X.θ : X.L →+* X.L) s = t := by
  obtain ⟨s, rfl⟩ := X.θ.surjective t
  have e := (pl_eq_comap_theta₂ h hX W).symm
  exact ⟨s, ⟨(valuation_map_lt_one_iff_of_comap_eq₅ _ e s).1 ht.1, fun a ha => (valuation_map_le_iff_of_comap_eq₂ _ e a s).1 (ht.2 _ ((valuation_map_lt_one_iff_of_comap_eq₅ _ e a).2 ha))⟩, rfl⟩

theorem isIntegralAtPlace_twist_iff (h : E0) (hX : X.IsValidConstantExtension) {W} {u : G X k} : IsIntegralMatrixAtPlace W (tg X u) ↔ IsIntegralMatrixAtPlace (pl X W) u := by
  rw [IsIntegralMatrixAtPlace, IsIntegralMatrixAtPlace, pl_eq_comap_theta₂ h hX]; rfl
theorem twist_mem_maximalCompact_iff (h : E0) (hX : X.IsValidConstantExtension) {W} {u : G X k} : tg X u ∈ Kx k W ↔ u ∈ Kx k (pl X W) := by
  rw [mem_kx_iff_isIntegralAtPlace, mem_kx_iff_isIntegralAtPlace, ← map_inv, isIntegralAtPlace_twist_iff h hX, isIntegralAtPlace_twist_iff h hX]
theorem congruent_twist_of_congruent (h : E0) (hX : X.IsValidConstantExtension) {W N} {u : G X k} (H : Cong (pl X W) N u) : Cong W N (tg X u) := by
  refine ⟨(twist_mem_maximalCompact_iff h hX).2 H.1, fun t ht i j => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_isUnif_pl_theta_eq h hX ht
  have := H.2 s hs i j
  rw [← map_zpow₀, ← valuation_map_le_iff_of_comap_eq₂ _ (pl_eq_comap_theta₂ h hX W).symm, map_zpow₀, map_zpow₀] at this
  rw [tg_val_sub_one]; exact this

theorem tg_iterate_n_eq_self (h : E0) (hX : X.IsValidConstantExtension) (g : G X k) : (tg X)^[X.n] g = g := by
  have : ∀ n, ((tg X)^[n] g).val = g.val.map (X.θ ^ n) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', pow_succ']; ext a b; exact congrArg X.θ (congrFun (congrFun ih a) b)
  exact Units.ext (by rw [this, twistedFrobenius_pow_degree_eq_one h hX]; rfl)

theorem spectralTwistedFrobenius_of_premises : E0 → BaseChangeBasicFacts := by
  intro h ka K _ _ _ X Om _ _ k hX hk g g'
  have hb := pl_bijective h hX
  have h1 : ∀ g : ExtendedMatrixFamily X k, (tf X)^[X.n] g = g := fun g => by
    have : ∀ n V, (tf X)^[n] g V = (tg X)^[n] (g ((pl X)^[n] V)) := fun n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => intro V; rw [iterate_succ_apply', tf, ih, iterate_succ_apply' (tg X)]; rfl
    funext V; rw [this, iterate_pl_degree_eq_self h hX, tg_iterate_n_eq_self h hX]
  have h2 : ∀ Q : ExtendedMatrixFamily X k → Prop, (∀ g, Q g → Q (tf X g)) → (Q (tf X g) ↔ Q g) := fun Q H => ⟨fun a => by
    have : ∀ n, Q ((tf X)^[n + 1] g) := fun n => by
      induction n with
      | zero => exact a
      | succ n ih => rw [iterate_succ_apply']; exact H _ ih
    have := this (X.n - 1)
    rwa [Nat.sub_add_cancel (one_le_constantExtensionDegree h hX), h1] at this, H g⟩
  obtain ⟨-, n1, -, -, -, h3, h4⟩ := h ka K X ℚ 1 hX le_rfl
  refine ⟨funext fun V => map_mul _ _ _, h1 g, h2 _ fun g a => ?_, fun d => h2 (IsDeg · d) ?_, fun N N' hP => h2 _ fun g a V => ?_, fun _ => rfl, fun V c => ?_⟩
  · exact (a.preimage hb.1.injOn).subset fun V hV e => hV ((twist_mem_maximalCompact_iff h hX).2 e)
  · rintro g ⟨D, rfl, hD⟩
    refine ⟨Finsupp.equivMapDomain (Equiv.ofBijective _ hb).symm D, ?_, fun V t ht => ?_⟩
    · rw [B.HDiv.deg, Finsupp.sum_equivMapDomain]
      refine Finsupp.sum_congr fun V _ => ?_
      obtain ⟨V, rfl⟩ := hb.2 V
      obtain ⟨x, hx, -⟩ := (h3 V).1
      have a := (((h4 x).2.1 V hx).1).trans ((h4 x).2.1 _ (ov_pl_iterate_of_comap (pl_eq_comap_theta₂ h hX) hx 1)).1.symm
      rw [Equiv.ofBijective_symm_apply_apply, Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ n1) a]; rfl
    · obtain ⟨s, hs, rfl⟩ := exists_isUnif_pl_theta_eq h hX ht
      have := hD _ s hs
      rw [← map_zpow₀, ← valuation_map_eq_iff_of_comap_eq _ (pl_eq_comap_theta₂ h hX V).symm, map_zpow₀, map_zpow₀, RingHom.map_det] at this
      exact this
  · obtain ⟨x, hx, -⟩ := (h3 V).1
    have := a (pl X V)
    rw [hP x (pl X V) (ov_pl_iterate_of_comap (pl_eq_comap_theta₂ h hX) hx 1), ← hP x V hx] at this
    exact congruent_twist_of_congruent h hX this
  · funext W
    by_cases e : W = V
    · subst e; simp [tf]
    · simp [tf, e, hb.1.ne e]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
