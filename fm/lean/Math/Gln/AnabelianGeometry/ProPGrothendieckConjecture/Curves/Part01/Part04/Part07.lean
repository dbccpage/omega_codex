import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part05
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open IntermediateField ProPGrothendieck.CurveTowers.S Module
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p}
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
open Finset Polynomial in
theorem exists_level_function_field_trdeg_one (V : OpenSubgroup X.F) (h : IsUnramifiedOrdinaryGenusOne X) : ∃ K : IntermediateField X.k X.E, (∀ a, a ∈ K ↔ X.IsFixedBySubgroup₆ V a) ∧ Algebra.EssFiniteType X.k K ∧ Algebra.trdeg X.k K = 1 := by
  classical
  obtain ⟨-, -, -, -, dx, -, ⟨L, fd, hL⟩, -⟩ := h
  have ht : Transcendental X.k X.x := fun a => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
    rw [← e, X.d.map_algebraMap] at dx
    exact zero_ne_one dx
  let K : IntermediateField L X.E := (FixedPoints.subfield V.toSubgroup X.E).toIntermediateField fun a γ => (hL a).1 a.2 γ trivial
  have e : L.toSubfield = FixedPoints.subfield X.F X.E := SetLike.ext fun a => (hL a).trans ⟨fun o γ => o γ trivial, fun o γ _ => o γ⟩
  have := Fintype.ofFinite (X.F ⧸ V.toSubgroup)
  have : Module.Finite L K := Module.rank_lt_aleph0_iff.1 ((rank_le (n := Fintype.card (X.F ⧸ V.toSubgroup)) fun s li => by
    have l1 : LinearIndepOn L.toSubfield id (Subtype.val '' (s : Set K)) := LinearIndepOn.id_image (LinearIndependent.map' li K.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective))
    rw [e, ← coe_image] at l1
    have l2 : LinearIndependent X.E fun (a : s.image Subtype.val) (q : X.F ⧸ V.toSubgroup) => q.out • a.1 := by
      refine .of_comp (LinearMap.funLeft X.E X.E (QuotientGroup.mk : X.F → _)) ?_
      convert FixedPoints.linearIndependent_smul_of_linearIndependent X.F X.E l1 using 0
      refine iff_of_eq (congrArg (fun v : s.image Subtype.val → X.F → X.E => LinearIndependent X.E v) (_root_.funext fun a => _root_.funext fun g => ?_))
      obtain ⟨b, -, hb⟩ := mem_image.1 a.2
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup g
      change (g : X.F ⧸ V.toSubgroup).out • a.1 = g • a.1
      rw [hu, mul_smul, ← hb]
      exact congrArg _ (b.2 u)
    simpa [card_image_of_injective _ Subtype.val_injective] using l2.fintype_card_le_finrank).trans_lt Cardinal.natCast_lt_aleph0)
  have : Module.Finite X.k⟮X.x⟯ K := .trans L K
  have : IsScalarTower X.k L X.E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower X.k X.k⟮X.x⟯ K := .of_algebraMap_eq fun _ => rfl
  refine ⟨K.restrictScalars X.k, fun a => ⟨fun o γ m => o ⟨γ, m⟩, fun o γ => o γ γ.2⟩, (?_ : Algebra.EssFiniteType X.k K), (?_ : Algebra.trdeg X.k K = 1)⟩
  · have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := X.k) (Set.finite_singleton X.x))
    exact .comp _ X.k⟮X.x⟯ _
  · have := IsLocalization.isAlgebraic (RatFunc X.k) (nonZeroDivisors X.k[X])
    have := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap X.k⟮X.x⟯ K).injective
    rw [← trdeg_add_eq X.k X.k⟮X.x⟯, trdeg_eq_zero (A := K), add_zero, ← (RatFunc.algEquivOfTranscendental _ ht).trdeg_eq, ← trdeg_add_eq X.k X.k[X], trdeg_eq_zero (R := X.k[X])]
    simp
theorem l3_log (hp : p.Prime) (ok : IsUnramifiedOrdinaryGenusOne X) {V : OpenSubgroup X.F} {W s} (h : X.IsParameterAtPlace W s) {t f z : X.E} (t0 : t ≠ 0) (ht : W.valuation (t / X.d s) = 1) (ev : ∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c)
    (od : ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n) (fx : X.IsFixedBySubgroup₆ V f) (e : z * t = X.d f / f) : z * s ∈ W := by
  have := Fact.mk hp
  by_cases f0 : f = 0
  · rw [(mul_eq_zero.1 (e.trans (by simp [f0]))).resolve_right t0, zero_mul]; exact zero_mem W
  obtain ⟨K, k, _, td⟩ := exists_level_function_field_trdeg_one V ok
  obtain ⟨r, l⟩ := p2_loc h ev
  obtain ⟨n, o⟩ := od f f0
  have s0 := p5_s0 h
  have sK : s ∈ K := (k s).2 fun γ _ => h.2.1 γ trivial
  have v : W.valuation (f / s ^ n) = 1 := by rw [map_div₀, map_zpow₀, o s h, div_self (zpow_ne_zero _ (by simpa using s0))]
  have un : ∀ a, W.valuation a = 1 → a ∈ W ∧ a⁻¹ ∈ W := fun a o => ⟨(W.valuation_le_one_iff _).1 o.le, (W.valuation_le_one_iff _).1 (by simp [o])⟩
  have g := l.reg X.d (un _ v).1 ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) K td).2 W ⟨s, sK⟩ r l ⟨_, div_mem ((k f).2 fx) (zpow_mem sK n)⟩).2
  obtain ⟨u, rfl⟩ : ∃ u, f = u * s ^ n := ⟨_, (div_mul_cancel₀ f (zpow_ne_zero n s0)).symm⟩
  rw [mul_div_cancel_right₀ _ (zpow_ne_zero n s0)] at g v
  have d0 : X.d s ≠ 0 := fun o => by simp [o] at ht
  have u0 := left_ne_zero_of_mul f0
  have : z * s = (s * (X.d u / X.d s) * u⁻¹ + n) * (t / X.d s)⁻¹ := by
    rw [eq_div_of_mul_eq t0 e, X.d.leibniz, X.d.leibniz_zpow, zpow_sub_one₀ s0]
    simp only [smul_eq_mul, zsmul_eq_mul]
    field
  rw [this]
  exact mul_mem (add_mem (mul_mem (mul_mem l.s1 g) (un _ v).2) (intCast_mem W n)) (un _ ht).2
theorem l3_cm {γ : X.F} (h : Dense (Subgroup.zpowers γ : Set X.F)) (a b : X.F) : a * b = b * a :=
  congrFun (Continuous.ext_on (f := fun z : X.F × X.F => z.1 * z.2) (g := fun z => z.2 * z.1) (h.prod h) (by fun_prop) (by fun_prop)
    (by rintro ⟨_, _⟩ ⟨⟨i, rfl⟩, j, rfl⟩; exact zpow_mul_comm γ i j)) (a, b)
theorem l3_sq {γ : X.F} (h : Dense (Subgroup.zpowers γ : Set X.F)) {V : OpenSubgroup X.F} (n : 2 < V.toSubgroup.index) : γ * γ ∉ V.toSubgroup := fun m => by
  have : V.toSubgroup.Normal := ⟨fun a o g => by rwa [l3_cm h g, mul_inv_cancel_right]⟩
  let π := QuotientGroup.mk' V.toSubgroup
  let H := (Subgroup.zpowers (π γ)).comap π
  have c : IsClosed (H : Set X.F) := H.isClosed_of_isOpen (Subgroup.isOpen_mono (fun a o => show π a ∈ Subgroup.zpowers (π γ) by rw [show π a = 1 from (QuotientGroup.eq_one_iff a).2 o]; exact one_mem _) V.isOpen)
  have e := orderOf_eq_card_of_forall_mem_zpowers (g := π γ) fun q => q.inductionOn' fun a =>
    closure_minimal (Subgroup.zpowers_le_of_mem (H := H) (Subgroup.mem_zpowers _)) c (h a)
  have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one (x := π γ) (by rw [sq, ← map_mul]; exact (QuotientGroup.eq_one_iff _).2 m))
  exact (e.ge.trans this).not_gt n
end ProPGrothendieck.CurveTowers.A.H
