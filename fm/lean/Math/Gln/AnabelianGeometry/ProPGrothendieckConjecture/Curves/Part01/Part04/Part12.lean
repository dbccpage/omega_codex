import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part11
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.ClassCount

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p}
section
open Finset Polynomial IntermediateField Module
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_fixed_field_essFiniteType_trdeg_one (V : OpenSubgroup X.F) (h : IsUnramifiedOrdinaryGenusOne X) : ∃ K : IntermediateField X.k X.E, (∀ a, a ∈ K ↔ X.IsFixedBySubgroup₆ V a) ∧ Algebra.EssFiniteType X.k K ∧ Algebra.trdeg X.k K = 1 := by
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
end
structure lhK (X : S.CharPTower p) (t : X.E) : Prop where
  pp : p.Prime
  p2 : p ≠ 2
  ok : IsUnramifiedOrdinaryGenusOne X
  tf : ∃ f, X.IsFixedBySubgroup₆ ⊤ f ∧ t = X.d f / f
  t0 : t ≠ 0
  pa : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s
  un : ∀ W s, X.IsParameterAtPlace W s → W.valuation (X.d s / t) = 1
  ev : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ∈ W, ∃ c : X.k, hasValueAt₂ (E := X.E) W a c
  od : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n
  ct : ∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c
  cm : ∀ a b : X.F, a * b = b * a
  rr : ∀ (V : OpenSubgroup X.F) n (S : Fin n → _) d, PlacesInDistinctOrbits X V S → 0 < ∑ i, d i → Module.finrank X.k (DivisorSectionSpace X V S d) = ∑ i, d i
  rg : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ∈ W, X.d a / t ∈ W
theorem AX_lhK_of_L0 (l0 : L0) : ForAllCurvesWithFunction fun _ X t => lhK X t := by
  intro p X t hp p2 ok tM t0
  obtain ⟨a, b, ⟨γ, c⟩, d⟩ := l0 p X t hp p2 ok tM t0
  have := Fact.mk hp
  have un : ∀ W s, X.IsParameterAtPlace W s → W.valuation (X.d s / t) = 1 := fun W s h => by rw [← inv_div, map_inv₀, (a W h.1).2.1 s h, inv_one]
  refine ⟨hp, p2, ok, tM.1, t0, fun W w => (a W w).1, un, fun W w => (a W w).2.2.1, fun W w => (a W w).2.2.2.1, b, fun x y => ?_, fun V n S e h => ((d V).2 n S e h).2, fun W w z m => ?_⟩
  · refine c.denseRange_val.induction_on₂ (p := fun x y => x * y = y * x) (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    exact zpow_mul_comm γ i j
  obtain ⟨s, h⟩ := (a W w).1
  obtain ⟨r, l⟩ := p2_loc h (a W w).2.2.1
  obtain ⟨K, hK, _, td⟩ := exists_fixed_field_essFiniteType_trdeg_one ⟨MulAction.stabilizer _ z, ok.2.2.1 z⟩ ok
  have := mul_mem (l.reg X.d m ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) (E := X.E) K td).2 W ⟨s, (hK _).2 fun γ _ => h.2.1 γ trivial⟩ r l ⟨z, (hK _).2 fun _ o => o⟩).2) ((W.valuation_le_one_iff _).1 (un W s h).le)
  rwa [div_mul_div_cancel₀ fun o => by simpa [o] using un W s h] at this
variable (X) in
def levelSubfield (V : Subgroup X.F) : Subfield X.E where
  carrier := {a | X.IsFixedBySubgroup₆ V a}
  mul_mem' u v γ m := by rw [smul_mul', u γ m, v γ m]
  one_mem' γ _ := smul_one γ
  add_mem' u v γ m := by rw [smul_add, u γ m, v γ m]
  zero_mem' γ _ := smul_zero γ
  neg_mem' u γ m := by rw [smul_neg, u γ m]
  inv_mem' _ u γ m := by rw [smul_inv'', u γ m]
variable {V : Subgroup X.F} {W W' : ValuationSubring X.E} {a b s s' t z z' : X.E} {γ : X.F} {I : Type} {S : I → ValuationSubring X.E}
theorem algebraMap_mem_levelSubfield (c : X.k) : algebraMap _ _ c ∈ levelSubfield X V := fun γ _ => smul_algebraMap γ c
theorem mem_levelSubfield_of_mem_top (h : a ∈ levelSubfield X ⊤) : a ∈ levelSubfield X V := fun γ _ => h γ trivial
theorem mem_smul_iff_of_mem_levelSubfield (h : a ∈ levelSubfield X V) (m : γ ∈ V) : a ∈ γ • W ↔ a ∈ W := by
  conv_lhs => rw [← h γ m]
  exact ValuationSubring.smul_mem_pointwise_smul_iff
theorem smul_valuation_lt_one_iff_of_mem_levelSubfield (h : a ∈ levelSubfield X V) (m : γ ∈ V) : (γ • W).valuation a < 1 ↔ W.valuation a < 1 := by
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, mem_smul_iff_of_mem_levelSubfield (inv_mem h) m]
theorem placeCondition_or_exists_smul_eq (V : Subgroup X.F) (S : I → _) (w : IsPlaceTrivialOnConstants X.k W) : PlaceCondition X V S W ∨ ∃ i, ∃ γ ∈ V, γ • S i = W := by
  by_contra! o
  exact o.1 ⟨w, o.2⟩
theorem div_mem_of_valuation_le₂ (h : W.valuation a ≤ W.valuation b) : a / b ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
theorem valuation_le_of_div_mem (h : a / b ∈ W) (n : b ≠ 0) : W.valuation a ≤ W.valuation b := by
  rwa [← W.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 n)] at h
theorem mem_and_inv_mem_of_valuation_eq_one (h : W.valuation a = 1) : a ∈ W ∧ a⁻¹ ∈ W := ⟨(W.valuation_le_one_iff _).1 h.le, (W.valuation_le_one_iff _).1 (by simp [h])⟩
theorem valuation_inv_lt_one_of_not_mem (h : a ∉ W) : W.valuation a⁻¹ < 1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr (by simpa))
theorem ne_zero_of_not_mem_valuationSubring (h : a ∉ W) : a ≠ 0 := fun e => h (e ▸ zero_mem _)
theorem valuation_mul_eq_one_of_not_mem (u : X.IsParameterAtPlace W s) (h : a ∉ W) (m : a * s ∈ W) : W.valuation (a * s) = 1 := le_antisymm ((W.valuation_le_one_iff _).2 m) (by
  have := u.2.2.2 _ (valuation_inv_lt_one_of_not_mem h)
  rwa [map_inv₀, inv_le_iff_one_le_mul₀' ((Valuation.pos_iff _).2 (ne_zero_of_not_mem_valuationSubring h)), ← map_mul] at this)
namespace lhK
variable (h : lhK X t)
include h
theorem s0 (u : X.IsParameterAtPlace W s) : s ≠ 0 := fun o => by simpa [o] using h.un W s u
theorem fs (δ : X.F) (u : a ∈ levelSubfield X V) : δ • a ∈ levelSubfield X V := fun γ m => by rw [← mul_smul, h.cm, mul_smul, u γ m]
theorem ft : t ∈ levelSubfield X ⊤ := h.tf.elim fun f u γ m => by rw [u.2, smul_div₀', ← h.ok.2.2.2.2.2.1, u.1 γ m]
theorem fd (u : a ∈ levelSubfield X V) : X.d a / t ∈ levelSubfield X V := div_mem (fun γ m => by rw [← h.ok.2.2.2.2.2.1, u γ m]) (mem_levelSubfield_of_mem_top h.ft)
variable {U : Subgroup X.F}
theorem fl (u : z ∈ Lo X V S U t) : z ∈ levelSubfield X V := by
  obtain ⟨⟨f, a, e⟩, -⟩ := u
  rw [eq_div_of_mul_eq h.t0 e, div_right_comm]
  exact div_mem (h.fd a) a
theorem lg (u : X.IsParameterAtPlace W s) (l : z ∈ Lo X V S U t) : ∃ n : ℤ, z - n * (X.d s / t / s) ∈ W := by
  obtain ⟨⟨f, -, e⟩, -⟩ := l
  rw [eq_div_of_mul_eq h.t0 e]
  obtain rfl | f0 := eq_or_ne f 0
  · exact ⟨0, by simp⟩
  obtain ⟨n, o⟩ := h.od W u.1 f f0
  have s0 := h.s0 u
  have sn := zpow_ne_zero n s0
  have m := mem_and_inv_mem_of_valuation_eq_one (W := W) (a := f / s ^ n) (by rw [map_div₀, map_zpow₀, o s u, div_self (zpow_ne_zero _ (by simpa))])
  have g0 := div_ne_zero f0 sn
  rw [← div_mul_cancel₀ f sn]
  generalize f / s ^ n = g at m g0
  refine ⟨n, ?_⟩
  convert mul_mem (h.rg W u.1 g m.1) m.2 using 1
  have := h.t0
  rw [X.d.leibniz, X.d.leibniz_zpow, zpow_sub_one₀ s0]
  simp only [smul_eq_mul, zsmul_eq_mul]
  field_simp
  ring
theorem sp (u : X.IsParameterAtPlace W s) (l : z ∈ Lo X V S U t) : z * s ∈ W := by
  obtain ⟨n, m⟩ := h.lg u l
  have := h.s0 u
  convert add_mem (mul_mem m (mem_of_valuation_lt_one u.2.2.1)) (mul_mem (intCast_mem W n) (mem_and_inv_mem_of_valuation_eq_one (h.un W s u)).1) using 1
  field_simp
  ring
theorem re {J : Type} {S' : J → _} {V' U' : Subgroup X.F} (w : IsPlaceTrivialOnConstants X.k W) (l : z ∈ Lo X V S U t) (l' : z' ∈ Lo X V' S' U' t) (o : z' ∉ W) : ∃ n m : ℤ, z - algebraMap X.k X.E (n / m) * z' ∈ W := by
  obtain ⟨s, u⟩ := h.pa W w
  obtain ⟨n, a⟩ := h.lg u l
  obtain ⟨m, b⟩ := h.lg u l'
  have : (m : X.E) ≠ 0 := fun e => o (by simpa [e] using b)
  refine ⟨n, m, ?_⟩
  convert sub_mem a (mul_mem (algebraMap_mem_of_place w (n / m)) b) using 1
  rw [map_div₀, map_intCast, map_intCast]
  field_simp
  ring
theorem th (u : X.IsParameterAtPlace W s) {n : ℕ} (n0 : ((n + 1 : ℕ) : X.k) ≠ 0) (e : W.valuation (a * s ^ (n + 1)) = 1) : W.valuation (X.d a / t * s ^ (n + 2)) = 1 := by
  have := h.t0
  have v : W.valuation (algebraMap X.k X.E (n + 1 : ℕ)) = 1 := ((W.valuation_le_one_iff _).2 (algebraMap_mem_of_place u.1 _)).eq_of_not_lt ((valuation_lt_one_iff_value_eq_zero (algebraMap_mem_of_place u.1) (hasValueAt_algebraMap _)).not.2 n0)
  have w : W.valuation (-(algebraMap X.k X.E (n + 1 : ℕ) * (a * s ^ (n + 1)) * (X.d s / t))) = 1 := by rw [Valuation.map_neg, map_mul, map_mul, v, e, h.un W s u]; simp
  rw [← w]
  refine W.valuation.map_eq_of_sub_lt (w ▸ ?_)
  convert valuation_mul_lt_one_of_lt_one_of_mem₂ u.2.2.1 (h.rg W u.1 _ (mem_and_inv_mem_of_valuation_eq_one e).1) using 2
  rw [X.d.leibniz, X.d.leibniz_pow, map_natCast]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  field_simp
  ring
theorem dg {V : OpenSubgroup X.F} [Fintype I] [Nonempty I] {d : I → ℤ} (ds : PlacesInDistinctOrbits X V S) (a0 : a ≠ 0) (f : a ∈ levelSubfield X V) (u : ∀ i s, X.IsParameterAtPlace (S i) s → a * s ^ d i ∈ S i) (v : ∀ W, PlaceCondition X V S W → a ∈ W) : 0 ≤ ∑ i, d i := by
  let e := (Fintype.equivFin I).symm
  have ds' : PlacesInDistinctOrbits X V (S ∘ e) := fun i => ⟨(ds _).1, fun j γ m o => e.injective ((ds _).2 _ γ m o)⟩
  have c : (1 : ℤ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  obtain ⟨m, m0, m1⟩ : ∃ m : ℤ, 0 < m ∧ 0 < m + ∑ i, d i := ⟨|∑ i, d i| + 1, by positivity, by linarith [neg_abs_le (∑ i, d i)]⟩
  have r1 := h.rr V _ _ (fun _ => m) ds'
  have r2 := h.rr V _ _ (fun i => d (e i) + m) ds'
  rw [Finset.sum_add_distrib, e.sum_comp] at r2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at r1 r2
  replace r1 := r1 (by nlinarith)
  replace r2 := r2 (by nlinarith)
  have : Module.Finite X.k (DivisorSectionSpace X V (S ∘ e) fun i => d (e i) + m) := Module.finite_of_finrank_pos (by zify; nlinarith)
  have l : (DivisorSectionSpace X V (S ∘ e) fun _ => m).map (LinearMap.mulLeft X.k a) ≤ DivisorSectionSpace X V (S ∘ e) fun i => d (e i) + m := Submodule.map_span_le _ _ _ |>.2 fun b o => Submodule.subset_span
    ⟨mul_mem (s := levelSubfield X V) f o.1, fun i s x => by rw [zpow_add₀ (h.s0 x), LinearMap.mulLeft_apply, mul_mul_mul_comm]; exact mul_mem (u _ s x) (o.2.1 i s x),
      fun W w => mul_mem (v W ⟨w.1, fun i => by simpa using w.2 (e.symm i)⟩) (o.2.2 W w)⟩
  have := Submodule.finrank_mono l
  rw [← (Submodule.equivMapOfInjective _ (mul_right_injective₀ a0) _).finrank_eq] at this
  omega
theorem one {V : OpenSubgroup X.F} (w : IsPlaceTrivialOnConstants X.k W) (f : a ∈ levelSubfield X V) (u : ∀ s, X.IsParameterAtPlace W s → a * s ∈ W) (v : ∀ W', PlaceCondition X V ![W] W' → a ∈ W') : ∃ c, a = algebraMap X.k X.E c := by
  have r := h.rr V 1 ![W] (fun _ => 1) (fun i => ⟨by simpa, fun j _ _ _ => Subsingleton.elim _ _⟩) (by simp)
  obtain ⟨c, e⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, Submodule.subset_span ⟨(levelSubfield X V).one_mem, fun i s x => by simpa using mem_of_valuation_lt_one x.2.2.1, fun _ _ => one_mem _⟩⟩ : DivisorSectionSpace X V ![W] fun _ => 1)
    fun o => one_ne_zero (congrArg Subtype.val o)).1 (by simpa using r) ⟨a, Submodule.subset_span ⟨f, fun i s x => by simpa using u s (by simpa using x), v⟩⟩
  exact ⟨c, (congrArg Subtype.val e).symm.trans (Algebra.algebraMap_eq_smul_one c).symm⟩
theorem ix (U : OpenSubgroup X.F) (n : ℕ) : ∃ V ≤ U, n < V.toSubgroup.index := by
  have fi : ∀ V : OpenSubgroup X.F, V.toSubgroup.FiniteIndex := fun V => (h.ok.2.1 V).elim fun e o => ⟨o ▸ pow_ne_zero _ h.pp.ne_zero⟩
  induction n with
  | zero => exact ⟨U, le_rfl, Nat.pos_of_ne_zero (fi U).1⟩
  | succ n ih =>
    obtain ⟨V, l, o⟩ := ih
    have c := (h.ok.2.2.2.2.2.2.2.2 V).1
    have := Nat.finite_of_card_ne_zero (c ▸ h.pp.ne_zero :)
    have := Finite.one_lt_card_iff_nontrivial.1 (c ▸ h.pp.one_lt :)
    obtain ⟨⟨f, lc⟩, x⟩ := exists_ne (⟨1, .const 1⟩ : {l : V.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l})
    let V' : OpenSubgroup X.F := ⟨f.ker.map V.toSubgroup.subtype, V.isOpen.isOpenMap_subtype_val _ (lc.isOpen_fiber 1)⟩
    have l' : V'.toSubgroup ≤ V.toSubgroup := Subgroup.map_subtype_le _
    have := fi V'
    exact ⟨V', le_trans (α := OpenSubgroup X.F) l' l, Nat.lt_of_le_of_lt o (Subgroup.index_strictAnti (l'.lt_of_not_ge fun g => x (Subtype.ext (MonoidHom.ext fun y => (g y.2).elim fun z q => Subtype.ext q.2 ▸ q.1))))⟩
end lhK
end ProPGrothendieck.CurveTowers.A.H
