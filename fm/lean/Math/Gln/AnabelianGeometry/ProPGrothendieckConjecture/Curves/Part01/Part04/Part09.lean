import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open IntermediateField ProPGrothendieck.CurveTowers.S Finset Module
open scoped Pointwise Polynomial
variable {p : ℕ} {X : S.CharPTower p} {t : X.E}
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem l4_K (V : OpenSubgroup X.F) (h : IsUnramifiedOrdinaryGenusOne X) : ∃ K : IntermediateField X.k X.E, (∀ a, a ∈ K ↔ X.IsFixedBySubgroup₆ V a) ∧ Algebra.EssFiniteType X.k K ∧ Algebra.trdeg X.k K = 1 := by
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
def valuationOrderCondition (W : ValuationSubring X.E) (d : ℤ) (a : X.E) : Prop := ∀ s, X.IsParameterAtPlace W s → a * s ^ d ∈ W
def levelDivisorCondition (V : Subgroup X.F) {I : Type} (S : I → ValuationSubring X.E) (d : I → ℤ) (a : X.E) : Prop := X.IsFixedBySubgroup₆ V a ∧ (∀ i, valuationOrderCondition (S i) (d i) a) ∧ ∀ W, PlaceCondition X V S W → a ∈ W
structure l4H (t : X.E) (o : ValuationSubring X.E → X.E → ℤ) : Prop where
  mul : ∀ {W a b}, IsPlaceTrivialOnConstants X.k W → a ≠ 0 → b ≠ 0 → o W (a * b) = o W a + o W b
  g : ∀ {W a} d, IsPlaceTrivialOnConstants X.k W → a ≠ 0 → (valuationOrderCondition W d a ↔ -d ≤ o W a)
  par : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s ∧ s ≠ 0 ∧ o W s = 1
  od : ∀ {W a n}, IsPlaceTrivialOnConstants X.k W → HasOrderAt₂ X W a n → a ≠ 0 ∧ o W a = n
  ev : ∀ {W a}, IsPlaceTrivialOnConstants X.k W → a ∈ W → ∃ c, a - algebraMap X.k X.E c ≠ 0 → 0 < o W (a - algebraMap X.k X.E c)
  con : ∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c
  log : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∃ e, valuationOrderCondition W 1 e ∧ ∀ f ≠ 0, X.d f / f / t - o W f * e ∈ W
  bas : ∀ {W s a} (V : OpenSubgroup X.F), X.IsParameterAtPlace W s → X.IsFixedBySubgroup₆ V a → ∃ b : Fin p → X.E, (∀ i, X.IsFixedBySubgroup₆ V (b i)) ∧ a = ∑ i, b i ^ p * s ^ i.1
  rr : ∀ (V : OpenSubgroup X.F) {I : Type} [Fintype I] (S : I → ValuationSubring X.E) (d : I → ℤ), PlacesInDistinctOrbits X V S → ∑ i, d i = 1 → ∃ a ≠ 0, levelDivisorCondition V S d a ∧ ∀ b, levelDivisorCondition V S d b → ∃ c : X.k, c • a = b
theorem exists_l4H_of_L0 (l0 : L0) (hp : p.Prime) (p2 : p ≠ 2) (ok : IsUnramifiedOrdinaryGenusOne X) (m : t ∈ X.M ⊤) (t0 : t ≠ 0) : ∃ o, l4H t o := by
  have := Fact.mk hp
  have : CharP X.E p := charP_of_injective_algebraMap (algebraMap X.k X.E).injective p
  obtain ⟨h1, h2, -, h4⟩ := l0 p X t hp p2 ok m t0
  choose! o ho using fun W w => (h1 W w).2.2.2.1
  have v0 : ∀ {W s}, X.IsParameterAtPlace W s → 0 < W.valuation s := fun h => by simpa [pos_iff_ne_zero] using p5_s0 h
  have od : ∀ {W a n}, IsPlaceTrivialOnConstants X.k W → HasOrderAt₂ X W a n → a ≠ 0 ∧ o W a = n := fun {W a n} w h => by
    obtain ⟨s, hs⟩ := (h1 W w).1
    have a0 : a ≠ 0 := by
      rintro rfl
      exact (zpow_pos (v0 hs) n).ne ((map_zero _).symm.trans (h s hs))
    exact ⟨a0, zpow_right_injective₀ (v0 hs) hs.2.2.1.ne ((ho W w a a0 s hs).symm.trans (h s hs))⟩
  have g : ∀ {W a s} (d : ℤ), X.IsParameterAtPlace W s → a ≠ 0 → (a * s ^ d ∈ W ↔ -d ≤ o W a) := fun {W a s} d hs a0 => by
    rw [← W.valuation_le_one_iff, map_mul, map_zpow₀, ho W hs.1 a a0 s hs, ← zpow_add₀ (v0 hs).ne', zpow_le_one_iff_right_of_lt_one₀ (v0 hs) hs.2.2.1]
    omega
  have vs : ∀ {W s s'}, X.IsParameterAtPlace W s → X.IsParameterAtPlace W s' → W.valuation s = W.valuation s' := fun a b => le_antisymm (b.2.2.2 _ a.2.2.1) (a.2.2.2 _ b.2.2.1)
  have bas : ∀ {W s a} (V : OpenSubgroup X.F), X.IsParameterAtPlace W s → X.IsFixedBySubgroup₆ V a → ∃ b : Fin p → X.E, (∀ i, X.IsFixedBySubgroup₆ V (b i)) ∧ a = ∑ i, b i ^ p * s ^ i.1 := fun {W s a} V hs f => by
    obtain ⟨K, hK, _, td⟩ := l4_K V ok
    obtain ⟨r, l⟩ := p2_loc hs (h1 W hs.1).2.2.1
    obtain ⟨b, e⟩ := ((exists_pow_mul_mem_and_eq_sum_pow_prime (p := p) K td).2 W ⟨s, (hK s).2 fun γ _ => hs.2.1 γ trivial⟩ r l ⟨a, (hK a).2 f⟩).2
    change a = ∑ i, b i ^ p * s ^ i.1 at e
    refine ⟨b, fun i γ m => by_contra fun n => l.s0 ?_, e⟩
    have e' := f γ m
    rw [e, smul_sum, ← sub_eq_zero, ← sum_sub_distrib] at e'
    simp only [smul_mul', smul_pow', hs.2.1 γ trivial, ← sub_mul, ← sub_pow_char] at e'
    have := l.bas (a := fun j => s⁻¹ / (γ • b i - b i) * (γ • b j - b j)) (by
      simp only [mul_pow, mul_assoc, ← mul_sum, e', mul_zero]
      exact zero_mem W) i
    simpa [sub_ne_zero.2 n] using this
  refine ⟨o, fun {W a b} w a0 b0 => (od w fun s hs => ?_).2, fun {W a} d w a0 => ⟨fun h => ?_, fun h s hs => (g d hs a0).2 h⟩, fun {W} w => ?_, od, fun {W a} w h => ?_, h2, fun {W} w => ?_, bas, fun V I _ S d ds e => ?_⟩
  · rw [map_mul, ho W w a a0 s hs, ho W w b b0 s hs, zpow_add₀ (v0 hs).ne']
  · obtain ⟨s, hs⟩ := (h1 W w).1
    exact (g d hs a0).1 (h s hs)
  · obtain ⟨s, hs⟩ := (h1 W w).1
    exact ⟨s, hs, od w fun s' h => (vs hs h).trans (zpow_one _).symm⟩
  · obtain ⟨s, hs⟩ := (h1 W w).1
    refine ((h1 W w).2.2.1 a h).imp fun c e n => ?_
    rwa [CharPTower.HasValueAtPlace₈, ho W w _ n s hs, zpow_lt_one_iff_right_of_lt_one₀ (v0 hs) hs.2.2.1] at e
  · obtain ⟨s, hs⟩ := (h1 W w).1
    obtain ⟨r, l⟩ := p2_loc hs (h1 W w).2.2.1
    have u := (h1 W w).2.1 s hs
    have s0 := p5_s0 hs
    have d0 : X.d s ≠ 0 := fun e => by simp [e] at u
    have m1 : (t / X.d s)⁻¹ ∈ W := by rw [← W.valuation_le_one_iff, map_inv₀, u, inv_one]
    refine ⟨X.d s / s / t, fun s' h => ?_, fun f f0 => ?_⟩
    · have : s' / s ∈ W := by rw [← W.valuation_le_one_iff, map_div₀, vs h hs, div_self (v0 hs).ne']
      convert mul_mem this m1 using 1
      rw [zpow_one]; field
    have e := ho W w f f0 s hs
    generalize o W f = n at e ⊢
    obtain ⟨y, rfl⟩ : ∃ y, f = y * s ^ n := ⟨f / s ^ n, (div_mul_cancel₀ _ (zpow_ne_zero _ s0)).symm⟩
    rw [map_mul, map_zpow₀, mul_eq_right₀ (zpow_pos (v0 hs) n).ne'] at e
    have y0 := left_ne_zero_of_mul f0
    have := l.reg X.d ((W.valuation_le_one_iff y).1 e.le) ((bas ⟨MulAction.stabilizer _ y, ok.2.2.1 y⟩ hs fun _ => id).imp fun _ => And.right)
    convert mul_mem (mul_mem this m1) (show y⁻¹ ∈ W by rw [← W.valuation_le_one_iff, map_inv₀, e, inv_one]) using 1
    have := zpow_ne_zero n s0
    rw [Derivation.leibniz, Derivation.leibniz_zpow, zpow_sub_one₀ s0]
    simp only [smul_eq_mul, zsmul_eq_mul]
    field
  let q := (Fintype.equivFin I).symm
  have r := ((h4 V).2 _ (S ∘ q) (d ∘ q) fun i => ⟨(ds _).1, fun j γ m e => q.injective ((ds _).2 _ γ m e)⟩).2
  rw [show ∑ i, (d ∘ q) i = 1 from (q.sum_comp d).trans e] at r
  obtain ⟨a, a0, ha⟩ := finrank_eq_one_iff'.1 (show finrank X.k (DivisorSectionSpace X V (S ∘ q) (d ∘ q)) = 1 by exact_mod_cast r one_pos)
  have sm : ∀ {W} {a : X.E} (c : X.k), IsPlaceTrivialOnConstants X.k W → a ∈ W → c • a ∈ W := fun c w h => by
    rw [Algebra.smul_def]; exact mul_mem (w.2 _ (isAlgebraic_algebraMap c)) h
  refine ⟨a, fun e => a0 (Subtype.ext e), Submodule.span_induction (p := fun a _ => levelDivisorCondition V S d a) ?_ ?_ ?_ ?_ a.2, fun b h => (ha ⟨b, Submodule.subset_span
    ⟨h.1, fun i => h.2.1 _, fun W w => h.2.2 W ⟨w.1, q.surjective.forall.2 w.2⟩⟩⟩).imp fun c e => congrArg Subtype.val e⟩
  · exact fun b h => ⟨h.1, q.surjective.forall.2 h.2.1, fun W w => h.2.2 W ⟨w.1, fun i => w.2 _⟩⟩
  · exact ⟨fun _ _ => smul_zero _, fun i s _ => by simp, fun W _ => zero_mem W⟩
  · exact fun a b _ _ u v => ⟨fun γ m => by rw [smul_add, u.1 γ m, v.1 γ m], fun i s h => by rw [add_mul]; exact add_mem (u.2.1 i s h) (v.2.1 i s h), fun W w => add_mem (u.2.2 W w) (v.2.2 W w)⟩
  · exact fun c a _ u => ⟨fun γ m => by rw [smul_comm, u.1 γ m], fun i s h => by rw [smul_mul_assoc]; exact sm c h.1 (u.2.1 i s h), fun W w => sm c w.1 (u.2.2 W w)⟩
end ProPGrothendieck.CurveTowers.A.H
