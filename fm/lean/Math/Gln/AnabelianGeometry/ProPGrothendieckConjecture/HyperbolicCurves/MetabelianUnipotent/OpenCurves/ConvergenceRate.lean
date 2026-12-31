import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.RowsAndFlags.LevelPoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.FreeLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.KernelTrace.Invariance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.KernelTrace.ProductActions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves.MetabelianOpenCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
abbrev GeneratorIndex₄ (h : ℕ) := Fin (h + 1)
def _root_.ProPGrothendieck.HyperbolicCurves.rfG.IsOpenFreeProPBasis {p : ℕ} [Fact p.Prime] (Y : rfG p) (O : Subgroup Y.Q) {h : ℕ} (x : GeneratorIndex₄ h → Y.Q) : Prop := IsOpen (O : Set Y.Q) ∧ ∃ z : GeneratorIndex₄ h → O, (∀ i, x i = z i) ∧ 1 ≤ h ∧ Fr p O x ∧ O = ⊤
def kc {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (O : Subgroup Q) {h : ℕ} (x : GeneratorIndex₄ h → Q) (_ : GeneratorIndex₄ h) (ψ : Q → ℂ_[p]) (j : GeneratorIndex₄ h) : Q → ℂ_[p] := ec O x ψ (Pi.single j 1)
def AZ' (T : ∀ (p : ℕ) [Fact p.Prime] (Y : rfG p) (_ : Subgroup Y.Q) (h : ℕ), (GeneratorIndex₄ h → Y.Q) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : rfG p) (_ : Unit) O h x, Y.IsOpenFreeProPBasis O x → SubgroupLayerCondition O → T p Y O h x
def CharacterDiscCoordinates : Prop := AZ' fun p _ _ O h x => (∀ d : GeneratorIndex₄ h → ℂ_[p], (∀ i, ‖d i - 1‖ < 1) ↔ ∃ ψ : CharacterSpace₂ p O, ψ.1 ∘ x = d) ∧ (∀ ψ : CharacterSpace₂ p O, ∃ l n z, IsBoundedHom O l ∧ IsExponentialOnLine l n z ψ) ∧
  ∀ (ψ : _ → ℂ_[p]) w, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → ((∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ c ∘ x = w ∧ ∀ u ∈ O, ‖c u‖ ≤ ‖w‖) ↔ True)
def AnalyticFunctionConvergence : Prop := AZ' fun p _ _ O _ _ => (∀ u, (fun ψ => ψ.1 u) ∈ AnalyticFunctionAlgebra₂ p O) ∧ ∀ l, IsBoundedHom O l → (∀ φ ∈ AnalyticFunctionAlgebra₂ p O, IsAnalyticAlongLineWithGrowth l 0 φ) ∧ ∀ θ (φ : CharacterSpace₂ p O → ℂ_[p]), IsAnalyticAlongLineWithGrowth l θ φ →
  (∀ θ' φ', IsAnalyticAlongLineWithGrowth l θ' φ' → IsAnalyticAlongLineWithGrowth l (θ + θ') (φ * φ') ∧ (θ' ≤ θ → IsAnalyticAlongLineWithGrowth l θ (φ + φ'))) ∧ (∀ i : CharacterSpace₂ p O → CharacterSpace₂ p O, (∀ ψ u, (i ψ).1 u = ψ.1 u⁻¹) → IsAnalyticAlongLineWithGrowth (-l) θ (φ ∘ i)) ∧
  ∀ ζ, Tr ζ → (∃! f, IsGermAt l ζ φ f) ∧ ∀ f, IsGermAt l ζ φ f → f ∈ ExponentialSumRing (l '' O) ∧ coeff 0 f = φ ζ ∧ ∀ φ' f', IsGermAt l ζ φ' f' → IsGermAt l ζ (φ + φ') (f + f') ∧ IsGermAt l ζ (φ * φ') (f * f')
def P1 : Prop := AZ' fun p _ _ O _ x => ∀ κ, ActsTriviallyOnFrattiniQuotient p O κ → (∀ l i j, IsBoundedHom O l → ∀ u ∈ O, ∀ ζ, Tr ζ → ∃ f ∈ ExponentialSumRing (l '' O), IsGermAt l ζ (fun ψ : CharacterSpace₂ p O => lg κ (kc O x i ψ.1 j) u) f) ∧ ∀ δ < (1 : ℝ), ∃ M : ℝ, ∀ κ', ActsTriviallyOnFrattiniQuotient p O κ' → ∀ (ψ : _ → ℂ_[p]) c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c →
  (∀ u ∈ O, ‖ψ u - 1‖ ≤ δ ∧ ‖c u‖ ≤ 1) → ∀ u ∈ O, ∀ k : ℕ, ‖c ((κ' ^ p ^ k) u) - c u - p ^ k * lg κ' c u‖ * p ^ (2 * k) ≤ M ∧ ‖lg κ c ((κ' ^ p ^ k) u) - lg κ c u‖ * p ^ k ≤ M
variable {p : ℕ} [Fact p.Prime] {Y : rfG p} {O : Subgroup Y.Q} {h : ℕ} {x : GeneratorIndex₄ h → Y.Q}
theorem syF (sy : Y.IsOpenFreeProPBasis O x) : 1 ≤ h ∧ Fr p O x := ⟨sy.2.choose_spec.2.1, sy.2.choose_spec.2.2.1⟩
theorem syT (Y : rfG p) : Y.IsOpenFreeProPBasis ⊤ Y.x := ⟨isOpen_univ, fun _ => ⟨_, trivial⟩, fun _ => rfl, Y.r1, Y.fr, rfl⟩
theorem uqS (sy : Y.IsOpenFreeProPBasis O x) (ψ c ψ' c' : Y.Q → ℂ_[p]) (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c') (e : ψ ∘ x = ψ' ∘ x) : Set.EqOn ψ ψ' O ∧ (c ∘ x = c' ∘ x → Set.EqOn c c' O) :=
  ⟨fun u m => (cocycle_eq_on_of_eq_on_generators (syF sy).2 (dp_z0 z) (dp_z0 z') (fun i => ⟨congrFun e i, rfl⟩) u m).1, fun o u m => (cocycle_eq_on_of_eq_on_generators (syF sy).2 z z' (fun i => ⟨congrFun e i, congrFun o i⟩) u m).2⟩
theorem characterDiscCoordinates_holds : CharacterDiscCoordinates := fun p _ Y _ O h x sy _ =>
  have k := exponentialLogarithm_ec_holds p Y.Q O h x Y.odd (syF sy).1 (syF sy).2
  ⟨k.1, k.2.1, fun ψ w z => iff_true_intro ⟨_, (k.2.2.2.1 ψ w z).1, (k.2.2.2.1 ψ w z).2.1, (k.2.2.2.1 ψ w z).2.2.1⟩⟩
theorem analyticFunctionConvergence_holds : AnalyticFunctionConvergence := fun p _ Y _ O h x sy _ => ringLawsAndGerms_holds p Y.Q O h x Y.odd (syF sy).1 (syF sy).2
theorem exists_padicInt_homs_detecting_frattini (sy : Y.IsOpenFreeProPBasis O x) : ∃ l : GeneratorIndex₄ h → O →* Multiplicative ℤ_[p], (∀ i, Continuous (l i) ∧ True) ∧ ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ x y : O, x * y * x⁻¹ * y⁻¹ ∈ D) → ∀ q,
      ((∀ x : O, x ^ p ∈ D) ∧ ∀ i, (p : ℤ_[p]) ∣ (l i q).toAdd) → q ∈ D := by
  obtain ⟨n, c, n1, a, b, -⟩ := exists_padicInt_coords_of_homs (hp := Y.odd) (r1 := (syF sy).1) (fr := (syF sy).2)
  have nc : ∀ i, Continuous fun u : O => n u i := fun i => (continuous_apply i).comp c.domRestrict
  refine ⟨fun i => .mk' (fun u => .ofAdd (n u i)) fun u v => congrArg Multiplicative.ofAdd (congrFun (a _ u.2 _ v.2) i), fun i => ⟨continuous_ofAdd.comp (nc i), trivial⟩, fun D d1 d2 q ⟨d3, d4⟩ => ?_⟩
  have Dn : D.Normal := ⟨fun d hd x => by simpa [mul_assoc] using D.mul_mem (d2 x d) hd⟩
  have Wc : ∀ u v : O ⧸ D, u * v = v * u := fun u v => by
    induction u using QuotientGroup.induction_on
    induction v using QuotientGroup.induction_on
    rename_i x y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    simpa [mul_assoc] using d2 y⁻¹ x⁻¹
  let _ : CommGroup (O ⧸ D) := { (inferInstance : Group (O ⧸ D)) with mul_comm := Wc }
  obtain ⟨z, e, -, dn⟩ := exists_lift_dense_closure_range (syF sy).2
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Fact (1 < p ^ 1) := ⟨Nat.one_lt_pow one_ne_zero (Fact.out : p.Prime).one_lt⟩
  let π := QuotientGroup.mk' D
  have hm : ∀ (u : O) (m : ℕ), π u ^ (m % p ^ 1) = π u ^ m := fun u m => by
    conv_rhs => rw [← Nat.div_add_mod m (p ^ 1), pow_add, pow_mul, ← map_pow π u, show π (u ^ p ^ 1) = 1 from (QuotientGroup.eq_one_iff _).2 (by simpa using d3 u), one_pow, one_mul]
  let K : O → (GeneratorIndex₄ h → ZMod (p ^ 1)) := fun u i => PadicInt.toZModPow 1 (n u i)
  have Kc : Continuous K := continuous_pi fun i => (SurfaceGroupOuterActions.A.continuous_toZModPow_reduction 1).comp (nc i)
  let τ : O →* O ⧸ D := .mk' (fun u => ∏ i, π (z i) ^ (K u i).val) fun u v => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [K, Subgroup.coe_mul, a _ u.2 _ v.2, Pi.add_apply, map_add, ZMod.val_add, hm, pow_add]
  have t : ⇑τ = π := ((continuous_of_discreteTopology (f := fun v : GeneratorIndex₄ h → ZMod (p ^ 1) => ∏ i, π (z i) ^ (v i).val)).comp Kc).ext_on dn QuotientGroup.continuous_mk
    (MonoidHom.eqOn_closure (f := τ) (g := π) (by
      rintro _ ⟨k, rfl⟩
      show ∏ i, π (z i) ^ (PadicInt.toZModPow 1 (n (z k) i)).val = π (z k)
      rw [← e, b, Finset.prod_eq_single k (fun i _ hi => by rw [Pi.single_eq_of_ne hi, map_zero, ZMod.val_zero, pow_zero]) (by simp), Pi.single_eq_same, map_one, ZMod.val_one, pow_one]))
  refine (QuotientGroup.eq_one_iff q).1 ((congrFun t q).symm.trans (show ∏ i, π (z i) ^ (K q i).val = 1 from Finset.prod_eq_one fun i _ => ?_))
  obtain ⟨w, hw⟩ := d4 i
  rw [show K q i = 0 from by
    show PadicInt.toZModPow 1 (n q i) = 0
    rw [show n q i = p * w from hw, map_mul, map_natCast, show ((p : ℕ) : ZMod (p ^ 1)) = 0 from (ZMod.natCast_eq_zero_iff _ _).2 (by simp), zero_mul], ZMod.val_zero, pow_zero]
open Multiplicative in
theorem exists_isTrivialOnFrattiniQuotient_precomposeEnd (sy : Y.IsOpenFreeProPBasis O x) {κ : MulAut Y.Q} (s : ActsTriviallyOnFrattiniQuotient p O κ) : ∃ e : O →* O, isTrivialOnFrattiniQuotient p e ∧ ∀ (c : Y.Q → ℂ_[p]) n (u : O), (precomposeEnd e ^ n) (fun v : O => c v) u = c ((κ ^ n) u) := by
  classical
  obtain ⟨l, a, b⟩ := exists_padicInt_homs_detecting_frattini sy
  let e : O →* O := (κ.toMonoidHom.comp O.subtype).codRestrict O fun u => (s.2.1 u).2 u.2
  refine ⟨e, ⟨(s.1.comp continuous_subtype_val).subtype_mk _, fun D d1 d2 d3 q => b D d1 d2 _ ⟨d3, fun i => ?_⟩⟩, fun c n => ?_⟩
  · have iso : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ norm_zC₂
    let L : Y.Q → ℂ_[p] := fun u => if m : u ∈ O then zC p (l i ⟨u, m⟩).toAdd else 0
    have hL : ∀ u : O, L u = zC p (l i u).toAdd := fun u => dif_pos u.2
    obtain ⟨v, m, k⟩ := s.2.2 q q.2
    have := k L ⟨continuousOn_const, continuousOn_iff_continuous_domRestrict.2 ((iso.continuous.comp (continuous_toAdd.comp (a i).1)).congr fun u => (hL u).symm), rfl, fun u m v n =>
      ⟨(mul_one _).symm, (hL (⟨u, m⟩ * ⟨v, n⟩)).trans (by rw [map_mul, toAdd_mul, map_add, ← hL, ← hL, Pi.one_apply, one_mul])⟩⟩
    refine ⟨(l i ⟨v, m⟩).toAdd, iso.injective ?_⟩
    rw [map_div, toAdd_div, map_sub, map_mul, map_natCast, ← hL, ← hL, ← hL]
    exact sub_eq_of_eq_add' this
  · induction n with
    | zero => exact fun _ => rfl
    | succ n i => exact fun u => by rw [pow_succ', pow_succ]; exact i (e u)
theorem hasAugmentationPowerBound_of_cocycle₂ {δ : ℝ} (d : 0 < δ) {ψ c : Y.Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (b : ∀ u ∈ O, ‖ψ u - 1‖ ≤ δ ∧ ‖c u‖ ≤ 1) : hasAugmentationPowerBound (δ⁻¹ + 1) δ fun v : O => c v := by
  refine ⟨z.2.1.domRestrict, fun l y => ?_⟩
  obtain ⟨α, β, a1, a2, e⟩ : ∃ α β : ℂ_[p], ‖α‖ ≤ δ⁻¹ * δ ^ l.length ∧ ‖β‖ ≤ δ ^ l.length ∧ ∀ y : O, IteratedDifference₂ l (fun v : O => c v) y = α + β * c y := by
    induction l with
    | nil => exact ⟨0, 1, by simpa using d.le, by simp, fun y => by simp [IteratedDifference₂]⟩
    | cons u l i =>
      obtain ⟨α, β, -, a2, e⟩ := i
      refine ⟨β * c u, β * (ψ u - 1), ?_, ?_, fun y => by simp only [IteratedDifference₂, e, Subgroup.coe_mul, (z.2.2.2 _ u.2 _ y.2).2]; ring⟩
      · rw [norm_mul, List.length_cons, pow_succ', inv_mul_cancel_left₀ d.ne']
        exact (mul_le_of_le_one_right (norm_nonneg _) (b _ u.2).2).trans a2
      · rw [norm_mul, List.length_cons, pow_succ]
        exact mul_le_mul a2 (b _ u.2).1 (norm_nonneg _) (by positivity)
  rw [e, add_mul, one_mul]
  exact (norm_add_le _ _).trans (add_le_add a1 ((norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (b _ y.2).2).trans a2)))
theorem log_convergence_rate_bound (sy : Y.IsOpenFreeProPBasis O x) (δ : ℝ) (d : δ < 1) : ∃ M : ℝ, ∀ κ κ', ActsTriviallyOnFrattiniQuotient p O κ → ActsTriviallyOnFrattiniQuotient p O κ' → ∀ (ψ : _ → ℂ_[p]) c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → (∀ u ∈ O, ‖ψ u - 1‖ ≤ δ ∧ ‖c u‖ ≤ 1) → ∀ u ∈ O, ∀ k : ℕ,
    ‖((p : ℂ_[p]) ^ k)⁻¹ * (c ((κ' ^ p ^ k) u) - c u) - lg κ' c u‖ * p ^ k ≤ M ∧ ‖lg κ c ((κ' ^ p ^ k) u) - lg κ c u‖ * p ^ k ≤ M := by
  have ⟨p0, p1⟩ := SurfaceGroupOuterActions.A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)
  wlog r : ‖(p : ℂ_[p])‖ ≤ δ generalizing δ
  · obtain ⟨M, b⟩ := this _ p1 le_rfl
    exact ⟨M, fun κ κ' s s' ψ c z w => b κ κ' s s' ψ c z fun u m => ⟨(w u m).1.trans (not_le.1 r).le, (w u m).2⟩⟩
  obtain ⟨C, C', H⟩ := p1_log (G := O) d r
  refine ⟨max (C' * (δ⁻¹ + 1)) (C * (C * (δ⁻¹ + 1))), fun κ κ' s s' ψ c z w u m k => ?_⟩
  have a := hasAugmentationPowerBound_of_cocycle₂ ((norm_pos_iff.2 p0).trans_le r) z w
  have K : ∀ {κ : MulAut Y.Q}, ActsTriviallyOnFrattiniQuotient p O κ → _ := fun {κ} s => (exists_isTrivialOnFrattiniQuotient_precomposeEnd sy s).imp fun e he => And.intro he.2 (And.intro (H e he.1).1 ((H e he.1).2 _ _
    (fun k (v : O) => ((p : ℂ_[p]) ^ k)⁻¹ * (c ((κ ^ p ^ k) v) - c v)) a fun k => funext fun v => by rw [← he.2 c]; rfl))
  obtain ⟨-, -, -, b, -⟩ := K s
  obtain ⟨e, e1, e2, -, e3⟩ := K s'
  have q : (0 : ℝ) < p ^ k := pow_pos (one_pos.trans rw_p1) k
  have t := (e2 k _ _ b).2 [] ⟨u, m⟩
  have t' := e3 k ⟨u, m⟩
  rw [padicComplex_norm_prime₆, inv_pow] at t t'
  refine ⟨((le_mul_inv_iff₀ q).1 t').trans (le_max_left _ _), ((le_mul_inv_iff₀ q).1 ?_).trans (le_max_right _ _)⟩
  rw [← e1 (lg κ c) _ ⟨u, m⟩]
  exact t.trans_eq (by simp only [List.length_nil]; ring)
theorem j_p1 : P1 := by
  intro p _ Y S O h x sy ch κ sm
  have p1 := rw_p1 (p := p)
  have p0 := (SurfaceGroupOuterActions.A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)).1
  refine ⟨fun l i j hb u m ζ t => ?_, fun δ d => (log_convergence_rate_bound sy δ d).imp fun M H κ' s ψ c z w u m k => (H κ κ' sm s ψ c z w u m k).imp_left fun a => Eq.trans_le ?_ a⟩
  swap
  · rw [← mul_inv_cancel_left₀ (pow_ne_zero k p0) (_ - c u), ← mul_sub, norm_mul, norm_pow, padicComplex_norm_prime₆, inv_mul_cancel_left₀ (pow_ne_zero k p0), two_mul, pow_add, inv_pow]
    field_simp
  have ri := rowsStatement_holds p
  obtain ⟨X, A⟩ : Nonempty (Σ X : ClosedCurveField p, Cu X Y.Q) := by
    obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
    have : Algebra.IsAlgebraic (Polynomial (Qb p)) (RatFunc (Qb p)) := IsLocalization.isAlgebraic _ (nonZeroDivisors _)
    have dm : Algebra.trdeg (Qb p) (AlgebraicClosure (RatFunc (Qb p))) = 1 := by
      rw [← trdeg_add_eq (Qb p) (RatFunc (Qb p)), ← trdeg_add_eq (Qb p) (Polynomial (Qb p)) (A := RatFunc (Qb p)), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, trdeg_eq_zero]
      simp
    let X : ClosedCurveField p := { Ω := AlgebraicClosure (RatFunc (Qb p)), ζ := ζ, ep := hζ, dim := dm }
    obtain ⟨t, tr⟩ : ∃ t : X.Ω, Transcendental (Qb p) t := ⟨_, (transcendental_algebraMap_iff (algebraMap (RatFunc (Qb p)) _).injective).2 RatFunc.transcendental_X⟩
    exact ⟨X, t, {0}, X.PointwiseFixingSubgroup (insert t X.ConstantField₃), 1, ⟨tr, Set.finite_singleton _, Fx_le_Fx_of_subset (Set.subset_insert _ _), rfl, fun _ _ _ _ => (mul_one _).symm,
      fun _ _ => ⟨{t}, Set.finite_singleton _, fun _ a => ⟨a, fun i => i.elim0⟩⟩, fun _ _ _ a _ => ⟨a, rfl⟩⟩, Fx_le_Fx_of_subset (by simp), Set.singleton_nonempty _, fun _ _ _ _ => (mul_one _).symm,
      fun N => ⟨∅, Set.finite_empty, fun _ _ => N.one_mem⟩, fun _ _ _ _ _ => rfl⟩
  have la := (ri X Y.odd _ A O h x (syF sy).1 (syF sy).2).1 j
  have kz : ∀ ψ : CharacterSpace₂ p O, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 (kc O x i ψ.1 j) ∧ ∀ u ∈ O, ‖kc O x i ψ.1 j u‖ ≤ 1 := fun ψ =>
    have k := (exponentialLogarithm_ec_holds p Y.Q O h x Y.odd (syF sy).1 (syF sy).2).2.2.2.1 ψ.1 (Pi.single j 1) ψ.2.1
    ⟨k.1, fun u m => (k.2.2.1 u m).trans (by simp [Pi.norm_single])⟩
  obtain rfl := sy.2.choose_spec.2.2.2
  have km : ∀ k : ℕ, (κ ^ k) u ∈ (⊤ : Subgroup Y.Q) := fun k => by
    induction k with
    | zero => exact m
    | succ k a => rw [pow_succ']; exact (sm.2.1 _).2 a
  have G := p1_germ (φ := fun ψ : CharacterSpace₂ p ⊤ => lg κ (kc ⊤ x i ψ.1 j) u) hb (fun n => by
    obtain ⟨δ, d, hδ⟩ := p1_root (p := p) (n + 2)
    obtain ⟨M, H⟩ := log_convergence_rate_bound sy δ d
    refine levelPoint_uniform_limit_series_expansion (φ := fun _ ψ => lg κ (kc ⊤ x i ψ.1 j) u) hb (fun k =>
      let ⟨_, W⟩ := wt_zero_of_mem_la hb ((AnalyticFunctionAlgebra₂ p ⊤).smul_mem (sub_mem (la _ (km (p ^ k))) (la u m)) ((p : ℂ_[p]) ^ k)⁻¹); let ⟨_, a, f, _, _, hR, bd, e⟩ := W n
      ⟨_, inferInstance, a, f, fun k => overconvergent_of_bound (bd k) hR, fun z ψ o => (e z ψ o).1⟩) (ε := fun k => |M| * (p : ℝ)⁻¹ ^ k)
      (fun a b c => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ p1.le) c) (abs_nonneg M))
      (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1)).const_mul |M|) fun k z ψ o => ?_
    rw [inv_pow, le_mul_inv_iff₀ (by positivity)]
    refine (H κ κ sm sm _ _ (kz ψ).1 (fun v a => ⟨hδ _ ?_, (kz ψ).2 v a⟩) u m k).1.trans (le_abs_self M)
    rw [o.2 v a, exp_norm ex_holds₂ Y.odd norm_one.le (norm_prime_pow_mul_mul_le_inv o.1 (hb.2 v a))]
    exact norm_prime_pow_mul_mul_le_inv o.1 (hb.2 v a)) t
  obtain ⟨_, _, _, _, -, g⟩ := G 0
  refine ⟨_, Subring.subset_closure fun R => ?_, g⟩
  obtain ⟨s, a, f', M, b, g'⟩ := G R
  exact ⟨s, a, f', M, b, gj_unique hb g g'⟩
end ProPGrothendieck.HyperbolicCurves.MetabelianOpenCurves
