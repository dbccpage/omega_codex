import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.EndKummerBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.KummerRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles Polynomial
open scoped Pointwise

section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {c : AnnulusChart X} (M : CompletedChartRing c) (D : Derivation (Qb p) X.Ω X.Ω)

def k2_P (f : X.Ω) : Prop := f ≠ 0 ∧ ∃ (r : ℕ → X.Ω) (k : X.Au → ℤ_[p]) (u : M.A), r 0 = f ∧ (∀ m, r (m + 1) ^ p = r m ∧ r m ∈ c.Rb ∧ (r m)⁻¹ ∈ c.Rb) ∧
  c.τ 0 * D f / f ∈ c.Rb ∧ ModelElementCondition c M (M.j (c.τ 0 * D f / f)) ∧
    ∀ s : c.G, s.1 ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → X.Km r s (k s) ∧ M.k (zC p (k s)) = s • u - u + (c.κ s : ℚ_[p]) • M.j (c.τ 0 * D f / f)

theorem kummer_exponent_mul {r r' : ℕ → X.Ω} {s : X.Au} {a b : ℤ_[p]} (h : X.Km r s a) (k : X.Km r' s b) : X.Km (fun m => r m * r' m) s (a + b) :=
  km_iff_apply_eq_rootOfUnityPadicPow_mul.2 fun m => by
    show s (r m * r' m) = X.c (rootOfUnityPadicPow X m (a + b)) * (r m * r' m)
    rw [map_mul, km_iff_apply_eq_rootOfUnityPadicPow_mul.1 h m, km_iff_apply_eq_rootOfUnityPadicPow_mul.1 k m, rootOfUnityPadicPow_add, map_mul]; ring

theorem kummer_exponent_inv {r : ℕ → X.Ω} {s : X.Au} {a : ℤ_[p]} (h : X.Km r s a) : X.Km (fun m => (r m)⁻¹) s (-a) :=
  km_iff_apply_eq_rootOfUnityPadicPow_mul.2 fun m => by
    show s (r m)⁻¹ = X.c (rootOfUnityPadicPow X m (-a)) * (r m)⁻¹
    have e := rootOfUnityPadicPow_add (X := X) m a (-a)
    rw [add_neg_cancel, rootOfUnityPadicPow_zero] at e
    rw [map_inv₀, km_iff_apply_eq_rootOfUnityPadicPow_mul.1 h m, mul_inv, eq_inv_of_mul_eq_one_right e.symm, map_inv₀]

theorem scaled_logDeriv_mul {f g : X.Ω} (hf : f ≠ 0) (hg : g ≠ 0) : c.τ 0 * D (f * g) / (f * g) = c.τ 0 * D f / f + c.τ 0 * D g / g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem scaled_logDeriv_inv {f : X.Ω} (hf : f ≠ 0) : c.τ 0 * D f⁻¹ / f⁻¹ = -(c.τ 0 * D f / f) := by
  have e := D.leibniz (a := f) (b := f⁻¹)
  rw [mul_inv_cancel₀ hf, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e
  have e' : f * D f⁻¹ = -(f⁻¹ * D f) := eq_neg_of_add_eq_zero_left e.symm
  rw [div_inv_eq_mul, mul_assoc, mul_comm (D f⁻¹) f, e', div_eq_mul_inv]
  ring

theorem k2_mul {f g : X.Ω} (hf : k2_P M D f) (hg : k2_P M D g) : k2_P M D (f * g) := by
  obtain ⟨f0, r, k, u, r0, hr, hb, hG, hs⟩ := hf
  obtain ⟨g0, r', k', u', r0', hr', hb', hG', hs'⟩ := hg
  refine ⟨mul_ne_zero f0 g0, fun m => r m * r' m, fun s => k s + k' s, u + u', by show r 0 * r' 0 = f * g; rw [r0, r0'],
    fun m => ⟨by show (r (m + 1) * r' (m + 1)) ^ p = r m * r' m; rw [mul_pow, (hr m).1, (hr' m).1],
      (boundedUnramifiedSubring c).mul_mem (hr m).2.1 (hr' m).2.1, by show (r m * r' m)⁻¹ ∈ c.Rb; rw [mul_inv]; exact (boundedUnramifiedSubring c).mul_mem (hr m).2.2 (hr' m).2.2⟩,
    ?_, ?_, fun s hs0 => ⟨kummer_exponent_mul (hs s hs0).1 (hs' s hs0).1, ?_⟩⟩
  · rw [scaled_logDeriv_mul D f0 g0]; exact (boundedUnramifiedSubring c).add_mem hb hb'
  · rw [scaled_logDeriv_mul D f0 g0, boundedUnramifiedMap_add M hb hb']; exact (galoisFixedSubring M).add_mem hG hG'
  · rw [scaled_logDeriv_mul D f0 g0, boundedUnramifiedMap_add M hb hb', map_add, map_add, (hs s hs0).2, (hs' s hs0).2, smul_add, smul_add]; abel

theorem k2_inv {f : X.Ω} (hf : k2_P M D f) : k2_P M D f⁻¹ := by
  obtain ⟨f0, r, k, u, r0, hr, hb, hG, hs⟩ := hf
  refine ⟨inv_ne_zero f0, fun m => (r m)⁻¹, fun s => -k s, -u, by show (r 0)⁻¹ = f⁻¹; rw [r0],
    fun m => ⟨by show (r (m + 1))⁻¹ ^ p = (r m)⁻¹; rw [inv_pow, (hr m).1], (hr m).2.2,
      by show (r m)⁻¹⁻¹ ∈ c.Rb; rw [inv_inv]; exact (hr m).2.1⟩, ?_, ?_, fun s hs0 => ⟨kummer_exponent_inv (hs s hs0).1, ?_⟩⟩
  · rw [scaled_logDeriv_inv D f0]; exact (boundedUnramifiedSubring c).neg_mem hb
  · rw [scaled_logDeriv_inv D f0, boundedUnramifiedMap_neg M hb]; exact (galoisFixedSubring M).neg_mem hG
  · rw [scaled_logDeriv_inv D f0, boundedUnramifiedMap_neg M hb, map_neg, map_neg, (hs s hs0).2, smul_neg, smul_neg]; abel

theorem k2_root_bd (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {x y : X.Ω} {n : ℕ} (hn : n ≠ 0) (e : x ^ n = y) (h : ∃ M, c.Bd y M) : ∃ M, c.Bd x M := by
  obtain ⟨M0, hM⟩ := h
  refine ⟨max 1 M0, bas_Bd_of_pow ev hp hn (zero_le_one.trans (le_max_left _ _)) ?_⟩
  rw [e]
  exact chart_Bd_mono hM ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hn))

theorem k2_lin (w : W0) (dl : DL) (hp : p ≠ 2) (hD : D (c.τ 0) = 1) {a b : Qb p} {g : X.Ω} (hg : g = X.c a + X.c b * c.τ 0) (n : g ≠ 0)
    (i : g⁻¹ ∈ c.Rb) : k2_P M D g := by
  obtain ⟨r, r0, h⟩ := exists_rootTower (X := X) g
  have e : r 0 = X.c a + X.c b * c.τ 0 := r0.trans hg
  have n' : r 0 ≠ 0 := by rw [r0]; exact n
  have i' : (r 0)⁻¹ ∈ c.Rb := by rw [r0]; exact i
  have hp0 : ∀ m, p ^ m ≠ 0 := fun m => pow_ne_zero m (Fact.out : p.Prime).ne_zero
  have ev := W0.ev w
  have gR : g ∈ c.Rb := by rw [hg]; exact (boundedUnramifiedSubring c).add_mem (const_mem_Rb a) ((boundedUnramifiedSubring c).mul_mem (const_mem_Rb b) tau_zero_mem_Rb)
  have hq : ∀ x : Qb p, X.c x ∈ (Qb p)⟮c.τ 0⟯ := fun x => IntermediateField.algebraMap_mem _ x
  have gq : g ∈ (Qb p)⟮c.τ 0⟯ := by rw [hg]; exact add_mem (hq a) (mul_mem (hq b) (mem_adjoin_simple_self _ _))
  have dg : D g = X.c b := by
    rw [hg, map_add, Derivation.leibniz, hD, c_eq_algebraMap₂ a, c_eq_algebraMap₂ b, Derivation.map_algebraMap, Derivation.map_algebraMap]
    simp
  have ld : c.τ 0 * D g / g = X.c b * c.τ 0 / r 0 := by rw [dg, r0, mul_comm]
  have lR : X.c b * c.τ 0 / r 0 ∈ c.Rb := by
    rw [div_eq_mul_inv]; exact (boundedUnramifiedSubring c).mul_mem ((boundedUnramifiedSubring c).mul_mem (const_mem_Rb b) tau_zero_mem_Rb) i'
  have lq : X.c b * c.τ 0 / r 0 ∈ (Qb p)⟮c.τ 0⟯ := by
    rw [r0]; exact div_mem (mul_mem (hq b) (mem_adjoin_simple_self _ _)) gq
  obtain ⟨u, hu⟩ := dl p X hp c M r a b h e n' i'
  have om := root_tower_mem_of_inv_mem ev hp h e n' i'
  have bd : ∀ m, ∃ B, c.Bd (r m) B := fun m => k2_root_bd ev hp (hp0 m) (rootTower_pow_pow_eq_initial h m) (by rw [r0]; exact gR.2)
  have bdi : ∀ m, ∃ B, c.Bd (r m)⁻¹ B := fun m => k2_root_bd ev hp (hp0 m) (by rw [inv_pow, rootTower_pow_pow_eq_initial h m]) i'.2
  refine ⟨n, r, fun s => Classical.epsilon (X.Km r s), u, r0, fun m => ⟨h m, ⟨om m, bd m⟩, ⟨(unramifiedSubfield c).inv_mem (om m : r m ∈ unramifiedSubfield c), bdi m⟩⟩,
    by rw [ld]; exact lR, by rw [ld]; exact gf_j_of_mem_adjoin M lR lq, fun s hs => ?_⟩
  have fix : s.1 (r 0) = r 0 := apply_eq_self_of_mem_adjoin (mem_fx_insert_tau_iff.2 ⟨s.2, hs⟩) (by rw [r0]; exact gq)
  have km := Classical.epsilon_spec (exists_kummer_exponent h n' fix)
  exact ⟨km, by rw [ld]; exact hu s hs _ km⟩

theorem k2_const (w : W0) (dl : DL) (hp : p ≠ 2) (hD : D (c.τ 0) = 1) {l : Qb p} (l0 : l ≠ 0) : k2_P M D (X.c l) :=
  k2_lin M D w dl hp hD (a := l) (b := 0) (by rw [map_zero, zero_mul, add_zero]) ((map_ne_zero X.c).2 l0)
    (by rw [← map_inv₀]; exact const_mem_Rb _)

theorem k2_lin_inv (hg : c.g = Polynomial.X) {α : Qb p} (h : ‖α‖ ≠ 1) : (c.τ 0 - X.c α)⁻¹ ∈ c.Rb := by
  refine ⟨mem_Om_of_mem_adjoin_tau (inv_mem (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ α))), 1, fun V hV => ?_⟩
  have v := hV.1
  have hz : ‖X.ev V (c.τ 0)‖ = 1 := by
    have k : X.ev V (c.τ 0) ∈ c.Z := hV.2.2
    rw [chart_domain_eq_unit_circle c hg] at k; exact k
  have m : c.τ 0 - X.c α ∈ V := sub_mem hV.2.1 (c_mem_valuationSubring v α)
  have e : X.ev V (c.τ 0 - X.c α) = X.ev V (c.τ 0) - α := by rw [place_ev_sub v hV.2.1 (c_mem_valuationSubring v α), placeValue_const v]
  have n1 : 1 ≤ ‖X.ev V (c.τ 0) - α‖ := by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hz]; exact fun k => h k.symm), hz]
    exact le_max_left _ _
  have n0 : X.ev V (c.τ 0 - X.c α) ≠ 0 := by
    rw [e]; intro k; rw [k, norm_zero] at n1; linarith
  obtain ⟨mi, ei⟩ := inv_mem_and_ev_inv v m n0
  refine ⟨mi, ?_⟩
  rw [ei, norm_inv, e]
  exact inv_le_one_of_one_le₀ n1

theorem k2_prod (w : W0) (dl : DL) (hp : p ≠ 2) (hD : D (c.τ 0) = 1) (hg : c.g = Polynomial.X) (s : Multiset (Qb p)) (h : ∀ α ∈ s, ‖α‖ ≠ 1) :
    k2_P M D (s.map fun α => c.τ 0 - X.c α).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using k2_const M D w dl hp hD (l := 1) one_ne_zero
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine k2_mul M D (k2_lin M D w dl hp hD (a := -a) (b := 1) (by rw [map_neg, map_one, one_mul]; ring)
      (fun e => c.tr (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, (sub_eq_zero.1 e).symm⟩)) (k2_lin_inv hg (h a (Multiset.mem_cons_self a s))))
      (ih fun α hα => h α (Multiset.mem_cons_of_mem hα))

theorem k2_off (w : W0) (hp : p ≠ 2) (hg : c.g = Polynomial.X) {P Q : (Qb p)[X]} (cp : IsCoprime P Q) (q0 : Q ≠ 0)
    (f0 : aeval (c.τ 0) P / aeval (c.τ 0) Q ≠ 0) (b1 : c.Bd (aeval (c.τ 0) P / aeval (c.τ 0) Q) 1)
    (b2 : c.Bd (aeval (c.τ 0) P / aeval (c.τ 0) Q)⁻¹ 1) {α : Qb p} (hα : P.eval α = 0) : ‖α‖ ≠ 1 := by
  intro h1
  obtain ⟨V, hV⟩ := ((W0.ev w p X hp).2 (c.τ 0) c.tr).2.1 α |>.1
  have e1 : X.ev V (c.τ 0) = α := hV.2.2
  have hY : V ∈ c.Y := ⟨hV.1, hV.2.1, by show X.ev V (c.τ 0) ∈ c.Z; rw [chart_domain_eq_unit_circle c hg, e1]; exact h1⟩
  have m1 := (b1 V hY).1
  have m2 := (b2 V hY).1
  have hq := denom_eval_ne_zero_of_mem_place c.tr hV.1 hV.2.1 q0 cp m1
  have v := (value_aeval_div hV.1 hV.2.1 P hq).2
  rw [e1, hα, zero_div] at v
  have k := place_ev_mul hV.1 m1 m2
  rw [mul_inv_cancel₀ f0, placeValue_one hV.1, v, zero_mul] at k
  exact one_ne_zero k

theorem k2_main (w : W0) (dl : DL) (hp : p ≠ 2) (hD : D (c.τ 0) = 1) (hg : c.g = Polynomial.X) {f : X.Ω} (hf : f ∈ (Qb p)⟮c.τ 0⟯)
    (b1 : c.Bd f 1) (b2 : c.Bd f⁻¹ 1) (f0 : f ≠ 0) : k2_P M D f := by
  obtain ⟨P, Q, qm, cp, rfl⟩ := exists_monic_coprime_aeval_div c.tr hf
  have q0 : Q ≠ 0 := qm.ne_zero
  have p0 : P ≠ 0 := by rintro rfl; exact f0 (by simp)
  have fac : ∀ R : (Qb p)[X], aeval (c.τ 0) R = X.c R.leadingCoeff * (R.roots.map fun α => c.τ 0 - X.c α).prod := fun R => by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := R))]
    simp only [map_mul, aeval_C, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, aeval_X, c_eq_algebraMap₂]
  have rP : ∀ α ∈ P.roots, ‖α‖ ≠ 1 := fun α hα => k2_off w hp hg cp q0 f0 b1 b2 ((mem_roots p0).1 hα).eq_zero
  have rQ : ∀ α ∈ Q.roots, ‖α‖ ≠ 1 := fun α hα => k2_off w hp hg cp.symm p0 (by rw [← inv_div]; exact inv_ne_zero f0)
    (by rw [← inv_div]; exact b2) (by rw [inv_div]; exact b1) ((mem_roots q0).1 hα).eq_zero
  rw [fac P, fac Q, div_eq_mul_inv]
  exact k2_mul M D (k2_mul M D (k2_const M D w dl hp hD (leadingCoeff_ne_zero.2 p0)) (k2_prod M D w dl hp hD hg _ rP))
    (k2_inv M D (k2_mul M D (k2_const M D w dl hp hD (leadingCoeff_ne_zero.2 q0)) (k2_prod M D w dl hp hD hg _ rQ)))
end

theorem kodairaSpencer_K2 : W0 → DL → K2 := by
  intro w dl p _ X hp c M f D hg hf b1 b2 f0 hD
  exact (k2_main M D w dl hp hD hg hf b1 b2 f0).2

end ProPGrothendieck.SurfaceActionWeightCriterion
