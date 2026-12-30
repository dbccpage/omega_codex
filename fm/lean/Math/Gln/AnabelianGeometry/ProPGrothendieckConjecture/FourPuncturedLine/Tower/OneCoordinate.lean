import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.MarkedCurveFamilies.ImageOfPlace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LineFamily.LocallyFiniteOrder

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch ProPGrothendieck.SurfaceActionWeightCriterion Polynomial IntermediateField Multiplicative
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
theorem valuation_aeval_eq_pow_rootMultiplicity₆ {L : Type} [Field L] [Algebra k L] (O : Place k L) {u : L} {a : k} (h : congruentToConstant O.1 u a) {F : k[X]} (F0 : F ≠ 0) :
    O.1.valuation (aeval u F) = O.1.valuation (u - algebraMap k L a) ^ rootMultiplicity a F := by
  have ev : ∀ H : k[X], congruentToConstant O.1 (aeval u H) (H.eval a) := fun H => by
    induction H using Polynomial.induction_on' with
    | add f g i j =>
      unfold congruentToConstant at *
      rw [map_add, eval_add, map_add, add_sub_add_comm]
      exact Valuation.map_add_lt _ i j
    | monomial n c =>
      rw [aeval_monomial, eval_monomial]
      exact congruentToConstant_mul O.2.1 (by simp [congruentToConstant]) (congruentToConstant_pow O.2.1 h n)
  obtain ⟨H, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F F0 a
  conv_lhs => rw [e]
  rw [map_mul, map_mul, congruentToConstant_valuation_eq_one O.2.1 (fun z => n (dvd_iff_isRoot.2 z)) (ev H)]
  simp
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] (T : BranchedGaloisCover k Q)
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] in
theorem tower_action_smul (d : Q) (c : k) (z : T.KK) : T.af d (c • z) = c • T.af d z := by simp [Algebra.smul_def, T.lin.1]
theorem eigenvalue_eq_one_of_unit_at_fixed_place (O : Place k T.KK) {d : Q} (m : MapsPlaceTo T.af d O O) {y : T.KK} {a : k} {n : ℕ} (n0 : n ≠ 0) (h : O.1.valuation (y ^ n) = 1) (e : T.af d y = a • y) : a = 1 := by
  rw [map_pow, pow_eq_one_iff_left n0] at h
  obtain ⟨N, n1, n2⟩ := exists_isOpen_mem_fixed T y
  obtain ⟨_, -, -, -, s⟩ := valuation_discrete_and_congruentToConstant T O N n1
  obtain ⟨r, hr⟩ := (s _ n2).2.2 ((O.1.valuation_le_one_iff _).1 h.le)
  have r0 : r ≠ 0 := by rintro rfl; simp [congruentToConstant, h] at hr
  have e3 : congruentToConstant O.1 (T.af d y) r := by
    have := (valuation_map_lt_one_iff_of_comap_eq₂ (T.af d : T.KK →+* T.KK) (SetLike.ext fun z => (m z).symm) _).2 hr
    rwa [RingHom.coe_coe, map_sub, T.lin.1] at this
  have e4 := congruentToConstant_mul O.2.1 e3 (congruentToConstant_inv O.2.1 r0 hr).2
  rw [e, Algebra.smul_def, mul_inv_cancel₀ r0, mul_inv_cancel_right₀ (congruentToConstant_inv O.2.1 r0 hr).1] at e4
  exact eq_of_congruentToConstant_algebraMap O.2.1 e4
theorem exists_unit_eigenvector_of_trivial_on_stabilizer (χ : Q →* k) (o : IsOpen (χ.ker : Set Q)) (O : Place k T.KK) (h : ∀ d, MapsPlaceTo T.af d O O → χ d = 1) :
    ∃ w, O.1.valuation w = 1 ∧ ∀ d, T.af d w = χ d • w := by
  classical
  have : CompactSpace χ.ker := isCompact_iff_compactSpace.1 (χ.ker.isClosed_of_isOpen o).isCompact
  obtain ⟨-, o2, o3⟩ := place_orbits_holds k _ χ.ker T.KK (T.af.comp χ.ker.subtype) _ ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩ (level_is_fixed_field_of_subgroup T χ.ker)
  obtain ⟨_, _, _, _, -⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 _ o).1
  obtain ⟨V, hV⟩ := o2 O
  obtain ⟨f, -, -, hf⟩ := SurfaceActionLimitTower.C.exists_single_pole_of_order V _ (Nat.lt_succ_self _)
  have f1 : 1 < O.1.valuation f.1 := not_le.1 fun a => (hf V).2 rfl (hV ▸ (O.1.valuation_le_one_iff _).1 a)
  have f2 : ∀ q ∉ χ.ker, T.af q f.1 ∈ O.1 := fun q hq => by
    by_contra a
    obtain ⟨W, hW⟩ := o2 (MarkedSurfaceGroups.placeImage₃ id (T.af q) (T.lin.1 q) O)
    obtain rfl := (hf W).1 (hW ▸ a)
    obtain ⟨d, hd⟩ := (o3 _ _).1 (hV.trans hW.symm)
    have := h (q * d.1) (quo_mul (af := T.af) hd fun _ => Iff.rfl)
    rw [map_mul, d.2, mul_one] at this
    exact hq this
  have : Finite (Q ⧸ χ.ker) := Subgroup.quotient_finite_of_isOpen _ o
  have := Fintype.ofFinite (Q ⧸ χ.ker)
  have key : ∀ ψ : Q →* k, χ.ker ≤ ψ.ker → ∃ w, O.1.valuation w = O.1.valuation f.1 ∧ ∀ d, T.af d w = ψ d • w := fun ψ l => by
    let G : Q ⧸ χ.ker → T.KK := fun c => ψ c.out⁻¹ • T.af c.out f.1
    have g : ∀ q : Q, G q = ψ q⁻¹ • T.af q f.1 := fun q => by
      obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul χ.ker q
      simp only [G]
      rw [e, branchedGaloisCover_action_mul, (tower_mem_fixedField_iff T _ _).1 f.2 _ n.2, mul_inv_rev, map_mul, l (inv_mem n.2), one_mul]
    refine ⟨∑ c, G c, ?_, fun d => ?_⟩
    · have g1 : G 1 = f.1 := by simpa using g 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1), g1]
      refine Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt ((O.1.valuation_le_one_iff _).2 (sum_mem fun c m => ?_)) f1)
      simp only [G, Algebra.smul_def]
      exact mul_mem (O.2.1 _) (f2 _ fun a => (Finset.mem_erase.1 m).1 (c.out_eq'.symm.trans ((QuotientGroup.eq_one_iff _).2 a)))
    · rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft (d : Q ⧸ χ.ker)) G, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective c
      show _ = ψ d • G (d * q : Q)
      rw [g, g, tower_action_smul, branchedGaloisCover_action_mul, smul_smul, mul_comm, ← map_mul]
      simp
  obtain ⟨w, w1, w2⟩ := key χ le_rfl
  obtain ⟨t, t1, t2⟩ := key 1 fun _ _ => rfl
  refine ⟨w / t, by rw [map_div₀, w1, t1, div_self (zero_lt_one.trans f1).ne'], fun d => ?_⟩
  rw [map_div₀, w2, t2, MonoidHom.one_apply, one_smul, smul_div_assoc]
theorem exists_root_eigenvector_of_ramified_two_points (χ : Q →* k) (o : IsOpen (χ.ker : Set Q)) {u : T.KK} (hu : Transcendental k u) (h : k⟮u⟯ = fx k T.af ⊤) (a : k) {n : ℕ} (n0 : n ≠ 0) (c : ∀ d, χ d ^ n = 1)
    (hO : ∀ (O : Place k T.KK) b, b ≠ a → congruentToConstant O.1 u b → ∀ d, MapsPlaceTo T.af d O O → χ d = 1) :
    ∃ (y : T.KK) (e : ℕ), y ^ n = (u - algebraMap k _ a) ^ e ∧ ∀ d, T.af d y = χ d • y := by
  have nz : ∀ F : k[X], F ≠ 0 → aeval u F ≠ 0 := fun F a b => hu ⟨F, a, b⟩
  have nb : ∀ b, u - algebraMap k _ b ≠ 0 := fun b => by simpa using nz _ (X_sub_C_ne_zero b)
  have fx' : ∀ (F : k[X]) d, T.af d (aeval u F) = aeval u F := fun F => (tower_mem_fixedField_top_iff T _).1 (h ▸ algebra_adjoin_le_adjoin k _ (aeval_mem_adjoin_singleton k u))
  have fr : ∀ z ≠ 0, (∀ d, T.af d z = z) → ∃ A B : k[X], A ≠ 0 ∧ B ≠ 0 ∧ z * aeval u B = aeval u A := fun z z0 f => by
    obtain ⟨A, B, rfl⟩ := (mem_adjoin_simple_iff k z).1 (h ▸ (tower_mem_fixedField_top_iff T z).2 f)
    have := div_ne_zero_iff.1 z0
    exact ⟨A, B, by rintro rfl; simp at this, by rintro rfl; simp at this, div_mul_cancel₀ _ this.2⟩
  have pl : ∀ b ≠ a, ∃ (O : Place k T.KK) (w : T.KK), congruentToConstant O.1 u b ∧ O.1.valuation w = 1 ∧ ∀ d, T.af d w = χ d • w := fun b ba => by
    obtain ⟨O, m⟩ : ∃ O : Place k T.KK, (u - algebraMap k _ b)⁻¹ ∉ O.1 := by
      by_contra! f
      obtain ⟨r, e⟩ := SurfaceActionLimitTower.C.exists_algebraMap_eq_of_forall_mem_place _ f
      exact nb (r⁻¹ + b) (by simp [e])
    have s : congruentToConstant O.1 u b := (valuation_lt_one_iff_eq_zero_or_inv_not_mem₂ _).2 (.inr m)
    exact ⟨O, (exists_unit_eigenvector_of_trivial_on_stabilizer T χ o O (hO O b ba s)).imp fun _ e => ⟨s, e⟩⟩
  have c0 : ∀ d, algebraMap k T.KK (χ d) ≠ 0 := fun d => by simpa using ne_zero_pow n0 (c d ▸ one_ne_zero)
  suffices ∀ j (F : k[X]) (y : T.KK), F.natDegree = j → F ≠ 0 → y ^ n = aeval u F → (∀ d, T.af d y = χ d • y) →
      ∃ (y : T.KK) (e : ℕ), y ^ n = (u - algebraMap k _ a) ^ e ∧ ∀ d, T.af d y = χ d • y by
    obtain ⟨O, w, -, w1, w2⟩ := pl (a + 1) (by simp)
    obtain ⟨A, B, A0, B0, e⟩ := fr (w ^ n) (pow_ne_zero _ (by rintro rfl; simp at w1)) fun d => by rw [map_pow, w2, _root_.smul_pow, c, one_smul]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
    exact this _ (A * B ^ n) (w * aeval u B) rfl (mul_ne_zero A0 (pow_ne_zero _ B0)) (by rw [map_mul, ← e, map_pow, Nat.succ_eq_add_one]; ring)
      fun d => by rw [map_mul, w2, fx', smul_mul_assoc]
  intro j
  induction j using Nat.strong_induction_on with | _ j ih => ?_
  intro F y hj F0 e hy
  by_cases r : ∃ b ≠ a, F.IsRoot b
  · obtain ⟨b, ba, r⟩ := r
    obtain ⟨O, w, s, w1, w2⟩ := pl b ba
    obtain ⟨A, B, A0, B0, e'⟩ := fr (y / w) (div_ne_zero (ne_zero_pow n0 (e ▸ nz F F0)) (by rintro rfl; simp at w1)) fun d => by
      rw [map_div₀, hy, w2, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ (c0 d)]
    have v := congrArg (fun z => O.1.valuation z ^ n) e'
    simp only [map_mul, map_div₀, w1, div_one, mul_pow] at v
    rw [← map_pow, e, valuation_aeval_eq_pow_rootMultiplicity₆ O s F0, valuation_aeval_eq_pow_rootMultiplicity₆ O s A0, valuation_aeval_eq_pow_rootMultiplicity₆ O s B0, ← pow_mul, ← pow_mul, ← pow_add] at v
    have v' := pow_right_injective₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (nb b))) (ne_of_lt s) v
    have dv : n ∣ rootMultiplicity b F := (Nat.dvd_add_left (Nat.dvd_mul_left _ _)).1 (v' ▸ Nat.dvd_mul_left _ _)
    obtain ⟨G, rfl⟩ := (le_rootMultiplicity_iff F0).1 (Nat.le_of_dvd ((rootMultiplicity_pos F0).2 r) dv)
    have G0 := right_ne_zero_of_mul F0
    refine ih _ ?_ G (y / aeval u (X - C b)) rfl G0 ?_ fun d => by rw [map_div₀, hy, fx', smul_div_assoc]
    · rw [← hj, natDegree_mul (left_ne_zero_of_mul F0) G0, natDegree_pow, natDegree_X_sub_C]
      omega
    · rw [div_pow, e, map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (nz _ (X_sub_C_ne_zero b)))]
  · obtain ⟨H, e', m⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F F0 a
    have : H.degree = 0 := by
      by_contra f
      obtain ⟨b, f⟩ := IsAlgClosed.exists_root H f
      exact r ⟨b, fun g => m (dvd_iff_isRoot.2 (g ▸ f)), e' ▸ f.dvd (dvd_mul_left _ _)⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (H.coeff 0)⁻¹ n0.pos
    have H0 : H.coeff 0 ≠ 0 := coeff_ne_zero_of_eq_degree this
    refine ⟨s • y, rootMultiplicity a F, ?_, fun d => by rw [tower_action_smul, hy, smul_comm]⟩
    rw [_root_.smul_pow, hs, inv_smul_eq_iff₀ H0, e]
    conv_lhs => rw [e', eq_C_of_degree_eq_zero this]
    simp [Algebra.smul_def, mul_comm]
theorem exists_coordinate_root_cusp_action {p : ℕ} [Fact p.Prime] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) {x : k} {u : T.KK} {P : Fin 4 → Place k T.KK} (h : IsTowerOverFourPuncturedLine S T x u P) (m : ℕ) (i : Fin 4) (i2 : i ≠ 2) :
    ∃ (ζ : k) (y : T.KK), IsPrimitiveRoot ζ (p ^ m) ∧ y ^ p ^ m = cu u (algebraMap k _ x) i ∧ (P 2).1.valuation (y ^ p ^ m / u) = 1 ∧
      ∀ l, T.af (S.c l (ofAdd 1)) y = (if l = i then ζ else if l = 2 then ζ⁻¹ else 1) • y := by
  obtain ⟨-, -, hu, h, ⟨p1, p2⟩, p3⟩ := h
  obtain ⟨a, ha⟩ : ∃ a, cu u (algebraMap k _ x) i = u - algebraMap k _ a := by
    fin_cases i
    exacts [⟨0, by simp [cu]⟩, ⟨1, by simp [cu]⟩, absurd rfl i2, ⟨x, rfl⟩]
  have n0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have pg : IsPGroup p (rootsOfUnity (p ^ m) k) := fun g => ⟨m, Subtype.ext g.2⟩
  generalize p ^ m = n at *
  have : NeZero n := ⟨n0⟩
  have : NeZero (n : k) := ⟨Nat.cast_ne_zero.2 n0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  obtain ⟨t, ⟨t1, -, -, t2⟩, -⟩ := S.univ _ pg 1 1 (fun l => if l = i then hζ.toRootsOfUnity else if l = 2 then hζ.toRootsOfUnity⁻¹ else 1) (by
    fin_cases i <;> first | exact absurd rfl i2 | simp [CuspidalExtension.rel, List.ofFn_succ])
  let χ : Q →* k := (Units.coeHom k).comp ((rootsOfUnity n k).subtype.comp t)
  have o : IsOpen (χ.ker : Set Q) := t1 {z | (z.1 : k) = 1}
  have hχ : ∀ l, χ (S.c l (ofAdd 1)) = if l = i then ζ else if l = 2 then ζ⁻¹ else 1 := fun l => by
    simp only [χ, MonoidHom.comp_apply, t2]
    split_ifs <;> simp
  have fu : ∀ d, T.af d u = u := (tower_mem_fixedField_top_iff T u).1 (h ▸ mem_adjoin_simple_self k u)
  have fa : ∀ b d, T.af d (u - algebraMap k _ b) = u - algebraMap k _ b := fun b d => by rw [map_sub, fu, T.lin.1]
  have nb : ∀ b, u - algebraMap k _ b ≠ 0 := fun b e => hu (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap b)
  have u0 : u ≠ 0 := by simpa using nb 0
  have v2 : (P 2).1.valuation u⁻¹ < 1 := p3 2
  obtain ⟨y, e, y1, y2⟩ := exists_root_eigenvector_of_ramified_two_points T χ o hu h a n0 (fun d => by simpa [χ] using congrArg Units.val (t d).2) fun O b ba s d hd => by
    by_cases d1 : d = 1
    · rw [d1, map_one]
    obtain ⟨c, f, hf⟩ := p2 O d d1 hd
    have s' : congruentToConstant (P c).1 u b := (valuation_map_lt_one_iff_of_comap_eq₂ (T.af f : T.KK →+* T.KK) (SetLike.ext fun z => (hf z).symm) _).1 (by rwa [RingHom.coe_coe, fa])
    have ci : c ≠ i := by
      rintro rfl
      have := Valuation.map_sub_lt _ s' (ha ▸ p3 c)
      rw [sub_sub_sub_cancel_left] at this
      exact ba (eq_of_congruentToConstant_algebraMap (P c).2.1 this).symm
    have c2 : c ≠ 2 := by
      rintro rfl
      rw [map_inv₀] at v2
      exact not_le.2 v2 ((one_le_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 u0))).2 (congruentToConstant_valuation_le_one (P 2).2.1 s'))
    have := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le_of_mem (show _ ∈ χ.ker from (hχ c).trans (by rw [if_neg ci, if_neg c2])))
      (χ.ker.isClosed_of_isOpen o) ((p1 c _).1 (quo_mul hf (quo_mul hd (quo_inv hf))))
    rwa [MonoidHom.mem_ker, mul_assoc, map_mul, mul_comm, ← map_mul, mul_inv_cancel_right] at this
  have cp : Nat.Coprime e n := by
    obtain ⟨e', n', -, e1, e2⟩ := Nat.exists_coprime e n
    have g0 : e.gcd n ≠ 0 := Nat.gcd_ne_zero_right n0
    have := eigenvalue_eq_one_of_unit_at_fixed_place T (P i) ((p1 i _).2 (CuspedSurfaceGroupWeights.CuspGroups₂.grp_self _)) (y := y ^ n' / (u - algebraMap k _ a) ^ e') (a := ζ ^ n') g0
      (by rw [div_pow, ← pow_mul, ← pow_mul, ← e1, ← e2, y1, div_self (pow_ne_zero _ (nb a)), map_one])
      (by rw [map_div₀, map_pow, map_pow, fa, y2, hχ, if_pos rfl, _root_.smul_pow, smul_div_assoc])
    have q := hζ.dvd_of_pow_eq_one _ this
    have n1 : 0 < n' := Nat.pos_of_ne_zero fun z => n0 (by rw [e2, z, zero_mul])
    exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left n1 (by rwa [← e2, mul_one]))
  obtain ⟨s, r, e1⟩ := Nat.isCoprime_iff_coprime.2 cp
  have z : (y ^ s * (u - algebraMap k _ a) ^ r) ^ n = u - algebraMap k _ a := by
    rw [mul_pow, ← zpow_natCast, ← zpow_natCast, zpow_comm, zpow_natCast y, y1, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ (nb a), mul_comm _ s, e1, zpow_one]
  refine ⟨ζ ^ s, _, hζ.zpow_of_gcd_eq_one s (Int.isCoprime_iff_gcd_eq_one.1 ⟨e, r, by rwa [mul_comm]⟩), z.trans ha.symm, ?_, fun l => ?_⟩
  · rw [z, sub_div, div_self u0, div_eq_mul_inv]
    refine Valuation.map_one_sub_of_lt _ ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (((P 2).1.valuation_le_one_iff _).2 ((P 2).2.1 a))) v2
  · rw [map_mul, map_zpow₀, map_zpow₀, fa, y2, hχ, Algebra.smul_def, Algebra.smul_def, mul_zpow, ← map_zpow₀, mul_assoc]
    split_ifs <;> simp
theorem coordinateRootsInTower_holds : CoordinateRootsInTower₂ := by
  intro p _ k Q _ _ _ _ _ _ S T x u P _ _ h m
  choose! ζ y h1 h2 h3 h4 using exists_coordinate_root_cusp_action T S h m
  have n0 : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have z : (0 : Fin 4) ≠ 2 := by decide
  refine ⟨ζ 0, y, h1 0 z, fun i i2 => ⟨h2 i i2, fun l l2 => ?_⟩⟩
  have u0 : u ≠ 0 := by rintro rfl; simpa using h3 0 z
  have := eigenvalue_eq_one_of_unit_at_fixed_place T (P 2) ((h.2.2.2.2.1.1 2 _).2 (CuspedSurfaceGroupWeights.CuspGroups₂.grp_self _)) (y := y i / y 0) (a := (ζ i)⁻¹ / (ζ 0)⁻¹) n0
    (by rw [div_pow, ← div_div_div_cancel_right₀ u0, map_div₀, h3 i i2, h3 0 z, div_one])
    (by rw [map_div₀, h4 i i2, h4 0 z, if_neg i2.symm, if_neg z.symm, if_pos rfl, if_pos rfl]; simp only [Algebra.smul_def, map_div₀, mul_div_mul_comm])
  rw [h4 i i2, if_neg l2, inv_inj.1 ((div_eq_one_iff_eq (inv_ne_zero ((h1 0 z).ne_zero n0))).1 this)]
  split_ifs <;> simp
end ProPGrothendieck.FourPuncturedLine.G
