import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.AlmostPurity.InertiaLifting

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Polynomial
open AbsoluteGrothendieck.L0 (Qb)

theorem eq_zero_of_aeval_prod_X_sub_C_eq_zero₂ {k W : Type} [Field k] [AddCommGroup W] [Module k W] (σ : Module.End k W) (S : Submodule k W) (hS : ∀ b ∈ S, σ b ∈ S) (s : Finset k)
    (h : ∀ c ∈ s, ∀ y ∈ S, σ y = c • y → y = 0) : ∀ b ∈ S, aeval σ (∏ c ∈ s, (X - C c)) b = 0 → b = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b _ e; simpa using e
  | insert c s hc ih =>
    intro b hb e
    rw [Finset.prod_insert hc, mul_comm, map_mul, Module.End.mul_apply] at e
    have e1 : aeval σ (X - C c) b = σ b - c • b := by simp [Module.algebraMap_end_apply]
    rw [e1] at e
    exact h c (Finset.mem_insert_self _ _) b hb (sub_eq_zero.1
      (ih (fun c hc => h c (Finset.mem_insert_of_mem hc)) _ (S.sub_mem (hS b hb) (S.smul_mem c hb)) e))

theorem exists_valuationSubring_of_isNonarchimedean {F : Type} [Field F] (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) :
    ∃ V : ValuationSubring F, (∀ x, x ∈ V ↔ v x ≤ 1) ∧ ∀ x, V.valuation x < 1 ↔ v x < 1 := by
  let V : ValuationSubring F :=
    { carrier := {x | v x ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        show v (a * b) ≤ 1
        rw [map_mul]; exact mul_le_one₀ ha (v.nonneg b) hb
      one_mem' := (map_one v).le
      add_mem' := fun {a b} ha hb => (hv a b).trans (max_le ha hb)
      zero_mem' := by show v 0 ≤ 1; simp
      neg_mem' := fun {a} ha => by show v (-a) ≤ 1; rwa [v.map_neg]
      mem_or_inv_mem' := fun a => by
        show v a ≤ 1 ∨ v a⁻¹ ≤ 1
        rw [map_inv₀]
        exact (le_total (v a) 1).imp_right inv_le_one_of_one_le₀ }
  refine ⟨V, fun _ => Iff.rfl, fun x => ?_⟩
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  show x = 0 ∨ ¬ v x⁻¹ ≤ 1 ↔ _
  by_cases h : x = 0
  · simp [h]
  · rw [map_inv₀, not_le, one_lt_inv₀ (v.pos h)]; simp [h]

theorem exists_mem_normalizer_pow_mem_of_lt₂ {p : ℕ} [hp : Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (O O' : Subgroup Y.Q) (h' : IsOpen (O' : Set Y.Q)) (hl : O' < O) :
    ∃ d ∈ O, d ∉ O' ∧ d ∈ Subgroup.normalizer (O' : Set Y.Q) ∧ d ^ p ∈ O' := by
  classical
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h' O'.one_mem
  obtain ⟨e, he⟩ := Y.pro N.toOpenSubgroup
  have hq : ∀ d : Y.Q, d ^ p ^ e ∈ N.toSubgroup := fun d => he ▸ Subgroup.pow_index_mem N.toSubgroup d
  have : Finite (Y.Q ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  let π := QuotientGroup.mk' N.toSubgroup
  have hP : IsPGroup p (Y.Q ⧸ N.toSubgroup) := fun a => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨e, (QuotientGroup.eq_one_iff (g ^ p ^ e)).2 (hq g)⟩
  have hk : π.ker ≤ O' := by rw [QuotientGroup.ker_mk']; exact hN
  have m : ∀ d, π d ∈ O'.map π ↔ d ∈ O' := fun d => by
    rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self hk]
  have := (hP.to_subgroup (O.map π)).isNilpotent
  have h1 : (O'.map π).subgroupOf (O.map π) < ⊤ := lt_top_iff_ne_top.2 fun h => hl.not_ge fun d hd =>
    (m d).1 (Subgroup.subgroupOf_eq_top.1 h ⟨d, hd, rfl⟩)
  obtain ⟨⟨_, u, uO, rfl⟩, hu, hu'⟩ := SetLike.exists_of_lt (Group.normalizerCondition_of_isNilpotent _ h1)
  have un : u ∈ Subgroup.normalizer (O' : Set Y.Q) := Subgroup.mem_normalizer_iff.2 fun a => by
    by_cases ha : a ∈ O
    · have := Subgroup.mem_normalizer_iff.1 hu ⟨π a, a, ha, rfl⟩
      rw [← m, ← m, map_mul, map_mul, map_inv]
      exact this
    · exact iff_of_false (fun h => ha (hl.le h)) fun h => ha (by
        simpa [mul_assoc] using O.mul_mem (O.mul_mem (O.inv_mem uO) (hl.le h)) uO)
  have h2 : ∃ k, u ^ p ^ k ∈ O' := ⟨e, hN (hq u)⟩
  have h3 : Nat.find h2 ≠ 0 := fun h => hu' ((m u).2 (by simpa [h] using Nat.find_spec h2))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h3
  have h5 := Nat.find_spec h2
  rw [hk, Nat.pow_succ, pow_mul] at h5
  exact ⟨_, O.pow_mem uO _, Nat.find_min h2 (m := k) (by omega), pow_mem un _, h5⟩

section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] (T : BranchedGaloisCover k Q)

theorem mem_of_forall_fixedField_act_eq (V : Subgroup Q) (hV : IsOpen (V : Set Q)) (d : Q) (h : ∀ z ∈ fx k T.af V, T.af d z = z) : d ∈ V := by
  obtain ⟨c, hc, e⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 V hV).2.2 _ h
  rwa [T.inj e]

omit [T2Space Q] in
theorem derivation_act_comm (D : Derivation k T.KK T.KK) (hD : ∀ a ∈ fx k T.af ⊤, D a ∈ fx k T.af ⊤) (d : Q) (a : T.KK) : D (T.af d a) = T.af d (D a) := by
  have := tower_isGalois_fixedField_top T
  have f : ∀ m : fx k T.af ⊤, T.af d m = m := fun m => (tower_mem_fixedField_top_iff T _).1 m.2 d
  have key : ∀ P : (fx k T.af ⊤)[X], D (T.af d (aeval a P)) - T.af d (D (aeval a P)) = T.af d (aeval a (derivative P)) * (D (T.af d a) - T.af d (D a)) := by
    intro P
    induction P using Polynomial.induction_on with
    | C m => simp [IntermediateField.algebraMap_apply, f, (tower_mem_fixedField_top_iff T _).1 (hD _ m.2) d]
    | add P R h1 h2 => simp only [map_add]; linear_combination h1 + h2
    | monomial n m ih =>
      rw [pow_succ, ← mul_assoc]
      generalize C m * X ^ n = P at ih
      simp only [derivative_mul, derivative_X, map_mul, map_add, aeval_X, mul_one, Derivation.leibniz, smul_eq_mul]
      linear_combination (T.af d a) * ih
  have h := key (minpoly _ a)
  rw [minpoly.aeval] at h
  simp only [map_zero, sub_self] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left ((_root_.map_ne_zero _).2
    ((Algebra.IsSeparable.isSeparable (fx k T.af ⊤) a).aeval_derivative_ne_zero (minpoly.aeval _ a))))

theorem exists_inertial_inv_mul_mem (v : AbsoluteValue T.KK ℝ) (hv : IsNonarchimedean v) (V : Subgroup Q) (hV : IsOpen (V : Set Q)) (d : Q)
    (h : ∀ a ∈ fx k T.af V, v a ≤ 1 → v (T.af d a - a) < 1) : ∃ c, (∀ a, v a ≤ 1 → v (T.af c a - a) < 1) ∧ c⁻¹ * d ∈ V := by
  have := tower_isGalois_fixedField_top T
  obtain ⟨R, r1, r2⟩ := exists_valuationSubring_of_isNonarchimedean v hv
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift R (extendScalars (tower_fixedField_top_le T V)) (AlgEquiv.ofRingEquiv (f := T.af d) fun m => (tower_mem_fixedField_top_iff T _).1 m.2 d)
    fun x hx hR => (r2 _).2 (h x hx ((r1 x).1 hR))
  obtain ⟨c, -, e⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 ⊤ isOpen_univ).2.2 τ.toRingEquiv fun z hz => τ.commutes ⟨z, hz⟩
  have e' : ∀ z, T.af c z = τ z := fun z => by rw [← e]; rfl
  refine ⟨c, fun a ha => by rw [e']; exact (r2 _).1 (t1 a ((r1 a).2 ha)), mem_of_forall_fixedField_act_eq T V hV _ fun z hz => ?_⟩
  have : T.af d z = T.af c z := by rw [e']; exact (t2 z hz).symm
  rw [map_mul, RingAut.mul_apply, this, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

variable {p : ℕ} [hp : Fact p.Prime] {V : Subgroup Q} (hV : IsOpen (V : Set Q)) {d : Q} (hn : d ∈ Subgroup.normalizer (V : Set Q)) (hd : d ^ p ∈ V)
include hV hn hd

theorem kummer_exists_primitiveRoot_eigenvector_af (h : d ∉ V) : ∃ ζ : k, IsPrimitiveRoot ζ p ∧ ∃ y ∈ fx k T.af V, y ≠ 0 ∧ T.af d y = ζ • y := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  let σ : Module.End k T.KK := (AlgEquiv.ofRingEquiv (f := T.af d) (T.lin.1 d)).toLinearMap
  have s1 : ∀ n b, (σ ^ n) b = T.af (d ^ n) b := fun n => by
    induction n with
    | zero => intro b; simp
    | succ n ih => intro b; rw [pow_succ, pow_succ, map_mul, Module.End.mul_apply, ih]; rfl
  have hS : ∀ b ∈ (fx k T.af V).toSubmodule, σ b ∈ (fx k T.af V).toSubmodule := fun b hb => (tower_mem_fixedField_iff T V _).2 fun c hc => by
    have := (tower_mem_fixedField_iff T V b).1 hb _ ((Subgroup.mem_normalizer_iff''.1 hn c).1 hc)
    show T.af c (T.af d b) = T.af d b
    conv_rhs => rw [← this, ← RingAut.mul_apply, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, map_mul, RingAut.mul_apply]
  by_contra! H
  refine h (mem_of_forall_fixedField_act_eq T V hV d fun a ha => sub_eq_zero.1 (eq_zero_of_aeval_prod_X_sub_C_eq_zero₂ σ _ hS (primitiveRoots p k) (fun c hc y hy e => ?_) (σ a - a)
    (sub_mem (hS a ha) ha) ?_))
  · by_contra y0
    exact H c ((mem_primitiveRoots hp.out.pos).1 hc) y hy y0 e
  · have e1 : σ a - a = aeval σ (X - 1 : k[X]) a := by simp
    rw [← cyclotomic_eq_prod_X_sub_primitiveRoots hz, e1, ← Module.End.mul_apply, ← map_mul, cyclotomic_prime_mul_X_sub_one]
    rw [map_sub, map_pow, aeval_X, map_one, LinearMap.sub_apply, s1, (tower_mem_fixedField_iff T V a).1 ha _ hd]
    exact sub_self a

theorem adjoin_eigenvector_eq_fixedField {ζ : k} (hζ : IsPrimitiveRoot ζ p) {y : T.KK} (hy : y ∈ fx k T.af V) (y0 : y ≠ 0) (e : T.af d y = ζ • y) :
    (fx k T.af (Subgroup.zpowers d ⊔ V))⟮y⟯.restrictScalars k = fx k T.af V := by
  have := tower_isGalois_fixedField_top T
  have hle : fx k T.af (Subgroup.zpowers d ⊔ V) ≤ fx k T.af V := fun z hz =>
    (tower_mem_fixedField_iff T _ z).2 fun c hc => (tower_mem_fixedField_iff T _ z).1 hz c (Subgroup.mem_sup_right hc)
  have l1 : fx k T.af (Subgroup.zpowers d ⊔ V) ≤ (fx k T.af (Subgroup.zpowers d ⊔ V))⟮y⟯.restrictScalars k :=
    fun z hz => IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : fx k T.af (Subgroup.zpowers d ⊔ V))
  refine le_antisymm (fun z hz => (adjoin_simple_le_iff.2 hy : _ ≤ extendScalars hle) hz) fun z hz => ?_
  have l2 := (tower_fixedField_top_le T _).trans l1
  show z ∈ extendScalars l2
  rw [← InfiniteGalois.fixedField_fixingSubgroup (extendScalars l2), mem_fixedField_iff]
  intro τ hτ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hτ
  obtain ⟨c, hc, e1⟩ := ((towerGaloisCorrespondence_holds k Q T).2.1 _ (Subgroup.isOpen_mono (le_sup_right (a := Subgroup.zpowers d)) hV)).2.2 τ.toRingEquiv fun z hz => hτ z (l1 hz)
  have e' : ∀ z, T.af c z = τ z := fun z => by rw [← e1]; rfl
  rw [← e']
  refine (tower_mem_fixedField_iff T V z).1 hz c ?_
  have e2 : T.af c y = y := by rw [e']; exact hτ y (mem_adjoin_simple_self _ y)
  have hc' : c ∈ ((Subgroup.zpowers d ⊔ V : Subgroup Q) : Set Q) := hc
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ (by simpa using hn)] at hc'
  obtain ⟨_, ⟨i, rfl⟩, u, hu, rfl⟩ := hc'
  have p0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i p0.ne')
  have nl : n < p := by have := Int.emod_lt_of_pos i p0; omega
  have e3 : d ^ i * u = d ^ n * ((d ^ p) ^ (i / p) * u) := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← hn', Int.emod_add_mul_ediv]
  have hw : (d ^ p) ^ (i / p) * u ∈ V := V.mul_mem (V.zpow_mem hd _) hu
  have e4 : ∀ n : ℕ, T.af (d ^ n) y = ζ ^ n • y := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', map_mul, RingAut.mul_apply, ih, Algebra.smul_def, map_mul, T.lin.1, e, ← Algebra.smul_def, smul_smul, pow_succ]
  simp only at e2 ⊢
  rw [e3] at e2 ⊢
  rw [map_mul, RingAut.mul_apply, (tower_mem_fixedField_iff T V y).1 hy _ hw, e4, Algebra.smul_def, mul_eq_right₀ y0, map_eq_one_iff _ (algebraMap k T.KK).injective] at e2
  rw [Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one n e2) nl, pow_zero, one_mul]
  exact hw
end

theorem allLayersSmoothWithCoordinate_of (s0 : S0) (nd : KummerNormalForm) (st : ST) (et : UnramifiedStepLemma) : AllLayersSmoothWithCoordinate := by
  intro p hp Y T v D _ t x hv hc _ _ hi ht hx _
  refine ⟨derivation_act_comm T D fun a ha => (hx.2.2.2.2 a ha).1, ?_⟩
  have step : ∀ (V : Subgroup Y.Q) d s, IsOpen (V : Set Y.Q) → d ∉ V → d ∈ Subgroup.normalizer (V : Set Y.Q) → d ^ p ∈ V → IsSmoothWithCoordinate v D (fx _ T.af (Subgroup.zpowers d ⊔ V)) s →
      IsSmoothWithCoordinate v D (fx _ T.af V) s ∨ (∃ s, IsSmoothWithCoordinate v D (fx _ T.af V) s) ∧ ∃ c, t c = 1 ∧ c⁻¹ * d ∈ V := by
    intro V d s hV h hn hd hs
    obtain ⟨ζ, hζ, y, hy, y0, e⟩ := kummer_exists_primitiveRoot_eigenvector_af T hV hn hd h
    have hL : ∀ z, z ∈ fx _ T.af (Subgroup.zpowers d ⊔ V) ↔ T.af d z = z ∧ z ∈ fx _ T.af V := fun z => by
      rw [tower_mem_fixedField_iff T, tower_mem_fixedField_iff T]
      refine ⟨fun h => ⟨h d (Subgroup.mem_sup_left (Subgroup.mem_zpowers d)), fun c hc => h c (Subgroup.mem_sup_right hc)⟩, fun h c hc => ?_⟩
      exact (sup_le (Subgroup.zpowers_le.2 h.1) h.2 : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
    obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := nd p T.KK v D _ Y.odd hv hc s ζ hs hζ (y ^ p)
      ((hL _).2 ⟨by rw [map_pow, e, _root_.smul_pow, hζ.pow_eq_one, one_smul], pow_mem hy p⟩) (pow_ne_zero _ y0)
    have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
    have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
    have e3 : T.af d (y / g) = ζ • (y / g) := by rw [map_div₀, e, ((hL g).1 hg).1, smul_div_assoc]
    have e4 := adjoin_eigenvector_eq_fixedField T hV hn hd hζ (div_mem hy ((hL g).1 hg).2) (div_ne_zero y0 g0) e3
    let σ : T.KK ≃ₐ[fx _ T.af (Subgroup.zpowers d ⊔ V)] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => ((hL _).1 m.2).1
    rcases hη with rfl | ⟨h1, h2, h3⟩
    · exact Or.inl (e4 ▸ et p T.KK v D _ Y.odd hv hc s ζ G (y / g) σ hs hζ hG vG e2 e3 (hi d))
    · have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
      obtain ⟨a1, -, -, a2⟩ := st p T.KK v D _ Y.odd hv hc ζ η G (y / g) (η⁻¹ • (y / g - 1)) σ _ _
        ⟨hζ, h1, h2, ((s0 p T.KK v D _ Y.odd hv hc s hs).2 G hG).2.2 h3, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩ e4.symm rfl
      obtain ⟨c, c1, c2⟩ := exists_inertial_inv_mul_mem T v hv V hV d fun a ha va => lt_of_mul_lt_mul_right (a := ‖η‖)
        ((a2 a ha).2.1.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) va).trans_lt (by rwa [one_mul]))) η0.le
      exact Or.inr ⟨⟨_, a1⟩, c, (ht c).2 c1, c2⟩
  have main : ∀ (O : Subgroup Y.Q) s, IsSmoothWithCoordinate v D (fx _ T.af O) s → ∀ n, ∀ V ≤ O, IsOpen (V : Set Y.Q) → V.index = n →
      (∃ s, IsSmoothWithCoordinate v D (fx _ T.af V) s) ∧ (O ⊓ t.ker ≤ V → IsSmoothWithCoordinate v D (fx _ T.af V) s) := by
    intro O s hs n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V hle hV hn
      rcases hle.eq_or_lt with rfl | hl
      · exact ⟨⟨s, hs⟩, fun _ => hs⟩
      obtain ⟨d, dO, dV, dn, dp⟩ := exists_mem_normalizer_pow_mem_of_lt₂ Y O V hV hl
      have : Finite (Y.Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
      have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have l : V < Subgroup.zpowers d ⊔ V := right_lt_sup.2 fun h => dV (h (Subgroup.mem_zpowers d))
      obtain ⟨⟨s', i1⟩, i2⟩ := ih _ (hn ▸ Subgroup.index_strictAnti l) _ (sup_le (Subgroup.zpowers_le.2 dO) hle) (Subgroup.isOpen_mono l.le hV) rfl
      refine ⟨(step V d s' hV dV dn dp i1).elim (fun h => ⟨_, h⟩) And.left, fun h => (step V d s hV dV dn dp (i2 (h.trans l.le))).resolve_right ?_⟩
      rintro ⟨-, c, c1, c2⟩
      have cO : c ∈ O := by simpa using O.mul_mem dO (O.inv_mem (hle c2))
      exact dV (by simpa using V.mul_mem (h ⟨cO, c1⟩) c2)
  exact fun O => ⟨(main ⊤ x hx _ O le_top O.isOpen rfl).1, fun O' h1 h2 s hs => (main O s hs _ O' h1 O'.isOpen rfl).2 h2⟩
end ProPGrothendieck.CurveTowers.F
