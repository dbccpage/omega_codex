import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
  {X : CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
omit hp in
theorem finiteDimensional_adjoin_transcendental_of_genus {k M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] {n : ℕ} (g : IsFunctionFieldOfGenus k M n) {t : M} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ M := by
  obtain ⟨_, _, _, -⟩ := g
  have : Algebra.EssFiniteType k (RatFunc k) := fg_top_iff.1 (RatFunc.adjoin_X (K := k) ▸ fg_adjoin_of_finite (Set.finite_singleton _))
  have := IsLocalization.isAlgebraic (RatFunc k) (nonZeroDivisors (Polynomial k))
  refine MarkedExtensions₂.finiteDimensional_adjoin_of_trdeg_eq_one (fg_top_iff.2 (.comp k (RatFunc k) M)) ?_ ht
  have a := lift_trdeg_add_eq k (RatFunc k) M
  have b := trdeg_add_eq k (Polynomial k) (A := RatFunc k)
  rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero (R := Polynomial k), add_zero] at b
  rw [← b, trdeg_eq_zero (R := RatFunc k)] at a
  simpa using a.symm
include h
theorem p0_top : IsTowerFrame T v D x ⊤ := h.oy ⊤ (Set.subset_univ _)
theorem p0_xA : x ∈ A := p0_A h (O := ⊤) (Set.subset_univ _) h.xm (p0_top h).1.1.1.2.1
theorem coordinate_fixed_top₂ : X.IsFixedBySubgroup₆ ⊤ X.x := h.xx ⟨x, p0_xA h⟩ rfl ▸ reduction_fixed_of_mem_fixedField h (a := ⟨x, p0_xA h⟩) (tower_fixedField_top_le T _ h.xm)
theorem p0_x (c : Qb p) : 1 ≤ v (x - algebraMap _ _ c) := by
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  rw [map_pow]
  exact (p0_top h).1.1.1.2.2 _ (IntermediateField.algebraMap_mem _ b)
theorem p0_x1 : v x = 1 := le_antisymm (p0_top h).1.1.1.2.1 (by simpa using p0_x h 0)

theorem p0_st (a1 : G.A1) (W : ValuationSubring X.E) (γ : X.F) (w : IsPlaceTrivialOnConstants X.k W) (k : γ • W = W) : γ = 1 := by
  obtain ⟨W', P, e⟩ := p0_up h w
  by_contra n
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := γ)) (Ne.symm n)
  obtain ⟨d, rfl⟩ := h.s γ
  have o : IsOpen (N.toSubgroup.comap ρ : Set Y.Q) := N.isOpen.preimage h.c
  have i := p0_in h N.toSubgroup
  have dV : d ∉ N.toSubgroup.comap ρ := fun m => hN m rfl
  obtain ⟨m, hm⟩ := Y.pro ⟨_, o⟩
  have nV : (N.toSubgroup.comap ρ).Normal := inferInstance
  have dm : d ^ p ^ m ∈ N.toSubgroup.comap ρ := hm ▸ Subgroup.pow_index_mem _ d
  clear hm hN n
  generalize N.toSubgroup.comap ρ = V at *
  induction m generalizing d with
  | zero => exact dV (by simpa using dm)
  | succ m ih =>
    by_cases dp : d ^ p ∈ V
    swap
    · exact ih (d ^ p) (by rw [map_pow]; exact pow_mem (show ρ d ∈ MulAction.stabilizer _ W from k) p) dp (by rwa [← pow_mul, ← pow_succ'])
    let O : OpenSubgroup Y.Q := ⟨Subgroup.zpowers d ⊔ V, Subgroup.isOpen_mono le_sup_right o⟩
    have oy := h.oy O (i.trans (le_sup_right (a := Subgroup.zpowers d)))
    have dO : d ∈ O.toSubgroup := Subgroup.mem_sup_left (Subgroup.mem_zpowers d)
    rcases a5_st h.na h.vc s0_holds kummerNormalForm_holds y_ST o dV (by rw [Subgroup.normalizer_eq_top]; trivial) dp oy.1.1 with ⟨ζ, G, y, k1, k2, k3, k4, k5⟩ | l
    · have f := ((a1 p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx O oy.1 ζ _ G y k1 k2 k3 k4).2 rfl W' P).2 d dO (action_preserves_of_smul_eq h P e k)
      let σ : T.KK ≃ₐ[fx (Qb p) T.af O.toSubgroup] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => (tower_mem_fixedField_iff T _ _).1 m.2 d dO
      have l : (fx (Qb p) T.af O.toSubgroup)⟮y⟯ ≤ fixedField (Subgroup.zpowers σ) := adjoin_simple_le_iff.2 ((mem_fixedField_iff _ _).2 fun g hg =>
        (Subgroup.zpowers_le (H := MulAction.stabilizer _ y)).2 f hg)
      exact dV (mem_of_forall_fixedField_act_eq T V o d fun z m => (mem_fixedField_iff _ _).1 (l (k5.ge m)) σ (Subgroup.mem_zpowers _))
    · obtain ⟨c, c1, c2⟩ := exists_inertial_inv_mul_mem T v h.na V o d fun a ha va => by
        by_cases a0 : a = 0
        · simp [a0]
        exact (l a ha a0).trans_le va
      exact dV (by simpa using V.mul_mem (i c1) c2)

open Polynomial in
theorem p0_rat (P Q : (Qb p)[X]) (l : v (aeval x P / aeval x Q) ≤ 1) : ∃ b : A, r b ∈ X.k⟮X.x⟯ ∧ b.1 = aeval x P / aeval x Q := by
  have g := norm_coeff_le_aeval h.na h.vc (p0_x1 h).le (p0_x h)
  have xm : x ∈ (X.k⟮X.x⟯.toSubring.comap r).map A.subtype := ⟨⟨x, p0_xA h⟩, show r ⟨x, p0_xA h⟩ ∈ X.k⟮X.x⟯ by rw [h.xx _ rfl]; exact mem_adjoin_simple_self _ _, rfl⟩
  have pol : ∀ P : (Qb p)[X], v (aeval x P) ≤ 1 → aeval x P ∈ (X.k⟮X.x⟯.toSubring.comap r).map A.subtype := fun P l => by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    obtain ⟨a, c, a1, a2⟩ := p0_cst h ((g P i).trans l)
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ ⟨a, show r a ∈ X.k⟮X.x⟯ from a2 ▸ IntermediateField.algebraMap_mem _ c, a1⟩
      (Subring.pow_mem _ xm i)
  by_cases q0 : aeval x Q = 0
  · exact ⟨0, by simp, by simp [q0]⟩
  obtain ⟨j, hj⟩ := exists_val_aeval_le_norm_coeff h.na h.vc (p0_x1 h).le Q
  have e := le_antisymm hj (g Q j)
  have u0 : Q.coeff j ≠ 0 := norm_pos_iff.1 (e ▸ v.pos q0)
  have q1 : v (aeval x (C (Q.coeff j)⁻¹ * Q)) = 1 := by rw [map_mul, aeval_C, map_mul, h.vc, e, ← norm_mul, inv_mul_cancel₀ u0, norm_one]
  have q2 : aeval x (C (Q.coeff j)⁻¹ * P) / aeval x (C (Q.coeff j)⁻¹ * Q) = aeval x P / aeval x Q := by
    rw [map_mul, map_mul, mul_div_mul_left _ _ (by simpa using u0)]
  rw [← q2] at l ⊢
  rw [map_div₀, q1, div_one] at l
  obtain ⟨a, a1, a2⟩ := pol _ l
  obtain ⟨b, b1, b2⟩ := pol _ q1.le
  obtain ⟨c, c1, c2⟩ := p0_div h a (b := b) fun z => ((h.ker b).1 z).ne ((congrArg v b2).trans q1)
  exact ⟨c, c2 ▸ div_mem (show r a ∈ X.k⟮X.x⟯ from a1) (show r b ∈ X.k⟮X.x⟯ from b1), by rw [c1, ← a2, ← b2]; rfl⟩

theorem p0_fd : ∃ L : IntermediateField X.k⟮X.x⟯ X.E, FiniteDimensional X.k⟮X.x⟯ L ∧ ∀ a, a ∈ L ↔ X.IsFixedBySubgroup₆ ⊤ a := by
  have l : X.k⟮X.x⟯ ≤ FixedPoints.intermediateField X.F := adjoin_simple_le_iff.2 fun γ => coordinate_fixed_top₂ h γ trivial
  refine ⟨extendScalars l, ?_, fun a => ⟨fun m γ _ => m γ, fun m γ => m γ trivial⟩⟩
  let t : fx (Qb p) T.af ⊤ := ⟨x, h.xm⟩
  have := finiteDimensional_adjoin_transcendental_of_genus h.auxiliaryFullCondition.1 (t := t) fun a => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) t (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
    have := p0_x h c
    rw [show algebraMap _ T.KK c = x from congrArg Subtype.val e] at this
    norm_num at this
  refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := Module.finrank (Qb p)⟮t⟯ (fx (Qb p) T.af ⊤)) fun s li => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
  choose a a1 a2 using fun i : s => p0_K h ⊤ (b := i.1.1) fun γ _ => i.1.2 γ
  rw [← Fintype.card_coe]
  refine LinearIndependent.fintype_card_le_finrank (b := fun i => (⟨a i, a1 i⟩ : fx (Qb p) T.af ⊤)) (Fintype.linearIndependent_iff.2 fun c hc j => by_contra fun n => ?_)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => v (c i).1.1) ⟨j, Finset.mem_univ _⟩
  have cp : 0 < v (c m).1.1 := (v.pos fun z => n (Subtype.ext (Subtype.ext z))).trans_le (hm j (Finset.mem_univ _))
  have c0 := v.pos_iff.1 cp
  have k : ∀ i, ∃ b : A, r b ∈ X.k⟮X.x⟯ ∧ b.1 = (c i).1.1 / (c m).1.1 := fun i => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff _ _).1 (c i / c m).2
    have e : (c i).1.1 / (c m).1.1 = Polynomial.aeval x P / Polynomial.aeval x Q := by
      have := congrArg (fx (Qb p) T.af ⊤).val e
      rwa [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at this
    rw [e]
    exact p0_rat h P Q (by rw [← e, map_div₀, div_le_one cp]; exact hm i (Finset.mem_univ _))
  choose b b1 b2 using k
  have z : ∑ i, b i * a i = 0 := Subtype.ext (by
    have := congrArg (fx (Qb p) T.af ⊤).val hc
    rw [map_sum, map_zero] at this
    simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, b2, div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_eq_zero_iff.2 (.inl this))
  have := Fintype.linearIndependent_iff.1 li (fun i => ⟨r (b i), b1 i⟩) (Subtype.ext (by
    have := congrArg r z
    simp only [map_sum, map_mul, map_zero, a2] at this
    rw [AddSubmonoidClass.coe_finsetSum]
    exact this)) m
  have := (h.ker _).1 (congrArg Subtype.val this)
  rw [b2, div_self c0, map_one] at this
  exact this.false

theorem p0_B1 (U : Subgroup X.F) (y : A) {c : T.KK} (m : c ∈ ModelChart (fx (Qb p) T.af (U.comap ρ)) y) : ∃ b : A, b.1 = c ∧ r b ∈ X.B U (r y) := by
  refine ⟨⟨c, p0_A h (p0_in h U) m.1 (d3_le h.na h.vc ((h.mem y).1 y.2).1 (mem_regularOnSpecialFibreChart_of_mem_modelChart m))⟩, rfl, reduction_fixed_of_mem_fixedField h m.1, (p0_int _ _).2 fun W w i => ?_⟩
  obtain ⟨W', P, e⟩ := p0_up h w
  exact (e _).1 (mem_of_mem_modelChart P ((e y).2 i) m)

theorem p0_B2 (U : OpenSubgroup X.F) {b : X.E} (m : b ∈ X.B U X.x) : ∃ a : A, a.1 ∈ ModelChart (fx (Qb p) T.af (U.toSubgroup.comap ρ)) x ∧ r a = b := by
  obtain ⟨u, u1, rfl⟩ := p0_K h U m.1
  have gd := (h.oy (U.comap ρ h.c) (p0_in h _)).1
  have x1 := p0_x1 h
  have x0 : x ≠ 0 := fun e => by simp [e] at x1
  have xL := tower_fixedField_top_le T (U.toSubgroup.comap ρ) h.xm
  have o : ∀ a ∈ ModelChart (fx (Qb p) T.af (U.toSubgroup.comap ρ)) x, v a ≤ 1 := fun a m => d3_le h.na h.vc x1.le (mem_regularOnSpecialFibreChart_of_mem_modelChart m)
  let N : AddSubgroup T.KK :=
    { carrier := {a | ∃ b ∈ integralChartSubring (fx (Qb p) T.af (U.toSubgroup.comap ρ)) x, v (b - a) < 1}
      add_mem' := fun ⟨c, m, i⟩ ⟨d, n, j⟩ => ⟨c + d, add_mem m n, by rw [add_sub_add_comm]; exact et_alt h.na i j⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      neg_mem' := fun ⟨c, m, i⟩ => ⟨-c, neg_mem m, by rwa [neg_sub_neg, v.map_sub]⟩ }
  obtain ⟨c, c1, c2⟩ := d3_glue h.na h.vc xL x1 (fun i => by
      obtain ⟨c, l⟩ := d3_const h.na h.vc i (d3_in (.inl rfl))
      have := (p0_top h).1.1.2.2.2.2 _ (sub_mem (inv_mem h.xm) (IntermediateField.algebraMap_mem _ c))
      refine (this.2.trans_lt (by rwa [h.dx, map_one, mul_one])).ne ?_
      simp [D.leibniz_inv, h.dx, x1]) N
    (fun f i a ⟨c, m, l⟩ => ⟨f * c, mul_mem (mem_modelChart_iff_mem_integralChartSubring.1 i) m, by rw [← mul_sub, mul_comm]; exact abv_mul_lt_of_lt_of_le_one l (o f i)⟩) (fun a l => ⟨0, zero_mem _, by simpa⟩) ((h.mem u).1 u.2).1 fun W' P i => by
      obtain ⟨W, w, e⟩ := p0_dn h P
      obtain ⟨c, c1, c2⟩ := gd.2.2 W' P u u1 ((e u).2 ((p0_int _ _).1 m.2 W w (h.xx ⟨x, p0_xA h⟩ rfl ▸ (e _).1 i)))
      obtain ⟨f, f1, f2, f3⟩ := d3_loc x0 xL c1 i (.inl rfl)
      exact ⟨f, f1, f2, _, f3, by rw [← mul_sub, mul_comm]; exact abv_mul_lt_of_lt_of_le_one (by rwa [v.map_sub]) (o f f1)⟩
  exact ⟨⟨c, p0_A h (p0_in h _) c1.1 (o c c1)⟩, c1, (p0_eq h).2 c2⟩
end ProPGrothendieck.CurveTowers.S
