import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Finsupp AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem exists_regular_off_zero_at_unit_at {O P q : Place k F} (hO : q ≠ O) (hP : q ≠ P) (ne : O ≠ P) : ∃ t : F, (∀ V, V ≠ O → 0 ≤ ord V t) ∧ 1 ≤ ord P t ∧ ord q t = 0 ∧ t ≠ 0 := by
  classical
  obtain ⟨γ, hγ⟩ := C.riemann (k := k) (F := F)
  have g0 := C.isGenus_nonneg hγ
  obtain ⟨D, hD⟩ : ∃ D : Dv k F, D = single O (2 * γ + 1) - single P 1 := ⟨_, rfl⟩
  have d1 : deg D = 2 * γ := by rw [hD, C.deg_sub, C.deg_single, C.deg_single]; ring
  have e1 := C.riemannRoch_of_two_mul_genus_sub_one_le_deg hγ (D := D) (by omega)
  have e2 := C.riemannRoch_of_two_mul_genus_sub_one_le_deg hγ (D := D - single q 1) (by rw [C.deg_sub, C.deg_single]; omega)
  have lt : C.RiemannRochSubmodule₅ (D - single q 1) < C.RiemannRochSubmodule₅ D := lt_of_le_of_ne (C.riemannRochSpace_mono₁₂ (sub_le_self _ (single_nonneg.2 zero_le_one))) fun e => by
    rw [C.riemannRochDim_eq_finrank] at e1 e2
    rw [e, C.deg_sub, C.deg_single] at e2
    omega
  obtain ⟨t, ht, nt⟩ := SetLike.exists_of_lt lt
  rw [C.mem_riemannRochSpace] at ht nt
  rw [not_or, not_forall] at nt
  obtain ⟨t0, V, hV⟩ := nt
  have h := ht.resolve_left t0
  have DV : ∀ W, D W = (if O = W then 2 * γ + 1 else 0) - if P = W then 1 else 0 := fun W => by rw [hD, Finsupp.sub_apply, single_apply, single_apply]
  have vq : V = q := by
    by_contra c
    rw [Finsupp.sub_apply, single_apply, if_neg (Ne.symm c), sub_zero] at hV
    exact hV (h V)
  subst vq
  have hq := h V
  rw [Finsupp.sub_apply, single_apply, if_pos rfl] at hV
  rw [DV, if_neg (Ne.symm hO), if_neg (Ne.symm hP)] at hV hq
  refine ⟨t, fun W hW => ?_, ?_, by omega, t0⟩
  · have := h W
    rw [DV, if_neg (Ne.symm hW)] at this
    split_ifs at this <;> omega
  · have := h P
    rw [DV, if_neg ne, if_pos rfl] at this
    omega
omit [IsAlgClosed k] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] in
theorem algebraMap_constant_mem_valuationSubring {p : ℕ} (hp : p.Prime) (hk : ConstantFieldCondition p k) (W : ValuationSubring F) (c : k) : algebraMap k F c ∈ W := by
  obtain ⟨n, n0, e⟩ := hk c
  refine (W.valuation_le_one_iff _).1 (not_lt.1 fun l => ?_)
  have := pow_lt_pow_right₀ l (Nat.one_lt_pow n0 hp.one_lt)
  rw [pow_one, ← map_pow, ← map_pow, e] at this
  exact this.false
theorem exists_divisor_eq_zsmul_sub_points {p : ℕ} [hp : Fact p.Prime] [CharP k p] (hk : ConstantFieldCondition p k) {O P : Place k F} (ne : O ≠ P) : ∃ j : ℤ, j ≠ 0 ∧ ∃ a : F, a ≠ 0 ∧ C.dv k a = j • (single P 1 - single O 1) := by
  classical
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have := C.infinite_places (k := k) (F := F)
  obtain ⟨q0, hq0⟩ := Infinite.exists_notMem_finset ({O, P} : Finset (Place k F))
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hq0
  obtain ⟨u, u1, u2, -, u0⟩ := exists_regular_off_zero_at_unit_at hq0.1 hq0.2 ne
  have uo : u ∉ O.1 := fun o => by
    obtain ⟨c, rfl⟩ := C.const_of_regular (k := k) (f := u) fun V => by
      by_cases h : V = O
      exacts [h ▸ (C.mem_iff_ord _ _).1 o, u1 V h]
    rw [C.ord_const] at u2
    omega
  choose! t t1 t2 t3 t4 using fun (q : Place k F) (h : q ≠ O ∧ q ≠ P) => exists_regular_off_zero_at_unit_at h.1 h.2 ne
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset F, Z = (((C.dv k u).support.erase O).erase P).image t := ⟨_, rfl⟩
  have hB : ∀ g ∈ insert u Z, (∀ V, V ≠ O → 0 ≤ ord V g) ∧ 1 ≤ ord P g := fun g hg => by
    obtain rfl | hg := Finset.mem_insert.1 hg
    · exact ⟨u1, u2⟩
    rw [hZ] at hg
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hg
    have h : q ≠ O ∧ q ≠ P := ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 hq).2).1, (Finset.mem_erase.1 hq).1⟩
    exact ⟨t1 q h, t2 q h⟩
  obtain ⟨a, -, a0, ha⟩ := ProPGrothendieck.CurveTowers.A.H.l1_cl (p := p) (⊤ : Subfield F) (insert u Z) (Finset.mem_insert_self _ _) (fun _ _ => trivial) uo fun g hg W uW => by
    by_cases hW : W = ⊤
    · rw [hW]; trivial
    exact (C.mem_iff_ord (⟨W, algebraMap_constant_mem_valuationSubring hp.out hk W, hW⟩ : Place k F) g).2 ((hB g hg).1 _ fun e => uo (e ▸ uW))
  have hV := fun (V : Place k F) (h : V ≠ O) => ha V.1 ((C.mem_iff_ord V u).2 (u1 V h))
  have oP : 1 ≤ ord P a := ((C.val_lt_one_iff P a).1 ((hV P ne.symm).2.2 fun g hg => (C.val_lt_one_iff P g).2 (Or.inr (hB g hg).2))).resolve_left a0
  have oV : ∀ V, V ≠ O → V ≠ P → ord V a = 0 := fun V h h' => le_antisymm (not_lt.1 fun l => by
    have al := (hV V h).2.1 ((C.val_lt_one_iff V a).2 (Or.inr l))
    have zu := ((C.val_lt_one_iff V u).1 (al u (Finset.mem_insert_self _ _))).resolve_left u0
    have mz : t V ∈ insert u Z := Finset.mem_insert_of_mem (hZ ▸ Finset.mem_image_of_mem t (Finset.mem_erase.2 ⟨h', Finset.mem_erase.2 ⟨h, by
      rw [mem_support_iff, C.principalDivisor_apply₂]; omega⟩⟩))
    have := ((C.val_lt_one_iff V (t V)).1 (al _ mz)).resolve_left (t4 V ⟨h, h'⟩)
    rw [t3 V ⟨h, h'⟩] at this
    omega) ((C.mem_iff_ord V a).1 (hV V h).1)
  have e : C.dv k a = single P (ord P a) + single O (ord O a) := Finsupp.ext fun V => by
    rw [C.principalDivisor_apply₂, Finsupp.add_apply, single_apply, single_apply]
    by_cases h : V = O
    · subst h; rw [if_neg ne.symm, if_pos rfl, zero_add]
    by_cases h' : V = P
    · subst h'; rw [if_pos rfl, if_neg ne, add_zero]
    rw [if_neg (Ne.symm h'), if_neg (Ne.symm h), oV V h h', add_zero]
  have d := C.deg_principal_divisor_eq_zero₃ (k := k) a
  rw [e, C.deg_add, C.deg_single, C.deg_single] at d
  refine ⟨ord P a, by omega, a, a0, ?_⟩
  rw [e, smul_sub, smul_single, smul_single, smul_eq_mul, mul_one, show ord O a = -ord P a by omega, single_neg, sub_eq_add_neg]
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
