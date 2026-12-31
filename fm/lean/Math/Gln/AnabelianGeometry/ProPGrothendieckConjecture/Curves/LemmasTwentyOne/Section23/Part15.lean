import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.SmoothCurveForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open IntermediateField AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.CurveTowers.U.W
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion (valuation_map_lt_one_iff_of_mem_iff₂ valuation_map_eq_one_iff)
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : ProPGrothendieck.BranchedGaloisCover (Qb p) Y.Q} {D : Derivation (Qb p) T.KK T.KK} {U U' : Subgroup Y.Q} {A B C : ValuationSubring T.KK} {a z : T.KK}
theorem w1_mv (d : Y.Q) (a) : T.af d a ∈ mv T d A ↔ a ∈ A := by simp [mv]
theorem translate_mul₂ (d e : Y.Q) : mv T (d * e) A = mv T d (mv T e A) := ValuationSubring.ext _ _ ((T.af (d * e)).surjective.forall.2 fun a => by rw [w1_mv, gal_mul, w1_mv, w1_mv])
theorem w1_m1 : mv T 1 A = A := ValuationSubring.ext _ _ fun a => by rw [← w1_mv 1 a (A := A), map_one]; rfl
theorem translate_inv_translate₂ (d : Y.Q) : mv T d⁻¹ (mv T d A) = A := by rw [← translate_mul₂, inv_mul_cancel, w1_m1]
theorem isPlace_translate (h : IsPlaceTrivialOnConstants (Qb p) A) (d : Y.Q) : IsPlaceTrivialOnConstants (Qb p) (mv T d A) := ProPGrothendieck.CurveTowers.A.P.place_of_place_of_mem_iff (T.af d⁻¹) (T.lin.1 _) (fun a => by rw [← w1_mv d⁻¹ a, translate_inv_translate₂]) h
theorem w1_o1 (d : Y.Q) : (mv T d A).valuation (T.af d a) = 1 ↔ A.valuation a = 1 := valuation_map_eq_one_iff (e := (T.af d).toRingHom) (w1_mv d) a
theorem valuation_translate_lt_one_iff (d : Y.Q) : (mv T d A).valuation (T.af d a) < 1 ↔ A.valuation a < 1 := valuation_map_lt_one_iff_of_mem_iff₂ (e := (T.af d).toRingHom) (w1_mv d) a
theorem conjugate_refl : PlaceRelationOverLayer T U A A := ⟨1, one_mem _, w1_m1⟩
theorem conjugate_symm (h : PlaceRelationOverLayer T U A B) : PlaceRelationOverLayer T U B A := let ⟨d, m, e⟩ := h; ⟨d⁻¹, inv_mem m, e ▸ translate_inv_translate₂ d⟩
theorem w1_tr (h : PlaceRelationOverLayer T U A B) (h' : PlaceRelationOverLayer T U B C) : PlaceRelationOverLayer T U A C := let ⟨d, m, e⟩ := h; let ⟨d', m', e'⟩ := h'; ⟨d' * d, mul_mem m' m, by rw [translate_mul₂, e, e']⟩
theorem conjugate_mono (l : U' ≤ U) (h : PlaceRelationOverLayer T U' A B) : PlaceRelationOverLayer T U A B := let ⟨d, m, e⟩ := h; ⟨d, l m, e⟩
theorem w1_eq (n : U.Normal) (h : PlaceRelationOverLayer T U A B) (q : Y.Q) : PlaceRelationOverLayer T U (mv T q A) (mv T q B) := let ⟨d, m, e⟩ := h; ⟨_, n.conj_mem d m q, by rw [translate_mul₂, translate_mul₂, translate_inv_translate₂, e]⟩
theorem w1_c (h : IsPlaceTrivialOnConstants (Qb p) A) (c : Qb p) : algebraMap _ T.KK c ∈ A := h.2 _ (isAlgebraic_algebraMap c)
theorem w1_c1 (h : IsPlaceTrivialOnConstants (Qb p) A) {c : Qb p} (n : c ≠ 0) : A.valuation (algebraMap _ T.KK c) = 1 :=
  ((A.valuation_le_one_iff _).2 (w1_c h c)).eq_of_not_lt fun o => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 o).elim (by simpa) (· (map_inv₀ (algebraMap (Qb p) T.KK) c ▸ w1_c h _))
theorem place_value_unique (h : IsPlaceTrivialOnConstants (Qb p) A) {c c' : Qb p} (u : A.valuation (a - algebraMap _ _ c) < 1) (v : A.valuation (a - algebraMap _ _ c') < 1) : c = c' := by
  by_contra n
  have := A.valuation.map_sub_lt v u
  rw [sub_sub_sub_cancel_left, ← map_sub, w1_c1 h (sub_ne_zero.2 n)] at this
  exact this.false
variable (T D U) in
def hasOnlyDoublePoleAt (A : ValuationSubring T.KK) (z : T.KK) : Prop := z ∈ fx (Qb p) T.af U ∧ (z ∉ A ∧ A.valuation (D z ^ 2 / z ^ 3) = 1) ∧ ∀ C, IsPlaceTrivialOnConstants (Qb p) C → ¬ PlaceRelationOverLayer T U A C → z ∈ C
variable (T D U) in
def isModelWithOrigin (A : ValuationSubring T.KK) (e : Fin 3 → Qb p) (P : Option (Fin 3) → ValuationSubring T.KK) (z : Option (Fin 3) → T.KK) : Prop :=
  Function.Injective e ∧ P none = A ∧ (D (z none) / 2) ^ 2 = ∏ i, (z none - algebraMap _ _ (e i)) ∧ adjoin (Qb p) {z none, D (z none) / 2} = fx (Qb p) T.af U ∧ (∀ i j, PlaceRelationOverLayer T U (P i) (P j) → i = j) ∧
    (∀ i, (P (some i)).valuation (z none - algebraMap _ _ (e i)) < 1) ∧ ∀ j, IsPlaceTrivialOnConstants (Qb p) (P j) ∧ hasOnlyDoublePoleAt T D U (P j) (z j) ∧ ∀ C, IsPlaceTrivialOnConstants (Qb p) C → (C.valuation (D (z j)) ≠ 1 ↔ ∃ i, PlaceRelationOverLayer T U (P i) C)
variable (T D U) in
structure w1K : Prop where
  r : ∀ A, IsPlaceTrivialOnConstants (Qb p) A → ∀ a ∈ fx (Qb p) T.af U, a ∈ A → D a ∈ A ∧ ∃ c : Qb p, A.valuation (a - algebraMap _ _ c) < 1
  tw : ∀ A z, IsPlaceTrivialOnConstants (Qb p) A → hasOnlyDoublePoleAt T D U A z → ∀ w ∈ fx (Qb p) T.af U, (∀ C, IsPlaceTrivialOnConstants (Qb p) C → ¬ PlaceRelationOverLayer T U A C → w ∈ C) → w / z ∈ A → ∃ a b : Qb p, w = algebraMap _ _ a + b • z
  cm : ∀ A, IsPlaceTrivialOnConstants (Qb p) A → ∀ z ∈ fx (Qb p) T.af U, ∀ w ∈ fx (Qb p) T.af U, (z ∉ A ∧ A.valuation (D z ^ 2 / z ^ 3) = 1) → (w ∉ A ∧ A.valuation (D w ^ 2 / w ^ 3) = 1) → w / z ∈ A
  md : ∀ A, IsPlaceTrivialOnConstants (Qb p) A → ∃ e P z, isModelWithOrigin T D U A e P z
theorem w1K_of_w1G_of_restrict_eq (U : OpenSubgroup Y.Q) [Algebra (RatFunc (Qb p)) (fx (Qb p) T.af U)] [FiniteDimensional (RatFunc (Qb p)) (fx (Qb p) T.af U)] [IsScalarTower (Qb p) (RatFunc (Qb p)) (fx (Qb p) T.af U)]
    {δ : Derivation (Qb p) (fx (Qb p) T.af U) (fx (Qb p) T.af U)} (G : w1G δ) (h : ∀ a, D a.1 = (δ a).1) : w1K T D U := by
  obtain ⟨up, dn⟩ := SurfaceActionLimitTower.C.exists_place_above_and_below_level T U U.isOpen
  replace dn (A) (o : IsPlaceTrivialOnConstants (Qb p) A) : ∃ P : Place (Qb p) (fx (Qb p) T.af U), ∀ a, a.1 ∈ A ↔ a ∈ P.1 := (dn ⟨A, w1_c o, o.1⟩).imp fun P e a => by rw [← e]; rfl
  replace up (P : Place (Qb p) (fx (Qb p) T.af U)) : ∃ A, IsPlaceTrivialOnConstants (Qb p) A ∧ ∀ a, a.1 ∈ A ↔ a ∈ P.1 := (up P).elim fun O e => ⟨O.1, ⟨O.2.2, fun z i => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i.isIntegral))
    exact O.2.1 c⟩, fun a => by rw [← e]; rfl⟩
  have cw {A B} {P Q : Place (Qb p) (fx (Qb p) T.af U)} (u : ∀ a, a.1 ∈ A ↔ a ∈ P.1) (v : ∀ a, a.1 ∈ B ↔ a ∈ Q.1) : PlaceRelationOverLayer T U A B ↔ P = Q := by
    refine ⟨fun ⟨d, m, e⟩ => Subtype.ext (ValuationSubring.ext _ _ fun a => by rw [← u, ← v, ← e, ← w1_mv d, (tower_mem_fixedField_iff T _ _).1 a.2 d m]), fun e => ?_⟩
    obtain ⟨d, m, k⟩ := ProPGrothendieck.CurveTowers.A.P.exists_conj_valuationSubring_of_eq_on_fixedField T U A B fun z m => (u ⟨z, m⟩).trans (e ▸ (v ⟨z, m⟩).symm)
    exact ⟨d, m, ValuationSubring.ext _ _ ((T.af d).surjective.forall.2 fun a => (w1_mv d a).trans (k a).symm)⟩
  have lt {A} {P : Place (Qb p) (fx (Qb p) T.af U)} (u : ∀ a, a.1 ∈ A ↔ a ∈ P.1) (a) : ValuationSubring.valuation A a.1 < 1 ↔ P.1.valuation a < 1 := valuation_map_lt_one_iff_of_mem_iff₂ (e := algebraMap _ T.KK) u a
  have o1 {A} {P : Place (Qb p) (fx (Qb p) T.af U)} (u : ∀ a, a.1 ∈ A ↔ a ∈ P.1) (a) : ValuationSubring.valuation A a.1 = 1 ↔ P.1.valuation a = 1 := valuation_map_eq_one_iff (e := algebraMap _ T.KK) u a
  have dp {A} {P : Place (Qb p) (fx (Qb p) T.af U)} (u : ∀ a, a.1 ∈ A ↔ a ∈ P.1) (z) : z.1 ∉ A ∧ ValuationSubring.valuation A (D z.1 ^ 2 / z.1 ^ 3) = 1 ↔ ord P z = -2 := by
    rw [← G.dp, u, ← o1 u, h]; rfl
  have rg {A} {P : Place (Qb p) (fx (Qb p) T.af U)} (u : ∀ a, a.1 ∈ A ↔ a ∈ P.1) (z) : (∀ C, IsPlaceTrivialOnConstants (Qb p) C → ¬ PlaceRelationOverLayer T U A C → z.1 ∈ C) ↔ z ∈ regularOutsidePlace P :=
    ⟨fun k Q n => let ⟨C, c, v⟩ := up Q; (v z).1 (k C c fun o => n ((cw u v).1 o).symm), fun k C c n => let ⟨Q, v⟩ := dn C c; (v z).2 (k Q fun o => n ((cw u v).2 o.symm))⟩
  refine ⟨fun A o a m i => ?_, fun A z o ⟨m, z1, z2⟩ w m' w1 w2 => ?_, fun A o z m w m' z1 w1 => ?_, fun A o => ?_⟩ <;> obtain ⟨P, u⟩ := dn A o
  · have i := (u ⟨a, m⟩).1 i
    obtain ⟨c, k⟩ := ord_value P one_ne_zero (ord_one P) (.inr ((mem_iff_ord _ _).1 i))
    rw [zero_add, ← val_lt_one_iff, ← Algebra.algebraMap_eq_smul_one, ← lt u] at k
    exact ⟨(h ⟨a, m⟩).symm ▸ (u _).2 (G.r P _ i), c, k⟩
  · have z1 := (dp u ⟨z, m⟩).1 z1
    obtain ⟨a, b, k⟩ := G.two ((rg u ⟨z, m⟩).1 z2) z1 ((rg u ⟨w, m'⟩).1 w1) (by
      have := (mem_iff_ord _ _).1 ((u (⟨w, m'⟩ / ⟨z, m⟩)).1 w2)
      by_cases n : ord P ⟨w, m'⟩ = 0
      · omega
      · rw [ord_div P (w1_ne n) (w1_ne (A := P) (by omega))] at this
        omega)
    exact ⟨a, b, congrArg Subtype.val k⟩
  · have z1 := (dp u ⟨z, m⟩).1 z1
    have w1 := (dp u ⟨w, m'⟩).1 w1
    exact (u (⟨w, m'⟩ / ⟨z, m⟩)).2 ((mem_iff_ord _ _).2 (by rw [ord_div P (w1_ne (A := P) (by omega)) (w1_ne (A := P) (by omega))]; omega))
  · obtain ⟨e, Q, z, m1, m2, m3, m4, m5, m6, m7⟩ := G.md P
    have : ∀ j, ∃ B, (j = none → B = A) ∧ IsPlaceTrivialOnConstants (Qb p) B ∧ ∀ a, a.1 ∈ B ↔ a ∈ (Q j).1 := by
      rintro (_ | j)
      · exact ⟨A, fun _ => rfl, o, m2.symm ▸ u⟩
      · exact (up _).imp fun B k => ⟨nofun, k⟩
    choose B b1 b2 b3 using this
    refine ⟨e, B, fun j => (z j).1, m1, b1 _ rfl, ?_, ?_, fun i j k => m5 ((cw (b3 i) (b3 j)).1 k), fun i => (lt (b3 _) _).2 (m6 i),
      fun j => ⟨b2 j, ⟨(z j).2, (dp (b3 j) _).2 (m7 j).2.1, (rg (b3 j) _).2 (m7 j).1⟩, fun C c => ?_⟩⟩
    · rw [Fin.prod_univ_three] at m3 ⊢
      rw [h]; exact congrArg Subtype.val m3
    · have := congrArg lift m4
      rw [lift_adjoin, lift_top, Set.image_pair] at this
      rw [h]; exact this
    · obtain ⟨R, v⟩ := dn C c
      rw [h, Ne, o1 v]
      exact ((m7 j).2.2 R).trans (exists_congr fun i => (cw (b3 i) v).symm)
theorem w1_der (g : ProPGrothendieck.IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af ⊤) 1) : ∃ D : Derivation (Qb p) T.KK T.KK, (∀ d a, D (T.af d a) = T.af d (D a)) ∧ ∀ U : OpenSubgroup Y.Q, ProPGrothendieck.IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af U) 1 → w1K T D U := by
  obtain ⟨_, _, _, g⟩ := g
  have := SurfaceActionLimitTower.C.isAlgebraic_level_tower T ⊤
  obtain ⟨t, D, h⟩ := SurfaceActionLimitTower.C.mc_der (k := Qb p) (F := fx (Qb p) T.af ⊤) (L := T.KK)
  obtain ⟨ω, m, o⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv (Qb p) (fx (Qb p) T.af ⊤))) fun e => by
    rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen, dm_WW_eq_finrank_WS, e, finrank_bot] at g; omega
  have t0 := (SurfaceActionLimitTower.C.derivation_eq_differential_div_of_apply_eq_one D h t).1
  obtain ⟨f, rfl⟩ : ∃ f, ω = f * dx _ _ t := ⟨_, (div_mul_cancel₀ _ t0).symm⟩
  have f0 := left_ne_zero_of_mul o
  refine ⟨f.1⁻¹ • D, ProPGrothendieck.CurveTowers.F.derivation_act_comm T _ fun a k => mul_mem (inv_mem f.2) ?_, fun U ⟨_, _, _, g'⟩ => ?_⟩
  · change D a ∈ _
    rw [show D a = _ from (SurfaceActionLimitTower.C.derivation_eq_differential_div_of_apply_eq_one D h ⟨a, k⟩).2]
    exact (dx (Qb p) (fx (Qb p) T.af ⊤) ⟨a, k⟩ / dx (Qb p) (fx (Qb p) T.af ⊤) t).2
  let _ : Algebra (fx (Qb p) T.af ⊤) (fx (Qb p) T.af U) := (inclusion (tower_fixedField_top_le T U)).toRingHom.toAlgebra
  have : IsScalarTower (Qb p) (fx (Qb p) T.af ⊤) (fx (Qb p) T.af U) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional (fx (Qb p) T.af ⊤) (fx (Qb p) T.af U) := (tower_finrank_level_eq_index T U U.isOpen).1
  have k := SurfaceActionLimitTower.C.derivation_eq_differential_div_of_apply_eq_one (F := fx (Qb p) T.af U) D (t := algebraMap _ _ t) h
  have n := mul_ne_zero ((_root_.map_ne_zero (algebraMap _ (fx (Qb p) T.af U))).2 f0) (k 0).1
  refine w1K_of_w1G_of_restrict_eq U (w1_mk (δ := (algebraMap _ (fx (Qb p) T.af U) f * dx (Qb p) _ (algebraMap _ (fx (Qb p) T.af U) t))⁻¹ • dx (Qb p) (fx (Qb p) T.af U)) g' n ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.pull _ f t).1 ((mem_formSubspaceOfDivisor_iff _ _).1 m)) fun a => by
    rw [Derivation.smul_apply, smul_eq_mul, mul_right_comm, inv_mul_cancel₀ n, one_mul]) fun a => ?_
  refine (congrArg (f.1⁻¹ * ·) (k a).2).trans ?_
  rw [Derivation.smul_apply, smul_eq_mul, mul_inv, mul_assoc, div_eq_inv_mul]; rfl
end ProPGrothendieck.CurveTowers.U
