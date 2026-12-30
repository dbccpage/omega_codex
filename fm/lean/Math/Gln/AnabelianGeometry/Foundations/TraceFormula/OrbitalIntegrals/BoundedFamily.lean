import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.LatticeSum
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.Part03
noncomputable section
open Classical Matrix Polynomial Pointwise MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function

theorem os_closure_eq_of_equivariant_matching {Z Z' Y Y' Om : Type} [Group Z] [Group Z'] [MulAction Z Y] [MulAction Z' Y'] [Field Om] {S : Set Z} {S' : Set Z'}
    [hU : (Subgroup.closure S').Normal] {f : Y → Om} {f' : Y' → Om} (hi : ∀ (c : Z') y, f' (c • y) = f' y) (r : Y → Y' → Prop) (φ : Z →* Z')
    (hφ : Bijective φ) (hS : ∀ e, φ e ∈ S' ↔ e ∈ S) (h1 : ∀ x y x' y', r x y → r x' y' → (x = x' ↔ y = y'))
    (h2 : ∀ x y e, r x y → r (e • x) (φ e • y)) (h3 : ∀ x, f x ≠ 0 → ∃ y, r x y) (h4 : ∀ y, f' y ≠ 0 → ∃ x, r x y)
    (h5 : ∀ x y, r x y → f x = f' y) : os (Subgroup.closure S) f = os (Subgroup.closure S') f' := by
  have hU' : ∀ e, φ e ∈ Subgroup.closure S' ↔ e ∈ Subgroup.closure S := fun e => by
    have : S' = φ '' S := Set.ext fun c => by
      obtain ⟨e, rfl⟩ := hφ.2 c
      rw [hφ.1.mem_set_image, hS]
    rw [this, ← MonoidHom.map_closure, Subgroup.mem_map_iff_mem hφ.1]
  generalize Subgroup.closure S = U at *
  generalize Subgroup.closure S' = U' at *
  have a1 : ∀ x y, r x y → (orbit U x).ncard = (orbit U' y).ncard := fun x y h => by
    have b : ∀ a (ha : a ∈ orbit U x), r a (φ ha.choose.1 • y) := fun a ha => by
      have := h2 _ _ ha.choose.1 h
      rwa [show ha.choose.1 • x = a from ha.choose_spec] at this
    refine Set.ncard_congr (fun a ha => φ ha.choose.1 • y) (fun a ha => ⟨⟨_, (hU' _).2 ha.choose.2⟩, rfl⟩)
      (fun a a' ha ha' e => (h1 _ _ _ _ (b a ha) (b a' ha')).2 e) ?_
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    obtain ⟨e, rfl⟩ := hφ.2 c
    exact ⟨e • x, ⟨⟨e, (hU' _).1 hc⟩, rfl⟩, (h1 _ _ _ _ (b _ _) (h2 _ _ e h)).1 rfl⟩
  have a2 : ∀ (c : Z') (y : Y'), (orbit U' (c • y)).ncard = (orbit U' y).ncard := fun c y => by
    rw [← Set.ncard_image_of_injective (orbit U' y) (MulAction.injective c)]
    congr 1
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨⟨_, hU.conj_mem' _ a.2 c⟩, rfl⟩, by simp [Subgroup.smul_def, mul_smul]⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨⟨_, hU.conj_mem _ a.2 c⟩, by simp [Subgroup.smul_def, mul_smul]⟩
  let T := {o : orbitRel.Quotient Z Y // ∃ y, r o.out y}
  let j : T → orbitRel.Quotient Z' Y' := fun o => Quotient.mk _ o.2.choose
  rw [os, os, ← finsum_comp_injective_of_support_subset_range (ι := (Subtype.val : T → _)) Subtype.val_injective _ fun o h => ⟨⟨o, h3 _ (left_ne_zero_of_mul h)⟩, rfl⟩,
    ← finsum_comp_injective_of_support_subset_range (ι := j) (fun o o' e => ?_) _ fun o h => ?_]
  · refine finsum_congr fun o => ?_
    obtain ⟨c, hc⟩ : (j o).out ∈ orbit Z' o.2.choose := Quotient.mk_out (s := orbitRel Z' Y') _
    rw [← hc, hi, a2, h5 _ _ o.2.choose_spec, a1 _ _ o.2.choose_spec]
  · obtain ⟨c, hc⟩ : o.2.choose ∈ orbit Z' o'.2.choose := Quotient.exact e
    obtain ⟨c, rfl⟩ := hφ.2 c
    have := (h1 _ _ _ _ (h2 _ _ c o'.2.choose_spec) o.2.choose_spec).2 hc
    exact Subtype.ext (by rw [← o.1.out_eq, ← o'.1.out_eq]; exact Quotient.sound ⟨c, this⟩)
  · obtain ⟨x, hx⟩ := h4 _ (left_ne_zero_of_mul h)
    obtain ⟨c, hc⟩ : (Quotient.mk (orbitRel Z Y) x).out ∈ orbit Z x := Quotient.mk_out (s := orbitRel Z Y) _
    have b := h2 _ _ c hx
    rw [show c • x = _ from hc] at b
    refine ⟨⟨_, _, b⟩, (Quotient.sound (s := orbitRel Z' Y') ⟨φ c, ?_⟩).trans o.out_eq⟩
    exact (h1 _ _ _ _ b (Exists.choose_spec ⟨_, b⟩)).1 rfl

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} (X : Ce ka K) (x : P ka K) (ι : Type)

theorem algebraMap_mem_place_over_iff {X : Ce ka K} {x V} (h : liesOverPlace₄ X x V) {a : K} : algebraMap K X.L a ∈ V.1 ↔ a ∈ x.1 := by rw [← h]; rfl

def CommonDenominatorFamilies : Subring (ι → X.L) where
  carrier := {y | ∃ s ∈ x.1, s ≠ 0 ∧ ∀ i V, liesOverPlace₄ X x V → algebraMap K X.L s * y i ∈ V.1}
  mul_mem' := fun ⟨s, a, b, c⟩ ⟨s', a', b', c'⟩ => ⟨s * s', mul_mem a a', mul_ne_zero b b', fun i V h => by
    convert mul_mem (c i V h) (c' i V h) using 1; simp only [map_mul, Pi.mul_apply]; ring⟩
  add_mem' := fun ⟨s, a, b, c⟩ ⟨s', a', b', c'⟩ => ⟨s * s', mul_mem a a', mul_ne_zero b b', fun i V h => by
    convert add_mem (mul_mem ((algebraMap_mem_place_over_iff h).2 a') (c i V h)) (mul_mem ((algebraMap_mem_place_over_iff h).2 a) (c' i V h)) using 1; simp only [map_mul, Pi.add_apply]; ring⟩
  neg_mem' := fun ⟨s, a, b, c⟩ => ⟨s, a, b, fun i V h => by simpa using c i V h⟩
  one_mem' := ⟨1, one_mem _, one_ne_zero, fun i V h => by simp⟩
  zero_mem' := ⟨1, one_mem _, one_ne_zero, fun i V h => by simp⟩

def BoundedMatrixFamilies (k : ℕ) : Subring (ι → Matrix (Fin k) (Fin k) X.L) where
  carrier := {y | ∀ a b, (fun i => y i a b) ∈ CommonDenominatorFamilies X x ι}
  mul_mem' := fun {y z} h h' a b => by
    convert sum_mem (t := Finset.univ) fun c _ => mul_mem (h a c) (h' c b) using 1
    ext i; simp [Matrix.mul_apply]
  add_mem' := fun h h' a b => add_mem (h a b) (h' a b)
  neg_mem' := fun h a b => neg_mem (h a b)
  one_mem' := fun a b => by
    by_cases h : a = b
    · subst h; convert one_mem (CommonDenominatorFamilies X x ι) using 1; ext; simp
    · convert zero_mem (CommonDenominatorFamilies X x ι) using 1; ext; simp [h]
  zero_mem' := fun a b => zero_mem _

variable {X x ι} {t : K}

theorem const_mem_commonDenominatorFamilies (hX : X.IsValidConstantExtension) (a : X.L) : (fun _ => a) ∈ CommonDenominatorFamilies X x ι := by
  have : a ∈ Algebra.adjoin K (Set.range (algebraMap X.kb X.L)) := hX.2.2.2.2.2.2 ▸ trivial
  induction this using Algebra.adjoin_induction with
  | mem a h => obtain ⟨c, rfl⟩ := h; exact ⟨1, one_mem _, one_ne_zero, fun i V h => by simpa using V.2.1 c⟩
  | algebraMap a =>
    by_cases h : a ∈ x.1
    · exact ⟨1, one_mem _, one_ne_zero, fun i V h' => by rw [← h'] at h; simpa using h⟩
    · have h0 : a ≠ 0 := fun e => h (e ▸ zero_mem _)
      exact ⟨a⁻¹, (x.1.mem_or_inv_mem a).resolve_left h, inv_ne_zero h0, fun i V h' => by simp [h0]⟩
  | add a b _ _ h h' => exact add_mem h h'
  | mul a b _ _ h h' => exact mul_mem h h'

theorem const_mem_boundedMatrixFamilies (hX : X.IsValidConstantExtension) (y : Matrix (Fin k) (Fin k) X.L) : (fun _ => y) ∈ BoundedMatrixFamilies X x ι k := fun _ _ => const_mem_commonDenominatorFamilies hX _

theorem mem_boundedMatrixFamilies_iff {y : ι → Matrix (Fin k) (Fin k) X.L} :
    y ∈ BoundedMatrixFamilies X x ι k ↔ ∃ s ∈ x.1, s ≠ 0 ∧ ∀ i V, liesOverPlace₄ X x V → ∀ a b, algebraMap K X.L s * y i a b ∈ V.1 := by
  refine ⟨fun h => ?_, fun ⟨s, a, b, c⟩ p q => ⟨s, a, b, fun i V h => c i V h p q⟩⟩
  choose s a b c using h
  refine ⟨∏ p : Fin k × Fin k, s p.1 p.2, prod_mem fun _ _ => a _ _, Finset.prod_ne_zero_iff.2 fun _ _ => b _ _, fun i V h p q => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (p, q)), map_mul, mul_assoc]
  refine mul_mem (show _ ∈ V.1.comap _ from ?_) (c p q i V h)
  rw [h]; exact prod_mem fun _ _ => a _ _

theorem mem_boundedMatrixFamilies_of_it {g : ι → G X k} (h : ∀ i, IsIntegralAbove₂ X x (g i)) : (fun i => (g i).val) ∈ BoundedMatrixFamilies X x ι k :=
  mem_boundedMatrixFamilies_iff.2 ⟨1, one_mem _, one_ne_zero, fun i V hV a b => by simpa using h i V hV a b⟩

theorem hasFiniteQuotients_placeRing [Finite ka] (hF : B.IsFunField ka K) (V : P ka K) : Ring.HasFiniteQuotients V.1 := ⟨fun {I} hI => by
  have := PadicSections.H.place_isDiscreteValuationRing₂ hF V
  have : Finite (IsLocalRing.ResidueField V.1) := Nat.finite_of_card_ne_zero (by
      rw [FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg (CharP.char_is_prime ka (ringChar ka)) hF V]; exact pow_ne_zero _ Nat.card_pos.ne')
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible V.1
  obtain ⟨n, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hp
  exact IsLocalRing.finite_quotient_iff.2 ⟨n, by rw [hp.maximalIdeal_eq, Ideal.span_singleton_pow]⟩⟩

theorem finite_range_coset_of_boundedMatrixFamilies (H : LocalExtensionProperties X x t) (hfin : {W | liesOverPlace₄ X x W}.Finite) {g : ι → G X k} (h : (fun i => (g i).val) ∈ BoundedMatrixFamilies X x ι k)
    (h' : (fun i => (g i)⁻¹.val) ∈ BoundedMatrixFamilies X x ι k) (N : ℤ) : (Set.range fun i => (g i : G X k ⧸ Kb X x N)).Finite := by
  obtain ⟨s, a, b, c⟩ := mem_boundedMatrixFamilies_iff.1 h
  obtain ⟨s', a', b', c'⟩ := mem_boundedMatrixFamilies_iff.1 h'
  have := H.ok.1
  have := hfin.to_subtype
  let M := N.toNat + 1
  have hd : ∀ V : {W | liesOverPlace₄ X x W}, algebraMap K X.L (s * s' * t ^ M) ∈ V.1.1 := fun V => show _ ∈ V.1.1.comap _ from by
    rw [V.2]; exact mul_mem (mul_mem a a') (pow_mem ((x.1.valuation_le_one_iff _).1 H.un.1.le) _)
  have : ∀ V : {W | liesOverPlace₄ X x W}, Finite (V.1.1 ⧸ Ideal.span {(⟨_, hd V⟩ : V.1.1)}) := fun V =>
    (hasFiniteQuotients_placeRing H.ok.2.2.1 V.1).1 (by
      rw [Ne, Ideal.span_singleton_eq_bot, Subtype.ext_iff]; simp [b, b', ne_zero_of_isUnif₁₂ H.un])
  let q : ι → ∀ V : {W | liesOverPlace₄ X x W}, Fin k → Fin k → V.1.1 ⧸ Ideal.span {(⟨_, hd V⟩ : V.1.1)} := fun i V p r =>
    Ideal.Quotient.mk _ ⟨_, c i V V.2 p r⟩
  have F : FactorsThrough (fun i => (g i : G X k ⧸ Kb X x N)) q := fun i j e => QuotientGroup.eq.2 <| mem_kb_iff_cong.2 fun V hV =>
    congruence_mono (show N ≤ (M : ℤ) by omega) <| mem_kb_iff_cong.1 (mem_congruenceSubgroup_of_sub_one_mem H (by omega) fun V hV p r => by
      rw [show ((g i)⁻¹ * g j).val - 1 = (g i)⁻¹.val * ((g j).val - (g i).val) by rw [mul_sub, Units.inv_mul, Units.val_mul],
        valuation_le_unif_zpow_iff_div_mem (H.up V hV), Matrix.mul_apply, Finset.sum_div]
      refine sum_mem fun u _ => ?_
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (congrFun (congrFun (congrFun e.symm ⟨V, hV⟩) u) r))
      have hz : z.1 * _ = _ - _ := congrArg Subtype.val hz
      convert mul_mem (c' i V hV p u) z.2 using 1
      have e1 := (_root_.map_ne_zero (algebraMap K X.L)).2 b
      have e2 := (_root_.map_ne_zero (algebraMap K X.L)).2 (ne_zero_of_isUnif₁₂ H.un)
      simp only [map_mul, map_pow] at hz
      rw [zpow_natCast, div_eq_iff (pow_ne_zero _ e2), Matrix.sub_apply]
      refine mul_left_cancel₀ e1 ?_
      linear_combination (-(g i)⁻¹.val p u) * hz) V hV
  exact (Set.finite_range (extend q (fun i => (g i : G X k ⧸ Kb X x N)) fun _ => (1 : G X k))).subset fun _ ⟨i, e⟩ =>
    ⟨q i, (F.extend_apply _ i).trans e⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
