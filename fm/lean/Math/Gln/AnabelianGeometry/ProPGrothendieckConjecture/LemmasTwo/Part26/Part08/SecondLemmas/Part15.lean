import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative Polynomial
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] (X : Fr p)
theorem reduction_condition_on_fixed_field : F.ResidueNotPthPower X.v (fx (Qb p) X.T.af ⊤) X.x := X.gd.2.2.2.1.1
theorem tower_coordinate_transcendental : Transcendental (Qb p) X.x := G.transcendental_chart_coordinate X.gd.1 X.gd.2.1 (reduction_condition_on_fixed_field X)
def underlyingTower : T.L.LocalGaloisTower (Qb p) X.P := ⟨X.T.KK, X.T.af, X.T.lin, X.T.inj, X.x, (reduction_condition_on_fixed_field X).1, T.B.isAlgebraic_adjoin_branchedGaloisCover X.T (tower_coordinate_transcendental X)⟩
theorem mem_fixedField_action_iff (V : Subgroup X.P) (z : X.T.KK) : z ∈ fx (Qb p) X.T.af V ↔ ∀ d ∈ V, X.T.af d z = z := T.L.section12_lemma19 (underlyingTower X) V z
theorem derivation_mem_fixedField {V : Subgroup X.P} {a : X.T.KK} (h : a ∈ fx (Qb p) X.T.af V) : X.D a ∈ fx (Qb p) X.T.af V :=
  (mem_fixedField_action_iff X V _).2 fun d m => by rw [← derivation_action_comm₂, (mem_fixedField_action_iff X V a).1 h d m]
theorem fixedField_action_antitone {V V' : Subgroup X.P} (h : V ≤ V') : fx (Qb p) X.T.af V' ≤ fx (Qb p) X.T.af V := adjoin.mono _ _ _ fun _ hz d m => hz d (h m)
theorem fixedField_comp_subtype (I : Subgroup X.P) (V : Subgroup I) : fx (Qb p) (X.T.af.comp I.subtype) V = fx (Qb p) X.T.af (V.map I.subtype) := by
  unfold fx
  congr 1
  ext z
  exact ⟨fun h d ⟨e, m, q⟩ => q ▸ h e m, fun h e m => h _ ⟨e, m, rfl⟩⟩
theorem exists_val_derivation_le_mul (sm : InertiaFieldSmooth) {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (O : OpenSubgroup X.P) {w : AbsoluteValue X.T.KK ℝ} {y : X.T.KK} (g : LiesOverDiscBoundary p w y) :
    ∃ B : ℝ, ∀ f ∈ fx (Qb p) X.T.af O, w (X.D f) ≤ B * w f := by
  obtain ⟨I, hI, cI, pro, ide, -, s, -, S⟩ := sm p X w y g
  have : CompactSpace I := isCompact_iff_compactSpace.1 cI.isCompact
  have s0 : X.D s ≠ 0 := S.2.2.2.1
  let D' : Derivation (Qb p) X.T.KK X.T.KK := (X.D s)⁻¹ • X.D
  have hD' : ∀ a, D' a = (X.D s)⁻¹ * X.D a := fun a => rfl
  let Y : T.L.Su p := ⟨I, fun _ => 2, X.odd, pro, fun _ => le_rfl⟩
  have top : fx (Qb p) (X.T.af.comp I.subtype) ⊤ = fx (Qb p) X.T.af I := by
    rw [fixedField_comp_subtype, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  let Z : T.L.LocalGaloisTower (Qb p) Y.Q := ⟨X.T.KK, X.T.af.comp I.subtype, ⟨fun f c => X.T.lin.1 f c, fun z => (X.T.lin.2 z).preimage continuous_subtype_val⟩,
    X.T.inj.comp Subtype.val_injective, s, top ▸ S.1.1, T.B.isAlgebraic_adjoin_branchedGaloisCover X.T (G.transcendental_chart_coordinate g.1.1 g.1.2 S.1)⟩
  have S' : F.IsSmoothWithCoordinate w D' (fx (Qb p) X.T.af I) s := ⟨S.1, S.2.1, S.2.2.1, by rw [hD', inv_mul_cancel₀ s0]; exact one_ne_zero, fun a ha =>
    ⟨by rw [hD']; exact mul_mem (inv_mem (S.2.2.2.2 s S.1.1).1) (S.2.2.2.2 a ha).1, by
      rw [hD', hD', inv_mul_cancel₀ s0, map_one, mul_one, map_mul, map_inv₀]
      exact (inv_mul_le_iff₀ (w.pos s0)).2 (by rw [mul_comm]; exact (S.2.2.2.2 a ha).2)⟩⟩
  obtain ⟨-, s', S''⟩ := T.L.allLocalLayersSmooth_holds p Y Z w D' s ζ ⟨O.toSubgroup.subgroupOf I, O.isOpen'.preimage continuous_subtype_val⟩ g.1.1 g.1.2 (top ▸ S')
    (by rw [hD', inv_mul_cancel₀ s0]) (fun d a => ide (hI.le d.2) a) (fun d => hI.le d.2) hζ
  refine ⟨w (X.D s) * w (D' s'), fun f hf => ?_⟩
  have m : f ∈ fx (Qb p) (X.T.af.comp I.subtype) (O.toSubgroup.subgroupOf I) := by
    rw [fixedField_comp_subtype]
    exact fixedField_action_antitone X (by rintro _ ⟨e, m, rfl⟩; exact m) hf
  have := (S''.2.2.2.2 f m).2
  calc w (X.D f) = w (X.D s) * w (D' f) := by rw [hD', ← map_mul, mul_inv_cancel_left₀ s0]
    _ ≤ w (X.D s) * w (D' s') * w f := (mul_le_mul_of_nonneg_left this (w.nonneg _)).trans_eq (by ring)
theorem exists_uniform_val_derivation_le_mul (h4 : H4) (sm : InertiaFieldSmooth) {ζ : ℕ → Qb p} (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (O : OpenSubgroup X.P) {u : X.T.KK} (m : u ∈ fx (Qb p) X.T.af O)
    (t : Transcendental (Qb p) u) : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, LiesOverDiscBoundary p w u → ∀ f ∈ fx (Qb p) X.T.af O, w (X.D f) ≤ B * w f := by
  obtain ⟨S, hS, h⟩ := exists_finset_liesOverDiscBoundary_eqOn h4 t (T.B.isAlgebraic_adjoin_branchedGaloisCover X.T t) m (fg_fixedField_openSubgroup X O)
  choose! Bf hB using fun w (g : LiesOverDiscBoundary p w u) => exists_val_derivation_le_mul X sm hζ O g
  refine ⟨∑ w ∈ S, |Bf w|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun w g f hf => ?_⟩
  obtain ⟨w', m', e⟩ := h w g
  rw [e _ (derivation_mem_fixedField X hf), e f hf]
  exact (hB w' (hS w' m') f hf).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (f := fun w => |Bf w|) (fun _ _ => abs_nonneg _) m')) (w'.nonneg _))
include X in
theorem norm_prime_eq_inv₆ : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
  rw [← X.gd.2.1, map_natCast]
  exact val_prime_eq_inv₂ ⟨X.gd.1, X.gd.2.1⟩
end
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} {u : F}
theorem val_aeval_eq_leadingCoeff_mul_prod_roots (h : NormalizedValueCondition p w) (u : F) (P : (Qb p)[X]) : w (aeval u P) = ‖P.leadingCoeff‖ * (P.roots.map fun z => w (u - algebraMap _ F z)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, aeval_C, map_mul, h.2, map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  simp [Function.comp_def]
theorem leadingCoeff_mul_pow_le_val_aeval {r : ℝ} (h : LiesOverDiscRadiusGe p w u r) (P : (Qb p)[X]) : ‖P.leadingCoeff‖ * r ^ P.roots.card ≤ w (aeval u P) := by
  rw [val_aeval_eq_leadingCoeff_mul_prod_roots h.1]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := Multiset.prod_map_le_prod_map₀ (s := P.roots) (fun _ => r) (fun z => w (u - algebraMap _ F z)) (fun _ _ => h.2.2.1.le) fun z _ => h.2.2.2 z
  simpa using this
theorem val_aeval_le_leadingCoeff_mul_prod_max (h : NormalizedValueCondition p w) (l : w u ≤ 1) (P : (Qb p)[X]) : w (aeval u P) ≤ ‖P.leadingCoeff‖ * (P.roots.map fun z => max 1 ‖z‖).prod := by
  rw [val_aeval_eq_leadingCoeff_mul_prod_roots h]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => w.nonneg _) fun z _ => (val_sub_le_max h _ _).trans (max_le_max l (h.2 z).le)
theorem exists_discValueCondition_smul_of_norm_lt {x : F} {a b : Qb p} (g : LiesOverDiscBoundary p w (a • x - algebraMap _ F b)) : ∃ R > (0 : ℝ), ∀ β : Qb p, β ≠ 0 → ‖β‖ < R → DiscValueCondition p w (β • x) := by
  have a0 : a ≠ 0 := fun o => by
    have := g.2 (-b)
    rw [o, zero_smul, map_neg, zero_sub, sub_self, map_zero] at this
    exact absurd (this ▸ le_max_left 1 ‖-b‖) (by norm_num)
  have na : 0 < ‖a‖ := norm_pos_iff.2 a0
  have e : ∀ c : Qb p, w (x - algebraMap _ F c) = max 1 ‖a * c - b‖ / ‖a‖ := fun c => by
    rw [eq_div_iff na.ne', ← g.2, ← g.1.2 a, ← map_mul]
    congr 1
    rw [Algebra.smul_def, map_sub, map_mul]
    ring
  refine ⟨‖a‖ / max 1 ‖b‖, div_pos na (lt_max_of_lt_left one_pos), fun β β0 l => ?_⟩
  have nb : 0 < ‖β‖ := norm_pos_iff.2 β0
  have f : ∀ c : Qb p, w (β • x - algebraMap _ F c) = ‖β‖ * (max 1 ‖a * (c / β) - b‖ / ‖a‖) := fun c => by
    rw [← e, ← g.1.2 β, ← map_mul]
    congr 1
    rw [Algebra.smul_def, mul_sub, ← map_mul, mul_div_cancel₀ _ β0]
  have f0 : w (β • x) = ‖β‖ * (max 1 ‖b‖ / ‖a‖) := by simpa using f 0
  have l1 : w (β • x) < 1 := by
    rw [f0, ← mul_div_assoc, div_lt_one na]
    exact (lt_div_iff₀ (lt_max_of_lt_left one_pos)).1 l
  exact ⟨l1, ‖β‖ / ‖a‖, g.1, l1.le, div_pos nb na, fun c => by
    rw [f, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right nb.le (le_max_left _ _)) na.le⟩
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
