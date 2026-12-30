import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LongMap
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.FixedOrthogonalSums
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.InnerProductUpward
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.Freeness

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
variable {v : Win c.F} {σ τ : Type} [Fintype σ] [Fintype τ] {N m M R R' D s s₀ μ μ' : ℕ → ℕ} {ν : σ → ℕ → ℕ} {B : σ → Prop} {h : c.IntegralMapPair} {p : σ → LetterRow g δ × ℕ}
  {X : Set ℕ} {f : ℕ → ℕ} {b i a i' a' x x' o J : ℕ} {y y' : Lt} {e e' e₀ : BoxSides c.b c.V} {w w' : c.S.X (P v)} {q : SignedMove} {S : Set (c.S.X (P v))} {cp : ℕ × TT g → ℕ} {ε : ℝ}
omit [Fact l.Prime] in
theorem lt_of_mem_singleton_of_lt (n : x < b) : ∀ y ∈ ({x} : Set ℕ), y < b := fun _ a => a ▸ n
theorem shear_unimodular_of_lt (o : ∀ x ∈ X, x < b) (n) : IntegralMapPairCondition (sh c X (sp b n) 1) := (sh_sl boundedMultiplier_one (spareCopy_notMem o)).1
theorem shear_actions_commute_of_lt {X' : Set ℕ} (o : ∀ x ∈ X, x < b) (o' : ∀ x ∈ X', x < b) (y) :
    Tm v e (sh c X (sp b a) 1) (Tm v e (sh c X' (sp b a') 1) y) = Tm v e (sh c X' (sp b a') 1) (Tm v e (sh c X (sp b a) 1) y) :=
  move_comp_eq_of_mul_eq (shear_unimodular_of_lt o' a') (shear_unimodular_of_lt o a) (shear_unimodular_of_lt o a) (shear_unimodular_of_lt o' a') (.of_forall fun j t => by
    simp only [sh, mul_add, add_mul, one_mul, mul_one, Pi.one_apply, one_smul, shift_mul_shift_eq_zero (spareCopy_notMem o), shift_mul_shift_eq_zero (spareCopy_notMem o'), add_zero]; abel) y
abbrev mU (i a i' a' x J : ℕ) (cp : ℕ × TT g → ℕ) (t : Fin J × TT g) : SignedMove := [(1, ⟨i, a, cp (t.1, t.2)⟩, ⟨i', a', x⟩)]
omit [Fact l.Prime] in
theorem injective_comp_prod_eta (ci : Injective cp) : Injective fun t : Fin J × TT g => cp (t.1, t.2) := fun _ _ e => have e := Prod.ext_iff.1 (ci e); Prod.ext (Fin.ext e.1) e.2
omit [Fact l.Prime] in
theorem fill_neg (μ : Fin (g + g) → ℤ) (r r' : LetterRow g δ) : fill (-μ) r r' = -fill μ r r' := by
  simp only [fill, ← Finset.sum_neg_distrib, apply_ite Neg.neg, neg_zero, Pi.neg_apply]
theorem isFixedByMove_neg_one (k : IsFixedByMove v [(1, y, y')] M w) : IsFixedByMove v [(-1, y, y')] M w := fun μ u => by
  have : shE (c := c) [(-1, y, y')] μ = shE [(1, y, y')] (-μ) := funext₂ fun _ j => congrArg (1 + ·) (by
    ext r r'; simp only [SignedMove.nil, List.map, List.sum_cons, List.sum_nil, add_zero, one_smul, neg_smul, Matrix.neg_apply, arr, Pi.neg_apply, neg_vecMul, fill_neg]
    split_ifs <;> simp [add_comm])
  exact this ▸ k _ (by simpa using u)
theorem pairingCondition (c : Cx A Φ K l k δ Ax) (d : ℕ) (hd : d ≤ δ) (hi : i < 2 * δ) : Prg δ Φ.E (2 * d + i % 2) (d + (δ - i / 2)) (2 * d + (i + 1) % 2) (d + (δ - (i + 1) / 2)) := by
  rcases Nat.mod_two_eq_zero_or_one i with o | o
  · rw [show 2 * d + (i + 1) % 2 = 2 * d + i % 2 + 1 by omega, show (i + 1) / 2 = i / 2 by omega]; exact progression_rise (by omega) (by omega)
  · rw [show 2 * d + i % 2 = 2 * d + (i + 1) % 2 + 1 by omega, show d + (δ - i / 2) = d + (δ - (i + 1) / 2) + 1 by omega]
    exact progression_fall (by omega) (by omega) c.E_unit ⟨0, by have := c.std.2.2.2.2; omega⟩
variable (c) in
def Gro (N R : ℕ → ℕ) (μ : ℕ → ℕ → ℕ) : Prop := ∀ i < 2 * δ, ∀ᶠ j in c.UU, μ (i + 1) j = R j * μ i j ∧ μ (i + 1) j ∣ N j ∧ R j ∣ μ i j
theorem growth_bound (k : ∀ᶠ j in c.UU, 0 < N j ∧ R j ∣ R' j ∧ R' j ^ (2 * δ + 1) ∣ N j) : Gro c N R fun i => N / R' ^ (2 * δ) * R ^ i := fun i l => k.mono fun j ⟨p, ⟨u, k⟩, w, e⟩ => by
  have : 0 < R' j := Nat.pos_of_ne_zero fun z => by simp [e, z] at p
  obtain ⟨d, q⟩ := Nat.exists_eq_add_of_lt l
  simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Nat.div_eq_of_eq_mul_right (k := R' j * w) (pow_pos this (2 * δ)) (e.trans (by ring))]
  exact ⟨by ring, ⟨u ^ (i + 1) * R' j ^ d, by rw [e, q, k]; ring⟩, ⟨u * w * R j ^ i, by rw [k]; ring⟩⟩
abbrev kc (v : Win c.F) (N : ℕ → ℕ) (μ : ℕ → ℕ → ℕ) (d i x : ℕ) := k1 v N (μ i) (2 * d + i % 2) (d + (δ - i / 2)) x True
variable (z : CarrierHypotheses v)
include z
theorem fixed_boxSum (L : L0 v e s M) (k : q.IsAdmissibleMove δ) (a : ScaleComparison c 0 (c.wt (Rc.pw v 1)) D) (b : ScaleComparison c 4 D s) {y y'} (m : IsFixedByMove₂ v e q D y) (m' : IsFixedByMove₂ v e q D y') : IsFixedByMove₂ v e q D (y ⊞₂ y') := fun f r => by
  rw [(((tl z L).hat q D k a b).2 f r).1.box, m f r, m' f r]
theorem inner_lift_eq_zero_of_ne {s' M'} (L : L0 v e s M) (L' : L0 v e' s' M') (o : ScaleComparison c 1 s s') (m : k1 v N μ i a x True ∈ CarrierDomain v e s M) (m' : k1 v N μ' i' a' x' True ∈ CarrierDomain v e' s' M') (n : x ≠ x') :
    ip (lf e' (cr e s M (k1 v N μ i a x True))) (cr e' s' M' (k1 v N μ' i' a' x' True)) = 0 :=
  (z.Or e s M e' s' M' _ _ _ m.1 _ m'.1 _ _ _ L.1 L'.1 o L.2.1 L'.2.1 L.2.2 L'.2.2 (isCarrier_carrier m) ((up_iff_eq_lift z L.1 L'.1 o (isCarrier_carrier m).1.1 _).2 rfl) (isCarrier_carrier m') (rowCarrier_on_image z.H z.I p1_inj) (rowCarrier_on_image z.H z.I p1_inj)
    (Finset.disjoint_left.2 fun _ a a' => let ⟨_, _, e⟩ := Finset.mem_image.1 a; let ⟨_, _, e'⟩ := Finset.mem_image.1 a'; n (e.trans e'.symm))).trans
    (rowCarrier_sum_elim_and_inner_eq_zero z.H z.I (sum_elim_injective_of_ne p1_inj p1_inj fun _ _ => n)).2
theorem cellSum_mem_cone (k : IsClosedUnderAddSmul S) (ci : Injective cp) (cx : ∀ t, cp t ≠ x) (m : k1 v N μ' i' a' x True ∈ S) (m' : ∀ t, k1 v N μ i a (cp t) True ∈ S) : wU v N μ' μ i a i' a' x J cp ∈ S :=
  Set.mem_of_eq_of_mem (rowCarrier_sum_elim_and_inner_eq_zero z.H z.I (upwardPosition_injective ci cx)).1 <| k.box m (rowCarrier_of_forall_single_mem z.H z.I k (μ := fun _ => μ) (B := fun _ => True) (injective_comp_prod_eta ci) fun _ => m' _)
theorem map_commutes_matrixAction (L : L0 v e s M) (k : q.IsAdmissibleMove δ) (a : ScaleComparison c 0 (c.wt (Rc.pw v 1)) D) (b : ScaleComparison c 4 D s) (u : Cx.Cen h) (r : ∀ᶠ j in c.UU, ∀ B μ t, q.nil B μ * h t j = h t j * q.nil B μ)
    {f} (m : f ∈ Hat v e q D) {y} (n : Fam e y) : f (Tm v e h y) = Tm v e h (f y) := by
  have i := (tl z L).hat q D k a b
  have n' : Fam e (f y) := (i.2 f m).2.1.1 n
  obtain ⟨d, p, rfl⟩ := m
  have i₀ := i.1 0 fun _ _ => Nat.zero_le _
  have t := ((tl z L).cen h u).2.2.2.2 q q (c.τ * D)
  have e := fun y => @Function.invFun_eq _ _ ⟨0⟩ _ y ((mv_bij i₀).2 y)
  refine (mv_bij i₀).1 ((e _).trans ?_)
  rw [← t d y n r (i.1 d p), ← t 0 _ n' r i₀]; exact congrArg _ (e _).symm
theorem hat_sh (L : L0 v e s M) (k : SignedMove.IsAdmissibleMove δ [(1, y, y')]) (a : ScaleComparison c 0 (c.wt (Rc.pw v 1)) D) (b' : ScaleComparison c 4 D s) (o : ∀ x ∈ X, x < b) (l : y'.c < b) (l' : y.c ∉ X)
    {f} (m : f ∈ Hat v e [(1, y, y')] D) (n) {u} (r : Fam e u) : f (Tm v e (sh c X (sp b n) 1) u) = Tm v e (sh c X (sp b n) 1) (f u) :=
  map_commutes_matrixAction z L k a b' (sh_cen boundedMultiplier_one (spareCopy_notMem o)) (by
    filter_upwards [c.J_top.eventually_gt_atTop y.c, c.J_top.eventually_gt_atTop y'.c] with j p p' B μ t
    simp only [nil_one, sh, mul_add, add_mul, mul_one, one_mul, Pi.one_apply, one_smul, arrowMatrix_mul_shiftMatrix_eq_zero p l', shiftMatrix_mul_arrowMatrix_eq_zero p' fun _ _ => (l.trans_le le_spareCopy).ne']) m r
omit z
structure IsCellRepresentation (S : Set (c.S.X (P v))) (F : c.S.X (P v) → CarrierSpace v e') (s M N R : ℕ → ℕ) : Prop extends Rl S F s M where
  full : ∀ i a x, k1 v N 1 i a x True ∈ S ∧ F (k1 v N 1 i a x True) = cn c.S e' (k1 v N 1 i a x True)
  pi : ∀ {σ : Type} [Fintype σ] {ν} {p : σ → LetterRow g δ × ℕ} {B} i a x x', Injective p → (∀ᶠ j in c.UU, ∀ α, ν α j ∣ N j) → kw v N ν p B ∈ S →
    ((∀ α, (p α).2 ≠ x') → Pi' v e' x' ⟨i, a, x⟩ (F (kw v N ν p B))) ∧ (x ≠ x' → (∀ α, (p α).2 ≠ x) → Pi' v e' x' ⟨i, a, x⟩ (F (kw v N ν p B ⊞₂ k1 v N 1 i a x True)))
  num : ScaleComparison c 2 M R ∧ Sml c R
include z
theorem isCellRepresentation_of_power (k : LongMapSecondCondition v) (L : LevelScaleCondition v o e s M R R') (d : IsPowerInCellRange (c := c) N) {U : CarrierSpace v e → CarrierSpace v e'} (r : Rl S (fun w => U (cr e s M w)) s M) (l : S ⊆ CarrierDomain v e s M)
    (t : ∀ w ∈ S, ∀ h, IntegralMapPairCondition h → Tm v e h (cr e s M w) = cr e s M w → Tm v e' h (U (cr e s M w)) = U (cr e s M w))
    (f : ∀ i a x, k1 v N 1 i a x True ∈ S ∧ U (cr e s M (k1 v N 1 i a x True)) = cn c.S e' (k1 v N 1 i a x True)) : IsCellRepresentation S (fun w => U (cr e s M w)) s M N R :=
  ⟨r, f, fun i a x x' j q m => have k := k e s M N _ _ _ _ i a x x' L.l0 d j q (l m)
    ⟨fun o h u p => t _ m h u (k.1 o h u p), fun n o h u p => t _ (r.see.cn.box m (f i a x).1) h u (k.2 n o h u p)⟩,
    L.2.2.2.1, (L.num z.I).2.of ((L.num z.I).1.mono fun _ a => a.1)⟩
theorem full_mem_carriers (L : L0 v e s M) (d : IsPowerInCellRange (c := c) N) (i a x) : k1 v N 1 i a x True ∈ CarrierDomain v e s M ∧ cr e s M (k1 v N 1 i a x True) = cn c.S e (k1 v N 1 i a x True) :=
  mem_domain_and_reading_eq z L (rowCarrier_mem_hull z p1_inj) (con_full z.H z.I z.Mo d)
variable (H : TwoLevelData v)
theorem TwoLevelData.pw : IsPowerInCellRange (c := c) H.N := (H.dvd.and (H.L.nn z.I le_rfl).1).mono fun _ a => a.1.1.trans a.2
theorem highLow_high_condition (k : LongMapSecondCondition v) : IsCellRepresentation (CarrierDomain v H.e' H.u' H.M') H.hi H.u' H.M' H.N H.R' :=
  isCellRepresentation_of_power z k H.L' (H.pw z) (U := id) (rl0 z H.L'.l0) le_rfl (fun _ _ _ _ => id) (full_mem_carriers z H.L'.l0 (H.pw z))
theorem highLow_low_condition (k : LongMapSecondCondition v) (t : H.HasScalarTwist) : IsCellRepresentation (CarrierDomain v H.e H.u H.M) H.lo H.u H.M H.N H.R :=
  isCellRepresentation_of_power z k H.L (H.pw z) (rl1 z H.L.l0 H.L'.1 H.le.1) le_rfl (fun w m h u o => by
    obtain ⟨U, -, a, b⟩ := z.Mo.lift _ _ _ _ H.L.1 H.L'.1 H.le.1
    have e : ∀ y, Fam H.e y → lf H.e' y = U y := fun y f => ((a y f).2 _).1 ((up_iff_eq_lift z H.L.1 H.L'.1 H.le.1 f _).2 rfl)
    rw [e _ (isCarrier_carrier m).1.1, ← b h _ u, o]) fun i a x => ⟨(full_mem_carriers z H.L.l0 (H.pw z) i a x).1, by rw [(full_mem_carriers z H.L.l0 (H.pw z) i a x).2, t.1]⟩

end TranscendenceDegreeOne.E.Ca
