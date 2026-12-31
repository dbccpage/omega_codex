import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LongMap
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.LongMap.NilpotentPart
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Main

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetModuleSystems MumfordTateTateForms.LG Classical Cx Function BJ
open MumfordTateTateForms (slotwiseTensorAction)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {v : Win c.F} {b : Bool} {i a x x' i' a' y y' j : ℕ}
namespace BJ
section
omit [Fact l.Prime]
variable {S : Type} [CommRing S]
theorem pattern_component (t) : (pat (c := c) b i a x x' j t).b = 0 := by cases t <;> cases b <;> rfl
theorem pattern_apply_at (X : TensorCoordinates₂ g δ S) : (pat (c := c) b i a x x' j).at X = .lin (1 + nm _ b i a x x' X) := by
  refine Aff.ext ?_ (by ext; simp [Lp.at, pattern_component, Aff.lin])
  ext r' r
  cases b
  · simp [Lp.at, pat, Aff.lin, add, nm, kb, arr, one_apply, Matrix.sum_apply]
  · simp only [Lp.at, pat, Aff.lin, nm, kb, arr, cond, Fintype.sum_option, Option.elim, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, kx,
      MonoidHom.coe_mk, OneHom.coe_mk, Aff.one_a, one_apply, smul_eq_mul, one_mul]
    split_ifs <;> simp
theorem abs_pattern_bound (t r r') : |(pat (c := c) b i a x x' j t).a r r'| ≤ 2 := by
  cases t <;> cases b <;> simp only [pat, Option.elim, cond, add, Aff.lin, MonoidHom.coe_mk, OneHom.coe_mk, Aff.one_a, Matrix.add_apply, one_apply, arr, Matrix.zero_apply] <;>
    (try split_ifs) <;> simp
def pp (p p' : ∀ j, c.Lp j) (j : ℕ) : c.Lp j := fun t => ⟨(p j t).a + (p' j t).a - t.elim 1 0, 0⟩
theorem patternPair_at (X : TensorCoordinates₂ g δ S) : (pp (c := c) (pat b i a x x') (pat b i' a' y y') j).at X = .lin (1 + (nm _ b i a x x' X + nm _ b i' a' y y' X)) := by
  refine Aff.ext ?_ (by ext; simp [Lp.at, pp, Aff.lin])
  have e : ((pp (c := c) (pat b i a x x') (pat b i' a' y y') j).at X).a = ((pat b i a x x' j).at X).a + ((pat b i' a' y y' j).at X).a - 1 := by
    ext r' r
    simp [Lp.at, pp, Matrix.sum_apply, one_apply, mul_add, Finset.sum_add_distrib]
    ring
  rw [e, pattern_apply_at, pattern_apply_at]
  change 1 + _ + (1 + _) - 1 = 1 + _
  abel
theorem lin_comm {I C : Type} [Fintype I] [DecidableEq I] {M N : Matrix I I S} (h : Commute M N) : Commute (Aff.lin (1 + M) : Aff I C S) (.lin (1 + N)) :=
  ((Commute.one_left _).add_left ((Commute.one_right _).add_right h)).map _
theorem lin_nil {I C : Type} [Fintype I] [DecidableEq I] {M : Matrix I I S} (h : M * M = 0) : IsUnit (Aff.lin (1 + M) : Aff I C S) :=
  (IsNilpotent.isUnit_one_add ⟨2, by rw [sq, h]⟩).map _
theorem lt_J (L : List ℕ) : ∀ᶠ j in c.UU, ∀ t ∈ L, t < c.J j := by simpa using J_lt (c := c) L.toFinset
theorem lin_tens {J : ℕ} [NeZero J] {M N : MS' g δ J S} {T u} (h : (tens (C := Unit × Fin J) T u).a * M = N * (tens (C := Unit × Fin J) T u).a) :
    (tens T u * .lin (1 + M) : Aff _ (Unit × Fin J) S) = .lin (1 + N) * tens T u :=
  Aff.ext (show _ * (1 + M) = (1 + N) * _ by rw [mul_add, add_mul, h, mul_one, one_mul]) (show (tens (C := Unit × Fin J) T u).a * 0 + 0 = (1 + N) * 0 + 0 by rw [Matrix.mul_zero, Matrix.mul_zero])
theorem cov_pattern (h : i ≤ 1) (o : x ≠ x') : Cx.Cov (c := c) (pat b i a x x') := ⟨1, by
  filter_upwards [lt_J [x, x'], c.Q_top.eventually_ge_atTop 2] with j q p
  refine ⟨fun t r => ⟨fun r' => (abs_pattern_bound t r r').trans (by simpa using p), fun s => by simp [pattern_component]⟩, fun S _ X => ?_⟩
  simp only [pattern_apply_at]
  exact ⟨lin_nil (arrow_mul_arrow_eq_zero (q x (by simp)) (q x' (by simp)) o), fun t u => lin_tens (nilpotentPart_matrix_tensor h)⟩⟩
theorem cov_patternPair (h : i ≤ 1) (h' : i' ≤ 1) (o : [x, x', y, y'].Nodup) : Cx.Cov (c := c) (pp (pat b i a x x') (pat b i' a' y y')) := ⟨1, by
  filter_upwards [lt_J [x, x', y, y'], c.Q_top.eventually_ge_atTop 5] with j q p
  refine ⟨fun t r => ⟨fun r' => ?_, fun s => by simp [pp]⟩, fun S _ X => ?_⟩
  · have := abs_le.1 (abs_pattern_bound (c := c) (b := b) (i := i) (a := a) (x := x) (x' := x') t r r')
    have := abs_le.1 (abs_pattern_bound (c := c) (b := b) (i := i') (a := a') (x := y) (x' := y') t r r')
    cases t <;> simp only [pp, Option.elim, Matrix.sub_apply, Matrix.add_apply, one_apply, Pi.zero_apply, Matrix.zero_apply, abs_le, pow_one] <;> (try split_ifs) <;> omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.nodup_cons, not_or] at q o
  simp only [patternPair_at]
  refine ⟨lin_nil ?_, fun t u => lin_tens (by rw [mul_add, add_mul, nilpotentPart_matrix_tensor h, nilpotentPart_matrix_tensor h'])⟩
  rw [mul_add, add_mul, add_mul]
  exact (congrArg₂ _ (congrArg₂ _ (arrow_mul_arrow_eq_zero q.1 q.2.1 o.1.1) (arrow_mul_arrow_eq_zero q.2.2.1 q.2.1 (Ne.symm o.2.1.1))) (congrArg₂ _ (arrow_mul_arrow_eq_zero q.1 q.2.2.2 o.1.2.2)
    (arrow_mul_arrow_eq_zero q.2.2.1 q.2.2.2 o.2.2.1))).trans (by simp)⟩
end
variable {z : Φ.T} {o : BoxSides c.b (Fin n)} {h h' h'' : ∀ j, c.LevelAffineMap j ℤ} {t t' : Cx.JetMatrix₂ v o}
omit [Fact l.Prime] in
theorem quasiInvertible_of_flatFrame {T} (p : IsConstantInFlatFrames v z o T t) : c.S.AsymptoticMatrixCondition t := quasiInvertible_of_isUnit (p.mono fun _ p => p.1)
theorem isConstantInFlatFrames_mul (d : Sds v) (p : IsConstantInFlatFrames v z o (bA v ℂ h) t) (p' : IsConstantInFlatFrames v z o (bA v ℂ h') t') (e : ∀ᶠ j in c.UU, IsUnit (h j) ∧ IsUnit (h' j) ∧ h j * h' j = h'' j) :
    IsConstantInFlatFrames v z o (bA v ℂ h'') (t' * t) := ((d.mul z o _ _ _ _ p' p).and e).mono fun j ⟨q, e⟩ => by
  rwa [Pi.mul_apply (bA v ℂ h'), ← d.bA_mul ℂ h h' j e.1 e.2.1, show bA v ℂ (h * h') j = bA v ℂ h'' j by simp only [bA, Pi.mul_apply, e.2.2]] at q
theorem commute_op_of_flatFrame (d : Sds v) (p : IsConstantInFlatFrames v z o (bA v ℂ h) t) (p' : IsConstantInFlatFrames v z o (bA v ℂ h') t') (e : ∀ᶠ j in c.UU, IsUnit (h j) ∧ IsUnit (h' j) ∧ Commute (h j) (h' j)) :
    Function.Commute (c.S.op t) (c.S.op t') := op_op_eq_of_mul_eq (quasiInvertible_of_flatFrame p) (quasiInvertible_of_flatFrame p') (quasiInvertible_of_flatFrame p') (quasiInvertible_of_flatFrame p) (d.uniq z o _ _ _ _
  (isConstantInFlatFrames_mul (h'' := h * h') d p' p (e.mono fun _ e => ⟨e.2.1, e.1, e.2.2.symm⟩)) (isConstantInFlatFrames_mul d p p' (e.mono fun _ e => ⟨e.1, e.2.1, rfl⟩)) (.of_forall fun _ => rfl))
theorem iso_inv {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] {f f' g : X → X} (a : Iso f) (b : Iso f') (e : ∀ x, f (g x) = f' x) : Iso g :=
  .of (.of_dist_eq fun x y => by rw [← a.dist_eq, e, e, b.dist_eq]) fun r x => a.1.injective (by rw [e, a.2.1, e, b.2.1])
end BJ
namespace TwoLevelData
variable (H : TwoLevelData v) (z : CarrierHypotheses v) (J : c.Jets) (d : Sds v)
include z
theorem fil : Fil H.e' H.o := by
  have T := H.L'.1
  refine ⟨c.good _ ?_, T.1.mono fun _ a u => a (.inr u), fun i => (div_lim (f := H.u') (f' := H.m) ?_).congr'
    ((T.1.and H.jet.1).mono fun j a => by simp only [a.1 (.inl i), a.2 i, Sum.elim_inl])⟩
  · filter_upwards [powerGap_iff_eventually_mul_pow_le.1 (lt' (i'' := 3) H.L'.2.1 le0), wt_pos z.I, T.1] with j a p q u
    exact ((Nat.le_mul_of_pos_left _ p).trans a).trans_eq (q (.inl u)).symm
  · filter_upwards [powerGap_iff_eventually_mul_pow_le.1 (lt' (i'' := 1) H.le.2.1 le0), th_num z.I T] with j a p
    exact ⟨p.2.2.2.1, by simpa using a⟩
theorem ord : Cx.Ord H.o H.m := by
  filter_upwards [powerGap_iff_eventually_mul_pow_le.1 (lt' (i'' := 0) H.le.2.1 le0), lt' (i'' := 0) H.le.2.2 H.L'.l0.2.2, th_num z.I H.L'.1, H.jet.1] with j a b p q
  rw [pow_zero, mul_one] at a b
  exact ⟨p.2.2.2.1.trans_le a, by exact_mod_cast b, fun i => (q i).le⟩
include d in
theorem jk (h : i ≤ 1) (o : x ≠ x') : IsConstantInFlatFrames v H.s.z H.o (H.s.bA v ℂ (pat b i a x x')) (epsilon (IsConstantInFlatFrames v H.s.z H.o (H.s.bA v ℂ (pat b i a x x')))) :=
  epsilon_spec ((d.ex H.s _ H.o H.m (cov_pattern h o) (H.ord z) (lt' H.L'.2.1 H.le.2.1)).imp fun _ q => q.1)
include J
theorem val {y} (f : Fam H.e' y) : c.bk.Val H.Ψ y (H.r y) :=
  let ⟨x, _, p, _⟩ := J.val _ H.s.mem 0 _ _ _ H.jet.2 (H.fil z) y y f f; epsilon_spec (p := c.bk.Val H.Ψ y) ⟨x, p⟩
theorem r_eq {y w} (p : c.bk.Val H.Ψ y w) : H.r y = w := val_uniq (H.val z J (c.bk.into _ _ _ p).1) p
theorem see : See {y | Fam H.e' y} H.r := by
  have k := c.bk.cn (FrameProductIndex v) H.e' (H.fil z).1
  have e : ∀ y, Fam H.e' y → ∀ y', Fam H.e' y' → dist (H.r y) (H.r y') = dist y y' := fun y f y' f' => by
    obtain ⟨x, x', p, p', q⟩ := J.val _ H.s.mem 0 _ _ _ H.jet.2 (H.fil z) y y' f f'
    rwa [H.r_eq z J p, H.r_eq z J p']
  exact .of k.2 k.1 ⟨fun r y f => H.r_eq z J (c.bk.ren _ _ _ 1 r (H.val z J f)).2, fun y f y' f' => ⟨e y f y' f',
    (c.bk.lip _ _ _ _ _ (H.val z J f) (H.val z J f')).2 (e y f y' f') _ (H.val z J (k.1.box f f'))⟩⟩
theorem matrixAction_over {h : c.IntegralMapPair} (u : IntegralMapPairCondition h) : H.LiesOverJets (Tm v H.e' h) (o₁ c.S (c.Gx.mul H.o.ix) (both v K h)) :=
  ⟨(operator_laws.op_iso _ (qk (q_both u) _)).1, fun y f => H.r_eq z J ((J.cst _ H.Ψ _ y (H.fil z).1 (q_both u)).2 _ (H.val z J f))⟩
include d
theorem sj : H.IsJetSystem where
  see := H.see z J
  iso b i h a _ x x' o := ⟨(operator_laws.op_iso _ (quasiInvertible_of_flatFrame (H.jk z d h o))).1, by
    rintro rfl
    have u : Cx.Cen (aD (c := c) i a x x') := ⟨by
      filter_upwards [lt_J [x, x'], bd_one (c := c)] with j q p t
      refine ⟨IsNilpotent.isUnit_one_add ⟨2, (sq _).trans (arrow_mul_arrow_eq_zero (q x (by simp)) (q x' (by simp)) o)⟩, fun r r' =>
        (abs_pattern_bound (c := c) (b := false) none r r').trans (((p true).2.trans (p true).1).trans ?_)⟩
      rw [cond_true]; exact_mod_cast Nat.pow_le_pow_right c.std.1.pos (show c.ν j ≤ 2 * c.ν j by omega), .of_forall fun _ _ _ _ _ _ => cen_add⟩
    have e := opc (quasiInvertible_of_flatFrame (H.jk z d h o)) (d.uniq _ _ _ _ _ _ (H.jk (b := false) (a := a) z d h o) (d.cen _ H.s.mem H.o _ u) (.of_forall fun j => by
      rw [← d.inducedMatrix_linear ℂ fun _ => (add (C := Unit) 1 ⟨i, a, x⟩ ⟨i, a, x'⟩).a]
      simp only [NodeClassWithJet.bA, pattern_apply_at, nm, cond, mul_zero, zero_add]; rfl))
    exact (show H.G false i a x x' = _ from e) ▸ H.matrixAction_over z J u.1⟩
  tm X f o := have u := sh_cen (c := c) boundedMultiplier_one o
    ⟨_, H.matrixAction_over z J u.1, fun b i h a _ x m x' o' m' => commute_op_of_flatFrame (h' := fun j => .lin (sh c X f 1 true j)) d (H.jk z d h o')
      (by rw [d.inducedMatrix_linear]; exact d.cen _ H.s.mem H.o _ u) (by
      filter_upwards [lt_J [x, x'], u.1] with j q p
      rw [pattern_apply_at]
      exact ⟨lin_nil (arrow_mul_arrow_eq_zero (q x (by simp)) (q x' (by simp)) o'), (p true).1.map _,
        lin_comm (Commute.smul_right ((arrowMatrix_mul_shiftMatrix_eq_zero (q x (by simp)) m).trans (shiftMatrix_mul_arrowMatrix_eq_zero (q x' (by simp)) m').symm) _)⟩)⟩
  hat q D ok w w' f m := by
    have T := (tl z H.L'.l0).hat q D ok w w'
    have bi := (T.2 f m).2.1
    obtain ⟨s, hs, e⟩ := m
    obtain ⟨θ, r⟩ := T.1 s hs
    obtain ⟨θ₀, r₀⟩ := T.1 0 fun _ _ => Nat.zero_le _
    have R := J.rep _ H.s.mem 0 _ _ _ H.jet.2 (H.fil z) _ _ r
    have R₀ := J.rep _ H.s.mem 0 _ _ _ H.jet.2 (H.fil z) _ _ r₀
    have I₀ := operator_laws.op_iso _ R₀.1
    choose f' e' using fun y => I₀.2 (c.S.op (onM H.Ψ (moveMonomialMatrix v q (c.τ * D) s)) y)
    have cm : ∀ p t, Cx.Cov p → IsConstantInFlatFrames v H.s.z H.o (H.s.bA v ℂ p) t → (∀ᶠ j in c.UU, ∀ (S : Type) [CommRing S] B μ (x : TensorCoordinates₂ g δ S), q.sh B μ * (p j).at x = (p j).at x * q.sh B μ) →
        Function.Commute (c.S.op t) f' := fun p t cv k o y => I₀.1.1.injective (by
      rw [e', ← op_op_eq_of_mul_eq (quasiInvertible_of_flatFrame k) R₀.1 R₀.1 (quasiInvertible_of_flatFrame k) (d.hat _ p _ _ _ t q q _ 0 cv H.jet.2 k o), e']
      exact op_op_eq_of_mul_eq (quasiInvertible_of_flatFrame k) R.1 R.1 (quasiInvertible_of_flatFrame k) (d.hat _ p _ _ _ t q q _ s cv H.jet.2 k o) y)
    refine ⟨f', ⟨iso_inv I₀.1 (operator_laws.op_iso _ R.1).1 e', fun y F => I₀.1.1.injective ?_⟩, fun b i h a ha x x' o => ⟨fun k => cm _ _ (cov_pattern h o) (H.jk z d h o) ?_,
      fun i' h' a' ha' y y' nd k => ?_⟩⟩
    · have := (R₀.2 _ _ (H.val z J (bi.1 F))).2
      rw [show mv H.e' (moveMonomialMatrix v q (c.τ * D) 0) (f y) = mv H.e' (moveMonomialMatrix v q (c.τ * D) s) y from
        (congrArg _ (congrFun e y)).trans (@invFun_eq _ _ ⟨0⟩ _ _ ((mv_bij ⟨θ₀, r₀⟩).2 _))] at this
      exact (val_uniq this (R.2 _ _ (H.val z J F)).2).trans (e' _).symm
    · filter_upwards [lt_J [x, x'], lt_J (q.map (·.2.1.c)), lt_J (q.map (·.2.2.c))] with j p p' p'' S _ B μ X
      rw [pattern_apply_at]
      exact lin_comm (nilpotent_commute_matrix (p x (by simp)) (p x' (by simp)) fun t m => ⟨⟨p' _ (List.mem_map_of_mem m), p'' _ (List.mem_map_of_mem m)⟩, k t m⟩)
    · have o' : y ≠ y' := by rintro rfl; simp at nd
      have o'' : x ≠ y' := by rintro rfl; simp at nd
      have p := H.jk (b := b) (a := a) z d h o
      have p' := H.jk (b := b) (a := a') z d h' o'
      have := cm _ _ (cov_patternPair (b := b) (a := a) (a' := a') h h' nd) (isConstantInFlatFrames_mul d p p' (by
        filter_upwards [lt_J [x, x', y, y']] with j p
        rw [pattern_apply_at, pattern_apply_at, patternPair_at, ← map_mul, mul_add, add_mul, add_mul, show nm (c.J j) b i a x x' H.s.e * nm (c.J j) b i' a' y y' H.s.e = 0 from
          arrow_mul_arrow_eq_zero (p x (by simp)) (p y' (by simp)) o'']
        exact ⟨lin_nil (arrow_mul_arrow_eq_zero (p x (by simp)) (p x' (by simp)) o), lin_nil (arrow_mul_arrow_eq_zero (p y (by simp)) (p y' (by simp)) o'), by simp [add_assoc]⟩)) (by
        filter_upwards [lt_J [x, x', y, y']] with j p S _ B μ X
        rw [patternPair_at, k]
        exact lin_comm (BJ.nil_two h h' ha ha' p nd))
      exact (show c.S.op _ = _ ∘ _ from funext (operator_laws.op_mul _ _ (quasiInvertible_of_flatFrame p') (quasiInvertible_of_flatFrame p))) ▸ this
end TwoLevelData
theorem long_map_patterns : LongMapFirstPart := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z J d _ H => H.sj z J d

end TranscendenceDegreeOne.E.Ca
