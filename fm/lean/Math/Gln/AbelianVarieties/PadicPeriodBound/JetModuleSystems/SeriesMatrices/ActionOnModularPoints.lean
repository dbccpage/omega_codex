import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.EvaluationMatrix
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Laws
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.MapsInto
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.PiecesLaws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section
variable {k V ι κ ν N : Type} [Field k] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {s : V → ℕ}
theorem rank_edge₁ {μ J : Type} [Fintype μ] [Fintype J] (f : J → V) {ε : ℝ} (e : 0 ≤ ε) (p : ∀ v, 0 < s v) {A : Matrix μ (ι × ExponentBox₅ s) k}
    (h : ∀ y x, (∀ v, x.2 (f v) + ⌊ε * s (f v)⌋₊ < s (f v)) → A y x = 0) : (A.rank : ℝ) ≤ card J * (ε * card (ι × ExponentBox₅ s)) := by
  refine le_trans ?_ (cod_edge (k := k) f (d := fun v => ⌊ε * s (f v)⌋₊) p fun v => Nat.floor_le (by positivity))
  refine (rank_le_cod (U' := ⊥) fun x hx => _root_.funext fun y => Finset.sum_eq_zero fun a _ => ?_).trans_eq (add_eq_left.2 (by simp))
  exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => h y a fun v => not_le.1 fun l => n (mem_zeroCoordinates_iff.1 ((Submodule.mem_iInf _).1 hx v) a l))
theorem evalMatrix_mul_mulCoeffMatrix (ψ : JetModuleSystems.PolynomialModuleStructure V k ν) (w) (t : Matrix κ ι (MvPolynomial V k)) (y x) (h : ∀ v, (t y.1 x.1).degreeOf v + x.2 v < s v ∨ ψ (X v ^ s v) = 0) :
    (oneKronecker κ (monomialEvaluationMatrix s ψ w) * truncatedMulMatrix s s t) y x = (atM ψ t * oneKronecker ι (monomialEvaluationMatrix s ψ w)) y x := by
  have := box_sum (e := s) ψ.toLinearMap (t y.1 x.1 * monomial (mon x.2) 1) fun m hm => or_iff_not_imp_right.2 fun n v => by
    refine not_le.1 fun l => (h v).elim (fun d => ?_) fun z => n ?_
    · have := monomial_le_degreeOf v (mem_support_iff.2 (le_of_coeff hm).2)
      have e : mon x.2 v = x.2 v := rfl
      rw [Finsupp.tsub_apply] at this; omega
    · rw [← add_tsub_cancel_of_le (Finsupp.single_le_iff.2 l), ← one_mul (1 : k), ← monomial_mul_monomial, ← X_pow_eq_monomial]
      simp [z]
  replace := congrArg (fun A => (A *ᵥ w) y.2) this
  simp only [AlgHom.toLinearMap_apply, map_mul, ← mulVec_mulVec, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simpa [mul_apply, Fintype.sum_prod_type, one_apply, atM, truncatedMulMatrix, monomialEvaluationMatrix, mul_comm, mulVec.eq_1 (ψ (t _ _)), dotProduct] using this
end
variable {b : Base} {ι κ μ ν : ExponentialSizeIndexSets b}
section
variable {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] (S : UltrafilterModuleSystem b R G)
theorem _root_.JetModuleSystems.UltrafilterModuleSystem.gr_fix (Γ : ∀ j, Subgroup (G j)) {d} {ρ : Rg G ι} {x} (f : IsConstantOnFibres d ρ) (h : S.gr d 1 x = x) (r : ∀ g : ∀ j, Γ j, S.ren (fun j => g j) x = x)
    (m : ∀ᶠ j in (b.U : Filter ℕ), ∀ a, ρ j a ∈ Γ j) : S.gr d ρ x = x := by
  have := UltrafilterModuleSystem.into_iff.1 ((mapsIntoStatement_holds _ _ _ S).stab (fun j => (Γ j).prod ⊥) x fun γ => by
    rw [show (fun j => (γ j).1.2.1) = fun _ => 1 from _root_.funext fun j => congrArg _ (Subgroup.mem_bot.1 (γ j).2.2), (S.laws S.asymptoticCondition_blockDiagonal_iff).op_one]
    exact r fun j => ⟨_, (γ j).2.1⟩)
  refine Fil.eq_of_le_of_mean (fun c => ?_) (mean_map_filtration _ _).ge
  obtain ⟨s, s', p, q, u⟩ := (this c).eq
  rw [S.gr_step d ρ x p, ← h, S.gr_step d 1 x q]
  refine S.cls_le ((u.and m).mono fun j u => ?_)
  rw [S.e_gr _ _ _ (f j), S.embed_graded_one_eq_gradedTranslateSubmodule]
  exact iSup_mono fun a => (translate_gradedPiece _).trans_le ((gradedPiece_mono₂ ((PP.Sub.map_one _).ge.trans
    (u.1 (_, 1) ⟨(ρ j a, 1), ⟨u.2 a, Subgroup.mem_bot.2 rfl⟩, rfl⟩))).trans ((S.a j).one _ _).ge)
variable {S} {V : Type} [Fintype V] [DecidableEq V] (v : S.ValLaws V) {e e' : BoxSides b V} {u : S.X (ι.mul e.ix)} (h : S.Mod e u)
include v h
theorem value_level_change {p : ∀ j, μ.ι j → MvPolynomial V (R j)} (q : S.AsymptoticMatrixCondition (upM ι e' e p)) : S.vl e (ν := e'.ix) (fun _ => J _ _) u = S.op (upM ι e' e p) (S.cp 1 u) :=
  v.full e _ (fun j c m => (p j m).coeff (mon c)) _ u (fun j => by
    ext y x; exact if_congr .rfl (((cut_sum _ _ fun v => (y.2 v).2).trans (by rw [mul_comm])).symm) rfl) q h
theorem graded_value_split (ψ : PolynomialModuleFamily R V ν) (d : ∀ j, ν.ι j → ℕ) (z : ∀ᶠ j in (b.U : Filter ℕ), ∀ p y x, ψ j p y x ≠ 0 → d j y = d j x) :
    S.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 (S.vl e ψ u) = S.vl e ψ u :=
  ((mapsIntoStatement_holds _ _ _ S).split _ _).2 ((v.hom e ψ ψ u h).sp (z.mono fun j z _ ⟨a, c, k⟩ => Submodule.subset_span ⟨a, diagonal (c ∘ d j), fun p => by
    ext y x
    by_cases n : ψ j p y x = 0
    · simp [n]
    · simp [z p y x n, mul_comm], by rw [← k, ← diagonal_one, diagonal_kronecker_diagonal]; simp⟩))
end
variable {V : Type} [Fintype V] {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {a a' a'' : MonomialBoxLevel b V}
  {φ : LaurentMatrixFamily V k κ ι} {t t' : PM k (Option V) κ ι} {D : ∀ j, MvPolynomial (Option V) (k j)}
abbrev mc (a : MonomialBoxLevel b V) (t : PM k (Option V) κ ι) : Mat k (amb κ a) (amb ι a) := fun j => truncatedMulMatrix _ _ (t j)
abbrev am (ψ : PolynomialModuleFamily k (Option V) ν) (t : PM k (Option V) κ ι) : Mat k (κ.mul ν) (ι.mul ν) := fun j => atM (ψ j) (t j)
abbrev kn (ι : ExponentialSizeIndexSets b) (c : Mat k ν μ) : Mat k (ι.mul ν) (ι.mul μ) := fun j => (1 : Matrix (ι.ι j) (ι.ι j) (k j)) ⊗ₖ c j
theorem littleO_of_eventually_le {f : ℕ → ℝ} (C : ℕ) (h : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), 0 ≤ f j ∧ f j ≤ C * (ε * card (ι.ι j))) : ι.Lil f :=
  ExponentialSizeIndexSets.Lil.iff.2 fun ε e => (h (ε / (C + 1)) (by positivity)).mono fun j h => (abs_of_nonneg h.1).trans_le (h.2.trans (by
    rw [← mul_assoc]; gcongr; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith))
theorem near_evaluationMatrix_of_box_basis (ψ : PolynomialModuleFamily k (Option V) ν) (w : ∀ j, ν.ι j → k j) (E : Option V → Prop) (h : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ v,
    (E v → ∀ i' i, ((t j i' i).degreeOf v : ℝ) ≤ ε * a.s j v) ∧ (¬E v → ψ j (X v ^ a.s j v) = 0)) :
    IsNearMatrix (fun j => kn κ (μ := a.ix) (fun j => monomialEvaluationMatrix _ (ψ j) (w j)) j * mc a t j) fun j => am ψ t j * kn ι (μ := a.ix) (fun j => monomialEvaluationMatrix _ (ψ j) (w j)) j :=
  littleO_of_eventually_le _ fun ε e => (h ε e).mono fun j h => ⟨Nat.cast_nonneg _, rank_edge₁ (Subtype.val : {v // E v} → _) e.le (a.pos j) fun y x l =>
    sub_eq_zero.2 (evalMatrix_mul_mulCoeffMatrix _ _ _ _ _ fun v => (Classical.em (E v)).imp (fun u => by
      have := l ⟨v, u⟩; have := Nat.le_floor ((h v).1 u y.1 x.1); simp only at *; omega) (h v).2)⟩
theorem nr_upM (p : ∀ j, μ.ι j → MvPolynomial (Option V) (k j)) (h : a.sd.HasLittleODegrees t) : IsNearMatrix (ι := (amb ι a).mul μ)
    (fun j => mc a' t j * upM ι a'.sd a.sd p j) fun j => upM κ a'.sd a.sd p j * mc a t j ⊗ₖ (1 : Matrix (μ.ι j) (μ.ι j) _) :=
  littleO_of_eventually_le (card (Option V)) fun ε e => (h ε e).mono fun j h => ⟨Nat.cast_nonneg _, by
    refine (congrArg Nat.cast (rank_submatrix _ (.refl _) (sw (ι.ι j) (μ.ι j) (Box (a.s j))))).ge.trans
      ((rank_edge₁ id e.le (a.pos j) fun y x l => sub_eq_zero.2 ?_).trans_eq (by rw [card_congr (sw _ _ _)]))
    have p₁ := cut_sum (e := a'.s j) (t j y.1 x.1.1) (p j x.1.2 * monomial (mon x.2) 1) (s := mon y.2) fun v => (y.2 v).2
    have p₂ := box_sum (e := a.s j) (lcoeff _ (mon y.2) ∘ₗ LinearMap.mulLeft _ (p j x.1.2)) (t j y.1 x.1.1 * monomial (mon x.2) 1) fun m n =>
      .inl (lt_of_coeff (fun v => (add_comm _ _).trans_lt ((Nat.add_le_add_left (Nat.le_floor (h _ _ v)) _).trans_lt (l v))) n)
    refine Eq.trans ?_ ((p₁.trans ((congrArg (fun q : MvPolynomial (Option V) (k j) => q.coeff (mon y.2)) (mul_left_comm _ _ _)).trans p₂.symm)).trans ?_) <;>
      simp [mul_apply, Fintype.sum_prod_type, upM, truncatedMulMatrix, sw, one_apply, mul_comm]⟩
theorem up_mc (S : Sys W b k) (h : a.sd.HasLittleODegrees t) (f : Fit a a') : (IsQuasiIsomorphism₂ (mc a' t) ↔ IsQuasiIsomorphism₂ (mc a t)) ∧
    (IsQuasiIsomorphism₂ (mc a t) → ∀ x, up S a a' (S.op (mc a t) x) = S.op (mc a' t) (up S a a' x)) := by
  have n := nr_upM (a' := a') (blk k a.sd (a'.div a).sd) h
  have i : IsQuasiIsomorphism₂ (mc a t) → IsQuasiIsomorphism₂ (mc a' t) := fun q => (IsQuasiIsomorphism₂.of_mul (((quasiIso_up f).mul (q.kron .one)).nr n.symm) (quasiIso_up (k := k) f).sim).1
  refine ⟨⟨fun q => ?_, i⟩, fun q x => by rw [up_eq, up_eq, copy_operator_comm S q]; exact op_comm S (quasiIso_up f) (q.kron .one) (i q) (quasiIso_up f) n.symm _⟩
  refine Tendsto.congr (fun j => ?_) (IsQuasiIsomorphism₂.of_mul ((q.mul (quasiIso_up f)).nr n) ((sim_ambient_of_sim (sim_of q.sim)).mul (.refl _))).2
  have := ((a'.div a).ix.pos j).ne'
  simp only [MumfordTateTateForms.N.rk_kron, rank_one, card_prod (_ × _), Nat.cast_mul]; field_simp
theorem quasiIso_mul_matrix (s : ι.Sim κ) (h : a.sd.HasLittleODegrees t) (i : ∀ᶠ j in (b.U : Filter ℕ), Function.Injective ((t j).map (pl V _)).mulVec) : IsQuasiIsomorphism₂ (mc a t) := by
  refine IsQuasiIsomorphism₂.iff.2 ⟨sim_ambient_of_sim s, littleO_of_eventually_le (card (Option V)) fun ε e => ((h ε e).and i).mono fun j ⟨h, i⟩ => ⟨sub_nonneg.2 (rk_le (mc a t) j).1, ?_⟩⟩
  have c := cod_edge (k := k j) (ι := ι.ι j) id (d := fun v => ⌊ε * a.s j v⌋₊) (a.pos j) fun v => Nat.floor_le (by positivity)
  refine sub_le_iff_le_add.2 (le_trans ?_ ((cod_inf _ _).trans (add_le_add c (cod_ker (mc a t j).mulVecLin).le)))
  refine le_trans (by simp [cod]) (cod_anti (U' := ⊥) fun x hx => _root_.funext fun y => ?_)
  have z : emb x = 0 := i ((_root_.funext fun i' => ?_).trans (mulVec_zero _).symm)
  · rw [← pol_mon x y.1 y.2, by_contra fun n => (polynomialSeries_ne_zero_and_orderGe_inv n).1 ((emb_eq x y.1).symm.trans (congrFun z _))]; rfl
  refine (show _ = pl V _ (∑ i, t j i' i * pol x i) by simp [emb_eq, mulVec, dotProduct]).trans ((congrArg _ (MvPolynomial.ext _ _ fun m => ?_)).trans (map_zero _))
  refine by_contra fun n => ?_
  have n' := n
  simp only [pol, Finset.mul_sum, coeff_sum] at n'
  obtain ⟨i, -, n'⟩ := Finset.exists_ne_zero_of_sum_ne_zero n'
  obtain ⟨c, -, n'⟩ := Finset.exists_ne_zero_of_sum_ne_zero n'
  rw [← mul_one (x _), ← C_mul_monomial, mul_left_comm, coeff_C_mul] at n'
  obtain ⟨c', rfl⟩ := ex_mon (lt_of_coeff (N := a.s j) (fun v => by
    have := not_le.1 fun l => left_ne_zero_of_mul n' (mem_zeroCoordinates_iff.1 ((Submodule.mem_iInf _).1 hx.1 v) (i, c) l)
    exact (add_comm _ _).trans_lt ((Nat.add_le_add_left (Nat.le_floor (h i' i v)) _).trans_lt this)) (right_ne_zero_of_mul n'))
  exact n ((mulCoeffMatrix_mulVec _ x (i', c')).symm.trans (congrFun hx.2 _))
theorem admissible_series_of_congruence {χ : LaurentMatrixFamily V k ι κ} (d : Den a D) (z : Nul a fun j => pl V _ (D j) • φ j - (t j).map (pl V _))
    (h : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ i' i v, ((t j i' i).degreeOf (some v) : ℝ) ≤ ε * a.s j (some v))
    (s : ι.Sim κ) (i : ∀ᶠ j in (b.U : Filter ℕ), χ j * φ j = 1) (p : Pole a χ) : LaurentMatrixAdmissible a φ :=
  have r : RepresentsSeriesMatrix a φ _ := (RepresentsSeriesMatrix.mul s d.ok.2.spec.2 ((RepresentsSeriesMatrix.poly h).congr z (.of_eq (.of_forall fun _ => rfl)))).eq
    (d.1.mono fun j n => ⟨by ext1; simp [inv_mul_cancel_left₀ (polynomialSeries_ne_zero_and_orderGe_inv n).1], rfl⟩)
  ⟨_, r.qi s i p, r⟩
def Rt (a : MonomialBoxLevel b V) (φ : LaurentMatrixFamily V k κ ι) (D : ∀ j, MvPolynomial (Option V) (k j)) (t : PM k (Option V) κ ι) : Prop :=
  Den a D ∧ a.sd.HasLittleODegrees t ∧ ∀ᶠ j in (b.U : Filter ℕ), (t j).map (pl V _) = pl V _ (D j) • φ j
theorem Rt.poly (h : a.sd.HasLittleODegrees t) : Rt a (fun j => (t j).map (pl V _)) 1 t :=
  ⟨⟨.of_forall fun _ => one_ne_zero, fun _ _ => .of_forall fun _ _ => by rw [Pi.one_apply, degreeOf_one, Nat.cast_zero]; positivity⟩, h, .of_forall fun _ => by simp⟩
theorem Rt.hi (r : Rt a φ D t) (h : Fit a a') : Rt a' φ D t :=
  have l : ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ v, ε * a.s j v ≤ ε * a'.s j v := fun ε e => h.div.mono fun j d v => by
    gcongr; exact (Nat.le_mul_of_pos_right _ (MonomialBoxLevel.pos _ _ _)).trans (d v).2
  ⟨⟨r.1.1, fun ε e => ((r.1.2 ε e).and (l ε e)).mono fun _ c v => (c.1 v).trans (c.2 v)⟩,
    fun ε e => ((r.2.1 ε e).and (l ε e)).mono fun _ c _ _ v => (c.1 _ _ v).trans (c.2 v), r.2.2⟩
theorem Rt.eq (r : Rt a φ D t) (S : Sys W b k) : (LaurentMatrixAdmissible a φ ↔ IsQuasiIsomorphism₂ (mc a t)) ∧ (LaurentMatrixAdmissible a φ → ∀ x, S.op (mc a (scale₃ κ D)) (mv S a φ x) = S.op (mc a t) x) :=
  mv_rat S r.1 (null_sub_of_eventually_eq r.2.2) fun ε e => (r.2.1 ε e).mono fun _ h _ _ _ => h _ _ _
theorem Rt.ok (r : Rt a φ D t) (s : ι.Sim κ) (i : ∀ᶠ j in (b.U : Filter ℕ), Function.Injective (φ j).mulVec) : LaurentMatrixAdmissible a φ :=
  r.1.admissible_polynomial_smul_iff.1 (LaurentMatrixAdmissible.congr ⟨_, quasiIso_mul_matrix s r.2.1 ((i.and (r.1.1.and r.2.2)).mono fun j ⟨i, n, e⟩ x y z => i (smul_right_injective _ (polynomialSeries_ne_zero_and_orderGe_inv n).1 (by
    simpa only [e, smul_mulVec] using z))), RepresentsSeriesMatrix.poly fun ε e => (r.2.1 ε e).mono fun _ h _ _ _ => h _ _ _⟩ (null_sub_of_eventually_eq r.2.2))
theorem Rt.condition_ascends_to_extension (r : Rt a φ D t) (f : Fit a a') (S : Sys W b k) : LaurentMatrixAdmissible a' φ ↔ LaurentMatrixAdmissible a φ := by rw [(r.eq S).1, ((r.hi f).eq S).1, (up_mc S r.2.1 f).1]
theorem Rt.up_mv (r : Rt a φ D t) (o : LaurentMatrixAdmissible a φ) (f : Fit a a') (S : Sys W b k) (x) : up S a a' (mv S a φ x) = mv S a' φ (up S a a' x) :=
  (op_bij S (r.hi f).1.qi).1 (((up_mc S r.1.sm f).2 r.1.qi _).symm.trans ((congrArg _ ((r.eq S).2 o x)).trans
    (((up_mc S r.2.1 f).2 ((r.eq S).1.1 o) x).trans (((r.hi f).eq S).2 ((r.condition_ascends_to_extension f S).2 o) _).symm)))
theorem up_low (S : Sys W b k) (h : a.sd.HasLittleODegrees t) (f : Fit a a') (o : LaurentMatrixAdmissible a fun j => (t j).map (pl V _)) : LaurentMatrixAdmissible a' (fun j => (t j).map (pl V _)) ∧
    ∀ x, up S a a' (mv S a (fun j => (t j).map (pl V _)) x) = mv S a' (fun j => (t j).map (pl V _)) (up S a a' x) :=
  ⟨((Rt.poly h).condition_ascends_to_extension f S).2 o, (Rt.poly h).up_mv o f S⟩
variable {rp : ∀ j, PeriodBoundConeSystems.FieldMatrixRepresentation (F j) (k j)} {L : StableSubobjectLattices W rp b} (hL : L.Laws) {m : LevelwiseModuleStructure L} (v : m.ms.ValLaws (Option V)) {u : L.X (amb ι a)}
include v
theorem mod_up (f : Fit a a') : m.ms.Mod a'.sd (up (L.sys hL) a a' u) ↔ m.ms.Mod a.sd u := by
  rw [up_eq]; exact ⟨v.of_up _ _ _ _ (quasiIso_up f), fun h => (v.up (ν := a.ix) a'.sd a.sd (a'.div a).sd (fun j => J (k j) (a.s j)) u (quasiIso_up f) h).1⟩
theorem Rt.mod (r : Rt a φ D t) (o : LaurentMatrixAdmissible a φ) : m.ms.Mod a.sd (mv (L.sys hL) a φ u) ↔ m.ms.Mod a.sd u :=
  (v.op a.sd _ _ _ r.1.sm (fun _ => rfl) r.1.qi).1.symm.trans ((iff_of_eq (congrArg _ ((r.eq (L.sys hL)).2 o u))).trans
    (v.op a.sd _ _ _ r.2.1 (fun _ => rfl) ((r.eq (L.sys hL)).1.1 o)).1)
variable (h : m.ms.Mod a.sd u)
include h
theorem modular_frobenius (f : Fit a a') : m.ms.Mod a'.sd (levelFrobenius (L.sys hL) a a' u) := v.fr a'.sd a.sd (a'.div a).sd u (quasiIso_frobenius f) h
theorem modular_widen : m.ms.Mod a.sd (wid (L.sys hL) a ν u) := (v.cp (ν := a.ix) (μ := ν) a.sd (fun j => J (k j) (a.s j)) 1 u h).1
theorem raiseLevel_eq_value (f : Fit a a') : up (L.sys hL) a a' u = m.ms.vl a.sd (ν := a'.ix) (fun _ => J _ _) u := (up_eq (L.sys hL) u).trans (value_level_change (e' := a'.sd) v h (quasiIso_up f)).symm
theorem value_raiseLevel (f : Fit a a') (ψ : PolynomialModuleFamily k (Option V) ν) : m.ms.vl a'.sd ψ (up (L.sys hL) a a' u) = m.ms.vl a.sd ψ u := by
  rw [up_eq]; exact (v.up a'.sd a.sd (a'.div a).sd ψ u (quasiIso_up f) h).2
theorem up_up' (f : Fit a a') (f' : Fit a' a'') : up (L.sys hL) a' a'' (up (L.sys hL) a a' u) = up (L.sys hL) a a'' u := by
  rw [raiseLevel_eq_value hL v ((mod_up hL v f).2 h) f', value_raiseLevel hL v h f, raiseLevel_eq_value hL v h (f.trans f')]
theorem Rt.vl (r : Rt a φ D t) (o : LaurentMatrixAdmissible a φ) (ψ : PolynomialModuleFamily k (Option V) ν) (q : IsQuasiIsomorphism₂ (am ψ (scale₃ κ D))) (q' : IsQuasiIsomorphism₂ (am ψ t)) :
    L.op (am ψ (scale₃ κ D)) (m.ms.vl a.sd ψ (mv (L.sys hL) a φ u)) = L.op (am ψ t) (m.ms.vl a.sd ψ u) :=
  ((v.op a.sd _ _ _ r.1.sm (fun _ => rfl) r.1.qi).2 ψ ((r.mod hL v o).2 h) q).symm.trans ((congrArg _ ((r.eq (L.sys hL)).2 o u)).trans
    ((v.op a.sd _ _ _ r.2.1 (fun _ => rfl) ((r.eq (L.sys hL)).1.1 o)).2 ψ h q'))
theorem operator_eq_value_of_evaluationMatrix (ψ : PolynomialModuleFamily k (Option V) ν) {c : Mat k ν a.ix} (q : IsQuasiIsomorphism₂ c) (e : ∀ᶠ j in (b.U : Filter ℕ), ∃ w, c j = monomialEvaluationMatrix _ (ψ j) w) :
    L.op (kn ι c) u = m.ms.vl a.sd ψ u :=
  (congrArg _ (L.laws.rename_one₂ 1 (.of_forall fun _ => rfl) u).symm).trans ((v.into a.sd ψ u h).eq (g := 1) (e.mono fun j ⟨w, e⟩ => ⟨rfl, .of fun y _ => w y, by
    ext y x; simp [cyc, e, monomialEvaluationMatrix, one_apply, mul_apply, mulVec, dotProduct]⟩) (IsQuasiIsomorphism₂.one.kron q) (by rw [Fil.mean, (v.isVal a.sd ψ u h).2.1]; rfl))

end JetModuleSystems.S
