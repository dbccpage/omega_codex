import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.NodeToDisc.Intertwiners
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.RigidGeometry.NodeToDisc.KeyReindexing
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.SmallPowersEnv

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MvPowerSeries (coeff constantCoeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
namespace Dd
open X
variable {z : c.NodeClassWithJet} {W : Set Ax} {μ μ' h : ℕ → ℕ} {r : z.JetGridPresentation W μ μ' h} {Λ : π.Loc} {t : ∀ j, (c.X j).G} {io : ℂ →+* ℂ_[p]} {x : Fin n → ℂ_[p]} {e : BoxSides c.b c.V}
theorem isLittleO_of_mul_tau_le {f : ℕ → ℕ} (C : ℕ) (h : ∀ᶠ j in c.UU, f j * c.τ j ≤ C * π.r j) : Lil c.b (f ·) (π.r ·) := by
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ ((tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)).comp c.τ_top)
  filter_upwards [h, c.τ_pos] with j a d
  have := (π.o.fin j).2.1
  rw [Function.comp, div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast a
theorem num (R : Le' (c := c) 4 (c.sc 1 ·) (π.r ·)) : ∀ᶠ j in c.UU, 1 ≤ c.τ j ∧ 1 ≤ c.sc 1 j ∧ c.sc 1 j * c.τ j ^ 3 ≤ π.r j ∧ c.τ j ^ 4 ≤ π.r j := by
  filter_upwards [R, c.τ_pos, c.τ_sc 0 (i := 1) (by norm_num) 1] with j a d s
  replace a : c.sc 1 j * c.τ j ^ 4 ≤ π.r j := by exact_mod_cast a
  replace s : 1 ≤ c.sc 1 j := one_le_two.trans (by simpa using s)
  exact ⟨d, s, (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right d (by norm_num))).trans a, (Nat.le_mul_of_pos_left _ s).trans a⟩
theorem ex_o (C : ℕ) (L : Lil c.b (π.r ·) (μ ·)) (a : r.At Λ) : ∃ o : BoxSides c.b (Fin n), o.ix.Sim r.o.ix ∧ o.ix.Sim Λ.o.ix ∧ ∀ᶠ j in c.UU, ∀ i, o.e j i + C * π.r j ≤ r.o.e j i ∧ o.e j i ≤ Λ.o.e j i := by
  have le : ∀ j i, max 1 (Λ.o.e j i - C * π.r j) ≤ Λ.o.e j i := fun j i => max_le (Λ.o.pos j i) (Nat.sub_le _ _)
  have m : ∀ i, ∀ᶠ j in c.UU, (μ j : ℝ) ≠ 0 := fun i => r.side.1.mono fun j s => Nat.cast_ne_zero.2 ((r.o.pos j i).trans_eq (s i)).ne'
  have b : ∀ i (C : ℕ), Tendsto (fun j => ((Λ.o.e j i - C * π.r j) / μ j : ℝ)) c.UU (𝓝 1) := fun i C => by
    have := (Tendsto.add (a.2.1 i) (Tendsto.const_mul (C : ℝ) (show Tendsto _ _ _ from L))).const_sub 1
    simp only [mul_zero, add_zero, sub_zero] at this
    exact this.congr' ((m i).mono fun j m => by field_simp; ring)
  have d : ∀ i, ∀ᶠ j in c.UU, C * π.r j < Λ.o.e j i := fun i => ((b i C).eventually_const_lt one_pos).mono fun j s => by
    exact_mod_cast sub_pos.1 (((div_pos_iff.1 s).resolve_right fun k => k.2.not_ge (Nat.cast_nonneg _)).1)
  have f : ∀ i, Tendsto (fun j => ((max 1 (Λ.o.e j i - C * π.r j) : ℕ) / μ j : ℝ)) c.UU (𝓝 1) := fun i => (b i C).congr' ((d i).mono fun j s => by
    beta_reduce; rw [max_eq_right (by omega), Nat.cast_sub s.le, Nat.cast_mul])
  refine ⟨⟨fun j i => max 1 (Λ.o.e j i - C * π.r j), fun _ _ => lt_max_of_lt_left one_pos, Λ.o.small.imp fun _ s => s.mono fun j => le_trans (Real.log_le_log (by simp; positivity) (by
    simpa [-Nat.cast_prod, -Nat.cast_max] using Finset.prod_le_prod' fun i _ => le j i))⟩, sim_of f fun i => tendsto_const_nhds.congr' ((r.side.1.and (m i)).mono fun j s => by
      beta_reduce; rw [s.1, div_self s.2]), sim_of f fun i => by simpa using b i 0, ?_⟩
  filter_upwards [eventually_all.2 d, a.2.2, r.side.1] with j d a s i
  exact ⟨by have := d i; have := a.1 i; rw [s]; beta_reduce; omega, le j i⟩
variable (c) in
abbrev F₁ := c.Fx.mul (one c.b)
def rE {j : ℕ} (h : c.AffineMapsAtLevel j) : Equiv.Perm ((F₁ c).ι j) := (((c.eF j).trans (.mulRight (PeriodBoundGradedLattices.unitOrOne₂ h))).trans (c.eF j).symm).prodCongr (.refl _)
variable (Λ) in
def PΛ (h : ∀ j, (c.X j).G → c.AffineMapsAtLevel j) : IndexEquiv₂ (Λ.I (F₁ c)) (Λ.I (F₁ c)) := fun j => .prodCongrLeft fun q => (rE (h j (Λ.sh j q.1))).prodCongr (.refl _)
def boxExponentOnSubset (W : Set Ax) {a : Ax → ℕ} (v : ExponentBox₅ a) (u : Ax) : ℕ := if u ∈ W then v u else 0
theorem restriction_eq_of_eqOn {a a' : Ax → ℕ} {v : ExponentBox₅ a} {v' : ExponentBox₅ a'} (h : ∀ u ∈ W, (v u : ℕ) = v' u) : boxExponentOnSubset W v = boxExponentOnSubset W v' := funext fun u => ite_congr rfl (h u) fun _ => rfl
theorem gridBlock_mul_transpose_eq_one {R I S G : Type} [CommRing R] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq G] {o o₁ : Fin n → ℕ} {a a' : Ax → ℕ} (h : ∀ i, o₁ i ≤ o i) (k : a' = a) {f : S → G} (b : f.Bijective)
    {E : Matrix (I × (G × ExponentBox₅ o₁) × ExponentBox₅ a) ((I × ExponentBox₅ o) × S × ExponentBox₅ a') R} (e : ∀ y x, E y x = if y.1 = x.1.1 then GridBlockMatrix o o₁ a' R f y.2.2 y.2.1 (x.1.2, x.2) else 0) : E * Eᵀ = 1 := by
  subst k
  obtain ⟨f, rfl⟩ : ∃ g : S ≃ G, ⇑g = f := ⟨.ofBijective f b, rfl⟩
  obtain rfl : E = (mx R fun y => ((y.1, inc h y.2.1.2), f.symm y.2.1.1, y.2.2))ᵀ := by
    ext y x; rw [e, GridBlockMatrix, shiftMatrix_zero_eq_transpose_inclusion h]
    simp only [transpose_apply, mx, Prod.ext_iff, Equiv.eq_symm_apply, ← ite_and, Fin.val_inj, ← funext_iff]
    split_ifs with u v v <;> first | rfl | exact (v ⟨⟨u.1.symm, u.2.2⟩, u.2.1.1.symm, u.2.1.2⟩).elim | exact (u ⟨v.1.1.symm, ⟨v.2.1.symm, v.2.2⟩, v.1.2⟩).elim
  exact transpose_indexMatrix_mul_self fun y y' u => by
    simp only [Prod.ext_iff, f.symm.injective.eq_iff] at u ⊢
    exact ⟨u.1.1, ⟨u.2.1, funext fun i => Fin.castLE_injective _ (congrFun u.1.2 i)⟩, u.2.2⟩
theorem blk_eq {j} {a : Src} {θ : Matrix ((JetIndexSet (one c.b) r.o).ι j) ((JetIndexSet (one c.b) r.o).ι j) K} (h : ((1 : Matrix ((F₁ c).ι j) ((F₁ c).ι j) ℂ) ⊗ₖ Sh z.z r.o 1) * θ.map (algebraMap K ℂ) =
    (Matrix.of fun u v : (JetIndexSet (one c.b) r.o).ι j => if u.2.1 = v.2.1 then c.pm ℂ (z.tr a j u.2.1) u.1.1 v.1.1 * (jm (r.o.e j) ((1 : Matrix Unit Unit (PS n K)) u.1.2 v.1.2) u.2.2 v.2.2 : K) else 0) *
      ((1 : Matrix ((F₁ c).ι j) ((F₁ c).ι j) ℂ) ⊗ₖ Sh z.z r.o 1)) (i i') : Sh z.z r.o 1 * (Matrix.of fun u v => θ (i, u) (i', v)).map (algebraMap K ℂ) =
    (diagonal fun y => ((mx ℤ (rE (z.tr a j y.1)) i i' : ℤ) : ℂ)) * Sh z.z r.o 1 := by
  ext u v
  have := congrFun₂ h (i, u) (i', v)
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_prod_type, Finset.sum_eq_single i (fun _ _ k => by simp [one_apply, k.symm]) (by simp),
    Finset.sum_eq_single (i', u) (fun w _ k => ?_) (by simp)] at this
  · rw [diagonal_mul, Matrix.mul_apply]
    simpa [show ∀ o, jm o (1 : PS n K) = 1 from fun o => map_one (jH o), one_apply, pm, mx, rE, Prod.ext_iff] using this
  · by_cases a : w.1 = i'
    · by_cases b : u.1 = w.2.1
      · have : u.2 ≠ w.2.2 := fun d => k (Prod.ext a (Prod.ext b.symm d.symm))
        simp [show ∀ o, jm o (1 : PS n K) = 1 from fun o => map_one (jH o), one_apply, this]
      · simp [b]
    · simp [one_apply, a]
theorem un1 {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ : ExponentialSizeIndexSets b} {Θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition Θ) :
    S.AsymptoticMatrixCondition (ι := ι.mul (one b)) (fun j => .of fun y x => Θ j y x.1) ∧ ∀ Y, S.op (ι := ι.mul (one b)) (fun j => .of fun y x => Θ j y x.1) (S.cp 1 Y) = S.op Θ Y := by
  let E : IndexEquiv₂ ι (ι.mul (one b)) := fun j => (Equiv.prodUnique _ _).symm
  have a := (cj (ι := ι.mul (one b)) (κ := κ) (fun j => (E j).symm) (fun _ => .refl _) (θ := fun j => .of fun y x => Θ j y x.1) q (.of_forall fun _ _ _ => rfl)).1
  refine ⟨a, fun Y => ?_⟩
  rw [(lw S).cp_one (ν := one b) 1 (fun _ => ()) Y (.of_forall fun _ => card_unit), (lw S).rename_one₂ _ (.of_forall fun _ => by rfl) Y]
  exact ((lw S).op_mul _ _ a (.equiv E) Y).symm.trans (congrFun (opc q (.of_forall fun j => by rw [MumfordTateTateForms.N.mul_functionMatrix]; rfl)) Y)
theorem val_eq' {ι ν κ : ExponentialSizeIndexSets c.b} {Ψ : c.cov.CoverModuleFamily ν} {u y y'} (v : c.bk.Val (ι := ι) (e := e) Ψ u y) (v' : Λ.Val u y') {T : Mat π.o.O κ (ι.mul ν)} {Θ : Mat π.o.O κ (Λ.I ι)} (qT : π.w.S.AsymptoticMatrixCondition T) (qΘ : π.w.S.AsymptoticMatrixCondition Θ)
    (k : ∀ᶠ j in c.UU, ∀ s ∈ Λ.ev ι (one c.b) e j, s.1 = 1 ∧ (Matrix.of fun y x => Θ j y x.1) * s.2 ∈ Submodule.span (π.o.O j)
      {u | ∃ s', (1, s') ∈ Ψ.ev (G := CoverAuxTypeFamily) ι e j ∧ π.o.PadicMatrixCondition j (s'.map π.io) ∧ u = T j * (s'.map π.io).map (π.o.rd j)}) : π.w.S.op Θ y' = π.w.S.op T (π.w.D.red y) := by
  obtain ⟨Y, hY⟩ := ((lw _).op_iso _ qΘ).2 (π.w.S.op T (π.w.D.red y))
  obtain ⟨-, i₀, m⟩ := c.bk.into _ _ _ v
  have a : (π.w.S.cp (ν := one c.b) 1 Y).law = u.law := (law_sum_of_copies _).trans ((law_op qΘ _).symm.trans ((congrArg _ hY).trans ((law_op qT _).trans ((((gradingProjectionStatement_holds π.w.D).lip _).2.1 y).2.trans m))))
  rw [← hY, X.moduleCopies_injective ((v'.2 (one c.b) (π.w.S.cp 1 Y)).1 ⟨red_into i₀ qT (un1 qΘ).1 (((un1 qΘ).2 Y).trans hY) k, le_of_eq (congrArg (fun μ => ∫ a, a ∂μ) a)⟩)]
theorem fin_le {ι κ : ExponentialSizeIndexSets c.b} {Z : Type} [Countable Z] (D : IndexEquiv₂ κ κ) {H : Mat π.o.O κ κ} {T : Mat π.o.O κ ι} (qH : π.w.S.AsymptoticMatrixCondition H) (qT : π.w.S.AsymptoticMatrixCondition T) {a : ∀ j, ι.ι j → Z} {a' : ∀ j, κ.ι j → Z}
    (s : ∀ᶠ j in c.UU, ∀ y x, T j y x ≠ 0 → a' j y = a j x) {y} (g : gk c.S a 1 y = y) {A₀ θ : Mat (fun _ => K) ι ι} {ρ : ℕ → Z → GG Name}
    (a₀ : c.S.AsymptoticMatrixCondition A₀ ∧ ∀ x, π.w.S.op T (π.w.D.red (c.S.op A₀ x)) = π.w.S.op (fun j => H j * T j) (π.w.D.red x))
    (a₁ : c.S.AsymptoticMatrixCondition (fun j => A₀ j * θ j) ∧ ∀ x, π.w.S.op T (π.w.D.red (c.S.op (fun j => A₀ j * θ j) x)) = π.w.S.op (fun j => H j * (mx (π.o.O j) (D j) * T j : Matrix (κ.ι j) (ι.ι j) _)) (π.w.D.red x)) :
    dist (om _ D (gk _ a' ρ (π.w.S.op T (π.w.D.red y)))) (π.w.S.op T (π.w.D.red y)) ≤ dist (c.S.op θ (gk _ a ρ y)) y := by
  have b : π.w.D.red (gk c.S a ρ y) = gk _ a ρ (π.w.D.red y) := (gradingProjectionStatement_holds π.w.D).tw _ _ _ _ key_reindexing_map_property g
  rw [keyGraded_op_comm qT s, ← b, ← ((lw _).op_iso _ qH).1.dist_eq, om, ← (lw _).op_mul _ _ (.equiv D) qT, ← (lw _).op_mul _ _ qH ((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv D).mul qT),
    ← (lw _).op_mul _ _ qH qT, ← a₀.2, ← a₁.2, ((lw _).op_iso _ qT).1.dist_eq, (lw _).op_mul _ _ a₀.1 (a₁.1.of_mul (.refl _)).2, ← ((lw _).op_iso _ a₀.1).1.dist_eq (c.S.op θ _)]
  exact (((gradingProjectionStatement_holds π.w.D).lip _).1.dist_le_mul _ _).trans_eq (one_mul _)
theorem shift_eq_shift_restriction {W : Set Ax} {a : Ax → ℕ} (v : ExponentBox₅ a) {F : PolynomialsIn c.V} (h : ∀ u ∉ W, F.degreeOf (Sum.inr u) = 0) :
    MvPolynomial.aeval (fun u : c.V => (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => ((v u : ℕ) : PolynomialsIn c.V)) u : PolynomialsIn c.V)) F =
      MvPolynomial.aeval (fun u : c.V => (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => (boxExponentOnSubset W v u : PolynomialsIn c.V)) u : PolynomialsIn c.V)) F := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d m => congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
  rcases u with i | u
  · rfl
  · by_cases b : u ∈ W
    · rw [Sum.elim_inr, Sum.elim_inr, boxExponentOnSubset, if_pos b]
    · rw [Nat.le_zero.1 ((MvPolynomial.monomial_le_degreeOf _ m).trans_eq (h u b)), pow_zero, pow_zero]
theorem add_congr {N : c.PartialDegreeName c.V c.σU} {R R' : Nam c.V c.σU} {j} (h : R j = R' j) : N.add R j = N.add R' j := by unfold PartialDegreeName.add; rw [h]
end Dd

end TranscendenceDegreeOne.E
