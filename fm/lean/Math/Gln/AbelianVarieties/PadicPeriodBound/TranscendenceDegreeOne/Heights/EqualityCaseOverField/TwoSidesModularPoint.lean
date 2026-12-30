import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.ValuesOnModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.CancellationEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.Nodes.PiecesOnBlocks

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lf
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.UltrafilterModuleSystem Classical
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S (one)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ μ : ExponentialSizeIndexSets b}
  {V : Type} [Fintype V] {a a' r e e' q q' : BoxSides b V} {y z : S.X (ι.mul a.ix)} {y' z' : S.X (ι.mul a'.ix)}
theorem functionMatrix_kronecker_one {k α β γ : Type} [CommRing k] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] (f : α → β) : mx k f ⊗ₖ (1 : Matrix γ γ k) = mx k (Prod.map f id) := by
  ext y x; simp [mx, one_apply, Prod.ext_iff, ite_and]; split_ifs <;> rfl
variable (S a' r) in
abbrev uP (y : S.X (ι.mul a.ix)) : S.X (ι.mul a'.ix) := S.op (upM ι a' a (blk R a r)) (S.cp 1 y)
variable (S) in
def TwoSidesRelated (y : S.X (ι.mul a.ix)) (y' : S.X (ι.mul a'.ix)) : Prop := S.Mod a y ∧ S.vl a (JetModuleFamily R a') y = y'
theorem eventually_side_le_two_mul_side (T : Til a' a r) : ∀ᶠ j in (b.U : Filter ℕ), ∀ u, a.e j u ≤ 2 * a'.e j u := (T.eventually_lt_const one_half_pos).mono fun j h u => by
  by_contra! n
  have p : 0 < ∏ u, a.e j u * r.e j u := Finset.prod_pos fun u _ => mul_pos (a.pos j u) (r.pos j u)
  have l : ∏ u, min (a.e j u * r.e j u) (a'.e j u) ≤ ∏ u, a'.e j u := Finset.prod_le_prod' fun _ _ => min_le_right _ _
  have l' : 2 * ∏ u, min (a.e j u * r.e j u) (a'.e j u) ≤ ∏ u, a.e j u * r.e j u := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u), ← Finset.mul_prod_erase _ (fun u => a.e j u * r.e j u) (Finset.mem_univ u), ← mul_assoc]
    exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ (min_le_right _ _)).trans (n.le.trans (Nat.le_mul_of_pos_right _ (r.pos j u))))
      (Finset.prod_le_prod' fun _ _ => min_le_left _ _)
  rw [div_lt_iff₀ (Nat.cast_pos.2 p)] at h
  have := (Nat.cast_le (α := ℝ)).2 l
  have := (Nat.cast_le (α := ℝ)).2 l'
  rw [Nat.cast_mul, Nat.cast_two] at this
  linarith
theorem smallness_lemma (T : Til a' a r) {θ : PM R V κ ι} (s : a.HasLittleODegrees θ) : a'.HasLittleODegrees θ := fun ε p => ((s (ε / 2) (half_pos p)).and (eventually_side_le_two_mul_side T)).mono fun j h x x' u => by
  have : (a.e j u : ℝ) ≤ 2 * a'.e j u := by exact_mod_cast h.2 u
  nlinarith [h.1 x x' u]
theorem side_relation_of_mul (T : Til e' e r) (h : Tm a e q) (h' : Tm a' e' q) : Til a' a r := Tendsto.congr' ((h.and h').mono fun j e => by
  have p : ((∏ u, q.e j u : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun u _ => (q.pos j u).ne')
  simp only [e.1, e.2, mul_comm _ (q.e j _), mul_assoc, Nat.mul_min_mul_left, Finset.prod_mul_distrib (f := q.e j), Nat.cast_mul]
  rw [← mul_div_mul_left _ _ p]; congr 1; ring) T
theorem admissible_matrix_of_tiling (T : Til a' a r) : S.AsymptoticMatrixCondition (cyM ι a (JetModuleFamily R a') (μ := r.ix) fun j => wp _ (blk R a r j)) := (congrArg S.AsymptoticMatrixCondition (upM_eq (blk R a r))).mp (up_iff.2 T)
theorem admissible_matrix_of_tiling_of_small (T : Til a' a r) {θ : PM R V ι ι} (s : a.HasLittleODegrees θ) (p : S.AsymptoticMatrixCondition (aM (JetModuleFamily R a) θ)) : S.AsymptoticMatrixCondition (aM (JetModuleFamily R a') θ) := quasiIso_evalModule_of_cyclic s (admissible_matrix_of_tiling T) p
theorem up_iso (T : Til a' a r) : Iso (uP (ι := ι) (a := a) S a' r) := ((lw S).op_iso _ (up_iff.2 T)).1.comp ((lw S).cp_iso _)
variable (H : Tendsto b.H₀ b.U atTop)
include H
theorem related_iff_modular_and_eq (T : Til a' a r) : TwoSidesRelated S y y' ↔ S.Mod a y ∧ uP S a' r y = y' := and_congr_right fun m => by
  rw [(vw H S V).full a _ _ _ y (congrFun (upM_eq (blk R a r))) (up_iff.2 T) m]
theorem TwoSidesRelated.refl (m : S.Mod a y) : TwoSidesRelated S y y := ⟨m, value_eq_self_of_modular (c := false) H m⟩
theorem TwoSidesRelated.mod (h : TwoSidesRelated S y y') (T : Til a' a r) : S.Mod a' y' := ((related_iff_modular_and_eq H T).1 h).2 ▸ ((vw H S V).up a' a r (JetModuleFamily R a) y (up_iff.2 T) h.1).1
theorem TwoSidesRelated.vl (h : TwoSidesRelated S y y') (T : Til a' a r) (ψ : PolynomialModuleFamily R V μ) : S.vl a' ψ y' = S.vl a ψ y := ((related_iff_modular_and_eq H T).1 h).2 ▸ ((vw H S V).up a' a r ψ y (up_iff.2 T) h.1).2
theorem TwoSidesRelated.two {x : S.X (ι.mul e.ix)} (h : TwoSidesRelated S x y) (h' : TwoSidesRelated S x y') (T : Til a e r) : TwoSidesRelated S y y' := ⟨h.mod H T, (h.vl H T _).trans h'.2⟩
theorem related_operator_iff {θ : PM R V κ ι} (s : a.HasLittleODegrees θ) (p : S.AsymptoticMatrixCondition (aM (JetModuleFamily R a) θ)) (p' : S.AsymptoticMatrixCondition (aM (JetModuleFamily R a') θ)) :
    TwoSidesRelated S (S.op (aM (JetModuleFamily R a) θ) y) (S.op (aM (JetModuleFamily R a') θ) y') ↔ TwoSidesRelated S y y' := by
  rw [TwoSidesRelated, TwoSidesRelated, mod_op H s p]
  exact and_congr_right fun m => by rw [((vw H S V).op a θ (aM (JetModuleFamily R a) θ) y s (fun _ => rfl) p).2 _ m p']; exact (op_inj p').eq_iff
theorem related_kronecker_one_iff {t : Mat R κ ι} (p : S.AsymptoticMatrixCondition t) : TwoSidesRelated S (S.op (k1 t a.ix) y) (S.op (k1 t a'.ix) y') ↔ TwoSidesRelated S y y' := by
  rw [← evalModule_const (JetModuleFamily R a), ← evalModule_const (JetModuleFamily R a')]; exact related_operator_iff H (matrix_entries_spec t) (quasiIso_evalModule_const p) (quasiIso_evalModule_const p)
theorem TwoSidesRelated.wi (h : TwoSidesRelated S y y') (ρ : Rg G μ) : TwoSidesRelated S (WideningByCopies S ρ y) (WideningByCopies S ρ y') := h.2 ▸ (vw H S V).cp a (JetModuleFamily R a') ρ y h.1
theorem related_copy_two_sides (x : S.X ι) : TwoSidesRelated (a := a) (a' := a') S (S.cp 1 x) (S.cp 1 x) := (vw H S V).const a (JetModuleFamily R a') x
theorem TwoSidesRelated.box (h : TwoSidesRelated S y y') (h' : TwoSidesRelated S z z') (T : Til a' a r) : TwoSidesRelated S (y ⊞₂ z) (y' ⊞₂ z') := (related_iff_modular_and_eq H T).2 ⟨((vw H S V).cn ι a).1.box h.1 h'.1, by
  rw [← ((related_iff_modular_and_eq H T).1 h).2, ← ((related_iff_modular_and_eq H T).1 h').2]; exact (up_iso T).box _ _⟩
theorem TwoSidesRelated.gate (h : TwoSidesRelated S y y') (T : Til a' a r) {θ θ' : PM R V ι ι} (s : a.HasLittleODegrees θ) (s' : a.HasLittleODegrees θ') (p : S.AsymptoticMatrixCondition (aM (JetModuleFamily R a) θ)) (p' : S.AsymptoticMatrixCondition (aM (JetModuleFamily R a) θ')) :
    TwoSidesRelated S (gate S (aM (JetModuleFamily R a) θ) (aM (JetModuleFamily R a) θ') y) (gate S (aM (JetModuleFamily R a') θ) (aM (JetModuleFamily R a') θ') y') := (related_operator_iff H s p (admissible_matrix_of_tiling_of_small T s p)).1 (by
  rw [leftQuotient_eq p, leftQuotient_eq (admissible_matrix_of_tiling_of_small T s p)]; exact (related_operator_iff H s' p' (admissible_matrix_of_tiling_of_small T s' p')).2 h)
omit H
variable (R ι e a' q) in
def cX (w : ∀ j, μ.ι j → V →₀ ℕ) : Mat R (ι.mul a'.ix) ((ι.mul e.ix).mul μ) := fun j u x => if u.1 = x.1.1 ∧ ∀ v, (u.2 v : ℕ) = w j x.2 v + q.e j v * x.1.2 v then 1 else 0
variable (R a' q) in
def ψX : PolynomialModuleFamily R V a'.ix := fun j => (J _ (a'.e j)).comp (Vl.ex _ (q.e j))
theorem eq_cyclic_monomial_matrix (w : ∀ j, μ.ι j → V →₀ ℕ) (j) : cX R ι a' e q w j = cyc _ _ (ψX R a' q j) (wp _ fun m => monomial (w j m) (1 : R j)) := by
  ext u x
  rw [cX, cyc, ψX, AlgHom.comp_apply, expand_monomial_one, J_wp, wp, monomial_mul, coeff_monomial, one_mul, ← ite_and]
  congr 1
  exact propext (and_congr .rfl (by simp [Finsupp.ext_iff, mon, eq_comm, add_comm]))
theorem two_sides_nearness (m : Tm a e q) : S.AreNearMatrices (ι := ((ι.mul e.ix).mul q.ix).mul r.ix) (fun j => upM ι a' a (blk R a r) j * k1 (frM R ι a e q) r.ix j)
    fun j => cX R ι a' e q (μ := q.ix.mul r.ix) (fun j m => mon m.1 + sm (a.e j) (m.2 ·)) j * mx _ (Equiv.prodAssoc _ _ _) := .of_eq (m.mono fun j m => by
  ext u x
  rw [k1, boxLiftMatrix_eq_matrixOfMap m, functionMatrix_kronecker_one, MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.mul_functionMatrix]
  exact (upMatrix_block_apply ..).trans (if_congr (and_congr .rfl (forall_congr' fun v => by simp [tl, mon, add_right_comm])) rfl rfl))
include H
theorem value_eq_operator_copy_of_modular {w : ∀ j, μ.ι j → V →₀ ℕ} (p : S.AsymptoticMatrixCondition (cX R ι a' e q w)) {x} (m : S.Mod e x) : S.vl e (ψX R a' q) x = S.op (cX R ι a' e q w) (S.cp 1 x) :=
  (vw H S V).full e _ _ _ x (eq_cyclic_monomial_matrix w) p m
theorem TwoSidesRelated.fr {x : S.X (ι.mul e.ix)} {x' : S.X (ι.mul e'.ix)} (h : TwoSidesRelated S x x') (T : Til e' e r) (m : Tm a e q) (m' : Tm a' e' q')
    (o : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, q'.e j v = q.e j v) : TwoSidesRelated S (Fr S a q x) (Fr S a' q' x') := by
  have T' := side_relation_of_mul T m (a' := a') ((m'.and o).mono fun j z v => z.2 v ▸ z.1 v)
  have n' : S.AreNearMatrices (frM R ι a' e' q') (cX R ι a' e' q (μ := q'.ix) fun j m => mon m) := .of_eq (o.mono fun j o => by
    ext u x; exact if_congr (and_congr .rfl (forall_congr' fun v => by rw [← o v]; rfl)) rfl rfl)
  have A := admissible_assocMatrix (S := S) (ι := ι.mul e.ix) (β := q.ix) (ν := r.ix)
  have u := up_iff (S := S) (ι := ι).2 T'
  have f := admissible_boxLiftMatrix (S := S) (ι := ι) m
  have n := two_sides_nearness (S := S) (ι := ι) (a' := a') (r := r) m
  have pt := ((lw S).quasiIso_of_mul _ _ A.sim ((lw S).quasiIso_of_near _ _ (u.mul (qi1 f r.ix)) n)).1
  refine (related_iff_modular_and_eq H T').2 ⟨(vw H S V).fr _ _ _ _ f h.1, (congrArg _ (cp1 f _).symm).trans ((op_sq u (qi1 f _) pt A n _).trans (Eq.trans ?_
    ((value_eq_operator_copy_of_modular H pt h.1).symm.trans ((h.vl H T _).symm.trans ((value_eq_operator_copy_of_modular H ((lw S).quasiIso_of_near _ _ (admissible_boxLiftMatrix m') n') (h.mod H T)).trans (congrFun ((lw S).op_nr _ _ (admissible_boxLiftMatrix m') n') _))))))⟩
  exact congrArg _ (((lw S).cp_cp 1 1 x).trans (congrArg (S.cp · x) (funext₂ fun _ _ => mul_one _)))
theorem TwoSidesRelated.red {R' G' O I : ℕ → Type} [∀ j, CommRing (R' j)] [∀ j, Group (G' j)] [∀ j, CommRing (O j)] [∀ j, Group (I j)] {S' : UltrafilterModuleSystem b R' G'} {f : ∀ j, O j →+* R j}
    {f' : ∀ j, O j →+* R' j} {π : ∀ j, I j →* G j} {π' : ∀ j, I j →* G' j} (D : Dg S S' f f' π π') (h : TwoSidesRelated S y y') (T : Til a' a r) : TwoSidesRelated S' (D.red y) (D.red y') := by
  have c := (gradingProjectionStatement_holds D).cp _ r.ix 1 y
  simp only [Pi.one_apply, map_one] at c
  have z : ∀ {R : ℕ → Type} [∀ j, CommRing (R j)] (f : ∀ j, O j →+* R j), (fun j => (upM ι a' a (blk O a r) j).map (f j)) = upM ι a' a (blk R a r) := fun f => by
    ext j; simp only [map_apply, upMatrix_block_apply, apply_ite (f j), map_zero, map_one]
  have o := (gradingProjectionStatement_holds D).op _ _ (upM ι a' a (blk O a r))
  rw [z, z] at o
  refine (related_iff_modular_and_eq H T).2 ⟨NodeJetData.mod_red D h.1, ?_⟩
  rw [← ((related_iff_modular_and_eq H T).1 h).2, (o (up_iff.2 T)).2]
  exact congrArg _ c.symm

end TranscendenceDegreeOne.E.Lf
