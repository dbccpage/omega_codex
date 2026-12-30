import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.StablePoints.Commutant

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Mq
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical MumfordTateTateForms.LU Lf
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S (one)
open JetModuleSystems.UltrafilterModuleSystem hiding X sM
open MumfordTateTateForms.LG hiding mon
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section
variable {n : ℕ} {Ax R α β : Type} [Fintype Ax] [DecidableEq Ax] [CommRing R] {p p' a : Ax → ℕ} {o o' : Fin n → ℕ} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq α] {N : ℕ}
variable (R p p' a o o' N) in
def GridEmbeddingMatrix : Matrix ((ExponentBox₅ p' × ExponentBox₅ o') × ExponentBox₅ a) ((ExponentBox₅ p × ExponentBox₅ o) × ExponentBox₅ a) R := (Vl.bw R (fun _ => N) p' p ⊗ₖ Vl.bw R (fun _ => N) o' o) ⊗ₖ 1
variable (R p p' o o' N) in
def IsAdditivePower : Prop := (∃ (q m : ℕ) (_ : Fact q.Prime) (_ : CharP R q), N = q ^ m) ∧ (∀ x : R, x ^ N = x) ∧ (∃ L, ∀ i, o i = L) ∧ (∀ i, o' i = o i * N) ∧ ∀ u, p' u = p u * N
variable (h : IsAdditivePower R p p' o o' N)
include h
theorem IsAdditivePower.hom (S : Type) [CommRing S] (f : R →+* S) (i : Function.Injective f) : ∃ φ : S →+* S, ∀ x, φ x = x ^ N :=
  let ⟨q, m, _, _, e⟩ := h.1
  have := charP_of_injective_ringHom i q
  ⟨iterateFrobenius S q m, fun _ => e ▸ rfl⟩
theorem IsAdditivePower.ch (t : GridJetAlgebra Ax n R) : ch p' a o' (t ^ N) * GridEmbeddingMatrix R p p' a o o' N = GridEmbeddingMatrix R p p' a o o' N * ch p a o t := by
  obtain ⟨φ, f⟩ := h.hom _ _ (MvPowerSeries.C_injective (σ := Fin n))
  obtain ⟨ψ, f'⟩ := h.hom (Aj Ax n R) (C.comp MvPowerSeries.C) ((C_injective _ _).comp MvPowerSeries.C_injective)
  obtain ⟨-, r, ⟨L, l⟩, z, z'⟩ := h
  ext y x
  have := congrFun₂ (frobenius_mem_intertwiner_jetRep φ f ψ f' r l z z' (t (y.2 ·))) y.1 x.1
  rw [RingHom.comp_apply, f', Matrix.mul_apply, Matrix.mul_apply] at this
  by_cases e : y.2 = x.2 <;> simp [GridEmbeddingMatrix, Matrix.mul_apply, gridJetMatrix_apply, sum_prod_type (α₂ := ExponentBox₅ a), one_apply, e, -map_pow, -kroneckerMap_apply, kroneckerMap_apply _ (_ ⊗ₖ _)]
  exact e ▸ this
theorem IsAdditivePower.via (t : Matrix α β (GridJetAlgebra Ax n R)) : oneKronecker α (GridEmbeddingMatrix R p p' a o o' N) * via (Mq.ch p a o) t = via (Mq.ch p' a o') (t.map (· ^ N)) * oneKronecker β (GridEmbeddingMatrix R p p' a o o' N) := by
  ext y x; simpa [Matrix.mul_apply, E.via, sum_prod_type (α₁ := α), sum_prod_type (α₁ := β), one_apply] using (congrFun₂ (h.ch (a := a) (t y.1 x.1)) y.2 x.2).symm
theorem IsAdditivePower.cl (ω : β → GridJetAlgebra Ax n R) {z : ExponentBox₅ p × ExponentBox₅ o} {z' : ExponentBox₅ p' × ExponentBox₅ o'} (e : mon z.1 = 0 ∧ mon z.2 = 0) (e' : mon z'.1 = 0 ∧ mon z'.2 = 0) :
    oneKronecker β (GridEmbeddingMatrix R p p' a o o' N) * (cl p a o ω * w0 R a z) = cl p' a o' (ω · ^ N) * w0 R a z' := by
  have : w0 R a z' = GridEmbeddingMatrix R p p' a o o' N * w0 R a z := by
    have a : ∀ {V : Type} [Fintype V] [DecidableEq V] {e e' : V → ℕ} {z : ExponentBox₅ e} {z' : ExponentBox₅ e'}, mon z = 0 → mon z' = 0 → ∀ y,
        Vl.bw R (fun _ => N) e' e y z = if y = z' then 1 else 0 := fun {_ _ _ _ _ z z'} h h' y => by
      rw [Vl.bw, wp, h, show Vl.sm (fun _ => N) (0 : _ →₀ ℕ) = mon z' by rw [h']; exact Finsupp.ext fun _ => Nat.mul_zero _, coeff_monomial]
      exact if_congr (mon_inj.trans eq_comm) rfl rfl
    ext y x
    rw [Matrix.mul_apply, Finset.sum_eq_single (z, y.2) (fun w _ m => ?_) (by simp)]
    · simp [GridEmbeddingMatrix, w0, a e.1 e'.1, a e.2 e'.2, Prod.ext_iff, ite_and]; split_ifs <;> rfl
    · by_cases b : w.1 = z
      · exact mul_eq_zero_of_left (mul_eq_zero_of_right _ (one_apply_ne fun c => m (Prod.ext b c.symm))) _
      · exact mul_eq_zero_of_right _ (if_neg b)
  rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; congr 1
  ext y x; simpa [Matrix.mul_apply, Mq.cl, sum_prod_type (α₁ := β), one_apply] using (congrFun₂ (h.ch (a := a) (ω y.1)) y.2 x).symm
theorem IsAdditivePower.one (t : GridJetAlgebra Ax n R) : (t • (1 : Matrix β β (GridJetAlgebra Ax n R))).map (· ^ N) = t ^ N • 1 := by
  obtain ⟨⟨q, m, z, _, rfl⟩, -⟩ := h
  ext1 y x
  rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_pow, one_apply, ite_pow, one_pow, zero_pow (pow_ne_zero _ z.out.ne_zero)]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {ι κ M : ExponentialSizeIndexSets c.b} {j : ℕ}
variable {F : ℕ → Type} [∀ j, Field (F j)] {S : UltrafilterModuleSystem c.b F CoverAuxTypeFamily} {D : ∀ j, c.NodeFrameData j (F j)} {p p' b : BoxSides c.b Ax} {o o' : BoxSides c.b (Fin n)} {e a q : BoxSides c.b c.V}
  {ρ : ∀ j, 𝓞 K →+* F j} {G : ∀ j, Gd c j (F j)} {u : Mat (fun j => PS n (F j)) c.β c.β} {m : ℕ → ℕ}
variable (p p' b o o' u m) in
def ii : Mat F (BranchTransferAuxiliary p' o' b) (BranchTransferAuxiliary p o b) := fun j => vi p' b o' (fun j => (u j).map cA) j * oneKronecker _ (GridEmbeddingMatrix _ _ _ _ _ _ (m j + 1))
variable (D p p' b o o' u m q) in
abbrev liftMatrix₂ (ι : ExponentialSizeIndexSets c.b) : Mat F (ι.mul (BranchTransferAuxiliary p' o' b)) ((ι.mul (BranchTransferAuxiliary p o b)).mul q.ix) := fun j => lay _ fun r => BranchModuleFamily D p' b o' j (monomial (mon r) 1) * ii p p' b o o' u m j
section
variable (h : IsAdditivePower (F j) (p.e j) (p'.e j) (o.e j) (o'.e j) (m j + 1))
include h
theorem branchLift_mul_via {t t' : Matrix (c.β.ι j) (c.β.ι j) (GridJetAlgebra Ax n (F j))} (z : (u j).map cA * t.map (· ^ (m j + 1)) = t' * (u j).map cA) :
    ii p p' b o o' u m j * via (ch _ _ _) t = via (ch _ _ _) t' * ii p p' b o o' u m j := by
  rw [ii, Matrix.mul_assoc, h.via, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← via_mul, ← via_mul, z]
theorem via_mul_branchLift_comm {t t' : Matrix (c.β.ι j) (c.β.ι j) (GridJetAlgebra Ax n (F j))} (z : (u j).map cA * t.map (· ^ (m j + 1)) = t' * (u j).map cA) (P) :
    via (ch _ _ _) t' * (BranchModuleFamily D p' b o' j P * ii p p' b o o' u m j) = BranchModuleFamily D p' b o' j P * ii p p' b o o' u m j * via (ch _ _ _) t := by
  rw [← Matrix.mul_assoc, via_Y, Matrix.mul_assoc, Matrix.mul_assoc, branchLift_mul_via h z]
theorem branchLift_mul_eq_pow_mul (P) : ii p p' b o o' u m j * BranchModuleFamily D p b o j P = BranchModuleFamily D p' b o' j (P ^ (m j + 1)) * ii p p' b o o' u m j := by
  rw [Y_eq, Y_eq]; exact branchLift_mul_via h (by rw [h.one, map_pow]; simp)
theorem branchLift_mul_column (ω : c.β.ι j → GridJetAlgebra Ax n (F j)) : ii p p' b o o' u m j * (cl (p.e j) (b.e j) (o.e j) ω * W0 F p b o j : Matrix _ Unit (F j)) = cl (p'.e j) (b.e j) (o'.e j) ((u j).map cA *ᵥ (ω · ^ (m j + 1))) * W0 F p' b o' j := by
  rw [ii, Matrix.mul_assoc, h.cl _ ⟨Finsupp.ext fun _ => rfl, Finsupp.ext fun _ => rfl⟩ (z' := originIndex p' o' j) ⟨Finsupp.ext fun _ => rfl, Finsupp.ext fun _ => rfl⟩, ← Matrix.mul_assoc, via_cl]
end
theorem layer_mul_kronecker_one_apply {R ι ν ν' μ σ : Type} [CommRing R] [Fintype ι] [Fintype ν] [Fintype μ] [DecidableEq ι] [DecidableEq μ] (g : μ → Matrix ν' ν R) (T : Matrix (ι × ν) σ R) (y x) :
    (lay ι g * T ⊗ₖ (1 : Matrix μ μ R)) y x = ∑ z, g x.2 y.2 z * T (y.1, z) x.1 := by simp [Matrix.mul_apply, lay, sum_prod_type, one_apply]
theorem field_family_lemma (h : ∀ v, q.e j v = m j + 1) (s) : Vl.ex _ (q.e j) (monomial s 1) = monomial s (1 : F j) ^ (m j + 1) := by
  rw [expand_monomial_one, monomial_pow, one_pow]; exact congrArg (monomial · _) (Finsupp.ext fun d => congrArg (· * s d) (h d))
variable (h : ∀ᶠ j in c.UU, IsAdditivePower (F j) (p.e j) (p'.e j) (o.e j) (o'.e j) (m j + 1)) (T : FiniteFieldBoxCondition a e q m) (f : Fil' p o b e) (f' : Fil' p' o' b a) (d : GridPointsDistinct F b)
include h T f f' d
theorem quasiInvertible_lift_of_isUnit (z : ∀ᶠ j in c.UU, IsUnit (u j)) : S.AsymptoticMatrixCondition (liftMatrix₂ D p p' b o o' q u m ι) := by
  have q₁ := qi1 (xi_admissible (S := S) (D := fun j => { D j with U := 1 }) f d (De.qU (.of_forall fun j => (isUnit_one.map cA.mapMatrix).map (vH _ _ _ _ _))) ι) q.ix
  have q₂ := xi_admissible (S := S) (D := fun j => { D j with U := u j }) f' d (De.qU (z.mono fun j z => (z.map cA.mapMatrix).map (vH _ _ _ _ _))) ι
  refine (((q₂.mul (admissible_boxLiftMatrix T.tm)).nr (θ' := fun j => liftMatrix₂ D p p' b o o' q u m ι j * k1 (xi (fun j => { D j with U := 1 }) p o b ι e) q.ix j)
    (.of_eq ((h.and T).mono fun j ⟨h, T⟩ => ?_))).of_mul q₁.sim).1
  ext y x
  rw [boxLiftMatrix_eq_matrixOfMap fun v => (T v).2, Vl.mul_functionMatrix, xi_app, ← Matrix.mul_assoc, cl_Y, show monomial (mon (tl (fun v => (T v).2) x.2 x.1.2)) (1 : F j) = monomial (mon x.2) 1 * Vl.ex _ (q.e j) (monomial (mon x.1.2) 1) by
    rw [expand_monomial_one, monomial_mul, one_mul]; exact congrArg (monomial · _) (Finsupp.ext fun _ => rfl), field_family_lemma fun v => (T v).1, map_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    show (fun z => cA (u j z x.1.1.2)) = (u j).map cA *ᵥ fun z => cA ((1 : Matrix _ _ _) z x.1.1.2) ^ (m j + 1) by
      funext z; simp [mulVec, dotProduct, one_apply, apply_ite (cA (Ax := Ax) (n := n) (R := F j))], ← branchLift_mul_column h, ← Matrix.mul_assoc _ (ii _ _ _ _ _ _ _ _), ← branchLift_mul_eq_pow_mul h,
    Matrix.mul_assoc (ii _ _ _ _ _ _ _ _), ← Matrix.mul_assoc (BranchModuleFamily _ p _ _ _ _) (cl _ _ _ _), ← cl_Y, Matrix.mul_assoc (cl _ _ _ _), ← Matrix.mul_assoc _ (ii _ _ _ _ _ _ _ _), layer_mul_kronecker_one_apply]
  simp only [xi_app]
  split_ifs; exacts [rfl, by simp]
theorem val {s} (Q : FiniteFieldLiftData S (ag ρ) m s) (g : MatrixTupleBoxCondition e (ag ρ)) (H : ∀ᶠ j in c.UU, Co (D j) (ρ j) (G j)) (x : S.AsymptoticMatrixCondition (xi D p o b ι e)) (x' : S.AsymptoticMatrixCondition (xi D p' o' b ι a))
    (z : ∀ᶠ j in c.UU, IsUnit (u j) ∧ (u j).map cA *ᵥ (fun x => (cA (Ax := Ax) ((G j).2 x)) ^ (m j + 1)) = cA ∘ (G j).2 ∧
      ∀ t ∈ insert (hS c j) (Set.range (fS j)), (u j).map cA * ((G j).1 t).map (· ^ (m j + 1)) = (G j).1 (t ^ (m j + 1)) * (u j).map cA) (y) :
    S.op (xi D p' o' b ι a) (Ph S a q (ag ρ) m y) = S.op (liftMatrix₂ D p p' b o o' q u m ι) (S.cp 1 (S.op (xi D p o b ι e) y)) := by
  have := val_gen (S := S) (F' := BranchOperator p' b o' G) (Y' := BranchModuleFamily D p' b o') (i := ii p p' b o o' u m) (h := fun j => via (ch _ _ _) ((G j).1 (hS c j))) (h' := fun j => via (ch _ _ _) ((G j).1 (hS c j)))
    (n := m) T.tm (g.sm fun _ => Submodule.subset_span ⟨none, rfl⟩) (T.sm g).1 (T.sm g).2.1 (Q.q₀ g ι) (Q.q₁ T g ι) (Q.q₂ T g ι) (quasiInvertible_lift_of_isUnit h T f f' d (z.mono fun _ z => z.1)) (op_allBranches_matrix_eq_op_xi H x).1
    (((H.and (nd c)).and (z.and (h.and T))).mono fun j ⟨⟨H, r⟩, z, h, T⟩ => ⟨fun x => H.r₁ (r.2.2.1 none x),
      fun x => by rw [H.pow, H.mul, t₁, ag, ← Matrix.map_pow]; exact H.rel (r.2.2.2 _ x).1,
      fun x => by rw [H.pow, H.pow, H.mul, t₂, show fP (ag ρ j) _ = _ from (powerMatrix_map _ _).symm]; exact H.rel (r.2.2.2 _ x).2, rfl,
      fun P => by rw [← pow_succ', H.pow]; exact via_mul_branchLift_comm h (z.2.2 _ (.inl rfl)) P,
      fun x P s => by rw [field_family_lemma fun v => (T v).1, map_mul, H.pow, Matrix.mul_assoc, Matrix.mul_assoc, ← branchLift_mul_eq_pow_mul h, ← Matrix.mul_assoc _ (ii _ _ _ _ _ _ _ _), ← Matrix.mul_assoc,
        via_mul_branchLift_comm h (z.2.2 _ (.inr ⟨x, rfl⟩)) P, Matrix.mul_assoc]⟩)
  rw [← (op_allBranches_matrix_eq_op_xi H x).2, ← this.2, ← (op_allBranches_matrix_eq_op_xi H x').2, (De.qC this.1 ((h.and z).mono fun j ⟨h, z⟩ => ?_)).2]
  exact congrArg (eV ι (BranchOperator p' b o' G) j * cyc _ _ _ ·) ((branchLift_mul_column h _).trans (congrArg (cl _ _ _ · * _) z.2.1))
omit T f f' d h
theorem tt_ne {y x} (z : ∀ x x', ¬(br x ↔ br x') → u j x x' = 0) (w : liftMatrix₂ D p p' b o o' q u m ι j y x ≠ 0) : y.2.2.2 = x.1.2.2.2 ∧ (br y.2.1 ↔ br x.1.2.1) := by
  rw [liftMatrix₂, lay, ii, ← Matrix.mul_assoc, Y_eq, ← via_mul] at w
  refine ⟨by_contra fun e => w ?_, by_contra fun e => w ?_⟩
  · simp [Matrix.mul_apply (M := via _ _), via, gridJetMatrix_apply, GridEmbeddingMatrix, sum_prod_type, one_apply, e]
  · simp [Matrix.mul_apply (M := via _ _), via, sum_prod_type (α₁ := c.β.ι j), one_apply, z _ _ e]
theorem sigmaMatrix_block (y x) : (Matrix.of fun s t => sM D p o b (M := one c.b) 1 j (y, s) (x, t)) = via (ch _ _ _) (((D j).e ((c.eF j x.1)⁻¹ * c.eF j y.1)).map cA) := by
  ext s t; simp [sM, bk', via, gridJetMatrix_apply, cA]
theorem sigmaMatrix_power_intertwine (h : IsAdditivePower (F j) (p.e j) (p'.e j) (o.e j) (o'.e j) (m j + 1)) (z : ∀ γ, u j * ((D j).e γ).map (· ^ (m j + 1)) = (D j).e γ * u j) :
    sM D p' o' b (M := one c.b) 1 j * liftMatrix₂ D p p' b o o' q u m _ j = liftMatrix₂ D p p' b o o' q u m _ j * k1 (sM D p o b (M := one c.b) 1) q.ix j := layer_matrix_mul fun y x r => by
  rw [sigmaMatrix_block, sigmaMatrix_block]; refine via_mul_branchLift_comm h ?_ _
  rw [← Matrix.map_mul, ← z, Matrix.map_mul]; congr 1; ext1; exact (map_pow cA _ _).symm
theorem gr_blk {d d'} {r : RenamingFamily ι} {r' : RenamingFamily κ} {θ : Mat F κ ι} (f : IsConstantOnFibres d r) (f' : IsConstantOnFibres d' r') (q : S.AsymptoticMatrixCondition θ) (h : ∀ᶠ j in c.UU, ∀ y x, θ j y x ≠ 0 → d' j y = d j x ∧ r' j y = r j x) (x) :
    S.gr d' r' (S.op θ x) = S.op θ (S.gr d r x) := (lw S).gr_op _ _ _ _ _ _ f f' q (h.mono fun j h => ⟨fun y x => ⟨fun l => by_contra fun z => l.ne (h _ _ z).1, by
      split_ifs with e; exacts [rfl, by_contra fun z => e (h _ _ z).1]⟩, fun y x z => (h y x z).2⟩) x
theorem gr_c {d} {r : RenamingFamily ι} (f : IsConstantOnFibres d r) (x) : S.gr (ι := ι.mul κ) (fun j y => d j y.1) (fun j y => r j y.1) (S.cp 1 x) = S.cp 1 (S.gr d r x) :=
  (lw S).grading_copies_compat _ _ _ _ _ _ f (fun j _ _ => f j _ _) (fun _ _ _ _ => .rfl) (fun _ _ _ => (mul_one _).trans (one_mul _).symm) x
def eP (α β μ : Type) : ((α × Unit) × β) × μ ≃ (α × μ) × β := ⟨fun x => ((x.1.1.1, x.2), x.1.2), fun x => (((x.1.1, ()), x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩
variable (F M) in
abbrev sP (ν : ExponentialSizeIndexSets c.b) : Mat F ((c.Fx.mul M).mul ν) (((c.Fx.mul (one c.b)).mul ν).mul M) := fun _ => mx _ (eP _ _ _)
theorem branchLiftMatrix_admissible : S.AsymptoticMatrixCondition (sP M F κ) := De.quasiInvertible_of_equiv (ι := ((c.Fx.mul (one c.b)).mul κ).mul M) (κ := (c.Fx.mul M).mul κ) _
theorem liftOnBranches_admissible : S.AsymptoticMatrixCondition (ι := (c.SideAuxiliaryType (one c.b) e).mul M) (κ := c.SideAuxiliaryType M e) fun _ => mx _ (exE _ _ _ _) := De.quasiInvertible_of_equiv (ι := (c.SideAuxiliaryType (one c.b) e).mul M) (κ := c.SideAuxiliaryType M e) _
theorem ex_eq (y) : Cx.ex S e M y = S.op (k1 (sP M F c.β) e.ix) (Lf.WideningByCopies S 1 y) := by
  rw [Lf.WideningByCopies, ← (lw S).op_mul _ _ (qi1 branchLiftMatrix_admissible _) quasiIso_swap₂]
  exact congrArg (S.op · _) (funext fun j => by simp only [k1, swM, matrixOfMap_kronecker_one, Vl.functionMatrix_mul₂]; rfl)
theorem liftOnBranches_preserves {f y} (z : Fa S f (JetModuleFamily _ e) y) : Fa S f (JetModuleFamily _ e) (Cx.ex S e M y) := coverCondition_iff_forall_le.2 fun r => (le_via liftOnBranches_admissible (.of_eq (.of_forall fun j => by
  rw [MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, MumfordTateTateForms.N.mul_functionMatrix]; ext y x
  by_cases z : y.1.1.1 = x.1.1.1.1 <;> by_cases z' : y.1.1.2 = x.2 <;> simp [atM, exE, one_apply, Prod.ext_iff, z, z']))).1 (le_kroneckerOne_copies_iff.2 (coverCondition_iff_forall_le.1 z r))
theorem ex_mod {y} (z : S.Mod e y) : S.Mod e (Cx.ex S e M y) := by rw [ex_eq]; exact (modular_op_kroneckerOne_iff (HT c) branchLiftMatrix_admissible).2 (modular_copies (HT c) z _)
theorem lift_comm_extension {s A} (Q : FiniteFieldLiftData S A m s) (T : FiniteFieldBoxCondition a e q m) (g : MatrixTupleBoxCondition e A) (y) : Ph S a q A m (Cx.ex S e M y) = Cx.ex S a M (Ph S a q A m y) := op_inj (Q.q₁ T g _) (by
  rw [leftQuotient_eq (Q.q₁ T g _), ← ex_op (quasiIso_jetModule_of_quasiIso_eval (T.sm g).1 Q.pts.2.1), leftQuotient_eq (Q.q₁ T g _), ex_op (quasiIso_jetModule_of_quasiIso_eval (T.sm g).2.1 Q.pts.2.2), ex_eq, ex_eq, fr_k1 T.tm branchLiftMatrix_admissible, boxLift_widen_comm T.tm])
theorem xi_ex (x : ∀ ι, S.AsymptoticMatrixCondition (xi D p o b ι e)) (y) : S.op (xi D p o b _ e) (Cx.ex S e M y) = S.op (sP M F _) (S.cp 1 (S.op (xi D p o b _ e) y)) := by
  rw [← cp1 (x _)]
  refine op_sq (x _) liftOnBranches_admissible branchLiftMatrix_admissible (qi1 (x _) _) (.of_eq (.of_forall fun j => ?_)) _
  rw [MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, MumfordTateTateForms.N.mul_functionMatrix]; ext y x
  by_cases z : y.1.1 = x.1.1.1.1 <;> by_cases z' : y.1.2 = x.2 <;> simp [xi, exE, eP, one_apply, Prod.ext_iff, z, z']
theorem sigmaMatrix_branchLiftMatrix : sM D p o b (M := M) 1 j * sP M F _ j = sP M F _ j * k1 (sM D p o b (M := one c.b) 1) M j := by
  rw [MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, MumfordTateTateForms.N.mul_functionMatrix]; ext y x
  by_cases z : y.1.2 = x.2 <;> simp [sM, bk', eP, one_apply, z]

end TranscendenceDegreeOne.E.Mq
