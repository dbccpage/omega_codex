import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.Trait
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SpecialisationWithLattices
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.FrobeniusTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.GenericFibreModel
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.GaloisActionAndScalings
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SymmetrisedLattice
section
open Polynomial CharactersWithLocalConditions
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace FunctionFieldAlgebraicClosure

abbrev F0 : IntermediateField ℚ DworkFamily.Kb := IntermediateField.adjoin ℚ ({DworkFamily.tt} : Set DworkFamily.Kb)
abbrev A : IntermediateField F0 DworkFamily.Kb := algebraicClosure F0 DworkFamily.Kb

theorem isAlgebraic_rat_algebraicClosure₃ (x : Qb) : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x

theorem constant_mem₂ (x : Qb) : DworkFamily.kc x ∈ A := by
  rw [mem_algebraicClosure_iff]
  let f : Qb →+* DworkFamily.Kb := (algebraMap Qb[X] DworkFamily.Kb).comp C
  have h : IsAlgebraic ℚ (f.toRatAlgHom x) := (isAlgebraic_rat_algebraicClosure₃ x).algHom f.toRatAlgHom
  exact IsAlgebraic.tower_top (K := ℚ) F0 h

theorem tt_mem : DworkFamily.tt ∈ A := by
  rw [mem_algebraicClosure_iff]
  have h : DworkFamily.tt ∈ F0 := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  exact isAlgebraic_algebraMap (A := DworkFamily.Kb) (⟨DworkFamily.tt, h⟩ : F0)

theorem pol_mem (p : Qb[X]) : algebraMap Qb[X] DworkFamily.Kb p ∈ A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact mul_mem (constant_mem₂ a) (pow_mem tt_mem n)

def φ : Qb[X] →+* A := (algebraMap Qb[X] DworkFamily.Kb).codRestrict A.toSubalgebra.toSubring pol_mem

theorem φ_val (p : Qb[X]) : algebraMap A DworkFamily.Kb (φ p) = algebraMap Qb[X] DworkFamily.Kb p := rfl

theorem φ_inj : Function.Injective φ := fun p q h =>
  PlaceValuationTraitAnyRank.alg_inj (by rw [← φ_val, ← φ_val, h])

theorem alg_A (z : DworkFamily.Kb) : IsAlgebraic A z := by
  have := PlaceValuationTraitAnyRank.isAlg (K := Qb)
  obtain ⟨q, hq0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := Qb[X]) z
  refine ⟨q.map φ, (Polynomial.map_ne_zero_iff φ_inj).2 hq0, ?_⟩
  rw [aeval_def, eval₂_map]
  have : (algebraMap A DworkFamily.Kb).comp φ = algebraMap Qb[X] DworkFamily.Kb := RingHom.ext φ_val
  rw [this, ← aeval_def, hq]

end FunctionFieldAlgebraicClosure

theorem algebraicOverRatFuncField_holds : T.AlgebraicOverRatFuncFieldAnyRank :=
  ⟨fun z => (FunctionFieldAlgebraicClosure.alg_A z).restrictScalars _⟩

end DworkFamily.DworkGeometryAllRanks

end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.GenericMonodromyContinuityAnyRank
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice CohomologyLatticePullback DworkGenericFibre SymmetrisedLatticeStabiliser
variable (l : ℕ) [Fact l.Prime]

theorem reduction_latticeMatrix_eq_of_congr {W : Type} [AddCommGroup W] [Module (Ql l) W] {L : Submodule (Ol l) W} {m : ℕ}
    (b : Module.Basis (Fin m) (Ol l) L) {T T' : W →ₗ[Ql l] W} (hT : Stab l L T) (hT' : Stab l L T')
    (h : ∀ v ∈ L, ∃ v' ∈ L, T v - T' v = (l : Ql l) • v') :
    DworkFamily.rd (mxB l b T) = DworkFamily.rd (mxB l b T') := by
  refine Units.ext (Matrix.ext fun k i => ?_)
  obtain ⟨y, hy, e⟩ := h (b i) (b i).2
  have f1 := (latticeMatrixMultiplicativity_holds₂ l b b).2.2.1 T hT i
  have f2 := (latticeMatrixMultiplicativity_holds₂ l b b).2.2.1 T' hT' i
  have key : ∀ (c : Ol l) (w : W), c • w = (c : Ql l) • w := fun _ _ => rfl
  have e2 : (∑ k, ((mxB l b T).val k i - (mxB l b T').val k i) • b k : L) = (l : Ol l) • (⟨y, hy⟩ : L) := by
    apply Subtype.ext
    have c1 : ((l : Ol l) : Ql l) = (l : Ql l) := by simp
    rw [Submodule.coe_smul, key, c1, ← e, f1, f2, ← Finset.sum_sub_distrib, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul, key, ← sub_smul]
    congr 1
  have e3 := congrArg (fun x => b.repr x k) e2
  simp only [Module.Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at e3
  have e4 := congrArg (IsLocalRing.residue (Ol l)) e3
  rw [map_sub, map_mul, MatrixContinuityTrace.res_l, zero_mul, sub_eq_zero] at e4
  exact e4

def genAddMonoidHom (X : Scheme.{0}) (r : ℕ) : EtaleCohomologyTheory.IntegralAdicCohomology l X r →+ V l X r := AddMonoidHom.mk' (gen l) fun a b => by
  have e : ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (a + b) : RationalAdicCohomology l X r) = 1 ⊗ₜ a + 1 ⊗ₜ b := TensorProduct.tmul_add _ _ _
  exact (congrArg (fun w : (EtaleCohomologyTheory.W l).H X r => (1 : Ql l) ⊗ₜ[ℚ_[l]] w) e).trans (TensorProduct.tmul_add _ _ _)

theorem pullback_sub_eq_smul_of_eq_mod {X Y : Scheme.{0}} (hF : AllFin l X) (a b : X ⟶ Y) (r : ℕ)
    (hx : ∀ x : TorsionEtaleCohomology l Y 1 r, ConstantSheafCohomology.pull a (Zn l 1) r x = ConstantSheafCohomology.pull b (Zn l 1) r x) (v : V l Y r) (hv : v ∈ Lat l Y r) :
    ∃ v' ∈ Lat l X r, pb l a r v - pb l b r v = (l : Ql l) • v' := by
  induction hv using Submodule.span_induction with
  | mem x hx' =>
    obtain ⟨t, rfl⟩ := hx'
    have h1 : (adicPullback (l := l) a r t - adicPullback (l := l) b r t).1 1 = 0 := by
      have s : (adicPullback (l := l) a r t - adicPullback (l := l) b r t).1 1 =
          (adicPullback (l := l) a r t).1 1 - (adicPullback (l := l) b r t).1 1 := rfl
      rw [s, sub_eq_zero]
      exact (IntegralAdicCohomology.pull_apply a r 1 t).trans ((hx _).trans (IntegralAdicCohomology.pull_apply b r 1 t).symm)
    obtain ⟨y, hy⟩ := hF.ker r 1 _ h1
    refine ⟨gen l y, Submodule.subset_span ⟨y, rfl⟩, ?_⟩
    have e1 : pb l a r (gen l t) - pb l b r (gen l t) =
        genAddMonoidHom l X r (adicPullback (l := l) a r t - adicPullback (l := l) b r t) := by
      rw [map_sub]
      rfl
    have e2 : ((l : ℤ_[l]) ^ 1 • y) = l • y := by
      rw [pow_one, Nat.cast_smul_eq_nsmul]
    have e3 : l • gen l y = (l : Ql l) • gen l y := (Nat.cast_smul_eq_nsmul _ _ _).symm
    refine (e1.trans ?_).trans e3
    rw [hy, e2, map_nsmul]
    rfl
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx' hy' =>
    obtain ⟨p, hp, ep⟩ := hx'
    obtain ⟨q, hq, eq⟩ := hy'
    refine ⟨p + q, add_mem hp hq, ?_⟩
    rw [map_add, map_add, smul_add, ← ep, ← eq]
    abel
  | smul c x _ hx' =>
    obtain ⟨p, hp, ep⟩ := hx'
    refine ⟨c • p, Submodule.smul_mem _ _ hp, ?_⟩
    have key : ∀ (w : V l X r), c • w = (c : Ql l) • w := fun _ => rfl
    have key' : c • x = (c : Ql l) • x := rfl
    rw [key', map_smul, map_smul, ← smul_sub, ep, key, smul_comm]
theorem reduction_latticeMatrix_inf_eq_of_congr {W : Type} [AddCommGroup W] [Module (Ql l) W] {Lt : Submodule (Ol l) W} {Sp : Submodule (Ql l) W} {m : ℕ}
    (b : Module.Basis (Fin m) (Ol l) (Lt ⊓ Sp.restrictScalars (Ol l) : Submodule (Ol l) W)) {T T' : W →ₗ[Ql l] W}
    (hT : Stab l (Lt ⊓ Sp.restrictScalars (Ol l)) T) (hT' : Stab l (Lt ⊓ Sp.restrictScalars (Ol l)) T')
    (h : ∀ v ∈ Lt, ∃ v' ∈ Lt, T v - T' v = (l : Ql l) • v') :
    DworkFamily.rd (mxB l b T) = DworkFamily.rd (mxB l b T') := by
  refine reduction_latticeMatrix_eq_of_congr l b hT hT' fun v hv => ?_
  obtain ⟨v', hv', e⟩ := h v (Submodule.mem_inf.1 hv).1
  refine ⟨v', Submodule.mem_inf.2 ⟨hv', ?_⟩, e⟩
  have m1 : T v ∈ Sp := (Submodule.mem_inf.1 ((hT.2 v).2 hv)).2
  have m2 : T' v ∈ Sp := (Submodule.mem_inf.1 ((hT'.2 v).2 hv)).2
  have hl0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have e3 : v' = (l : Ql l)⁻¹ • (T v - T' v) := by
    rw [e, smul_smul, inv_mul_cancel₀ hl0, one_smul]
  change v' ∈ Sp
  rw [e3]
  exact Sp.smul_mem _ (sub_mem m1 m2)
end DworkFamily.DworkGeometryAllRanks.GenericMonodromyContinuityAnyRank
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory TensorProduct
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkFamily.DworkGeometryAllRanks
open SymmetrisedCharLattice CohomologyLatticePullback DworkGenericFibre GenericMonodromyContinuityAnyRank

theorem cong_aux (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) {n u : ℕ} (j : Qb →+* Ql l) (hp : DworkFamily.IsDworkParameterAnyRank (M + 1) n u)
    (hl : ¬ l ∣ M + 1) (h0 : T.FermatFibreRankVanishing l hM n u j) {g h : DworkFamily.GK} {σ σ' : G} {a a' : ZMod (M + 1)} {z z' : Qb}
    (d : MonodromyElementData (M := M) n u g σ a z) (d' : MonodromyElementData (M := M) n u h σ' a' z')
    (hpull : ∀ x : EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) 1 (M - 1), ConstantSheafCohomology.pull (aG hM g) (Zn l 1) (M - 1) x = ConstantSheafCohomology.pull (aG hM h) (Zn l 1) (M - 1) x) :
    residualMonodromy₂ hM l j n u g = residualMonodromy₂ hM l j n u h := by
  obtain ⟨b, hb⟩ := bsK hM hp hl h0
  have e1 : integralMonodromy₂ hM l j n u g = mxB l b (pb l (aG hM g) (M - 1)) := mat_eq hM hp hl h0 hb _
  have e2 : integralMonodromy₂ hM l j n u h = mxB l b (pb l (aG hM h) (M - 1)) := mat_eq hM hp hl h0 hb _
  change DworkFamily.rd (integralMonodromy₂ hM l j n u g) = DworkFamily.rd (integralMonodromy₂ hM l j n u h)
  rw [e1, e2]
  exact reduction_latticeMatrix_inf_eq_of_congr l (Lt := Lat l (xK hM) (M - 1)) (Sp := SymmetrisedEigenspaceAllRanks l (aK hM) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) b
    (lin3G hM l j hp hl d (M - 1)).1 (lin3G hM l j hp hl d' (M - 1)).1
    (pullback_sub_eq_smul_of_eq_mod l (allFin_K hM l) (aG hM g) (aG hM h) (M - 1) hpull)

theorem residual_monodromy_continuous (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : T.ResidualActionContinuity l hM n u j := by
  intro hp hl h0
  classical
  have hfin : Finite (EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) 1 (M - 1)) := allFin_K hM l 1 (M - 1)
  choose S hS using dsc hM l algebraicOverRatFuncField_holds (M - 1)
  refine ⟨(Set.finite_univ (α := EtaleCohomologyTheory.TorsionEtaleCohomology l (xK hM) 1 (M - 1))).toFinset.biUnion S, fun g h hg hh hy => ?_⟩
  obtain ⟨σ, a, z, ho, ia, om, hz, ht⟩ := hg
  obtain ⟨σ', a', z', ho', ia', om', hz', ht'⟩ := hh
  exact cong_aux l hM j hp hl h0 (σ := σ) (σ' := σ') (a := a) (a' := a') (z := z) (z' := z') ⟨ho, ia, om, hz, ht⟩
    ⟨ho', ia', om', hz', ht'⟩ fun x => hS x g h z z' hz hz' ht ht'
    (fun y m => hy y (Finset.mem_biUnion.2 ⟨x, by simp, m⟩))
end DworkFamily.DworkGeometryAllRanks

end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatTraceFormula
open SymmetrisedCharLattice FibreGaloisScaling

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M)

def pbE {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (r : ℕ) : V l Y r ≃ₗ[Ql l] V l X r :=
  LinearEquiv.ofLinearMap (pb l f r) (pb l (inv f) r)
    (by rw [← (pullback_lattice_statement_allRanks l).2.1, IsIso.hom_inv_id, (pullback_lattice_statement_allRanks l).1])
    (by rw [← (pullback_lattice_statement_allRanks l).2.1, IsIso.inv_hom_id, (pullback_lattice_statement_allRanks l).1])

theorem pullbackEquiv_apply_of_isIso₂ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (r : ℕ) (v : V l Y r) :
    pbE (l := l) f r v = pb l f r v := rfl

theorem pullbackEquiv_mem_lattice_of_isIso₂ {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (r : ℕ) (v : V l Y r) :
    pbE (l := l) f r v ∈ Lat l X r ↔ v ∈ Lat l Y r := by
  refine ⟨fun h => ?_, fun h => (pullback_lattice_statement_allRanks l).2.2 _ _ _ h⟩
  have e : pb l (inv f) r (pb l f r v) = v := (pbE (l := l) f r).symm_apply_apply v
  have := (pullback_lattice_statement_allRanks l).2.2 (inv f) r _ h
  rwa [pullbackEquiv_apply_of_isIso₂, e] at this

theorem zero_ne {c : Qb} (hc : c ≠ 0) : (0 : Qb) ^ (M + 1) ≠ c := by
  rw [zero_pow (Nat.succ_ne_zero _)]
  exact hc.symm

theorem dworkForm_one_zero_eq_diagonalForm₂ : dwF M (1 : Qb) 0 = fermatDiagonalForm M (M + 1) (fun _ => 1) := by
  simp [dwF, fermatDiagonalForm]

theorem fiso' (n u : ℕ) {c γ : Qb} (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hc : c ≠ 0) (hγ : γ ^ (M + 1) = c) :
    ∃ e : geometricDworkFibreAllRanks hM n u c 0 ⟶ geometricDworkFibreAllRanks hM n u 1 0, IsIso e ∧
      (∀ ξ ∈ DiagonalRootsProdOne M, e ≫ (fA hM n u 1 0).h ξ = (fA hM n u c 0).h ξ ≫ e) ∧
      (∀ b, IsUnit b → e ≫ (fA hM n u 1 0).p b = (fA hM n u c 0).p b ≫ e) ∧
      (∀ z : Qb, z ^ (M + 1) = 1 → e ≫ (fA hM n u 1 0).d z = (fA hM n u c 0).d z ≫ e) ∧
      ∀ g ∈ Gal (k0 (M := M) n u c 0), g ∈ Gal (k0 (M := M) n u 1 0) →
        gm hM n u c 0 g ≫ e = e ≫ (fA hM n u 1 0).d (γ⁻¹ / g γ⁻¹) ≫ gm hM n u 1 0 g := by
  have hγ0 : γ ≠ 0 := fun e => hc (by rw [← hγ, e, zero_pow (Nat.succ_ne_zero _)])
  have h1 : c * γ⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hγ, mul_inv_cancel₀ hc]
  have h2 : (0 : Qb) * γ⁻¹ = 0 := zero_mul _
  have X := dworkFibreScalingIso_holds₂ hM n u c 0 γ⁻¹ hP hc (inv_ne_zero hγ0)
  rw [h1, h2] at X
  obtain ⟨e, a1, a2, a3, -, a5, a6⟩ := X
  exact ⟨e, a1, a2, a3, a5 rfl, a6 rfl⟩

variable (n u)
theorem exists_substitution_eq_diagonal_comp_scaling₂ {c : Qb} {ξ : Fin (M + 1) → Qb} (hx : ∀ k, ξ k ^ (M + 1) = 1) :
    ∃ ξH ∈ DiagonalRootsProdOne M, (∀ k, k ≠ 0 → ξH k = ξ k) ∧
      sm (iq hM n u c 0) ξ 1 = (fA hM n u c 0).h ξH ≫ (fA hM n u c 0).d (∏ k, ξ k) := by
  set w := ∏ k, ξ k with hw
  have hw1 : w ^ (M + 1) = 1 := by rw [hw, ← Finset.prod_pow]; simp [hx]
  have hw0 : w ≠ 0 := fun e => by
    rw [e, zero_pow (Nat.succ_ne_zero _)] at hw1
    exact zero_ne_one hw1
  have hξ : (fun k => ξ k * (up (M := M) w k)⁻¹) ∈ DiagonalRootsProdOne M := by
    refine ⟨fun k => ?_, ?_⟩
    · rw [mul_pow, inv_pow, hx, up_pow hw1, inv_one, one_mul]
    · rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, prod_up, ← hw, mul_inv_cancel₀ hw0]
  refine ⟨_, hξ, fun k hk => by simp only [up_ne _ hk, inv_one, mul_one], ?_⟩
  refine ActsByPermSubstitution.uniq (actsByPermSubstitution_substitution hM n u ξ 1 rfl hx (zero_mul _))
    (cg (ActsByPermSubstitution.comp (h_e hM n u hξ) (d_e hM n u hw1 (zero_mul _))) (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp))
  have h0 : up (M := M) w k ≠ 0 := by
    by_cases e : k = 0
    · rw [e, up_zero]; exact hw0
    · rw [up_ne _ e]; exact one_ne_zero
  simp [h0]

variable {n u} (j : Qb →+* Ql l)

abbrev fermatEigenlineExponentsAllRanks (M n u : ℕ) : Fin (M + 1) → ZMod (M + 1) :=
  fun i => DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1)) + (-1)

theorem sum_fermatExponent_eq_zero₂ (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) : ∑ k, fermatEigenlineExponentsAllRanks M n u k = 0 := by
  have : ∑ k : Fin (M + 1), DworkFamily.lab (M + 1) n u ((k.val : ℕ) : ZMod (M + 1)) = 0 := DworkFamily.DworkMonodromyAllRanks.EigenspaceLabels.sum_fin hP
  simp only [fermatEigenlineExponentsAllRanks, Finset.sum_add_distrib, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp

theorem fermatExponent_ne_zero₂ (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (k : Fin (M + 1)) : fermatEigenlineExponentsAllRanks M n u k ≠ 0 := by
  have h3 := hP.three
  have : Fact (1 < M + 1) := ⟨by omega⟩
  intro e
  have e1 : DworkFamily.lab (M + 1) n u (k.val : ZMod (M + 1)) = 1 := by linear_combination e
  unfold DworkFamily.lab at e1
  split_ifs at e1 with h
  · exact zero_ne_one e1
  · exact h (Or.inr ⟨0, hP.np.pos, by rw [e1, pow_zero]⟩)

theorem characterValue_eq_prod_pow_fermatExponent (h3 : 1 < M + 1) {ξ ξH : Fin (M + 1) → Qb} (hx : ∀ k, ξ k ^ (M + 1) = 1) (hH : ∀ k, k ≠ 0 → ξH k = ξ k) :
    diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξH = j (∏ k, ξ k) * ∏ k, j (ξ k) ^ (fermatEigenlineExponentsAllRanks M n u k).val := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  unfold diagonalCharValue
  refine Finset.prod_congr rfl fun k _ => ?_
  have hy : (j (ξ k)) ^ (M + 1) = 1 := by rw [← map_pow, hx, map_one]
  have : Fact (1 < M + 1) := ⟨h3⟩
  have e1 : j (ξ k) * j (ξ k) ^ (fermatEigenlineExponentsAllRanks M n u k).val = j (ξ k) ^ (DworkFamily.labelNat (M + 1) n u k) := by
    have := val_add_pow hy (1 : ZMod (M + 1)) (fermatEigenlineExponentsAllRanks M n u k)
    rw [ZMod.val_one, pow_one] at this
    rw [this]
    simp [fermatEigenlineExponentsAllRanks, DworkFamily.labelNat]
  rw [e1]
  by_cases e : k = 0
  · subst e
    rw [EigenProjectorAlgebra.labelNat_zero₂, pow_zero, pow_zero]
  · rw [hH k e]

theorem mem_eigenspace_of_exponent_one₂ (hs : Sys l n u (Lat l (geometricDworkFibreAllRanks hM n u 1 0) (M - 1)) (FibreDiagonalOperator (l := l) hM n u 1 0 (M - 1)) (FibrePermutationOperator (l := l) hM n u 1 0 (M - 1)))
    {v : V l (geometricDworkFibreAllRanks hM n u 1 0) (M - 1)} (hE : CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u 1 0 (M - 1)) v = v)
    (hZ : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) v = j z • v) :
    v ∈ DiagonalEigenspace₂ l j (iq hM n u 1 0) (fermatEigenlineExponentsAllRanks M n u) (M - 1) := by
  intro ξ hx
  obtain ⟨ξH, hH, h1, h2⟩ := exists_substitution_eq_diagonal_comp_scaling₂ n u hM (c := 1) hx
  have hw1 : (∏ k, ξ k) ^ (M + 1) = 1 := by rw [← Finset.prod_pow]; simp [hx]
  rw [h2, (pullback_lattice_statement_allRanks l).2.1, LinearMap.comp_apply, hZ _ hw1, map_smul]
  have e1 := LinearMap.congr_fun ((eigenProjectorBasicFacts_holds₂ l j hs).2.2.1 ξH hH) v
  simp only [LinearMap.comp_apply, hE, LinearMap.smul_apply] at e1
  have e2 : pb l ((fA hM n u 1 0).h ξH) (M - 1) v = _ := e1
  rw [e2, characterValue_eq_prod_pow_fermatExponent j (by omega) hx h1, smul_smul]
  have hw0 : j (∏ k, ξ k) ≠ 0 := fun e => by
    have := congrArg j hw1
    rw [map_pow, e, zero_pow (Nat.succ_ne_zero _), map_one] at this
    exact zero_ne_one this
  congr 1
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]

theorem k0_le {k : Fld} (hk : DworkFamily.K0 (M + 1) n u ≤ k) {c τ : Qb} (hc : c ∈ k) (ht : τ ∈ k) : k0 (M := M) n u c τ ≤ k := by
  refine sup_le hk (IntermediateField.adjoin_le_iff.2 ?_)
  rintro x (rfl | rfl)
  · exact hc
  · exact ht

theorem z_E (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {z : Qb} (hz : z ^ (M + 1) = 1) (v : V l (geometricDworkFibreAllRanks hM n u 1 0) (M - 1)) :
    CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u 1 0 (M - 1)) (pb l ((fA hM n u 1 0).d z) (M - 1) v) =
      pb l ((fA hM n u 1 0).d z) (M - 1) (CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u 1 0 (M - 1)) v) := by
  have hq := zq l hM n u 1 hP (M - 1)
  have h3 : 1 < M + 1 := by omega
  have : Fact (1 < M + 1) := ⟨h3⟩
  have hz0 : z ≠ 0 := fun e => by
    rw [e, zero_pow (Nat.succ_ne_zero _)] at hz
    exact zero_ne_one hz
  have hzi : z⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
  let e : V l (geometricDworkFibreAllRanks hM n u 1 0) (M - 1) ≃ₗ[Ql l] V l (geometricDworkFibreAllRanks hM n u 1 0) (M - 1) :=
    LinearEquiv.ofLinearMap (pb l ((fA hM n u 1 0).d z) (M - 1)) (pb l ((fA hM n u 1 0).d z⁻¹) (M - 1))
      (by rw [← hq.2.2.1 _ _ hz hzi, mul_inv_cancel₀ hz0, hq.2.1])
      (by rw [← hq.2.2.1 _ _ hzi hz, inv_mul_cancel₀ hz0, hq.2.1])
  have hc := EigenProjectorConjugation.conj_eigenProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (D := FibreDiagonalOperator (l := l) hM n u 1 0 (M - 1))
    (D' := FibreDiagonalOperator (l := l) hM n u 1 0 (M - 1)) e (fun ξ hξ v => by
      have := LinearMap.congr_fun ((hq.1 z hz).2 ξ hξ) v
      simp only [ZMod.val_one, pow_one, LinearMap.comp_apply] at this
      exact this.symm)
  exact EigenProjectorConjugation.conj_app l hc v

theorem galois_acts_by_jacobi_character (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (J : DworkFamily.Jac l j) (hJ : T.JacobiCharacterOnEigenlines l j J)
    {k : Fld} (hk : DworkFamily.K0 (M + 1) n u ≤ k) {c γ : Qb} (hck : c ∈ k) (hc : c ≠ 0) (hγ : γ ^ (M + 1) = c)
    {b₀ : V l (geometricDworkFibreAllRanks hM n u c 0) (M - 1)} (hb : b₀ ∈ LL hM j n u c 0)
    (hz : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u c 0).d z) (M - 1) b₀ = j z • b₀)
    {g : G} (hg : g ∈ Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1))) :
    FibreGaloisOperator₂ (l := l) hM n u c 0 (M - 1) g b₀ = (((J.th (M + 1) (M + 1) (fermatEigenlineExponentsAllRanks M n u) g : Ol l) : Ql l) * j (g γ / γ)) • b₀ := by
  have hgk : g ∈ Gal k := (mem_Gal_sup.1 hg).1
  have hgc : g ∈ Gal (AutomorphyLiftingStatement.cyc (M + 1)) := (mem_Gal_sup.1 hg).2
  have hgc' := mem_Gal_cyc.1 hgc
  have hg0 : g ∈ Gal (k0 (M := M) n u c 0) := mem_Gal.2 fun x hx => mem_Gal.1 hgk x (k0_le hk hck (zero_mem _) hx)
  have hg1 : g ∈ Gal (k0 (M := M) n u 1 0) := mem_Gal.2 fun x hx => mem_Gal.1 hgk x (k0_le hk (one_mem _) (zero_mem _) hx)
  have hs1 := sys (l := l) hM (n := n) (u := u) h hP hl (c := 1) (τ := 0) one_ne_zero (zero_ne one_ne_zero) (M - 1)
  obtain ⟨e, hi, eh, ep, ed, eg⟩ := fiso' hM n u hP hc hγ
  have hD : ∀ ξ ∈ DiagonalRootsProdOne M, ∀ v, FibreDiagonalOperator (l := l) hM n u c 0 (M - 1) ξ (pbE (l := l) e (M - 1) v) =
      pbE (l := l) e (M - 1) (FibreDiagonalOperator (l := l) hM n u 1 0 (M - 1) ξ v) := fun ξ hξ v =>
    (LinearMap.congr_fun (pullback_comp_of_comm_sq l (M - 1) (eh ξ hξ)) v).symm
  have hPp : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ v, FibrePermutationOperator (l := l) hM n u c 0 (M - 1) b (pbE (l := l) e (M - 1) v) =
      pbE (l := l) e (M - 1) (FibrePermutationOperator (l := l) hM n u 1 0 (M - 1) b v) := fun b hb v =>
    (LinearMap.congr_fun (pullback_comp_of_comm_sq l (M - 1) (ep b (CohomologyLatticePullback.isUnit_of_memPowersMod_succ hP hb))) v).symm
  have h9 := symmetrySystemTransport_holds₂ l j (pbE (l := l) e (M - 1)) (fun v => pullbackEquiv_mem_lattice_of_isIso₂ e (M - 1) v) hD hPp
  obtain ⟨v, rfl⟩ := (pbE (l := l) e (M - 1)).surjective b₀
  have hv := (h9.2 v).1 hb
  obtain ⟨w, hwL, hEw, hSw⟩ := ((eigenProjectorBasicFacts_holds₂ l j hs1).2.2.2.2 v).1 hv
  have hEv : CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u 1 0 (M - 1)) v = w := by
    rw [← hSw]
    exact (eigenProjectorBasicFacts_holds₂ l j hs1).2.2.2.1 w hEw
  have hZv : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) v = j z • v := fun z h1 => by
    apply (pbE (l := l) e (M - 1)).injective
    rw [map_smul, ← hz z h1]
    exact LinearMap.congr_fun (pullback_comp_of_comm_sq l (M - 1) (ed z h1)) v
  have hZw : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) w = j z • w := fun z h1 => by
    rw [← hEv, ← z_E hM j hP h1, hZv z h1, map_smul]
  have hlz := mem_eigenspace_of_exponent_one₂ hM j hs1 hEw hZw
  have hH : Hyp M (fermatDiagonalForm M (M + 1) (fun _ => (1 : Qb))) (iq hM n u 1 0) := dworkForm_one_zero_eq_diagonalForm₂ (M := M) ▸ iqH hM n u 1 0
  have ht := hJ (M + 1) M (by omega) hl hM (iq hM n u 1 0) (fermatEigenlineExponentsAllRanks M n u) g (gm hM n u 1 0 g) hH (sum_fermatExponent_eq_zero₂ hP) (fermatExponent_ne_zero₂ hP) hgc
    ((fibre_galoisAction_statement_allRanks l hM n u 1 0 hP).1 g hg1) w hlz
  have h3 : 1 < M + 1 := by omega
  have Nr := (fibre_galoisAction_statement_allRanks l hM n u 1 0 hP).2.2.2 g hg1 1 (actsOnRootsOfUnityByPow_one_of_fixes h3 hgc') (M - 1)
  have hGS : ∀ x, pb l (gm hM n u 1 0 g) (M - 1) (SumOverPowersAllRanks l n u (FibrePermutationOperator (l := l) hM n u 1 0 (M - 1)) x) =
      SumOverPowersAllRanks l n u (FibrePermutationOperator (l := l) hM n u 1 0 (M - 1)) (pb l (gm hM n u 1 0 g) (M - 1) x) := fun x => by
    simp only [SumOverPowersAllRanks, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact LinearMap.congr_fun (Nr.1 _ ⟨m, Finset.mem_range.1 hm, rfl⟩) x
  have hGv : pb l (gm hM n u 1 0 g) (M - 1) v = ((J.th (M + 1) (M + 1) (fermatEigenlineExponentsAllRanks M n u) g : Ol l) : Ql l) • v := by
    rw [← hSw, hGS, ht, map_smul]
  have e1 := LinearMap.congr_fun (pullback_comp_of_comm_sq l (M - 1) (eg g hg0 hg1)) v
  have hγ0 : γ ≠ 0 := fun e => hc (by rw [← hγ, e, zero_pow (Nat.succ_ne_zero _)])
  have hgγ : g γ ≠ 0 := fun e => hγ0 (by simpa using e)
  have hy : γ⁻¹ / g γ⁻¹ = g γ / γ := by
    rw [map_inv₀]
    field_simp
  have hy1 : (g γ / γ) ^ (M + 1) = 1 := by
    rw [div_pow, ← map_pow, hγ, mem_Gal.1 hgk c hck, div_self hc]
  rw [hy, (pullback_lattice_statement_allRanks l).2.1] at e1
  simp only [LinearMap.comp_apply] at e1
  rw [hGv, map_smul, hZv _ hy1, map_smul, map_smul, smul_smul] at e1
  exact e1
end FermatTraceFormula
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
open SymmetrisedCharLattice FermatTraceFormula

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {hM : 1 ≤ M} {j : Qb →+* Ql l}

theorem dwork_fermat_fibre_induced (h : SymmetrisedCharLattice.Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hD : T.DworkFibreRankHyp l hM n u j)
    (hE : T.FibreScalingEigenbasis l hM n u j) (hr : T.DworkFibreIsRep l hM n u j) (hF : T.FermatEigenspaceRanks₂ l j) (J : DworkFamily.Jac l j) (hJ : T.JacobiCharacterOnEigenlines l j J) :
    T.DworkFibreFermat l hM n u j J := by
  intro k c hfd hk hck hc
  have ht : (0 : Qb) ^ (M + 1) ≠ c := zero_ne hc
  have h3 : 1 < M + 1 := by omega
  have : Fact (1 < M + 1) := ⟨h3⟩
  have hex : ∃ b, IsScalingEigenbasis₂ l (fA hM n u c 0) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) b := hE c hc
  let b : Module.Basis (Fin n) (Ol l) (LL hM j n u c 0) := hex.choose
  have hb : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ m : Fin n, pb l ((fA hM n u c 0).d z) (M - 1) (b m : V l (geometricDworkFibreAllRanks hM n u c 0) (M - 1)) =
      (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • (b m : V l (geometricDworkFibreAllRanks hM n u c 0) (M - 1)) := hex.choose_spec
  have hfm : ∀ Op, fm l hM n u j c 0 Op = mxB l b Op := fun Op => by
    unfold fm mat mxO bs
    rw [dif_pos hex]
    rfl
  have hR : ∀ g, SymmetrisedCharLattice.R l hM n u j c 0 g = mxB l b (FibreGaloisOperator₂ (l := l) hM n u c 0 (M - 1) g) := fun g => by
    unfold SymmetrisedCharLattice.R
    rw [if_pos ⟨hc, ht⟩, hfm]
  have hkk : ∀ {g}, g ∈ Gal k → g ∈ Gal (k0 (M := M) n u c 0) := fun hg =>
    mem_Gal.2 fun x hx => mem_Gal.1 hg x (k0_le hk hck (zero_mem _) hx)
  have hss := sys (l := l) hM (n := n) (u := u) h hP hl hc ht (M - 1)
  have A : Ab j (M + 1) n u k (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) b (fun g => FibreGaloisOperator₂ (l := l) hM n u c 0 (M - 1) g)
      (fun z => pb l ((fA hM n u c 0).d z) (M - 1)) :=
    { h4 := h.l4
      par := hP
      li := fun b' => ((symmetrisedLatticeFree_holds₂ l j hss).2 b').1
      eig := hb
      mul := fun g hg g' hg' => by
        simp only [FibreGaloisOperator₂]
        rw [(fibre_galoisAction_statement_allRanks l hM n u c 0 hP).2.1 g (hkk hg) g' (hkk hg'), (pullback_lattice_statement_allRanks l).2.1]
      st := fun g hg => by
        obtain ⟨_, _, _, _, _, hs, _⟩ := gal_act (l := l) (n := n) (u := u) hM j h hP hl hc ht (hkk hg)
        exact hs
      tz := fun g hg z hz => (zq l hM n u c hP (M - 1)).2.2.2 g (hkk hg) z hz
      om := fun g hg => k0a _ _ _ hP g (mem_Gal.2 fun x hx => mem_Gal.1 hg x (hk hx))
      fix := fun g => by rw [mem_Gal_sup, mem_Gal_cyc] }
  let i0 : Fin n := ⟨0, hP.np.pos⟩
  obtain ⟨θ, hθ⟩ := A.char i0
  have hne : (b i0 : V l (geometricDworkFibreAllRanks hM n u c 0) (M - 1)) ≠ 0 := (A.li b).ne_zero i0
  have hle : Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) ≤ Gal k := fun g hg => (mem_Gal_sup.1 hg).1
  refine ⟨θ, -1, 1, ⟨0, hP.np.pos, by simp⟩, isUnit_one, ⟨fun a ha a' ha' => ?_, ?_⟩, fun γ hγ g hg => ?_, fun σ hσ => ?_⟩
  · refine Units.ext ?_
    rw [Units.val_mul]
    simp only [PolarisedDeformation.c1, TensorProductLifting.dg, A.char_mul (fun g hg => (hθ g hg).2) ha ha', Matrix.diagonal_mul_diagonal, Units.val_mul]
  · have hc0 := (hr k c 0 hfd hk hck (zero_mem _) hc ht).2
    have h1 : ContinuousOn (fun g => ((gen (SymmetrisedCharLattice.R l hM n u j c 0) g).val : Matrix (Fin n) (Fin n) (Ql l)) i0 i0)
        (Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) : Set G) :=
      ((continuous_apply_apply i0 i0).comp_continuousOn hc0).mono hle
    have h2 : ContinuousOn (fun g => Matrix.diagonal (fun _ : Fin 1 =>
        ((gen (SymmetrisedCharLattice.R l hM n u j c 0) g).val : Matrix (Fin n) (Fin n) (Ql l)) i0 i0))
        (Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) : Set G) :=
      (Continuous.matrix_diagonal (continuous_pi fun _ => continuous_id)).comp_continuousOn h1
    refine h2.congr fun g hg => ?_
    have e1 := (hθ g hg).1
    ext a a'
    simp only [gen, hR, PolarisedDeformation.c1, TensorProductLifting.dg, Matrix.GeneralLinearGroup.map_apply, Matrix.diagonal_apply, ← e1]
    split_ifs <;> simp
  · have hz : ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u c 0).d z) (M - 1) (b i0 : V l (geometricDworkFibreAllRanks hM n u c 0) (M - 1)) =
        j z • (b i0 : V l (geometricDworkFibreAllRanks hM n u c 0) (M - 1)) := fun z hz => by
      rw [hb z hz i0]
      simp [i0, ZMod.val_one]
    have e1 := galois_acts_by_jacobi_character hM j h hP hl J hJ hk hck hc hγ (b i0).2 hz hg
    have e2 := (hθ g hg).2.symm.trans e1
    rw [ZMod.val_one, pow_one]
    exact smul_left_injective (Ql l) hne e2
  · obtain ⟨Wm, h1, X, hX⟩ := A.ind i0 rfl (fun g hg => (hθ g hg).2) σ hσ
    exact ⟨Wm, h1, X, fun g hg => by rw [hR]; exact hX g hg⟩
end DworkFamily.DworkGeometryAllRanks

end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement TensorProduct
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FermatEigenspaceRank
open SymmetrisedCharLattice FibreGaloisScaling

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} (hM : 1 ≤ M) (j : Qb →+* Ql l)

theorem characterValue_up_eq_one (w : Qb) : diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) (up w) = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  by_cases e : k = 0
  · rw [e, EigenProjectorAlgebra.labelNat_zero₂, pow_zero]
  · rw [up_ne _ e, map_one, one_pow]

abbrev hH (ξ : Fin (M + 1) → Qb) : Fin (M + 1) → Qb := ξ * up (∏ k, ξ k)⁻¹

theorem w_ne {ξ : Fin (M + 1) → Qb} (hξ : ∀ k, ξ k ^ (M + 1) = 1) : ∏ k, ξ k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ e => by
    have := hξ k
    simp [e] at this

theorem w_pow {ξ : Fin (M + 1) → Qb} (hξ : ∀ k, ξ k ^ (M + 1) = 1) : (∏ k, ξ k) ^ (M + 1) = 1 := by
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun k _ => hξ k

theorem diagonalPart_mem_diagonalGroup {ξ : Fin (M + 1) → Qb} (hξ : ∀ k, ξ k ^ (M + 1) = 1) : hH ξ ∈ DiagonalRootsProdOne M := by
  refine ⟨fun k => ?_, ?_⟩
  · simp only [hH, Pi.mul_apply, mul_pow, hξ k, one_mul]
    exact up_pow (by rw [inv_pow, w_pow hξ, inv_one]) k
  · simp only [hH, Pi.mul_apply, Finset.prod_mul_distrib, prod_up]
    exact mul_inv_cancel₀ (w_ne hξ)

theorem substitution_eq_diagonal_comp_scaling₂ {c : Qb} {ξ : Fin (M + 1) → Qb} (hξ : ∀ k, ξ k ^ (M + 1) = 1) :
    sm (iq hM n u c 0) ξ 1 = (fA hM n u c 0).h (hH ξ) ≫ (fA hM n u c 0).d (∏ k, ξ k) :=
  ActsByPermSubstitution.uniq (actsByPermSubstitution_substitution hM n u ξ 1 rfl hξ (by simp))
    (cg (ActsByPermSubstitution.comp (h_e hM n u (diagonalPart_mem_diagonalGroup hξ)) (d_e hM n u (w_pow hξ) (by simp)))
      (RingHom.ext fun _ => rfl) (fun k => by
        simp only [Equiv.Perm.one_apply, RingHom.id_apply, hH, Pi.mul_apply, mul_assoc]
        rw [up_inv (w_ne hξ), mul_one]) (by simp))

theorem E_of {W : Type} [AddCommGroup W] [Module (Ql l) W] {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {v : W}
    (h : ∀ ξ ∈ DiagonalRootsProdOne M, D ξ v = (diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ)⁻¹ • v) :
    CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D v = v := by
  have h0 : ((Nat.card (DiagonalRootsProdOne M) : ℕ) : Ql l) ≠ 0 := by
    rw [EigenProjectorAlgebra.H_card]
    exact Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.succ_ne_zero _))
  rw [EigenProjectorAlgebra.eigenProjector_eq_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  have : ∀ ξ ∈ EigenProjectorAlgebra.DiagonalGroupFinset M, (diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ • D ξ) v = v := fun ξ hξ => by
    rw [LinearMap.smul_apply, h ξ (EigenProjectorAlgebra.mem_HF.1 hξ), smul_smul,
      mul_inv_cancel₀ (EigenProjectorAlgebra.characterValue_ne_zero_of_mem l j _ (EigenProjectorAlgebra.mem_HF.1 hξ)), one_smul]
  rw [Finset.sum_congr rfl this, Finset.sum_const, EigenProjectorAlgebra.HF_card, ← Nat.cast_smul_eq_nsmul (Ql l), smul_smul,
    inv_mul_cancel₀ h0, one_smul]

variable {c : Qb} {r : ℕ}

theorem mem_eigenspace_iff_substitution₂ (b : ZMod (M + 1)) (v : V l (geometricDworkFibreAllRanks hM n u c 0) r) :
    v ∈ DiagonalEigenspace₂ l j (iq hM n u c 0) (ab M n u b) r ↔ ∀ ξ : Fin (M + 1) → Qb, (∀ k, ξ k ^ (M + 1) = 1) →
      pb l (sm (iq hM n u c 0) ξ 1) r v = (∏ k, j (ξ k) ^ (ab M n u b k).val)⁻¹ • v := Iff.rfl

theorem mem_eigenspace_iff_projector_and_scaling₂ (hs : Sys l n u (Lat l (geometricDworkFibreAllRanks hM n u c 0) r) (FibreDiagonalOperator hM n u c 0 r) (FibrePermutationOperator hM n u c 0 r)) (b : ZMod (M + 1))
    (v : V l (geometricDworkFibreAllRanks hM n u c 0) r) :
    v ∈ DiagonalEigenspace₂ l j (iq hM n u c 0) (ab M n u b) r ↔ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator hM n u c 0 r) v = v ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u c 0).d z) r v = (j z ^ b.val)⁻¹ • v := by
  rw [mem_eigenspace_iff_substitution₂]
  constructor
  · intro hv
    refine ⟨E_of j fun ξ hξ => ?_, fun z hz => ?_⟩
    · have := hv ξ hξ.1
      rw [prod_ab j hξ.1 b, hξ.2, map_one, one_pow, mul_one] at this
      exact this
    · have := hv (up z) (up_pow hz)
      rw [prod_ab j (up_pow hz) b, characterValue_up_eq_one, prod_up, one_mul] at this
      exact this
  · rintro ⟨e, hz⟩ ξ hξ
    rw [prod_ab j hξ b]
    have hm := diagonalPart_mem_diagonalGroup hξ
    obtain ⟨-, -, e3, -⟩ := eigenProjectorBasicFacts_holds₂ l j hs
    have hd : pb l ((fA hM n u c 0).h (hH ξ)) r v = (diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) (hH ξ))⁻¹ • v := by
      have := LinearMap.congr_fun (e3 _ hm) v
      rw [LinearMap.comp_apply, e, LinearMap.smul_apply, e] at this
      exact this
    have hc : diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) (hH ξ) = diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ := by
      rw [EigenProjectorAlgebra.characterValue_mul₃, characterValue_up_eq_one, mul_one]
    rw [substitution_eq_diagonal_comp_scaling₂ hM hξ, (pullback_lattice_statement_allRanks l).2.1, LinearMap.comp_apply, hz _ (w_pow hξ), map_smul, hd, hc, smul_smul, mul_inv, mul_comm]

theorem ht1 : (0 : Qb) ^ (M + 1) ≠ 1 := by
  rw [zero_pow (Nat.succ_ne_zero _)]
  exact zero_ne_one

theorem hyp1 : Hyp M (fermatDiagonalForm M (M + 1) (fun _ => (1 : Qb))) (iq hM n u 1 0) := by
  have e : dwF M (1 : Qb) 0 = fermatDiagonalForm M (M + 1) (fun _ => (1 : Qb)) := by
    simp [dwF, fermatDiagonalForm]
  rw [← e]
  exact iqH hM n u 1 0

theorem fermatFibre_eigenspace_rank_vanishing_allRanks (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks₂ l j) (b : ZMod (M + 1)) :
    ((∀ k, ab M n u b k ≠ 0) → Module.finrank (Ql l) (DiagonalEigenspace₂ l j (iq hM n u 1 0) (ab M n u b) (M - 1)) = 1) ∧
    ((∃ k, ab M n u b k = 0) → DiagonalEigenspace₂ l j (iq hM n u 1 0) (ab M n u b) (M - 1) = ⊥) ∧
    ∀ r, r ≠ M - 1 → DiagonalEigenspace₂ l j (iq hM n u 1 0) (ab M n u b) r = ⊥ :=
  hF (M + 1) M (Nat.succ_pos _) hl hM (iq hM n u 1 0) (hyp1 hM) (ab M n u b) (sum_ab hP b) (ab_ne hP b)

theorem finrank_symmetrisedEigenspace_fermat (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks₂ l j) :
    Module.finrank (Ql l) (SymmetrisedEigenspace₂ l j n u (FibreDiagonalOperator (l := l) hM n u 1 0 (M - 1)) (FibrePermutationOperator (l := l) hM n u 1 0 (M - 1))) = n ∧
    ∀ m < n, ∃ v ∈ SymmetrisedEigenspace₂ l j n u (FibreDiagonalOperator (l := l) hM n u 1 0 (M - 1)) (FibrePermutationOperator (l := l) hM n u 1 0 (M - 1)), v ≠ 0 ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → pb l ((fA hM n u 1 0).d z) (M - 1) v =
        (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v := by
  have hs := sys (l := l) (c := 1) (τ := 0) hM h hP hl one_ne_zero ht1 (M - 1)
  obtain ⟨z1, z2, z3, -⟩ := zq l hM n u 1 hP (M - 1)
  exact core j hs z1 z2 z3 (Lz := fun b => DiagonalEigenspace₂ l j (iq hM n u 1 0) (ab M n u b) (M - 1))
    (fun b v e hz => (mem_eigenspace_iff_projector_and_scaling₂ hM j hs b v).2 ⟨e, hz⟩) (fun b v hv => (mem_eigenspace_iff_projector_and_scaling₂ hM j hs b v).1 hv)
    (fun b hb => (fermatFibre_eigenspace_rank_vanishing_allRanks hM j hP hl hF b).1 (ab_all hP hb)) (fun b hb => (fermatFibre_eigenspace_rank_vanishing_allRanks hM j hP hl hF b).2.1 (ab_ex hb))

theorem vanish1 (h : Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks₂ l j) (hr : r ≠ M - 1) :
    CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) (FibreDiagonalOperator (l := l) hM n u 1 0 r) = 0 := by
  have hs := sys (l := l) (c := 1) (τ := 0) hM h hP hl one_ne_zero ht1 r
  obtain ⟨z1, z2, z3, -⟩ := zq l hM n u 1 hP r
  exact vanish j hs z1 z2 z3 (Lz := fun b => DiagonalEigenspace₂ l j (iq hM n u 1 0) (ab M n u b) r)
    (fun b v e hz => (mem_eigenspace_iff_projector_and_scaling₂ hM j hs b v).2 ⟨e, hz⟩) fun b => (fermatFibre_eigenspace_rank_vanishing_allRanks hM j hP hl hF b).2.2 r hr

def pbE (h : Hy) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) : V l Y r ≃ₗ[Ql l] V l X r :=
  LinearEquiv.ofLinearMap (pb l e r) (pb l (inv e) r)
    (by rw [← (h.pl l).2.1, IsIso.hom_inv_id, (h.pl l).1])
    (by rw [← (h.pl l).2.1, IsIso.inv_hom_id, (h.pl l).1])

theorem pullbackEquiv_apply_eq (h : Hy) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) (v : V l Y r) :
    pbE (l := l) h e r v = pb l e r v := rfl

theorem pullbackEquiv_lattice (h : Hy) {X Y : Scheme.{0}} (e : X ⟶ Y) [IsIso e] (r : ℕ) (v : V l Y r) :
    pbE (l := l) h e r v ∈ Lat l X r ↔ v ∈ Lat l Y r := by
  refine ⟨fun hv => ?_, fun hv => (h.pl l).2.2 e r v hv⟩
  have := (h.pl l).2.2 (inv e) r _ hv
  rwa [pullbackEquiv_apply_eq, ← LinearMap.comp_apply, ← (h.pl l).2.1, IsIso.inv_hom_id, (h.pl l).1, LinearMap.id_apply] at this

theorem pullback_comm_square (h : Hy) {X Y Y' Z : Scheme.{0}} {a : X ⟶ Y} {b : Y ⟶ Z} {c : X ⟶ Y'} {d : Y' ⟶ Z} (e : a ≫ b = c ≫ d)
    (r : ℕ) (v : V l Z r) : pb l a r (pb l b r v) = pb l c r (pb l d r v) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← (h.pl l).2.1, ← (h.pl l).2.1, e]

theorem exists_fermat_fibre_iso_equivariant {γ : Qb} (hγ : γ ^ (M + 1) = c) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hc : c ≠ 0) :
    ∃ e : geometricDworkFibreAllRanks hM n u c 0 ⟶ geometricDworkFibreAllRanks hM n u 1 0, IsIso e ∧
      (∀ ξ ∈ DiagonalRootsProdOne M, e ≫ (fA hM n u 1 0).h ξ = (fA hM n u c 0).h ξ ≫ e) ∧
      (∀ b, IsUnit b → e ≫ (fA hM n u 1 0).p b = (fA hM n u c 0).p b ≫ e) ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → e ≫ (fA hM n u 1 0).d z = (fA hM n u c 0).d z ≫ e := by
  have hγ0 : γ ≠ 0 := fun e => hc (by rw [← hγ, e, zero_pow (Nat.succ_ne_zero _)])
  have e1 : (1 : Qb) = c * γ⁻¹ ^ (M + 1) := by rw [inv_pow, hγ, mul_inv_cancel₀ hc]
  have e2 : (0 : Qb) = 0 * γ⁻¹ := (zero_mul _).symm
  have key : ∀ c' τ' : Qb, c' = c * γ⁻¹ ^ (M + 1) → τ' = 0 * γ⁻¹ → ∃ e : geometricDworkFibreAllRanks hM n u c 0 ⟶ geometricDworkFibreAllRanks hM n u c' τ', IsIso e ∧
      (∀ ξ ∈ DiagonalRootsProdOne M, e ≫ (fA hM n u c' τ').h ξ = (fA hM n u c 0).h ξ ≫ e) ∧
      (∀ b, IsUnit b → e ≫ (fA hM n u c' τ').p b = (fA hM n u c 0).p b ≫ e) ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → e ≫ (fA hM n u c' τ').d z = (fA hM n u c 0).d z ≫ e := by
    rintro _ _ rfl rfl
    obtain ⟨e, a, b, p, -, d, -⟩ := dworkFibreScalingIso_holds₂ hM n u c 0 γ⁻¹ hP hc (inv_ne_zero hγ0)
    exact ⟨e, a, b, p, d rfl⟩
  exact key 1 0 e1 e2

end FermatEigenspaceRank
open SymmetrisedCharLattice FermatEigenspaceRank

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {hM : 1 ≤ M} {j : Qb →+* Ql l}

theorem fermat_fibre_rank_vanishing (h : SymmetrisedCharLattice.Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks₂ l j) : T.FermatFibreRankVanishing l hM n u j :=
  ⟨(finrank_symmetrisedEigenspace_fermat hM j h hP hl hF).1, fun _ hr => vanish1 hM j h hP hl hF hr⟩

theorem eig (h : SymmetrisedCharLattice.Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (hF : T.FermatEigenspaceRanks₂ l j) (hD : T.DworkFibreRankHyp l hM n u j)
    (h8 : T.SymmetrisedLatticeEigenbasis) : T.FibreScalingEigenbasis l hM n u j := by
  intro c hc
  have ht : (0 : Qb) ^ (M + 1) ≠ c := by
    rw [zero_pow (Nat.succ_ne_zero _)]
    exact hc.symm
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.succ_pos M)
  obtain ⟨e, hi, eh, ep, ed⟩ := exists_fermat_fibre_iso_equivariant hM hγ hP hc
  obtain ⟨z1, z2, z3, -⟩ := zq l hM n u c hP (M - 1)
  have hs := sys (l := l) (c := c) (τ := 0) hM h hP hl hc ht (M - 1)
  have tr := (symmetrySystemTransport_holds₂ l (n := n) (u := u) (L := Lat l (geometricDworkFibreAllRanks hM n u 1 0) (M - 1)) (L' := Lat l (geometricDworkFibreAllRanks hM n u c 0) (M - 1))
    (D := FibreDiagonalOperator (l := l) hM n u 1 0 (M - 1)) (P := FibrePermutationOperator (l := l) hM n u 1 0 (M - 1))
    (D' := FibreDiagonalOperator (l := l) hM n u c 0 (M - 1)) (P' := FibrePermutationOperator (l := l) hM n u c 0 (M - 1)) j (pbE (l := l) h e (M - 1))
    (fun v => pullbackEquiv_lattice h e _ v)
    (fun ξ hξ v => pullback_comm_square h (eh ξ hξ).symm _ v)
    (fun b hb v => pullback_comm_square h (ep b (CohomologyLatticePullback.isUnit_of_memPowersMod_succ hP hb)).symm _ v)).1
  obtain ⟨b, hb⟩ := h8 l j (fun z => pb l ((fA hM n u c 0).d z) (M - 1)) hs z1 z2 z3
    (fun z _ v hv => (h.pl l).2.2 _ _ v hv) (hD c 0 hc ht).1 (fun m hm => by
      obtain ⟨v, hv, h0, hz⟩ := (finrank_symmetrisedEigenspace_fermat hM j h hP hl hF).2 m hm
      refine ⟨pbE (l := l) h e (M - 1) v, (tr v).2 hv, fun e0 => h0 ((pbE (l := l) h e (M - 1)).map_eq_zero_iff.1 e0),
        fun z hz1 => ?_⟩
      rw [pullbackEquiv_apply_eq, pullback_comm_square h (ed z hz1).symm, hz z hz1, map_smul])
  exact ⟨b, hb⟩

theorem dworkZeroFibreScalingDiagonal_of_eigen (h : SymmetrisedCharLattice.Hy) (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (hl : ¬ l ∣ M + 1) (_hD : T.DworkFibreRankHyp l hM n u j)
    (hE : T.FibreScalingEigenbasis l hM n u j) : T.DworkZeroFibreScalingDiagonal l hM n u j := by
  have hb := hE 1 one_ne_zero
  have hbE := hb.choose_spec
  have hfm : ∀ T, fm l hM n u j 1 0 T = mxB l hb.choose T := fun T => by
    unfold fm mat mxO bs
    rw [dif_pos hb]
    rfl
  set b := hb.choose
  have hs := sys (l := l) (c := 1) (τ := 0) hM h hP hl one_ne_zero ht1 (M - 1)
  obtain ⟨z1, z2, z3, -⟩ := zq l hM n u 1 hP (M - 1)
  refine ⟨-1, isUnit_one.neg, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have hz' : z⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
  have hV : SymmetrisedCharLattice.V0 l hM n u j 1 z = mxB l b (pb l ((fA hM n u 1 0).d z⁻¹) (M - 1)) := by
    rw [SymmetrisedCharLattice.V0, hfm, FibreGaloisScaling.gm_one hM n u, (h.pl l).1, LinearMap.comp_id]
  have e1 : pb l ((fA hM n u 1 0).d z⁻¹) (M - 1) ∘ₗ pb l ((fA hM n u 1 0).d z) (M - 1) = LinearMap.id := by
    rw [← z3 _ _ hz' hz, inv_mul_cancel₀ hz0, z2]
  have e2 : pb l ((fA hM n u 1 0).d z) (M - 1) ∘ₗ pb l ((fA hM n u 1 0).d z⁻¹) (M - 1) = LinearMap.id := by
    rw [← z3 _ _ hz hz', mul_inv_cancel₀ hz0, z2]
  have st := (h.l3 l j 1 1 _ _ hs ⟨0, hP.np.pos, by simp⟩ (one_mul 1) (z1 _ hz') (z1 z hz) e1 e2
    (fun v hv => (h.pl l).2.2 _ _ v hv) (fun v hv => (h.pl l).2.2 _ _ v hv)).1
  have li := ((symmetrisedLatticeFree_holds₂ l j hs).2 b).1
  have hjz : j z ^ (M + 1) = 1 := by rw [← map_pow, hz, map_one]
  ext k i
  show algebraMap (Ol l) (Ql l) ((SymmetrisedCharLattice.V0 l hM n u j 1 z).val k i) = _
  rw [hV]
  have f1 := ((h.l4 l b b).2.2.1 _ st i).symm.trans (hbE _ hz' i)
  set y := j z⁻¹ ^ (((u : ZMod (M + 1)) ^ i.val).val) with hy
  have hy2 : y = j z ^ ((-1 : ZMod (M + 1)) * (u : ZMod (M + 1)) ^ i.val).val := by
    rw [hy, map_inv₀, inv_pow, neg_one_mul]
    exact inv_eq_of_mul_eq_one_left (pow_val_neg_mul_pow_val₂ hjz _)
  have f2 := Fintype.linearIndependent_iff.1 li
    (fun k => (((mxB l b (pb l ((fA hM n u 1 0).d z⁻¹) (M - 1))).val k i : Ol l) : Ql l) - if k = i then y else 0)
    (by
      simp [sub_smul, Finset.sum_sub_distrib, ite_smul]
      exact sub_eq_zero.2 f1) k
  rw [Matrix.diagonal_apply]
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, ← hy2]
    simpa using sub_eq_zero.1 f2
  · rw [if_neg hki]
    simpa [hki] using f2
end DworkFamily.DworkGeometryAllRanks
end
end
