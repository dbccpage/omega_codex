import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.FourierCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.HilbertModularForms.GaussianPoissonSummation
import Gln.Functoriality.SmallRank.LFunctions.Hecke.GaussianTheta
import Gln.Functoriality.SmallRank.RealGroups.KFiniteVectors.HarishChandraModule
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Determinant
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Eigenfunctional
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.StrongApproximation
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
section
open NumberField Matrix Complex Set
open scoped Classical Real
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.GaussianPoissonSummation
open SolubleTowers.H
open AutomorphicRepresentationsGL (RP reE)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {J : Type} [Fintype J] {S : Matrix J J ℤ} {P : Matrix J J ℝ}
abbrev TT (F : Type) [Field F] [NumberField F] (J : Type) : Type := (_ : J) × RP F
def emb (P : Matrix J J ℝ) : (J → F) →+ (TT F J → ℝ) where
  toFun x t := (P *ᵥ fun l => reE t.2 (x l)) t.1
  map_zero' := by ext t; simp [mulVec, dotProduct]
  map_add' x y := by ext t; simp [mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
def IsGramSquareRoot (S : Matrix J J ℤ) (P : Matrix J J ℝ) : Prop := IsPosDefIntMatrix S ∧ Pᵀ * P = (2 : ℝ) • S.map (Int.cast : ℤ → ℝ)
lemma exists_gramSquareRoot (h : IsPosDefIntMatrix S) : ∃ P, IsGramSquareRoot S P := (posDef_exists_transpose_mul_self (PosDef.smul h two_pos)).imp fun _ e => ⟨h, e⟩
lemma symm (h : IsPosDefIntMatrix S) : Sᵀ = S := by
  ext i j; have := h.isHermitian.apply i j; simpa using this
lemma bilinearForm_eq_two_mul_dotProduct (h : IsPosDefIntMatrix S) (x y : J → F) : BB S x y = 2 * (x ⬝ᵥ S.map (Int.cast : ℤ → F) *ᵥ y) := by
  have : y ⬝ᵥ S.map (Int.cast : ℤ → F) *ᵥ x = x ⬝ᵥ S.map (Int.cast : ℤ → F) *ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ← transpose_map, symm h, dotProduct_comm]
  simp only [BB, GramQuadraticForm, mulVec_add, add_dotProduct, dotProduct_add, this]; ring
lemma re_dot (w : RP F) (x y : J → F) : reE w (x ⬝ᵥ S.map (Int.cast : ℤ → F) *ᵥ y) =
    (fun l => reE w (x l)) ⬝ᵥ S.map (Int.cast : ℤ → ℝ) *ᵥ fun l => reE w (y l) := by
  simp [mulVec, dotProduct]
lemma emb_B (h : IsGramSquareRoot S P) (w : RP F) (x y : J → F) : ∑ j, emb P x ⟨j, w⟩ * emb P y ⟨j, w⟩ = reE w (BB S x y) := by
  change (P *ᵥ fun l => reE w (x l)) ⬝ᵥ (P *ᵥ fun l => reE w (y l)) = _
  rw [bilinearForm_eq_two_mul_dotProduct h.1, map_mul, re_dot, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h.2, smul_mulVec, dotProduct_smul,
    map_ofNat, smul_eq_mul]
lemma emb_Q (h : IsGramSquareRoot S P) (w : RP F) (x : J → F) : ∑ j, emb P x ⟨j, w⟩ ^ 2 = 2 * reE w (GramQuadraticForm S x) := by
  simp only [sq, emb_B h, bilinearForm_eq_two_mul_dotProduct h.1, map_mul, map_ofNat, GramQuadraticForm]
lemma sum_sigma_eq_sum_places {M : Type} [AddCommMonoid M] (f : TT F J → M) : ∑ t, f t = ∑ w, ∑ j, f ⟨j, w⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_comm]
lemma traceExp_quadraticForm_eq_gaussian (h : IsGramSquareRoot S P) (x : J → F) (z : Pt F) : ee (GramQuadraticForm S x) z = G (fun t => z t.2) (emb P x) := by
  rw [ee, G, sum_sigma_eq_sum_places, Finset.mul_sum, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun w _ => ?_
  have := congrArg ofReal (emb_Q h w x)
  push_cast at this
  simp only [← Finset.mul_sum, this]; ring
lemma dot_eq (h : IsGramSquareRoot S P) (x y : J → F) : emb P x ⬝ᵥ emb P y = ∑ w, reE w (BB S x y) := by
  rw [dotProduct, sum_sigma_eq_sum_places]; simp only [emb_B h]
lemma e1_eq (a : F) : e1 a = E (∑ w, reE w a) := by simp [e1, ee, E]
lemma tr_eq (a : F) : ((Algebra.trace ℚ F a : ℚ) : ℝ) = ∑ w, reE w a := by
  have : IsEmpty {w : InfinitePlace F // w.IsComplex} :=
    ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)⟩
  rw [← ClassFieldsTheory.Th.tr_emb, ClassFieldsTheory.Th.tr, Finset.sum_eq_zero (s := _) (fun (w : {w : InfinitePlace F // w.IsComplex}) _ => isEmptyElim w), add_zero]
  convert rfl
  rfl
lemma Q_pos (h : IsPosDefIntMatrix S) {x : J → F} (hx : x ≠ 0) : Pos (GramQuadraticForm S x) := fun w => by
  rw [GramQuadraticForm, re_dot]
  refine h.dotProduct_mulVec_pos (x := fun l => reE w (x l)) fun e => hx (funext fun l => ?_)
  simpa using congrFun e l
lemma card_realPlaces_eq_finrank : Fintype.card (RP F) = Module.finrank ℚ F := by
  rw [IsTotallyReal.finrank, InfinitePlace.nrRealPlaces]; convert rfl
def lc (b : Module.Basis (TT F J) ℚ (J → F)) (k : TT F J → ℤ) : J → F := ∑ i, k i • b i
def mt (P : Matrix J J ℝ) (b : Module.Basis (TT F J) ℚ (J → F)) : Matrix (TT F J) (TT F J) ℝ := of fun i => emb P (b i)
lemma emb_lc (b : Module.Basis (TT F J) ℚ (J → F)) (k) : emb P (lc b k) = (fun i => (k i : ℝ)) ᵥ* mt P b := by
  rw [vecMul_eq_sum, lc, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, Int.cast_smul_eq_zsmul]; rfl
lemma lc_eq (b : Module.Basis (TT F J) ℚ (J → F)) (k) : lc b k = b.equivFun.symm fun i => (k i : ℚ) := by
  simp only [lc, Module.Basis.equivFun_symm_apply, Int.cast_smul_eq_zsmul]
lemma lc_inj (b : Module.Basis (TT F J) ℚ (J → F)) : Function.Injective (lc b) := fun k l e => funext fun i => by
  rw [lc_eq, lc_eq] at e; exact_mod_cast congrFun ((LinearEquiv.injective _) e) i
lemma lc_cl (b : Module.Basis (TT F J) ℚ (J → F)) : AddSubgroup.closure (range (lc b)) = .closure (range b) := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) (AddSubgroup.closure_mono ?_)
  · rintro _ ⟨k, rfl⟩
    exact sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (mem_range_self i)) _
  · rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, by simp [lc, Pi.single_apply]⟩
lemma exists_basis_integral_lattice : ∃ b : Module.Basis (TT F J) ℚ (J → F), ∀ x, (∀ j, IsIntegral ℤ (x j)) ↔ x ∈ range (lc b) := by
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ RP F := Fintype.equivOfCardEq (by
    rw [card_realPlaces_eq_finrank, ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank])
  let b := Pi.basis fun _ : J => (integralBasis F).reindex e
  refine ⟨b, fun x => ⟨fun h => ⟨fun t => (RingOfIntegers.basis F).repr ⟨x t.1, h _⟩ (e.symm t.2), ?_⟩, ?_⟩⟩
  · rw [lc_eq, LinearEquiv.symm_apply_eq]
    ext t
    have := integralBasis_repr_apply F ⟨x t.1, h _⟩ (e.symm t.2)
    simp only [Module.Basis.equivFun_apply, b, Pi.basis_repr, Module.Basis.repr_reindex_apply]
    exact this.symm
  · rintro ⟨k, rfl⟩ j
    rw [lc, Finset.sum_apply]
    refine IsIntegral.sum _ fun i _ => IsIntegral.smul (x := b i j) (k i) ?_
    simp only [b, Pi.basis_apply, Pi.single_apply, Module.Basis.reindex_apply, integralBasis_apply]
    split_ifs
    · exact RingOfIntegers.isIntegral_coe _
    · exact isIntegral_zero
lemma exists_dual_basis_gram (h : IsGramSquareRoot S P) (b : Module.Basis (TT F J) ℚ (J → F)) : ∃ d : Module.Basis (TT F J) ℚ (J → F),
    ∀ y i, ((d.repr y i : ℚ) : ℝ) = emb P y ⬝ᵥ emb P (b i) := by
  let B : LinearMap.BilinForm ℚ (J → F) := LinearMap.mk₂ ℚ (fun x y => Algebra.trace ℚ F (BB S x y))
    (fun _ _ _ => by simp [bilinearForm_eq_two_mul_dotProduct h.1, mul_add]) (fun _ _ _ => by simp [bilinearForm_eq_two_mul_dotProduct h.1])
    (fun _ _ _ => by simp [bilinearForm_eq_two_mul_dotProduct h.1, mul_add, mulVec_add]) (fun _ _ _ => by simp [bilinearForm_eq_two_mul_dotProduct h.1, mulVec_smul])
  have hB (x y) : ((B x y : ℚ) : ℝ) = ∑ w, reE w (BB S x y) := tr_eq _
  have n (x) (hx : B x x = 0) : x = 0 := by
    by_contra x0
    have : Nonempty (RP F) := ⟨⟨Classical.arbitrary _, IsTotallyReal.isReal _⟩⟩
    have : 0 < ∑ w, reE w (BB S x x) := Finset.sum_pos (fun w _ => by
      rw [bilinearForm_eq_two_mul_dotProduct h.1, map_mul, map_ofNat]; exact mul_pos two_pos (Q_pos h.1 x0 w)) Finset.univ_nonempty
    rw [← hB, hx] at this; simp at this
  have nd : B.Nondegenerate := ⟨fun x hx => n x (hx x), fun x hx => n x (hx x)⟩
  refine ⟨B.dualBasis nd b, fun y i => ?_⟩
  rw [LinearMap.BilinForm.dualBasis_repr_apply, hB, dot_eq h]
def IsDualLatticeBasis (P : Matrix J J ℝ) (b d : Module.Basis (TT F J) ℚ (J → F)) : Prop :=
  (∀ x, (∀ j, IsIntegral ℤ (x j)) ↔ x ∈ range (lc b)) ∧ ∀ y i, ((d.repr y i : ℚ) : ℝ) = emb P y ⬝ᵥ emb P (b i)
variable {b d : Module.Basis (TT F J) ℚ (J → F)}
lemma IsDualLatticeBasis.inv (h : IsDualLatticeBasis P b d) : mt P b * (mt P d)ᵀ = 1 := by
  ext i j
  have := h.2 (d j) i
  rw [dotProduct_comm, d.repr_self, Finsupp.single_apply] at this
  rw [one_apply, mul_apply]
  refine Eq.trans this.symm ?_
  simp only [@eq_comm _ j i]; split_ifs <;> simp
lemma E_one {r : ℝ} : E r = 1 ↔ ∃ n : ℤ, r = n := by
  rw [E, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ?_
  rw [mul_comm _ (r : ℂ), mul_left_inj' two_pi_I_ne_zero]; norm_cast
lemma IsDualLatticeBasis.dual (h : IsDualLatticeBasis P b d) (hr : IsGramSquareRoot S P) (y : J → F) :
    (∀ u : J → 𝓞 F, e1 (BB S (fun j => (u j : F)) y) = 1) ↔ y ∈ range (lc d) := by
  simp only [e1_eq, ← dot_eq hr, E_one]
  constructor
  · intro H
    have bi (i) : ∀ j, IsIntegral ℤ (b i j) := (h.1 _).2 ⟨Pi.single i 1, by simp [lc, Pi.single_apply]⟩
    choose k hk using fun i => H fun j => ⟨b i j, bi i j⟩
    refine ⟨k, ?_⟩
    rw [lc_eq, LinearEquiv.symm_apply_eq]
    ext i
    have := (h.2 y i).trans ((dotProduct_comm _ _).trans (hk i))
    exact_mod_cast this.symm
  · rintro ⟨k, rfl⟩ u
    obtain ⟨m, hm⟩ := (h.1 fun j => (u j : F)).1 fun j => RingOfIntegers.isIntegral_coe _
    rw [← hm, emb_lc, emb_lc, ← mulVec_transpose (mt P d), dotProduct_mulVec, vecMul_vecMul, h.inv, vecMul_one]
    exact ⟨∑ i, m i * k i, by simp [dotProduct]⟩
lemma B_int (h : IsPosDefIntMatrix S) {x y : J → F} (hx : ∀ j, IsIntegral ℤ (x j)) (hy : ∀ j, IsIntegral ℤ (y j)) : e1 (BB S x y) = 1 := by
  have : IsIntegral ℤ (BB S x y) := by
    rw [bilinearForm_eq_two_mul_dotProduct h, two_mul]
    exact (fun {t : F} (h : IsIntegral ℤ t) => h.add h) (.sum _ fun i _ => (hx i).mul (.sum _ fun j _ =>
      (isIntegral_algebraMap (x := S i j)).mul (hy j)))
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) this)
  rw [e1_eq, ← tr_eq, E_one, ← hn]; exact ⟨n, by simp⟩
lemma IsDualLatticeBasis.idx (h : IsDualLatticeBasis P b d) (hr : IsGramSquareRoot S P) : ((IntegralVectorLattice F J).relIndex (DualIntegralVectorLattice F S) : ℝ) = (mt P b).det ^ 2 := by
  have e1 : IntegralVectorLattice F J = .closure (range b) := by rw [← lc_cl, IntegralVectorLattice]; congr 1; ext x; exact h.1 x
  have e2 : DualIntegralVectorLattice F S = .closure (range d) := by rw [← lc_cl, DualIntegralVectorLattice]; congr 1; ext x; exact h.dual hr x
  have := AddSubgroup.relIndex_eq_abs_det (IntegralVectorLattice F J) (DualIntegralVectorLattice F S)
    (AddSubgroup.closure_mono fun x hx u => B_int hr.1 (fun j => RingOfIntegers.isIntegral_coe _) hx) b d e1 e2
  have := congrArg (Rat.castHom ℝ) this
  rw [map_natCast] at this
  rw [this, Rat.coe_castHom, Rat.cast_abs, Module.Basis.det_apply, ← Rat.coe_castHom, RingHom.map_det]
  have e : (Rat.castHom ℝ).mapMatrix (d.toMatrix b) = mt P b * (mt P b)ᵀ := by
    ext i j; exact (h.2 (b j) i).trans (dotProduct_comm _ _)
  rw [e, det_mul, det_transpose, abs_mul_self, sq]
lemma den (d : Module.Basis (TT F J) ℚ (J → F)) : ∃ D : ℕ, 0 < D ∧ ∀ k j, IsIntegral ℤ ((D : F) * lc d k j) := by
  obtain ⟨n, n0, hn⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image fun p : TT F J × J => d p.1 p.2)
  refine ⟨n.natAbs, Int.natAbs_pos.2 n0, fun k j => ?_⟩
  have : ((n.natAbs : ℕ) : F) = n.sign * n := by rw [← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
  rw [this, mul_assoc, lc, Finset.sum_apply, Finset.mul_sum]
  refine (isIntegral_algebraMap (x := n.sign)).mul (.sum _ fun i _ => ?_)
  rw [Pi.smul_apply, mul_smul_comm, ← zsmul_eq_mul]
  exact (hn _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))).smul _
lemma emb_nat (N : ℕ) (x : J → F) : emb P (fun j => (N : F) * x j) = (N : ℝ) • emb P x := by
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul]; congr 1; ext j; simp
end SolubleTowers.GaussianPoissonSummation
end
end
section
open NumberField Matrix Complex Set
open scoped Classical Real
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.GaussianPoissonSummation
open SolubleTowers.H
open AutomorphicRepresentationsGL (RP reE)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {J : Type} [Fintype J] {S : Matrix J J ℤ} {P : Matrix J J ℝ}
variable {b d : Module.Basis (TT F J) ℚ (J → F)} {N : ℕ} {φ : (J → F) → ℂ}
def rp (N : ℕ) (q : J → ClassFieldsTheory.Th.IntegersModSquare₂ F N) : J → F := fun j => ((q j).out : F) / N
lemma red (h : HasSchwartzLevel N φ) {x : J → F} (hx : φ x ≠ 0) : ∃ (q : _) (u : J → 𝓞 F), x = rp N q + fun j => (N : F) * u j := by
  have N1 : (N : F) ≠ 0 := by exact_mod_cast h.1.ne'
  choose c hc using fun j => ClassFieldsTheory.Th.red (K := F) h.1 ⟨_, h.2.1 x hx j⟩
  refine ⟨fun j => Ideal.Quotient.mk _ ⟨_, h.2.1 x hx j⟩, fun j => -c j, funext fun j => ?_⟩
  simp only [rp, Pi.add_apply, hc]
  change _ = N * x j / N + _ + _
  push_cast; field_simp; ring
lemma bdd (h : HasSchwartzLevel N φ) : ∃ B, 0 ≤ B ∧ ∀ x, ‖φ x‖ ≤ B := by
  have := ClassFieldsTheory.Th.finite_integersModSquare₂ (K := F) h.1
  obtain ⟨M, hM⟩ := (finite_range fun q => ‖φ (rp N q)‖).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : φ x = 0
  · simp [hx]
  obtain ⟨q, u, rfl⟩ := red h hx
  rw [h.2.2]; exact le_max_of_le_left (hM ⟨q, rfl⟩)
def dv (N : ℕ) (b : Module.Basis (TT F J) ℚ (J → F)) (k : TT F J → ℤ) : J → F := fun j => lc b k j / N
lemma mul_mem_lattice_iff_mem_dividedLattice (N0 : 0 < N) (x : J → F) : (fun j => (N : F) * x j) ∈ range (lc b) ↔ x ∈ range (dv N b) := by
  have N1 : (N : F) ≠ 0 := by exact_mod_cast N0.ne'
  refine exists_congr fun k => ?_
  simp only [funext_iff, dv, div_eq_iff N1, mul_comm (N : F)]
lemma dividedLattice_injective (N0 : 0 < N) : Function.Injective (dv N b) := fun k l e => lc_inj b (funext fun j =>
  (div_left_inj' (by exact_mod_cast N0.ne')).1 (congrFun e j))
lemma embedding_dividedLattice (N0 : 0 < N) (k) : emb P (dv N b k) = (fun i => (k i : ℝ)) ᵥ* ((N : ℝ)⁻¹ • mt P b) := by
  have N1 : (N : F) ≠ 0 := by exact_mod_cast N0.ne'
  have N2 : (N : ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  have : lc b k = fun j => (N : F) * dv N b k j := by ext j; simp only [dv]; field_simp
  rw [vecMul_smul, ← emb_lc, this, emb_nat, inv_smul_smul₀ N2]
lemma IsDualLatticeBasis.invN (h : IsDualLatticeBasis P b d) {c : ℝ} (c0 : c ≠ 0) : (c • mt P b) * (c⁻¹ • mt P d)ᵀ = 1 := by
  rw [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ c0, h.inv]
lemma IsDualLatticeBasis.sum (h : IsDualLatticeBasis P b d) (hr : IsGramSquareRoot S P) (hφ : HasSchwartzLevel N φ) {z : Pt F} (hz : Up z) : Summable fun x => φ x * ee (GramQuadraticForm S x) z := by
  obtain ⟨B, -, hB⟩ := bdd hφ
  have N2 : (N : ℝ) ≠ 0 := by exact_mod_cast hφ.1.ne'
  obtain ⟨u, u1, u2⟩ := G_sum (h.invN (inv_ne_zero N2)) (τ := fun t => z t.2) (fun t => hz t.2) 0
  refine ((dividedLattice_injective (b := b) hφ.1).summable_iff fun x hx => ?_).1 (.of_norm_bounded (u1.mul_left B) fun k => ?_)
  · by_contra e
    exact hx ((mul_mem_lattice_iff_mem_dividedLattice hφ.1 x).1 ((h.1 _).1 (hφ.2.1 x (left_ne_zero_of_mul e))))
  · have := u2 0 (by simp) k
    rw [zero_add] at this
    rw [Function.comp_apply, norm_mul, traceExp_quadraticForm_eq_gaussian hr, embedding_dividedLattice hφ.1]
    exact mul_le_mul (hB _) this (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
lemma IsDualLatticeBasis.cnt (h : IsDualLatticeBasis P b d) (hr : IsGramSquareRoot S P) (hφ : HasSchwartzLevel N φ) : ∃ C : ℝ, ∀ ξ, ∃ s : Finset (J → F),
    (s.card : ℝ) ≤ C * (1 + ∑ w, |reE w ξ|) ^ Fintype.card (TT F J) ∧
      Function.support (indicator {x | GramQuadraticForm S x = ξ} φ) ⊆ s := by
  have N2 : (N : ℝ) ≠ 0 := by exact_mod_cast hφ.1.ne'
  obtain ⟨A, A0, hA⟩ := exists_sum_abs_le_mul_norm_vecMul (h.invN (inv_ne_zero N2))
  refine ⟨(2 * A + 3) ^ Fintype.card (TT F J), fun ξ => ?_⟩
  have r0 : 0 ≤ ∑ w, |reE w ξ| := by positivity
  set ρ := 1 + ∑ w, |reE w ξ| with hρ
  have r1 : 1 ≤ ρ := by linarith
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-(⌈A * ρ⌉₊ : ℤ)) ⌈A * ρ⌉₊).image (dv N b), ?_, fun x hx => ?_⟩
  · refine (Nat.cast_le.2 Finset.card_image_le).trans ?_
    have e : (Finset.Icc (-(⌈A * ρ⌉₊ : ℤ)) ⌈A * ρ⌉₊).card = 2 * ⌈A * ρ⌉₊ + 1 := by rw [Int.card_Icc]; omega
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, e, ← mul_pow]
    push_cast; gcongr
    have := Nat.ceil_lt_add_one (a := A * ρ) (by positivity)
    nlinarith
  · rw [support_indicator] at hx
    obtain ⟨k, rfl⟩ := (mul_mem_lattice_iff_mem_dividedLattice hφ.1 x).1 ((h.1 _).1 (hφ.2.1 x hx.2))
    refine Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun t => ?_))
    have n : ‖emb P (dv N b k)‖ ≤ ρ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => by
      have a1 := Finset.single_le_sum (f := fun j => emb P (dv N b k) ⟨j, s.2⟩ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ s.1)
      have a2 := Finset.single_le_sum (f := fun w => |reE w ξ|) (fun _ _ => by positivity) (Finset.mem_univ s.2)
      rw [emb_Q hr, show GramQuadraticForm S (dv N b k) = ξ from hx.1, ← sq_abs] at a1
      have := le_abs_self (reE s.2 ξ)
      rw [Real.norm_eq_abs]
      change |emb P (dv N b k) s| ^ 2 ≤ _ at a1
      nlinarith [sq_nonneg (|emb P (dv N b k) s| - 1)]
    have a3 := Finset.single_le_sum (f := fun t => |(k t : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ t)
    have a4 := hA fun i => (k i : ℝ)
    rw [← embedding_dividedLattice hφ.1] at a4
    have a5 : |(k t : ℝ)| ≤ (⌈A * ρ⌉₊ : ℕ) := (a3.trans (a4.trans (by gcongr))).trans (Nat.le_ceil _)
    rw [Finset.mem_Icc, ← abs_le]; exact_mod_cast a5
lemma IsDualLatticeBasis.one (h : IsDualLatticeBasis P b d) (hr : IsGramSquareRoot S P) (hφ : HasSchwartzLevel N φ) :
    HasPolynomialGrowthCoeffs (cf S φ) ∧ ∀ z, Up z → HasSum (fun x => φ x * ee (GramQuadraticForm S x) z) (ser (cf S φ) z) := by
  obtain ⟨C, hC⟩ := h.cnt hr hφ
  obtain ⟨B, B0, hB⟩ := bdd hφ
  have e (ξ) : cf S φ ξ = ∑ᶠ x, indicator {x | GramQuadraticForm S x = ξ} φ x := finsum_mem_def _ _
  refine ⟨⟨N ^ 2, Fintype.card (TT F J), C * B, pow_pos hφ.1 _, fun ξ => ⟨fun hξ => ?_, ?_⟩⟩, fun z hz => ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x, indicator {x | GramQuadraticForm S x = ξ} φ x ≠ 0 := by
      by_contra! H; exact hξ (by simp only [e, H, finsum_zero])
    replace hx := indicator_apply_ne_zero.1 hx
    obtain ⟨rfl, hx⟩ := hx
    constructor
    · by_cases x0 : x = 0
      · left; simp [x0, GramQuadraticForm]
      · exact .inr (Q_pos hr.1 x0)
    · have : ((N ^ 2 : ℕ) : F) * GramQuadraticForm S x = ∑ i, (N * x i) * ∑ j, (S i j : F) * (N * x j) := by
        simp only [GramQuadraticForm, dotProduct, mulVec, map_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [this]
      exact .sum _ fun i _ => (hφ.2.1 x hx i).mul (.sum _ fun j _ => (isIntegral_algebraMap (x := S i j)).mul (hφ.2.1 x hx j))
  · obtain ⟨s, s1, s2⟩ := hC ξ
    rw [e, finsum_eq_sum_of_support_subset _ s2, mul_right_comm]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun x _ => (norm_indicator_le_norm_self _ _).trans (hB x)).trans ?_)
    rw [nsmul_eq_mul]; gcongr
  · have H := (h.sum hr hφ hz).hasSum
    have := (H.tsum_fiberwise (GramQuadraticForm S)).tsum_eq
    convert H
    rw [← this, ser]
    refine tsum_congr fun ξ => ?_
    obtain ⟨s, -, s2⟩ := hC ξ
    rw [e, ← tsum_eq_finsum (L := .unconditional _) (s.finite_toSet.subset s2), ← tsum_mul_right,
      tsum_subtype _ fun x => φ x * ee (GramQuadraticForm S x) z]
    refine tsum_congr fun x => ?_
    by_cases hx : GramQuadraticForm S x = ξ <;> simp [indicator, hx]
lemma BB_natCast_mul_left_eq_right (h : IsPosDefIntMatrix S) (x y : J → F) : BB S (fun j => (N : F) * x j) y = BB S x fun j => (N : F) * y j := by
  change BB S ((N : F) • x) y = BB S x ((N : F) • y)
  simp only [bilinearForm_eq_two_mul_dotProduct h, smul_dotProduct, mulVec_smul, dotProduct_smul]
lemma IsDualLatticeBasis.supp (h : IsDualLatticeBasis P b d) (hr : IsGramSquareRoot S P) (N0 : 0 < N) (y : J → F) :
    (∀ u : J → 𝓞 F, e1 (BB S (fun j => (N : F) * u j) y) = 1) ↔ y ∈ range (dv N d) := by
  simp only [BB_natCast_mul_left_eq_right hr.1, ← mul_mem_lattice_iff_mem_dividedLattice N0, ← h.dual hr]
lemma e1_add (a c : F) : e1 (a + c) = e1 a * e1 c := by
  simp only [e1_eq, E, map_add, Finset.sum_add_distrib, ofReal_add, mul_add, Complex.exp_add]
lemma e1_neg {a : F} (h : e1 a = 1) : e1 (-a) = 1 := by
  have := e1_add a (-a)
  rw [h, one_mul, add_neg_cancel] at this
  rw [← this]; simp [e1_eq, E]
lemma BB_add_right_of_PD (h : IsPosDefIntMatrix S) (x y z : J → F) : BB S x (y + z) = BB S x y + BB S x z := by
  simp only [bilinearForm_eq_two_mul_dotProduct h, mulVec_add, dotProduct_add, mul_add]
lemma IsDualLatticeBasis.lv (h : IsDualLatticeBasis P b d) (hr : IsGramSquareRoot S P) (N0 : 0 < N) : HasSomeSchwartzLevel (FT S N φ) := by
  have N1 : (N : F) ≠ 0 := by exact_mod_cast N0.ne'
  obtain ⟨D, D0, hD⟩ := den d
  refine ⟨N * D, mul_pos N0 D0, fun y hy j => ?_, fun y u => ?_⟩
  · obtain ⟨k, rfl⟩ := (h.supp hr N0 y).1 (by by_contra h'; exact hy (if_neg h'))
    convert hD k j using 1
    simp only [dv]; push_cast; field_simp
  · have i1 (n : ℕ) (v : J → 𝓞 F) (j) : IsIntegral ℤ ((n : F) * v j) := RingOfIntegers.isIntegral_coe ((n : 𝓞 F) * v j)
    have a1 (v : J → 𝓞 F) : e1 (BB S (fun j => (N : F) * v j) fun j => ((N * D : ℕ) : F) * u j) = 1 :=
      B_int hr.1 (i1 _ _) (i1 _ _)
    have a2 (v : J → 𝓞 F) : e1 (-BB S (fun j => (v j : F) / N) fun j => ((N * D : ℕ) : F) * u j) = 1 := by
      refine e1_neg ?_
      simp only [Nat.cast_mul, mul_assoc]
      rw [← BB_natCast_mul_left_eq_right hr.1]
      simp only [mul_div_cancel₀ _ N1]
      exact B_int hr.1 (fun j => RingOfIntegers.isIntegral_coe _) (i1 _ _)
    simp only [FT, BB_add_right_of_PD hr.1, neg_add, e1_add, a1, mul_one]
    congr 2; ext x; rw [a2 fun j => (x j).out, mul_one]
end SolubleTowers.GaussianPoissonSummation
end
end
section
open NumberField Matrix Complex Set
open scoped Classical Real
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.GaussianPoissonSummation
open SolubleTowers.H
open AutomorphicRepresentationsGL (RP reE)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {J : Type} [Fintype J] {S : Matrix J J ℤ} {P : Matrix J J ℝ}
variable {b d : Module.Basis (TT F J) ℚ (J → F)} {N : ℕ} {φ : (J → F) → ℂ}
lemma IsDualLatticeBasis.det (h : IsDualLatticeBasis P b d) : 0 < |(mt P b).det| :=
  abs_pos.2 (left_ne_zero_of_mul_eq_one (by rw [← det_mul, h.inv, det_one]))
lemma IsDualLatticeBasis.coset (h : IsDualLatticeBasis P b d) (hr : IsGramSquareRoot S P) (N0 : 0 < N) {w : ℕ} (hw : Fintype.card J = 2 * w) {z : Pt F} (hz : Up z) (a : J → F) :
    (Summable fun k => e1 (-BB S a (dv N d k)) * ee (GramQuadraticForm S (dv N d k)) z) ∧
    ∑' k, ee (GramQuadraticForm S (a + fun j => (N : F) * lc b k j)) (fun w' => -(z w')⁻¹) =
      (|(mt P b).det|⁻¹ : ℝ) / (N : ℂ) ^ (Module.finrank ℚ F * Fintype.card J) * (∏ w', z w' / I) ^ w *
        ∑' k, e1 (-BB S a (dv N d k)) * ee (GramQuadraticForm S (dv N d k)) z := by
  have N2 : (N : ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  have N3 : (N : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
  obtain ⟨p1, p2⟩ := gaussian_poisson_summation (h.invN N2) (z := fun t => z t.2) (fun t => hz t.2) (emb P a)
  have e (y) : e1 (-BB S a y) = E (-(emb P a ⬝ᵥ emb P y)) := by simp only [e1_eq, dot_eq hr, map_neg, Finset.sum_neg_distrib]
  simp only [e, traceExp_quadraticForm_eq_gaussian hr, embedding_dividedLattice N0, map_add, emb_nat, emb_lc, ← vecMul_smul]
  refine ⟨p1, ?_⟩
  have c : ∏ t : TT F J, (z t.2 / I) ^ (1 / 2 : ℂ) = (∏ w', z w' / I) ^ w := by
    rw [Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, hw, pow_mul]
    rw [← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun _ _ => by simpa using cpow_nat_inv_pow _ two_ne_zero
  have c2 : Fintype.card (TT F J) = Module.finrank ℚ F * Fintype.card J := by
    rw [Fintype.card_sigma]; simp [← card_realPlaces_eq_finrank, mul_comm]
  have d0 : ((|(mt P b).det| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.det.ne'
  rw [c, det_smul, abs_mul, c2, abs_of_pos (by positivity)] at p2
  rw [mul_assoc, ← p2]
  push_cast; field_simp
lemma IsDualLatticeBasis.two (h : IsDualLatticeBasis P b d) (hr : IsGramSquareRoot S P) (hφ : HasSchwartzLevel N φ) {w : ℕ} (hw : Fintype.card J = 2 * w) {z : Pt F} (hz : Up z) :
    ser (cf S φ) (fun w' => -(z w')⁻¹) = (|(mt P b).det|⁻¹ : ℝ) / (N : ℂ) ^ (Module.finrank ℚ F * Fintype.card J) *
      (∏ w', z w' / I) ^ w * ser (cf S (FT S N φ)) z := by
  have := ClassFieldsTheory.Th.finite_integersModSquare₂ (K := F) hφ.1
  have := Fintype.ofFinite (J → ClassFieldsTheory.Th.IntegersModSquare₂ F N)
  have N1 : (N : F) ≠ 0 := by exact_mod_cast hφ.1.ne'
  have hz' : Up fun w' => -(z w')⁻¹ := fun w' => inv_im (hz w')
  obtain ⟨N', hN'⟩ := h.lv (φ := φ) hr hφ.1
  have li (k j) : IsIntegral ℤ (lc b k j) := (h.1 _).2 ⟨k, rfl⟩ j
  let ψ : (J → ClassFieldsTheory.Th.IntegersModSquare₂ F N) × (TT F J → ℤ) → J → F := fun p => rp N p.1 + fun j => (N : F) * lc b p.2 j
  have inj : Function.Injective ψ := by
    rintro ⟨q, a⟩ ⟨q', a'⟩ e
    obtain rfl : q = q' := funext fun j => by
      have e := congrFun e j
      obtain ⟨u, hu⟩ : ∃ u : 𝓞 F, lc b a j = u := ⟨⟨_, li a j⟩, rfl⟩
      obtain ⟨u', hu'⟩ : ∃ u : 𝓞 F, lc b a' j = u := ⟨⟨_, li a' j⟩, rfl⟩
      have e' : Quotient.out (q j) + (N : 𝓞 F) ^ 2 * u = Quotient.out (q' j) + (N : 𝓞 F) ^ 2 * u' :=
        RingOfIntegers.ext (by
          simp only [ψ, rp, Pi.add_apply, hu, hu'] at e; push_cast; field_simp at e; exact e)
      have z : Ideal.Quotient.mk (Ideal.span {(N : 𝓞 F) ^ 2}) ((N : 𝓞 F) ^ 2) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      have := congrArg (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 F) ^ 2})) e'
      simp only [map_add, map_mul] at this
      erw [z, Ideal.Quotient.mk_out, Ideal.Quotient.mk_out, zero_mul, zero_mul, add_zero, add_zero] at this
      exact this
    exact Prod.ext rfl (lc_inj b (funext fun j => mul_left_cancel₀ N1 (congrFun (add_left_cancel e) j)))
  rw [← ((h.one hr hφ).2 _ hz').tsum_eq, ← ((h.one hr hN').2 _ hz).tsum_eq, ← inj.tsum_eq, ← (dividedLattice_injective (b := d) hφ.1).tsum_eq,
    Summable.tsum_prod (by exact (h.sum hr hφ hz').comp_injective inj), tsum_fintype]
  · have p (x k) : φ (x + fun j => (N : F) * lc b k j) = φ x := hφ.2.2 x fun j => ⟨_, li k j⟩
    simp only [ψ, p, tsum_mul_left, (h.coset hr hφ.1 hw hz _).2]
    have this (k) : FT S N φ (dv N d k) * ee (GramQuadraticForm S (dv N d k)) z =
        ∑ q, φ (rp N q) * (e1 (-BB S (rp N q) (dv N d k)) * ee (GramQuadraticForm S (dv N d k)) z) := by
      rw [FT, if_pos ((h.supp hr hφ.1 _).2 ⟨k, rfl⟩), finsum_eq_sum_of_fintype, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    simp only [this]
    rw [Summable.tsum_finsetSum fun j _ => (h.coset hr hφ.1 hw hz _).1.mul_left _]
    simp only [tsum_mul_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro y hy
    exact (h.supp hr hφ.1 y).1 (by by_contra h'; exact hy (by simp only [FT, if_neg h', zero_mul]))
  · intro x hx
    obtain ⟨q, u, rfl⟩ := red hφ (left_ne_zero_of_mul hx)
    obtain ⟨k, hk⟩ := (h.1 fun j => (u j : F)).1 fun j => RingOfIntegers.isIntegral_coe _
    exact ⟨(q, k), by simp only [ψ, hk]⟩
end SolubleTowers.GaussianPoissonSummation
namespace SolubleTowers.H
open SolubleTowers.GaussianPoissonSummation
theorem thP : ThP := fun F _ _ _ J _ S w hS hw => by
  obtain ⟨P, hr⟩ := exists_gramSquareRoot hS
  obtain ⟨b, hb⟩ := exists_basis_integral_lattice (F := F) (J := J)
  obtain ⟨d, hd⟩ := exists_dual_basis_gram hr b
  have h : IsDualLatticeBasis P b d := ⟨hb, hd⟩
  refine ⟨fun φ ⟨N, hφ⟩ => h.one hr hφ, |(mt P b).det|⁻¹, inv_pos.2 h.det, ?_,
    fun N φ hφ => ⟨h.lv hr hφ.1, fun z hz => h.two hr hφ hw hz⟩⟩
  rw [h.idx hr, ← sq_abs (mt P b).det, ← mul_pow, inv_mul_cancel₀ h.det.ne', one_pow]
end SolubleTowers.H
end
end
section
open NumberField Matrix Complex Filter
open scoped Classical InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SolubleTowers.H.WeightOneLieAction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK)
open KFiniteVectors.HarishChandraIrreducibility (CuspFiniteVectorSpan L1 L2 UnitaryLieAction mem_FS smooth_of_mem_cuspFiniteVectorSpan)
open AutomorphicRepresentationsGL.CM (RotationGeneratorMatrix UpperNilpotentMatrix exp_W exp_N exp_eq)
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero)
section alg
variable {R : Type} [Ring R] [Algebra ℂ R] {A N M : R}
theorem sl2_rotation_mul_lowering (h1 : A * N - N * A = N) (h2 : A * M - M * A = -M) (h3 : N * M - M * N = A + A) :
    (N - M) * (A + A - I • (N + M)) = (A + A - I • (N + M)) * (N - M) - (2 * I) • (A + A - I • (N + M)) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add]
  linear_combination (norm := module) (-2 : ℂ) • h1 + (2 : ℂ) • h2 - (2 * I) • h3 - (2 : ℂ) • I_mul_I • (N + M)
theorem sl2_raising_mul_lowering (h1 : A * N - N * A = N) (h2 : A * M - M * A = -M) (h3 : N * M - M * N = A + A)
    (h4 : M * N = -(A * A) - A - (1 / 4 : ℂ) • 1) :
    (A + A + I • (N + M)) * (A + A - I • (N + M)) = (N - M) * (N - M) - (2 * I) • (N - M) - 1 := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add]
  linear_combination (norm := module) (-2 * I) • h1 - (2 * I) • h2 + (2 : ℂ) • h3 + (4 : ℂ) • h4 -
    I_mul_I • (N * N + N * M + M * N + M * M)
end alg
variable {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin 2)} (w : RP F)
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
theorem L_add (X Y : M2) : L1 (π := π) w (X + Y) = L1 w X + L1 w Y :=
  LinearMap.ext fun f => LinearMap.congr_fun ((L2 (π := π) w).map_add X Y) f
theorem L_sub (X Y : M2) : L1 (π := π) w (X - Y) = L1 w X - L1 w Y :=
  LinearMap.ext fun f => LinearMap.congr_fun ((L2 (π := π) w).map_sub X Y) f
theorem L_neg (X : M2) : L1 (π := π) w (-X) = -L1 w X :=
  LinearMap.ext fun f => LinearMap.congr_fun ((L2 (π := π) w).map_neg X) f
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem lieAction_bracket (X Y : M2) : L1 (π := π) w (X * Y - Y * X) = L1 w X * L1 w Y - L1 w Y * L1 w X :=
  LinearMap.ext fun f => LinearMap.congr_fun ((L2 (π := π) w).map_lie X Y) f
variable (π) in
abbrev E (a b : Fin 2) : Module.End ℂ (CuspFiniteVectorSpan π) := L1 w (single a b 1)
theorem L_val (X : M2) (f : CuspFiniteVectorSpan π) : (L1 w X f).1 = lieDerivativeAlong (jR w) X f.1 := rfl
theorem elementaryDeriv_eq_lieDeriv_single (a b : Fin 2) (f : GK F 2 → ℂ) : RamanujanSelberg.elementaryLieDerivative (jR w) a b f = lieDerivativeAlong (jR w) (single a b 1) f := funext fun g => by
  have : RamanujanSelberg.lie (jR w) (single a b (RCLike.I : ℝ)) f g = 0 := by simp [RamanujanSelberg.lie]
  rw [RamanujanSelberg.elementaryLieDerivative, this]; simp; rfl
theorem op_val (σ u b) (f : CuspFiniteVectorSpan π) : RamanujanSelberg.CapelliAlongHomomorphism.op (jR w) σ u b f.1 =
    ((E π w (σ b) b + (if σ b = b then (u + 1 / 2 - b.val : ℂ) else 0) • 1) f).1 := by
  rw [RamanujanSelberg.CapelliAlongHomomorphism.op_eq, elementaryDeriv_eq_lieDeriv_single]; norm_num; split_ifs <;> rfl
def HasZeroInfinitesimalCharacter (π : Cusp F (Fin 2)) : Prop := ∀ τ, π.inf τ = {0, 0}
theorem cap (h : HasZeroInfinitesimalCharacter π) (u : ℂ) : (E π w 0 0 + (u + 1 / 2) • 1) * (E π w 1 1 + (u - 1 / 2) • 1) - E π w 1 0 * E π w 0 1 =
    (u * u) • 1 := LinearMap.ext fun f => Subtype.ext (funext fun g => by
  have a := RamanujanSelberg.kFiniteVectorInfChar RamanujanSelberg.capAlg RamanujanSelberg.capCalc RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.stdS RamanujanSelberg.smT F 2 π f.1 (mem_FS.1 f.2) w.1.embedding
  have r : (InfinitePlace.mk w.1.embedding).IsReal := by rw [InfinitePlace.mk_embedding]; exact w.2
  have e : (⟨_, r⟩ : RP F) = w := Subtype.ext (InfinitePlace.mk_embedding _)
  rw [RamanujanSelberg.HasInfCharProductModel, dif_pos r, e, h] at a
  have b := a.2.2 u g
  have p : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [RamanujanSelberg.CapelliAlongHomomorphism.cap_eq, p, Finset.sum_pair (by decide)] at b
  simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.foldr, op_val] at b
  have c : u + 2⁻¹ + -1 = u + -2⁻¹ := by ring
  simpa [c, sub_eq_add_neg, mul_assoc] using b)
theorem trace0 (h : HasZeroInfinitesimalCharacter π) : E π w 1 1 = -E π w 0 0 := by
  have a := cap w h 0
  have b := cap w h 1
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, mul_one, one_mul] at a b
  linear_combination (norm := module) b - a
theorem cas (h : HasZeroInfinitesimalCharacter π) : E π w 1 0 * E π w 0 1 = -(E π w 0 0 * E π w 0 0) - E π w 0 0 - (1 / 4 : ℂ) • 1 := by
  have a := cap w h 0
  rw [trace0 w h] at a
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, mul_one, one_mul, mul_neg] at a
  linear_combination (norm := module) -a
theorem r1 : E π w 0 0 * E π w 0 1 - E π w 0 1 * E π w 0 0 = E π w 0 1 := by
  rw [← lieAction_bracket]; simp [single_mul_single_same, single_mul_single_of_ne]
theorem r2 : E π w 0 0 * E π w 1 0 - E π w 1 0 * E π w 0 0 = -E π w 1 0 := by
  rw [← lieAction_bracket, ← L_neg]; simp [single_mul_single_same, single_mul_single_of_ne]
theorem r3 (h : HasZeroInfinitesimalCharacter π) : E π w 0 1 * E π w 1 0 - E π w 1 0 * E π w 0 1 = E π w 0 0 + E π w 0 0 := by
  rw [← lieAction_bracket, single_mul_single_same, single_mul_single_same, mul_one, L_sub]
  show _ - E π w 1 1 = _
  rw [trace0 w h, sub_neg_eq_add]
theorem W_eq : L1 (π := π) w RotationGeneratorMatrix = E π w 0 1 - E π w 1 0 := by
  rw [← L_sub]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [RotationGeneratorMatrix]
theorem one_eq (h : HasZeroInfinitesimalCharacter π) : L1 (π := π) w 1 = 0 := by
  have : (1 : M2) = single 0 0 1 + single 1 1 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [this, L_add]
  show _ + E π w 1 1 = _
  rw [trace0 w h, add_neg_cancel]
variable (π) in
def Lo : Module.End ℂ (CuspFiniteVectorSpan π) := E π w 0 0 + E π w 0 0 - I • (E π w 0 1 + E π w 1 0)
variable (π) in
def RaisingOperator₂ : Module.End ℂ (CuspFiniteVectorSpan π) := E π w 0 0 + E π w 0 0 + I • (E π w 0 1 + E π w 1 0)
theorem lo_wt (h : HasZeroInfinitesimalCharacter π) {f : CuspFiniteVectorSpan π} {l : ℂ} (hf : L1 w RotationGeneratorMatrix f = l • f) : L1 w RotationGeneratorMatrix (Lo π w f) = (l - 2 * I) • Lo π w f := by
  have := LinearMap.congr_fun (sl2_rotation_mul_lowering (R := Module.End ℂ (CuspFiniteVectorSpan π)) (r1 w) (r2 w) (r3 w h)) f
  rw [← W_eq, ← Lo] at this
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, hf, map_smul] at this
  rw [this, sub_smul]
theorem raisingOperator_lowering_eq_smul (h : HasZeroInfinitesimalCharacter π) {f : CuspFiniteVectorSpan π} {l : ℂ} (hf : L1 w RotationGeneratorMatrix f = l • f) : RaisingOperator₂ π w (Lo π w f) = ((l - I) * (l - I)) • f := by
  have := LinearMap.congr_fun (sl2_raising_mul_lowering (R := Module.End ℂ (CuspFiniteVectorSpan π)) (r1 w) (r2 w) (r3 w h) (cas w h)) f
  rw [← W_eq, ← Lo, ← RaisingOperator₂] at this
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, hf, map_smul, Module.End.one_apply] at this
  rw [this]
  linear_combination (norm := module) -(I_mul_I • f)
theorem skew (D : LocalHarmonicAnalysis.NumberFieldFlath.Dat π) (X : M2) (hX : ∀ t, (matrixExpGL X t).val.det = 1) (a b : CuspFiniteVectorSpan π) :
    ⟪KFiniteVectors.HarishChandraIrreducibility.I D (L1 w X a), KFiniteVectors.HarishChandraIrreducibility.I D b⟫_ℂ = -⟪KFiniteVectors.HarishChandraIrreducibility.I D a, KFiniteVectors.HarishChandraIrreducibility.I D (L1 w X b)⟫_ℂ := by
  have e : UnitaryLieAction D w X = L1 w X := by
    have : Loc.lD X (KFiniteVectors.HarishChandraIrreducibility.χw D w) 1 = 0 := by
      show deriv (fun t => KFiniteVectors.HarishChandraIrreducibility.χw D w (1 * matrixExpGL X t)) 0 = 0
      simp [KFiniteVectors.HarishChandraIrreducibility.χw, KFiniteVectors.HarishChandraIrreducibility.tG_jR_eq_inv_mul_log_norm_det, hX]
    rw [UnitaryLieAction, this, zero_smul, sub_zero]
  have d := (KFiniteVectors.HarishChandraIrreducibility.hasDerivAt_rho_expG_Lu D w X a 0).inner ℂ (KFiniteVectors.HarishChandraIrreducibility.hasDerivAt_rho_expG_Lu D w X b 0)
  simp only [LinearIsometryEquiv.inner_map_map, e] at d
  have := d.unique (hasDerivAt_const _ _)
  linear_combination this
def CartanGenerator₂ : M2 := !![1, 0; 0, -1]
theorem exp_H (t : ℝ) : (matrixExpGL CartanGenerator₂ t).val = !![Real.exp t, 0; 0, Real.exp (-t)] := by
  refine exp_eq (γ := fun t => !![Real.exp t, 0; 0, Real.exp (-t)]) (by simp [one_fin_two]) (fun s a b => ?_) t
  have := (hasDerivAt_neg s).exp
  fin_cases a <;> fin_cases b <;> simp [CartanGenerator₂, hasDerivAt_const, Real.hasDerivAt_exp]
  simpa using this
theorem H_eq (h : HasZeroInfinitesimalCharacter π) : L1 (π := π) w CartanGenerator₂ = E π w 0 0 + E π w 0 0 := by
  have : CartanGenerator₂ = single 0 0 1 - single 1 1 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [CartanGenerator₂]
  rw [this, L_sub]
  show _ - E π w 1 1 = _
  rw [trace0 w h, sub_neg_eq_add]
theorem N_eq : L1 (π := π) w UpperNilpotentMatrix = E π w 0 1 := by
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [UpperNilpotentMatrix]
theorem S_eq : E π w 0 1 + E π w 1 0 = L1 w UpperNilpotentMatrix + L1 w UpperNilpotentMatrix - L1 w RotationGeneratorMatrix := by rw [W_eq, N_eq]; abel
theorem lo_zero (h : HasZeroInfinitesimalCharacter π) {f : CuspFiniteVectorSpan π} (hf : L1 w RotationGeneratorMatrix f = I • f) : Lo π w f = 0 := by
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  have r := raisingOperator_lowering_eq_smul w h hf
  have k : ∀ b, ⟪KFiniteVectors.HarishChandraIrreducibility.I D (Lo π w f), KFiniteVectors.HarishChandraIrreducibility.I D b⟫_ℂ = -⟪KFiniteVectors.HarishChandraIrreducibility.I D f, KFiniteVectors.HarishChandraIrreducibility.I D (RaisingOperator₂ π w b)⟫_ℂ := fun b => by
    have a1 := skew w D CartanGenerator₂ (fun t => by simp [exp_H, ← Real.exp_add]) f b
    have a2 := skew w D UpperNilpotentMatrix (fun t => by simp [exp_N]) f b
    have a3 := skew w D RotationGeneratorMatrix (fun t => by rw [exp_W, det_fin_two_of]; nlinarith [Real.sin_sq_add_cos_sq t]) f b
    rw [Lo, RaisingOperator₂, S_eq, ← H_eq w h]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_sub, map_smul, inner_add_left,
      inner_sub_left, inner_smul_left, inner_add_right, inner_sub_right, inner_smul_right, a1, a2, a3, conj_I]
    ring
  have := k (Lo π w f)
  rw [r, sub_self, zero_mul, zero_smul, map_zero, inner_zero_right, neg_zero, inner_self_eq_zero] at this
  exact KFiniteVectors.HarishChandraIrreducibility.I_inj D (this.trans (map_zero _).symm)
end SolubleTowers.H.WeightOneLieAction
end
end
section
open NumberField Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SolubleTowers.H.WeightOneLieAction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK)
open SymplecticTransfer (rt)
open KFiniteVectors.HarishChandraIrreducibility (CuspFiniteVectorSpan L1 L2 UnitaryLieAction mem_FS smooth_of_mem_cuspFiniteVectorSpan FS_K FS_le)
open AutomorphicRepresentationsGL.CM (RotationGeneratorMatrix UpperNilpotentMatrix exp_W exp_N exp_eq)
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero mem_unitaryMaximalCompact)
variable {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin 2)} (w : RP F)
theorem hasDerivAt_lieAction_zero (X : M2) (f : CuspFiniteVectorSpan π) (g) : HasDerivAt (fun t => f.1 (g * jR w (matrixExpGL X t))) ((L1 w X f).1 g) 0 := by
  have := Loc.hasDerivAt_lD_of_smoothG (smooth_of_mem_cuspFiniteVectorSpan w f.2 g) X 1
  rw [← KFiniteVectors.HarishChandraIrreducibility.lie_eq1] at this
  simpa [L_val] using this
theorem der (X : M2) (f : CuspFiniteVectorSpan π) (g) (s : ℝ) :
    HasDerivAt (fun t => f.1 (g * jR w (matrixExpGL X t))) ((L1 w X f).1 (g * jR w (matrixExpGL X s))) s := by
  have a := hasDerivAt_lieAction_zero w X f (g * jR w (matrixExpGL X s))
  rw [← sub_self s] at a
  have := a.comp_sub_const s s
  simpa only [mul_assoc, ← map_mul, ← expG_add, add_sub_cancel] using this
theorem ode {X : M2} {f : CuspFiniteVectorSpan π} {l : ℂ} (h : L1 w X f = l • f) (t : ℝ) (g) : f.1 (g * jR w (matrixExpGL X t)) = exp (l * t) * f.1 g := by
  have d : ∀ s, HasDerivAt (fun t : ℝ => exp (-(l * t)) * f.1 (g * jR w (matrixExpGL X t))) 0 s := fun s => by
    have a := ((((hasDerivAt_id (s : ℂ)).const_mul l).neg.cexp).comp_ofReal).mul (der w X f g s)
    rw [h] at a
    refine a.congr_deriv ?_
    simp [mul_assoc]
  have := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  simp only [expG_zero, map_one, mul_one, ofReal_zero, mul_zero, neg_zero, exp_zero, one_mul] at this
  rw [← this, ← mul_assoc, ← exp_add]; simp
theorem lieDerivative_eq_smul_of_exp_eigen {X : M2} {f : CuspFiniteVectorSpan π} {l : ℂ} (h : ∀ (t : ℝ) g, f.1 (g * jR w (matrixExpGL X t)) = exp (l * t) * f.1 g) : L1 w X f = l • f :=
  Subtype.ext (funext fun g => by
    have a := hasDerivAt_lieAction_zero w X f g
    simp only [h] at a
    have b := ((((hasDerivAt_id ((0 : ℝ) : ℂ)).const_mul l).cexp).comp_ofReal).mul_const (f.1 g)
    simpa using a.unique b)
def CompactTranslate {k} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin 2)) (f : CuspFiniteVectorSpan π) : CuspFiniteVectorSpan π := ⟨rt (jR w k) f.1, FS_K (KFiniteVectors.HarishChandraIrreducibility.jR_mem_KA_of_mem_KU w hk) f.2⟩
theorem W_K (t : ℝ) : matrixExpGL RotationGeneratorMatrix t ∈ UnitaryMaximalCompact ℝ (Fin 2) := mem_unitaryMaximalCompact.2 (by
  rw [exp_W]
  have := Real.sin_sq_add_cos_sq t
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> nlinarith)
def sg : GL (Fin 2) ℝ := dd 1 (-1)
theorem signMatrix_mem_maximalCompact : sg ∈ UnitaryMaximalCompact ℝ (Fin 2) := mem_unitaryMaximalCompact.2 (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, sg, dd])
theorem exp_rotation_mul_signMatrix (t : ℝ) : matrixExpGL RotationGeneratorMatrix t * sg = sg * matrixExpGL RotationGeneratorMatrix (-t) := Units.ext (by
  simp only [Units.val_mul, exp_W]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, sg, dd])
theorem W_pi : matrixExpGL RotationGeneratorMatrix Real.pi = -1 := Units.ext (by
  rw [exp_W]
  ext i j; fin_cases i <;> fin_cases j <;> simp)
def IsLieAlgebraCompactStable (N : Submodule ℂ (CuspFiniteVectorSpan π)) : Prop := (∀ X, ∀ f ∈ N, L1 w X f ∈ N) ∧ ∀ k (hk : k ∈ UnitaryMaximalCompact ℝ (Fin 2)), ∀ f ∈ N, CompactTranslate w hk f ∈ N
theorem eig {N : Submodule ℂ (CuspFiniteVectorSpan π)} (hN : IsLieAlgebraCompactStable w N) {f₀} (m : f₀ ∈ N) (h0 : f₀ ≠ 0) : ∃ f ∈ N, f ≠ 0 ∧ ∃ l : ℂ, L1 w RotationGeneratorMatrix f = l • f := by
  let U : Submodule ℂ (GK F 2 → ℂ) := Submodule.span ℂ ((fun k => rt k f₀.1) '' (StandardMaximalCompactAdelic F 2))
  have fd : FiniteDimensional ℂ U := (mem_FS.1 f₀.2).2
  have st : ∀ k ∈ StandardMaximalCompactAdelic F 2, ∀ f ∈ U, rt k f ∈ U := fun k hk f hf => by
    refine (Submodule.span_le (p := U.comap (AutomorphicComparison.rtR (GK F 2) ℂ k))).2 ?_ hf
    rintro _ ⟨k', h', rfl⟩
    exact Submodule.subset_span ⟨k * k', mul_mem hk h', funext fun g => congrArg f₀.1 (mul_assoc g k k').symm⟩
  have cl : IsClosed (U : Set (GK F 2 → ℂ)) := U.closed_of_finiteDimensional
  let P : Submodule ℂ (CuspFiniteVectorSpan π) := N ⊓ U.comap (CuspFiniteVectorSpan π).subtype
  have fP : FiniteDimensional ℂ P := FiniteDimensional.of_injective
    (((CuspFiniteVectorSpan π).subtype ∘ₗ P.subtype).codRestrict U fun x => x.2.2) fun a b e => Subtype.ext (Subtype.ext (Subtype.ext_iff.1 e :))
  have sP : ∀ f ∈ P, L1 w RotationGeneratorMatrix f ∈ P := fun f hf => ⟨hN.1 _ f hf.1, by
    have t : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (rt (jR w (matrixExpGL RotationGeneratorMatrix t)) f.1 - f.1)) (𝓝[≠] 0) (𝓝 (L1 w RotationGeneratorMatrix f).1) :=
      tendsto_pi_nhds.2 fun g => by
        simpa [expG_zero, rt] using (hasDerivAt_lieAction_zero w RotationGeneratorMatrix f g).tendsto_slope_zero
    exact cl.mem_of_tendsto t (.of_forall fun t => U.smul_mem _ (U.sub_mem (st _ (KFiniteVectors.HarishChandraIrreducibility.jR_mem_KA_of_mem_KU w (W_K t)) _ hf.2) hf.2))⟩
  have : Nontrivial P := ⟨⟨f₀, m, Submodule.subset_span ⟨1, one_mem _, funext fun g => congrArg f₀.1 (mul_one g)⟩⟩, 0,
    fun e => h0 (congrArg Subtype.val e)⟩
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((L1 w RotationGeneratorMatrix).restrict sP)
  obtain ⟨x, hx⟩ := hl.exists_hasEigenvector
  exact ⟨x.1, x.2.1, fun e => hx.2 (Subtype.ext e), l, congrArg Subtype.val hx.apply_eq_smul⟩
def IsTotallyOdd (π : Cusp F (Fin 2)) : Prop := ∀ w, ∀ φ ∈ π.1, rt (jR w (-1 : GL (Fin 2) ℝ)) φ = -φ
theorem odd (o : IsTotallyOdd π) {N : Submodule ℂ (CuspFiniteVectorSpan π)} (hN : IsLieAlgebraCompactStable w N) {f₀} (m : f₀ ∈ N) (h0 : f₀ ≠ 0) :
    ∃ k : ℕ, ∃ f ∈ N, f ≠ 0 ∧ L1 w RotationGeneratorMatrix f = ((2 * k + 1) * I) • f := by
  obtain ⟨f, m, h0, l, hl⟩ := eig w hN m h0
  obtain ⟨g, hg⟩ := Function.ne_iff.1 (fun e => h0 (Subtype.ext e) : f.1 ≠ 0)
  have a := ode w hl Real.pi g
  have b : f.1 (g * jR w (-1 : GL (Fin 2) ℝ)) = -f.1 g := congrFun (o w f.1 (FS_le f.2)) g
  rw [W_pi, b, ← neg_one_mul, ← exp_pi_mul_I] at a
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_right_cancel₀ hg a).symm
  have e : l = (2 * n + 1) * I := mul_right_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) (by rw [hn]; ring)
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, n = k ∨ n = -(k + 1) := by
    rcases le_or_gt 0 n with h | h
    · exact ⟨n.toNat, .inl (by omega)⟩
    · exact ⟨(-n - 1).toNat, .inr (by omega)⟩
  · exact ⟨k, f, m, h0, by simpa [e] using hl⟩
  · refine ⟨k, CompactTranslate w signMatrix_mem_maximalCompact f, hN.2 _ _ f m, fun z => hg ?_, lieDerivative_eq_smul_of_exp_eigen w fun t g => ?_⟩
    · simpa [CompactTranslate, rt] using congrFun (congrArg Subtype.val z) (g * (jR w sg)⁻¹)
    · show f.1 (g * _ * _) = _ * f.1 (g * _)
      rw [mul_assoc, ← map_mul, exp_rotation_mul_signMatrix, map_mul, ← mul_assoc, ode w hl, e]
      congr 2; push_cast; ring
theorem low (h : HasZeroInfinitesimalCharacter π) {N : Submodule ℂ (CuspFiniteVectorSpan π)} (hN : IsLieAlgebraCompactStable w N) (k : ℕ) : ∀ f ∈ N, f ≠ 0 → L1 w RotationGeneratorMatrix f = ((2 * k + 1) * I) • f →
    ∃ f ∈ N, f ≠ 0 ∧ L1 w RotationGeneratorMatrix f = I • f := by
  induction k with
  | zero => exact fun f m h0 e => ⟨f, m, h0, by simpa using e⟩
  | succ k ih =>
    intro f m h0 e
    refine ih (Lo π w f) (N.sub_mem (N.add_mem (hN.1 _ f m) (hN.1 _ f m)) (N.smul_mem _ (N.add_mem (hN.1 _ f m) (hN.1 _ f m))))
      (fun z => ?_) (by rw [lo_wt w h e]; congr 1; push_cast; ring)
    have a := raisingOperator_lowering_eq_smul w h e
    rw [z, map_zero] at a
    have c : (2 * ((k + 1 : ℕ) : ℂ) + 1) * I - I ≠ 0 := by
      rw [show (2 * ((k + 1 : ℕ) : ℂ) + 1) * I - I = 2 * ((k + 1 : ℕ) : ℂ) * I by ring]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 k.succ_ne_zero)) I_ne_zero
    exact h0 ((smul_eq_zero.1 a.symm).resolve_left (mul_ne_zero c c))
theorem realPlaceEmbedding_comm {w w' : RP F} (h : w ≠ w') (a b : GL (Fin 2) ℝ) : (jR w a * jR w' b : GK F 2) = jR w' b * jR w a :=
  Prod.ext (Prod.ext (Pi.mulSingle_commute (f := fun _ => GL (Fin 2) ℝ) h a b) rfl) rfl
variable (π) in
def WeightOneSubspace (S : Finset (RP F)) : Submodule ℂ (CuspFiniteVectorSpan π) where
  carrier := {f | ∀ w ∈ S, ∀ (t : ℝ) g, f.1 (g * jR w (matrixExpGL RotationGeneratorMatrix t)) = exp (I * t) * f.1 g}
  zero_mem' := fun w _ t g => by simp
  add_mem' := fun a b w hw t g => by simp [a w hw, b w hw, mul_add]
  smul_mem' := fun c _ a w hw t g => by simp [a w hw, mul_left_comm]
theorem St_NS_of_notMem {S : Finset (RP F)} (hw : w ∉ S) : IsLieAlgebraCompactStable w (WeightOneSubspace π S) := by
  have c : ∀ f ∈ WeightOneSubspace π S, ∀ u ∈ S, ∀ (t : ℝ) g x, f.1 (g * jR u (matrixExpGL RotationGeneratorMatrix t) * jR w x) = exp (I * t) * f.1 (g * jR w x) :=
    fun f m u hu t g x => by
      rw [mul_assoc, realPlaceEmbedding_comm (fun e : u = w => hw (e ▸ hu)), ← mul_assoc, m u hu]
  refine ⟨fun X f m u hu t g => ?_, fun k hk f m u hu t g => c f m u hu t g k⟩
  simp only [L_val, lieDerivativeAlong, c f m u hu, deriv_const_mul_field']
theorem par (h : HasZeroInfinitesimalCharacter π) (o : IsTotallyOdd π) : ∃ f : CuspFiniteVectorSpan π, f ≠ 0 ∧ ∀ w, L1 w RotationGeneratorMatrix f = I • f := by
  have : ∀ S : Finset (RP F), ∃ f ∈ WeightOneSubspace π S, f ≠ 0 := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨φ, a, b⟩ := (LocalHarmonicAnalysis.flathAll F 2 π).ne
      exact ⟨⟨φ, mem_FS.2 a⟩, fun w hw => by simp at hw, fun e => b (congrArg Subtype.val e)⟩
    | insert w S hw ih =>
      obtain ⟨f, m, h0⟩ := ih
      obtain ⟨k, f, m, h0, e⟩ := odd w o (St_NS_of_notMem w hw) m h0
      obtain ⟨f, m, h0, e⟩ := low w h (St_NS_of_notMem w hw) k f m h0 e
      refine ⟨f, fun u hu => ?_, h0⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact ode u e
      · exact m u hu
  obtain ⟨f, m, h0⟩ := this Finset.univ
  exact ⟨f, h0, fun w => lieDerivative_eq_smul_of_exp_eigen w (m w (Finset.mem_univ w))⟩
end SolubleTowers.H.WeightOneLieAction
end
end
section
open NumberField Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H.WeightOneLieAction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Cb Unif q)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {F : Type} [Field F] [NumberField F]
theorem adelicScalar_eq_diagonal (z : (FiniteAdeles₄ F)ˣ) : (scA ((1, z) : IdeleGroup₃ F) : GK F 2) = finitePartInclusionGL2 (dd z z) := by
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) (Units.ext ?_)
  · exact map_one (GeneralLinearGroup.scalar (Fin 2))
  · exact map_one (GeneralLinearGroup.scalar (Fin 2))
  · show diagonal _ = !![_, _; _, _]
    ext i j; fin_cases i <;> fin_cases j <;> simp
theorem localEmbedding_scalar_diagonal (v : RamanujanSelberg.Pl F) (x : (Fv F v)ˣ) : localToFiniteAdelicGL2₂ v (dd x x) = dd (at1 v x) (at1 v x) := by
  refine Units.ext (Matrix.ext fun i j => ext_ev fun w => ?_)
  show ev w (upd v _ _) = _
  by_cases h : w = v
  · subst h
    rw [ev_update_self]
    fin_cases i <;> fin_cases j <;> simp [dd, at1, localIdeleEmbedding₂, ev_update_self]
  · rw [ev_update_ne h]
    fin_cases i <;> fin_cases j <;> simp [dd, at1, localIdeleEmbedding₂, ev_update_ne h]
theorem mul_scalar_diagonal_comm {A : Type} [CommRing A] (z : Aˣ) (g : GL (Fin 2) A) : g * dd z z = dd z z * g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [dd, mul_apply, mul_comm]
theorem inf_comm (z : (FiniteAdeles₄ F)ˣ) (g : GK F 2) : g * finitePartInclusionGL2 (dd z z) = finitePartInclusionGL2 (dd z z) * g :=
  Prod.ext ((mul_one _).trans (one_mul _).symm) (mul_scalar_diagonal_comm z g.2)
theorem in2 (hE : HkE) (hL : ExistsLevelSubgroup) : FiniteVectorHeckeData := by
  intro F _ _ _ π hu φ hφ h0
  have cb := RamanujanSelberg.bdd F 2 π two_pos hu φ hφ h0
  refine ⟨cb, ?_⟩
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨J, Jo, hJ⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨φ, hφ.1⟩) hφ
  have un := (LocalHarmonicAnalysis.flathAll F 2 π).unr
  rw [eventually_cofinite] at un
  obtain ⟨S, K, hS, hK, lev⟩ := hL F J un.toFinset Jo
  obtain ⟨ω, hω⟩ := π.exists_cc
  have cz : ∀ z g, φ (finitePartInclusionGL2 (dd z z) * g) = ((ω.χ.comp (MonoidHom.inr _ _)) z : ℂ) * φ g := fun z g => by
    rw [← adelicScalar_eq_diagonal]; exact hω φ hφ.1 _ g
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 h0
  refine ⟨S, K, ω.χ.comp (MonoidHom.inr _ _), lev, fun z => ?_, fun u hu g => hJ u (hK hu) g, cz, fun v hv => ?_⟩
  · obtain ⟨C, hC⟩ := cb.bdd
    have key : ∀ z, ‖((ω.χ.comp (MonoidHom.inr _ _)) z : ℂ)‖ ≤ 1 := fun z => by
      by_contra hc
      have t := (tendsto_pow_atTop_atTop_of_one_lt (not_le.1 hc)).atTop_mul_const (norm_pos_iff.2 hg0)
      obtain ⟨n, hn⟩ := (t.eventually_gt_atTop C).exists
      have := hC (finitePartInclusionGL2 (dd (z ^ n) (z ^ n)) * g0)
      rw [cz, map_pow, Units.val_pow_eq_pow_val, norm_mul, norm_pow] at this
      exact absurd this (not_le.2 hn)
    have a := key z⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at a
    exact le_antisymm (key z) ((inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))).1 a)
  · obtain ⟨-, l, s, t⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v
    have sph : (π.loc v).Sph := by
      by_contra hc
      exact hv (hS (un.mem_toFinset.2 fun h => hc (h _ l)))
    obtain ⟨α, hα⟩ := s.1 sph
    have fx : ∀ k ∈ RamanujanSelberg.KO v 2, ∀ g, φ (g * finitePlaceEmbeddingGL v k) = φ g := fun k hk g => hJ _ (hK ((lev.2 v hv).1 k hk)) g
    have U := fun ϖ h i hi g => RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v α hα φ hφ
      (fun k hk => funext fun g => fx k ((RamanujanSelberg.hkL F 2 v).1 ▸ hk) g) ϖ h i hi g
    have E := fun ϖ h g => hE F v ϖ (fun x => φ (g * finitePlaceEmbeddingGL v x)) h (fun u hu x => by
      simp only [map_mul, ← mul_assoc]; exact fx u hu _)
    have c : (ms α).card = 2 := by simp [ms]
    rw [t α hα]
    refine ⟨sph, c, fun ϖ h => ⟨?_, fun g => ?_⟩⟩
    · have a := ((E ϖ h g0).2.1).symm.trans (U ϖ h 2 le_rfl g0)
      have e : (finitePlaceEmbeddingGL v (dd ϖ ϖ) : GK F 2) = finitePartInclusionGL2 (dd (at1 v ϖ) (at1 v ϖ)) := by rw [← localEmbedding_scalar_diagonal]; rfl
      simp only [e] at a
      rw [inf_comm, cz] at a
      have b : (ms α).esymm 2 = (ms α).prod := by
        have : ∀ s : Multiset ℂ, s.esymm s.card = s.prod := fun s => by simp [Multiset.esymm, Multiset.powersetCard_self]
        have := this (ms α)
        rwa [c] at this
      rw [b] at a
      simpa using mul_right_cancel₀ hg0 a
    · have a := ((E ϖ h g).1).symm.trans (U ϖ h 1 one_le_two g)
      have b : (ms α).esymm 1 = (ms α).sum := by simp [Multiset.esymm, Multiset.powersetCard_one]
      rw [b] at a
      simpa [TT] using a
end SolubleTowers.H.WeightOneLieAction
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.H.IwasawaDecomposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open QuaternionJacquetLanglands.QuaternionStrongApproximation
variable {F : Type} [Field F] [NumberField F]
def SL (F : Type) [Field F] [NumberField F] : Subgroup (FiniteAdelicGL2₂ F) :=
  ((GeneralLinearGroup.det : GL (Fin 2) F →* Fˣ).ker).map ι
theorem nu_cont : Continuous (UpperUnipotent₂ : FiniteAdeles₄ F → FiniteAdelicGL2₂ F) := Units.continuous_iff.2
  ⟨continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp [UpperUnipotent₂] <;> fun_prop,
   continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp [UpperUnipotent₂] <;> fun_prop⟩
theorem continuous_lowerUnipotent₂ : Continuous (LowerUnipotentMatrix₂ : FiniteAdeles₄ F → FiniteAdelicGL2₂ F) := Units.continuous_iff.2
  ⟨continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp [LowerUnipotentMatrix₂] <;> fun_prop,
   continuous_matrix fun i j => by fin_cases i <;> fin_cases j <;> simp [LowerUnipotentMatrix₂] <;> fun_prop⟩
theorem nu_mem (x : FiniteAdeles₄ F) : UpperUnipotent₂ x ∈ (SL F).topologicalClosure :=
  strongApproximation_finiteAdeles.induction_on (p := fun x => UpperUnipotent₂ x ∈ (SL F).topologicalClosure) x
    ((SL F).isClosed_topologicalClosure.preimage nu_cont) fun a =>
    (SL F).le_topologicalClosure ⟨UpperUnipotent₂ a, Units.ext (by simp [Nu_val]), map_Nu _ _⟩
theorem lowerUnipotent_mem_closure_SL (x : FiniteAdeles₄ F) : LowerUnipotentMatrix₂ x ∈ (SL F).topologicalClosure :=
  strongApproximation_finiteAdeles.induction_on (p := fun x => LowerUnipotentMatrix₂ x ∈ (SL F).topologicalClosure) x
    ((SL F).isClosed_topologicalClosure.preimage continuous_lowerUnipotent₂) fun a =>
    (SL F).le_topologicalClosure ⟨LowerUnipotentMatrix₂ a, Units.ext (by simp [lowerUnipotent_val]), map_lowerUnipotent _ _⟩
theorem sl_mem (s : FiniteAdelicGL2₂ F) (hs : s.val.det = 1) : s ∈ (SL F).topologicalClosure := by
  refine all_in _ (SL F).isClosed_topologicalClosure (fun w g hg => ?_) s hs
  have : CharZero (AdelicSymplecticBasics.Fv F w) := algebraRat.charZero _
  let H := (SL F).topologicalClosure.comap (QuaternionJacquetLanglands.localToFiniteAdelicGL2 w)
  have hu : ∀ r, UpperUnipotent₂ r ∈ H := fun r => by
    have : QuaternionJacquetLanglands.localToFiniteAdelicGL2 w (UpperUnipotent₂ r) = UpperUnipotent₂ (upd w 0 r) := finiteAdelicGL2_ext fun p => by
      by_cases e : p = w
      · subst e; rw [localComponent_localEmbedding_self₂, SimpleTraceFormula.cp, map_Nu, ev_update_self]
      · rw [localComponent_localEmbedding_eq_one e, SimpleTraceFormula.cp, map_Nu, ev_update_ne e, map_zero, Nu_zero]
    exact Subgroup.mem_comap.2 (this ▸ nu_mem _)
  have hl : ∀ r, LowerUnipotentMatrix₂ r ∈ H := fun r => by
    have : QuaternionJacquetLanglands.localToFiniteAdelicGL2 w (LowerUnipotentMatrix₂ r) = LowerUnipotentMatrix₂ (upd w 0 r) := finiteAdelicGL2_ext fun p => by
      by_cases e : p = w
      · subst e; rw [localComponent_localEmbedding_self₂, SimpleTraceFormula.cp, map_lowerUnipotent, ev_update_self]
      · rw [localComponent_localEmbedding_eq_one e, SimpleTraceFormula.cp, map_lowerUnipotent, ev_update_ne e, map_zero, lowerUnipotent_zero]
    exact Subgroup.mem_comap.2 (this ▸ lowerUnipotent_mem_closure_SL _)
  show g ∈ H
  by_cases c : g.val 1 0 = 0
  · refine (H.mul_mem_cancel_left (hl 1)).1 (sl2_step H hl hu _ (by rw [Units.val_mul, det_mul, hg]; simp [lowerUnipotent_val]) ?_)
    rw [det_fin_two, c] at hg
    have : g.val 0 0 ≠ 0 := fun z => by simp [z] at hg
    simpa [lowerUnipotent_val, Matrix.mul_apply, Fin.sum_univ_two, c] using this
  · exact sl2_step H hl hu g hg c
theorem sa1 (K : Subgroup (FiniteAdelicGL2₂ F)) (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) (s : FiniteAdelicGL2₂ F) (hs : s.val.det = 1) :
    ∃ γ : GL (Fin 2) F, γ.val.det = 1 ∧ (ι γ)⁻¹ * s ∈ K := by
  obtain ⟨_, h, γ, hγ, rfl⟩ := mem_closure_iff.1 (sl_mem s hs) {x | x⁻¹ * s ∈ K}
    (hK.preimage (continuous_inv.mul continuous_const)) (by simp)
  exact ⟨γ, congrArg Units.val (MonoidHom.mem_ker.1 hγ), h⟩
theorem sa2 (K : Subgroup (FiniteAdelicGL2₂ F)) (hK : IsOpen (K : Set (FiniteAdelicGL2₂ F))) (g : FiniteAdelicGL2₂ F) :
    ∃ (γ : GL (Fin 2) F) (y : (FiniteAdeles₄ F)ˣ), γ.val.det = 1 ∧ (ι γ * dd y 1)⁻¹ * g ∈ K := by
  let y := GeneralLinearGroup.det g
  let d : FiniteAdelicGL2₂ F := dd y 1
  have hd : GeneralLinearGroup.det d = y := Units.ext (by simp [d, dd])
  obtain ⟨γ, h1, h2⟩ := sa1 (K.comap (MulAut.conj d⁻¹).toMonoidHom)
    (hK.preimage (f := fun x => d⁻¹ * x * d⁻¹⁻¹) (by fun_prop)) (g * d⁻¹)
    (congrArg Units.val (show GeneralLinearGroup.det (g * d⁻¹) = 1 by rw [map_mul, map_inv, hd, mul_inv_cancel]))
  refine ⟨γ, y, h1, ?_⟩
  have : d⁻¹ * ((ι γ)⁻¹ * (g * d⁻¹)) * d⁻¹⁻¹ ∈ K := h2
  simpa [mul_assoc] using this
theorem lev (K₀ : Subgroup (FiniteAdelicGL2₂ F)) (S₀ : Finset (RamanujanSelberg.Pl F)) (h : IsOpen (K₀ : Set (FiniteAdelicGL2₂ F))) :
    ∃ S K, S₀ ⊆ S ∧ K ≤ K₀ ∧ Lev S K := by
  obtain ⟨S, V, hV, hk⟩ := (SimpleTraceFormula.soft F 2).nhd _ (h.mem_nhds (one_mem K₀))
  refine ⟨S₀ ∪ S, K₀ ⊓ AutomorphicRepresentationsGL.Loc.Kf F (Fin 2), Finset.subset_union_left, inf_le_left, h.inter LocalHarmonicAnalysis.NumberFieldFlath.Kf_open, fun v hv => ?_⟩
  rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
  refine ⟨fun u hu => ?_, fun u hu => AutomorphicRepresentationsGL.Loc.mem_Kf.1 hu.2 v⟩
  have k : ∀ w, SimpleTraceFormula.cp w (QuaternionJacquetLanglands.localToFiniteAdelicGL2 v u) ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := fun w => by
    by_cases e : w = v
    · subst e; rwa [localComponent_localEmbedding_self₂]
    · rw [localComponent_localEmbedding_eq_one e]; exact one_mem _
  refine ⟨hk (QuaternionJacquetLanglands.localToFiniteAdelicGL2 v u) (fun w hw => ?_) fun w _ => k w, AutomorphicRepresentationsGL.Loc.mem_Kf.2 k⟩
  rw [localComponent_localEmbedding_eq_one (by rintro rfl; exact hv (Finset.mem_union_right _ hw))]
  exact mem_of_mem_nhds (hV w)
end SolubleTowers.H.IwasawaDecomposition
end
end
section
namespace SolubleTowers.H
theorem sA : StrongApproximationReduction := fun _ _ _ _ K hK => ⟨IwasawaDecomposition.sa1 K hK, IwasawaDecomposition.sa2 K hK⟩
theorem levX : ExistsLevelSubgroup := fun _ _ _ => IwasawaDecomposition.lev
theorem sqU : OpenSubgroupDetectsSquares := fun F _ _ => IwasawaDecomposition.sq_all F
theorem red : Red := fun F _ _ _ K hK => by
  obtain ⟨T, δ, h, H⟩ := IwasawaDecomposition.exists_reduction_im_lower_bound K hK
  refine ⟨T, δ, h, fun g z hz => ?_⟩
  obtain ⟨γ, t, a, b, c, d⟩ := H g z hz
  have e : (dd 1 1 : FiniteAdelicGL2₂ F) = 1 := Units.ext (by simp [dd, Matrix.one_fin_two])
  exact ⟨γ, t, 1, a, b, by rwa [e, one_mul], d⟩
end SolubleTowers.H
end
section
open NumberField Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SolubleTowers.H.WeightOneLieAction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK)
open KFiniteVectors.HarishChandraIrreducibility (CuspFiniteVectorSpan L1 mem_FS smooth_of_mem_cuspFiniteVectorSpan)
open AutomorphicRepresentationsGL.CM (RotationGeneratorMatrix UpperNilpotentMatrix exp_W exp_N exp_eq)
open AutomorphicRepresentationsGL.Loc (expG_zero)
variable {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin 2)} (w : RP F)
theorem pointMatrix_val_of_im_pos {s : ℂ} (h : 0 < s.im) : (mz s).val = !![s.im, s.re; 0, 1] := by
  rw [mz, dif_pos h.ne']
  ext i j; fin_cases i <;> fin_cases j <;> simp [nn, dd, mul_apply]
theorem exp_1 (t : ℝ) : (matrixExpGL (1 : M2) t).val = !![Real.exp t, 0; 0, Real.exp t] := by
  refine exp_eq (γ := fun t => !![Real.exp t, 0; 0, Real.exp t]) (by simp [one_fin_two]) (fun s a b => ?_) t
  fin_cases a <;> fin_cases b <;> simp [hasDerivAt_const, Real.hasDerivAt_exp]
theorem exp_A (t : ℝ) : (matrixExpGL (single 0 0 1 : M2) t).val = !![Real.exp t, 0; 0, 1] := by
  refine exp_eq (γ := fun t => !![Real.exp t, 0; 0, 1]) (by simp [one_fin_two]) (fun s a b => ?_) t
  fin_cases a <;> fin_cases b <;> simp [hasDerivAt_const, Real.hasDerivAt_exp, mul_apply]
theorem exists_iwasawa_decomposition₁₀ (h : GL (Fin 2) ℝ) (hd : 0 < h.val.det) : ∃ t θ : ℝ, h = mz (moebiusAction₃ h I) * matrixExpGL 1 t * matrixExpGL RotationGeneratorMatrix θ ∧
    exp (I * θ) * jj h I = 1 / (√(moebiusAction₃ h I).im : ℝ) := by
  rw [det_fin_two] at hd
  have z0 : (⟨h.val 1 1, -h.val 1 0⟩ : ℂ) ≠ 0 := fun e => by
    have a : h.val 1 1 = 0 := congrArg re e
    have b : -h.val 1 0 = 0 := congrArg im e
    rw [a, neg_eq_zero.1 b] at hd; simp at hd
  obtain ⟨t, θ, h1, h2⟩ : ∃ t θ : ℝ, h.val 1 1 = Real.exp t * Real.cos θ ∧ h.val 1 0 = -(Real.exp t * Real.sin θ) := by
    have := exp_log z0
    exact ⟨_, _, ((congrArg re this).symm.trans (exp_re _) :), neg_eq_iff_eq_neg.1 ((congrArg im this).symm.trans (exp_im _))⟩
  have sc := Real.sin_sq_add_cos_sq θ
  have e0 := Real.exp_pos t
  have ns : normSq ((h.val 1 0 : ℂ) * I + h.val 1 1) = Real.exp t ^ 2 := by
    simp [normSq_apply, h1, h2, -ofReal_exp, -ofReal_sin, -ofReal_cos]; linear_combination Real.exp t ^ 2 * sc
  have im : (moebiusAction₃ h I).im = (h.val 0 0 * h.val 1 1 - h.val 0 1 * h.val 1 0) / Real.exp t ^ 2 := by
    rw [moebiusAction₃, div_im, ns]; simp; ring
  have re : (moebiusAction₃ h I).re = (h.val 0 0 * h.val 1 0 + h.val 0 1 * h.val 1 1) / Real.exp t ^ 2 := by
    rw [moebiusAction₃, div_re, ns]; simp; ring
  refine ⟨t, θ, Units.ext ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul, pointMatrix_val_of_im_pos (by rw [im]; positivity), exp_1, exp_W, im, re]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, h1, h2]
    · field_simp; linear_combination -h.val 0 0 * sc
    · field_simp; linear_combination -h.val 0 1 * sc
  · have a : exp (I * θ) * ((h.val 1 0 : ℂ) * I + h.val 1 1) = Real.exp t := by
      rw [mul_comm I, exp_mul_I, h1, h2]; push_cast
      linear_combination cexp t * sin_sq_add_cos_sq (θ : ℂ) - cexp t * sin θ ^ 2 * I_mul_I
    rw [jj, ← mul_div_assoc, a, im, Real.sqrt_div' _ (by positivity), Real.sqrt_sq e0.le, det_fin_two]
    push_cast; rw [one_div_div]
theorem apply_mul_eq_prod_mul (φ : GK F 2 → ℂ) (a k : RP F → GL (Fin 2) ℝ) (c : RP F → ℂ) (hk : ∀ w g, φ (g * jR w (k w)) = c w * φ g) (b g) :
    φ ((fun w => a w * k w, b), g) = (∏ w, c w) * φ ((a, b), g) := by
  have : ∀ S : Finset (RP F), φ ((fun w => if w ∈ S then a w * k w else a w, b), g) = (∏ w ∈ S, c w) * φ ((a, b), g) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert w S hw ih =>
      rw [Finset.prod_insert hw, mul_assoc, ← ih, ← hk]
      refine congrArg φ (Prod.ext (Prod.ext (funext fun u => ?_) (mul_one _).symm) (mul_one _).symm)
      show _ = _ * Pi.mulSingle (M := fun _ => GL (Fin 2) ℝ) w (k w) u
      by_cases e : u = w
      · subst e; simp [hw]
      · simp [e]
  simpa using this Finset.univ
theorem hol1 [IsTotallyReal F] (h : HasZeroInfinitesimalCharacter π) {f : CuspFiniteVectorSpan π} (hf : ∀ w, L1 w RotationGeneratorMatrix f = I • f) (g : GK F 2) (hg : ∀ w, 0 < (g.1.1 w).val.det) :
    f.1 g * jk 1 g.1.1 (fun _ => I) = cl 1 f.1 g.2 (act g.1.1 fun _ => I) := by
  choose t θ e1 e2 using fun w => exists_iwasawa_decomposition₁₀ (g.1.1 w) (hg w)
  have e : g = ((fun w => mz (moebiusAction₃ (g.1.1 w) I) * (matrixExpGL 1 (t w) * matrixExpGL RotationGeneratorMatrix (θ w)), 1), g.2) :=
    Prod.ext (Prod.ext (funext fun w => (e1 w).trans (mul_assoc _ _ _))
      (funext fun w => absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2))) rfl
  have p := apply_mul_eq_prod_mul f.1 (fun w => mz (moebiusAction₃ (g.1.1 w) I)) (fun w => matrixExpGL 1 (t w) * matrixExpGL RotationGeneratorMatrix (θ w)) (fun w => exp (I * θ w)) (fun w x => by
    rw [map_mul, ← mul_assoc, ode w (hf w), ode w (l := 0) (by rw [one_eq w h]; simp)]; simp) 1 g.2
  rw [← e] at p
  rw [p, jk, cl, pow_one, pow_one, mul_right_comm, ← Finset.prod_mul_distrib]
  simp only [e2, act, one_div, Finset.prod_inv_distrib]
  rw [mul_comm]; rfl
theorem differentiableAt_weight_one_pointMatrix (h : HasZeroInfinitesimalCharacter π) {f : CuspFiniteVectorSpan π} (hf : L1 w RotationGeneratorMatrix f = I • f) (g : GK F 2) {s : ℂ} (hs : 0 < s.im) :
    DifferentiableAt ℂ (fun s => f.1 (g * jR w (mz s)) / (√s.im : ℝ)) s := by
  set u : ℂ → ℂ := fun s => f.1 (g * jR w (mz s)) / (√s.im : ℝ) with hu
  have q0 : 0 < √s.im := Real.sqrt_pos.2 hs
  have q1 : ((√s.im : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 q0.ne'
  have dR : DifferentiableAt ℝ u s := by
    obtain ⟨Φ, a, b⟩ := smooth_of_mem_cuspFiniteVectorSpan w f.2 g
    let m : ℂ → Fin 2 → Fin 2 → ℝ := fun s a b => !![s.im, s.re; 0, 1] a b
    have dm : DifferentiableAt ℝ m s := differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => by
      fin_cases a <;> fin_cases b <;> simp [m] <;> first | exact imCLM.differentiableAt | exact reCLM.differentiableAt
    have o : m s ∈ Loc.InvertibleMatrixSet ℝ (Fin 2) := by simpa [m, Loc.InvertibleMatrixSet, det_fin_two] using hs.ne'
    have d1 := ((a.contDiffAt (Loc.isOpen_invertibleMatrixSet.mem_nhds o)).differentiableAt (by simp)).comp s dm
    have d2 : DifferentiableAt ℝ (fun s : ℂ => ((√s.im : ℝ) : ℂ)) s :=
      ofRealCLM.differentiableAt.comp s (imCLM.differentiableAt.sqrt hs.ne')
    refine (d1.mul (d2.inv q1)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hs] with x hx
    have := b (mz x)
    rw [pointMatrix_val_of_im_pos hx] at this
    simp only [hu, this, div_eq_mul_inv]; rfl
  have c1 : HasDerivAt (fun t : ℝ => s + (t * s.im : ℝ)) (s.im • (1 : ℂ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s.im).ofReal_comp.const_add s
  have c2 : HasDerivAt (fun t : ℝ => (s.re : ℂ) + (s.im * Real.exp t : ℝ) * I) (s.im • I) 0 := by
    simpa using (((Real.hasDerivAt_exp 0).const_mul s.im).ofReal_comp.mul_const I).const_add (s.re : ℂ)
  have k1 := dR.hasFDerivAt.comp_hasDerivAt_of_eq 0 c1 (by simp)
  have k2 := dR.hasFDerivAt.comp_hasDerivAt_of_eq 0 c2 (by simp)
  have l1 := (hasDerivAt_lieAction_zero w UpperNilpotentMatrix f (g * jR w (mz s))).div_const ((√s.im : ℝ) : ℂ)
  have l2 := ((hasDerivAt_lieAction_zero w (single 0 0 1) f (g * jR w (mz s))).div_const ((√s.im : ℝ) : ℂ)).mul
    (((hasDerivAt_id (0 : ℝ)).div_const 2).neg.exp.ofReal_comp)
  have n1 := k1.unique (l1.congr_of_eventuallyEq (.of_forall fun t => by
    have i : (s + (t * s.im : ℝ)).im = s.im := by simp
    have : mz (s + (t * s.im : ℝ)) = mz s * matrixExpGL UpperNilpotentMatrix t := Units.ext (by
      rw [Units.val_mul, pointMatrix_val_of_im_pos (i ▸ hs), pointMatrix_val_of_im_pos hs, exp_N]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply]
      ring)
    simp only [hu, Function.comp, this, i, map_mul, mul_assoc]))
  have n2 := k2.unique (l2.congr_of_eventuallyEq (.of_forall fun t => by
    have i : ((s.re : ℂ) + (s.im * Real.exp t : ℝ) * I).im = s.im * Real.exp t := by simp [-ofReal_exp]
    have : mz ((s.re : ℂ) + (s.im * Real.exp t : ℝ) * I) = mz s * matrixExpGL (single 0 0 1) t := Units.ext (by
      rw [Units.val_mul, pointMatrix_val_of_im_pos (by rw [i]; positivity), pointMatrix_val_of_im_pos hs, exp_A]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, -ofReal_exp])
    simp only [hu, Function.comp, this, i]
    simp only [map_mul, mul_assoc, Pi.mul_apply, Pi.neg_apply, id, Real.sqrt_mul hs.le, ← Real.exp_half,
      Real.exp_neg, ofReal_mul, ofReal_inv, div_eq_mul_inv, mul_inv]))
  have z := congrFun (congrArg Subtype.val (lo_zero w h hf)) (g * jR w (mz s))
  rw [Lo, S_eq] at z
  simp [hf] at z
  rw [map_smul, real_smul] at n1 n2
  simp [expG_zero] at n2
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨dR, mul_left_cancel₀ (ofReal_ne_zero.2 hs.ne') ?_⟩
  rw [smul_eq_mul, mul_left_comm, n1, n2]
  linear_combination (2 * (√s.im : ℝ) : ℂ)⁻¹ * z - (2 * (√s.im : ℝ) : ℂ)⁻¹ * f.1 (g * jR w (mz s)) * I_mul_I
end SolubleTowers.H.WeightOneLieAction
namespace SolubleTowers.H
open WeightOneLieAction AutomorphicRepresentationsGL
theorem in2 (hE : HkE) (hL : ExistsLevelSubgroup) : FiniteVectorHeckeData := WeightOneLieAction.in2 hE hL
theorem in1 : WeightOneHolomorphy := by
  intro F _ _ _ π hu h o
  obtain ⟨f, h0, hf⟩ := par h o
  refine ⟨f.1, KFiniteVectors.HarishChandraIrreducibility.mem_FS.1 f.2, fun e => h0 (Subtype.ext e), hol1 h hf, fun g z w hz s hs => ?_⟩
  refine ((differentiableAt_weight_one_pointMatrix w h (hf w) ((Function.update (fun u => mz (z u)) w 1, 1), g) hs).div_const
    (∏ u ∈ Finset.univ.erase w, ((√(z u).im : ℝ) : ℂ))).differentiableWithinAt.congr (fun x _ => ?_) ?_ <;>
  · rw [cl, pow_one, div_div, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w), Function.update_self]
    congr 1
    · refine congrArg f.1 (Prod.ext (Prod.ext (funext fun u => ?_) (mul_one _).symm) (mul_one _).symm)
      show _ = _ * Pi.mulSingle (M := fun _ => GL (Fin 2) ℝ) w _ u
      by_cases e : u = w
      · subst e; simp
      · simp [e]
    · congr 1
      exact Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
end SolubleTowers.H
end
end
