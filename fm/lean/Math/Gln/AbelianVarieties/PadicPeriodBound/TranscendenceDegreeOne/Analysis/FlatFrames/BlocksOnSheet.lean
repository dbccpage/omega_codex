import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.FlatFrames.AnalyticBounds
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.ShearsAndPermutations
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.DividedPowerSeries
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.CoefficientBound
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.GenericFixedRing
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.RankLemmas

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms (tc zc rc rq pt)
open MvPowerSeries (coeff)
local notation "𝔱" => (2 * Real.pi * Complex.I : ℂ)
section
variable {n : ℕ} {ι Γ σ S : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] [Fintype σ] [DecidableEq σ] [CommRing S] (e : Fin n → ℕ)
def sheetBlockHom (ι Γ : Type) [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] : (Γ → Matrix ι ι (PS n ℂ)) →+* Matrix (ι × Γ × ExponentBox₅ e) (ι × Γ × ExponentBox₅ e) ℂ :=
  (blockMatrixHom ((blockMatrixHom (jH e) Γ).comp (diagonalRingHom Γ _)) ι).comp piRingEquiv.symm.toRingHom
theorem sheetBlockHom_apply (t : Γ → Matrix ι ι (PS n ℂ)) (y x) : sheetBlockHom e ι Γ t y x = if y.2.1 = x.2.1 then jm e (t y.2.1 y.1 x.1) y.2.2 x.2.2 else 0 := by
  change jH e (diagonal (fun s => t s y.1 x.1) y.2.1 x.2.1) y.2.2 x.2.2 = _
  rw [diagonal_apply]; split_ifs; exacts [rfl, by simp]
theorem sheetBlockHom_smul_C (t : Matrix ι ι ℂ) (F : PS n ℂ) : sheetBlockHom e ι Γ (fun _ => F • t.map .C) = t ⊗ₖ ((1 : Matrix Γ Γ ℂ) ⊗ₖ jm e F) := by
  ext y x
  simp only [sheetBlockHom_apply, kroneckerMap_apply, one_apply, Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm F, jm, mul_assoc, MvPowerSeries.coeff_C_mul]
  split_ifs <;> simp
theorem pairing_dividedPowers_eq_pairing_map (F : MvPowerSeries σ S) (P : MvPolynomial σ ℤ) : pr (dv F) P = MumfordTateTateForms.LU.pr (P.map (Int.castRingHom S)) F := by
  induction P using MvPolynomial.induction_on' with
  | monomial d a => rw [pairing_monomial₂, MvPolynomial.map_monomial, MumfordTateTateForms.LU.seriesPairing_monomial, zsmul_eq_mul]; rfl
  | add p q a b => rw [map_add, map_add, MumfordTateTateForms.LU.seriesPairing_add, a, b]
theorem analyticAt_exp_character {s : ℕ} (u : Fin s → ℂ) (p) : AnalyticAt ℂ (fun p : (Fin n → ℂ) × (Fin s → ℂ) => Complex.exp (𝔱 * (u ⬝ᵥ p.2))) p :=
  (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_pi_iff.1 analyticAt_snd i))).cexp'
theorem zetaP {N : ℕ} [NeZero N] (t : ℤ) : MumfordTateTateForms.ee (1 / N) ^ (t : ZMod N).val = Complex.exp (𝔱 * (t / N)) := by
  have N0 : (N : ℂ) ≠ 0 := NeZero.ne _
  have a : ((t : ZMod N).val : ℂ) = t - N * (t / N : ℤ) := by
    rw [← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]; push_cast; rfl
  rw [MumfordTateTateForms.ee, ← Complex.exp_nat_mul, a, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(t / N), by push_cast; field_simp; ring⟩
def IsLowPolynomial (H : ℝ) (p : MvPolynomial σ ℂ) : Prop := p.totalDegree ≤ 1 ∧ ∀ d, ‖p.coeff d‖ ≤ H
theorem IsLowPolynomial.add {H H' : ℝ} {p q : MvPolynomial σ ℂ} (a : IsLowPolynomial H p) (b : IsLowPolynomial H' q) : IsLowPolynomial (H + H') (p + q) :=
  ⟨(p.totalDegree_add q).trans (max_le a.1 b.1), fun d => (norm_add_le _ _).trans (add_le_add (a.2 d) (b.2 d))⟩
theorem exists_isLowPolynomial_of_degree_le_one (p : ι → MvPolynomial σ ℂ) (h : ∀ i, p i ∈ MvPolynomial.restrictTotalDegree σ ℂ 1) : ∃ H, 0 ≤ H ∧ ∀ i, IsLowPolynomial H (p i) :=
  ⟨∑ i, ∑ d ∈ (p i).support, ‖(p i).coeff d‖, by positivity, fun i => ⟨(MvPolynomial.mem_restrictTotalDegree _ _ _).1 (h i), fun d =>
    le_trans (by
      by_cases m : d ∈ (p i).support
      · exact Finset.single_le_sum (f := fun d => ‖(p i).coeff d‖) (fun _ _ => norm_nonneg _) m
      · rw [MvPolynomial.notMem_support_iff.1 m, norm_zero]; positivity)
      (Finset.single_le_sum (f := fun i => ∑ d ∈ (p i).support, ‖(p i).coeff d‖) (fun _ _ => by positivity) (Finset.mem_univ i))⟩⟩
theorem exists_isLowPolynomial_nilpotent {g : ℕ} (δ : ℕ) (m : SignedMove) (B : Mx g ℤ) (μ : Fin (g + g) → MvPolynomial σ ℂ) (h : ∀ i, μ i ∈ MvPolynomial.restrictTotalDegree σ ℂ 1) :
    ∃ H, 0 ≤ H ∧ ∀ (J : ℕ) [NeZero J] (y x : LtJ g δ J), IsLowPolynomial H (m.nil B μ y x) := by
  have f : ∀ μ : Fin (g + g) → MvPolynomial σ ℂ, (∀ i, μ i ∈ MvPolynomial.restrictTotalDegree σ ℂ 1) → ∀ r r' : LetterRow g δ, fill μ r r' ∈ MvPolynomial.restrictTotalDegree σ ℂ 1 :=
    fun μ h r r' => sum_mem fun _ _ => sum_mem fun a _ => by split_ifs; exacts [h a, zero_mem _]
  induction m with
  | nil => exact ⟨0, le_rfl, fun J _ y x => by simp [nil_nil, IsLowPolynomial]⟩
  | cons a m i =>
    obtain ⟨H, H0, i⟩ := i
    have h' : ∀ s, (μ ᵥ* B.map (↑)) s ∈ MvPolynomial.restrictTotalDegree σ ℂ 1 := fun s => by
      rw [vecMul, dotProduct]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_apply, ← zsmul_eq_mul']; exact zsmul_mem (h t) _
    obtain ⟨H', H1, i'⟩ := exists_isLowPolynomial_of_degree_le_one (fun r : LetterRow g δ × LetterRow g δ => a.1 • (fill μ r.1 r.2 + fill (μ ᵥ* B.map (↑)) r.2 r.1)) fun r =>
      zsmul_mem (Submodule.add_mem _ (f _ h r.1 r.2) (f _ h' r.2 r.1)) a.1
    refine ⟨H' + H, by positivity, fun J _ y x => ?_⟩
    rw [nil_cons, Matrix.add_apply, Matrix.smul_apply, arr]
    refine .add ?_ (i J y x)
    split_ifs; exacts [i' (_, _), by simp [IsLowPolynomial, H1]]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
namespace Cx
variable (v : Win c.F) (m : SignedMove) (j : ℕ) {S : Type} [CommRing S]
def Tm (B M : Mx g ℤ) : Matrix ((P v).ι j) ((P v).ι j) (MvPolynomial (Fin (g + g)) ℤ) := tq v j (m.sh B (M.map (↑) *ᵥ MvPolynomial.X))
theorem shearPolynomialMatrix_map (B M) (f : MvPolynomial _ ℤ →+* S) : (Tm v m j B M).map f = tq v j (m.sh B (M.map (↑) *ᵥ fun i => f (.X i))) := by
  rw [Tm, affineActionMatrix_map, sh_map]; congr 2; ext i; simp [mulVec, dotProduct]
def exP (x : c.FlatFrameBlockIndex j) : Matrix (c.Fx.ι j) (c.Fx.ι j) ℂ :=
  (card (c.FlatFrameBlockIndex j) : ℂ)⁻¹ • CharacterBlockMatrix (MumfordTateTateForms.ee (1 / (l ^ c.ν j : ℕ))) ((-8 : c.Zn j) • Φ.E.map (↑)) (fun μ => c.pm ℂ (m.sh Φ.E μ)) x
variable {v m j} (ok : m.IsAdmissibleMove δ) (i : m.LettersInRange δ (c.J j))
theorem isPrimitiveRoot_exp_inv_level (j) : IsPrimitiveRoot (MumfordTateTateForms.ee (1 / (l ^ c.ν j : ℕ))) (l ^ c.ν j) := isPrimitiveRoot_exp_one_div (NeZero.ne _)
theorem ex_le (x y y') : ‖exP (c := c) m j x y y'‖ ≤ 1 := by
  rw [exP, Matrix.smul_apply, norm_smul, norm_inv, Complex.norm_natCast, CharacterBlockMatrix, Matrix.sum_apply]
  refine inv_mul_le_one_of_le₀ ((norm_sum_le_of_le _ (n := fun _ => 1) fun μ _ => ?_).trans (by simp)) (by positivity)
  rw [Matrix.smul_apply, norm_smul, norm_pow, (isPrimitiveRoot_exp_inv_level j).norm'_eq_one (NeZero.ne _), one_pow, one_mul, pm, mx]
  split_ifs <;> simp
theorem shearPolynomialMatrix_degree_norm_le {B M : Mx g ℤ} {H : ℝ} (H0 : 0 ≤ H) (h : ∀ y x : c.LevelRowIndex j, IsLowPolynomial H (m.nil B (M.map (↑) *ᵥ MvPolynomial.X : _ → MvPolynomial _ ℂ) y x)) {w} (we : w = c.wt (Rc.pw v 1) j) (y x p)
    (e : p = ((Tm v m j B M).map (MvPolynomial.map (Int.castRingHom ℂ))) y x) :
    p.totalDegree ≤ w ∧ ∑ d ∈ p.support, ‖p.coeff d‖ ≤ ((card (c.LevelEntryIndex j) + 1) * (card (Fin (g + g)) + 1) * (1 + H)) ^ w := by
  subst e
  have d : x.mo.degree ≤ w := by
    rw [we, show Rc.pw v 1 = fun j => (v j).p.1 from funext fun _ => pow_one _, Finsupp.degree_eq_sum]
    exact le_trans (Finset.sum_le_sum fun s _ => Nat.le_mul_of_pos_left _ (pow_pos (v j).p.2.pos _)) x.2
  obtain ⟨p, q⟩ := MumfordTateTateForms.LU.co_le (fun (y : c.LevelEntryIndex j × Fin (2 * k)) e => big (m.sh B (M.map (↑) *ᵥ MvPolynomial.X) : c.LevelAffineMap j _) y.1 e) (fun y e => (e, y.2))
    (le_add_of_nonneg_right H0) (fun y e => by
      change IsLowPolynomial _ (((1 : Matrix _ _ _) y.1.1 e.1 + _) * (1 : Matrix _ _ _) y.1.2 e.2)
      rw [one_apply (i := y.1.2)]; split_ifs
      · rw [mul_one]; refine .add ?_ (h _ _)
        rw [one_apply]; split_ifs; exacts [⟨by simp, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp⟩, by simp [IsLowPolynomial]]
      · simp [IsLowPolynomial, add_nonneg, H0]) x.mo y.mo (((Tm v m j B M).map (MvPolynomial.map (Int.castRingHom ℂ))) y x) (by
      rw [shearPolynomialMatrix_map]; simp [tq, Rc.affM, matP, MumfordTateTateForms.AW.aff, SignedMove.sh, Aff.lin])
  exact ⟨p.trans d, q.trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (le_add_of_nonneg_left (Nat.cast_nonneg _))) (by linarith)) d)⟩
theorem exists_isLowPolynomial_nil (B M : Mx g ℤ) : ∃ H, 0 ≤ H ∧ ∀ (J : ℕ) [NeZero J] (y x : LtJ g δ J), IsLowPolynomial H (m.nil B (M.map (↑) *ᵥ MvPolynomial.X : _ → MvPolynomial _ ℂ) y x) :=
  exists_isLowPolynomial_nilpotent δ m B _ fun s => by
    rw [mulVec, dotProduct]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_apply, ← zsmul_eq_mul]; exact zsmul_mem ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (MvPolynomial.totalDegree_X t).le) _
include ok i
theorem oneP (B M) : OneP (Tm v m j B M) := ⟨by rw [shearPolynomialMatrix_map]; simp [sh_zero, affineActionMatrix_one, ← Pi.zero_def], by
  erw [shearPolynomialMatrix_map (f := (Vl.sh (k := ℤ)).toRingHom)]
  rw [shearPolynomialMatrix_map, shearPolynomialMatrix_map, ← affineActionMatrix_mul, ← sh_add ok i, ← mulVec_add]; congr 3; ext1 s; simp [Vl.sh, add_comm]⟩
theorem permMatrix_shear_add (μ μ' : c.FlatFrameBlockIndex j) : c.pm S (m.sh Φ.E (μ + μ')) = c.pm S (m.sh Φ.E μ) * c.pm S (m.sh Φ.E μ') := by
  rw [add_comm μ, sh_add ok i, permutationMatrix_mul_of_isUnit (sh_unit ok i) (sh_unit ok i)]
theorem ex_idem : CompleteOrthogonalIdempotents (exP (c := c) m j) := characterBlocks_completeOrthogonalIdempotents (isPrimitiveRoot_exp_inv_level j)
  (by rw [← one_mul (Φ.E.map _), ← smul_mul_assoc, ← Algebra.algebraMap_eq_smul_one]
      exact ((unit8 j).neg.map _).mul (c.E_unit.map (Int.castRingHom _).mapMatrix)) (permMatrix_shear_add ok i) (by rw [sh_zero, pm_one]) (inv_mul_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero))
theorem ex_mul (x μ) : exP m j x * c.pm ℂ (m.sh Φ.E μ) = MumfordTateTateForms.ee (1 / (l ^ c.ν j : ℕ)) ^ (8 • x ⬝ᵥ Φ.E.map (↑) *ᵥ μ).val • exP m j x := by
  rw [exP, Matrix.smul_mul, characterBlock_mul (isPrimitiveRoot_exp_inv_level j).pow_eq_one (permMatrix_shear_add ok i), smul_comm, smul_mulVec, dotProduct_smul, neg_dotProduct, smul_dotProduct,
    neg_smul_neg, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
theorem ex_rk (B : Finset (c.FlatFrameBlockIndex j)) : (∑ x ∈ B, exP m j x).rank * card (c.FlatFrameBlockIndex j) ≤ B.card * card (c.Fx.ι j) := by
  have u := fun μ : c.FlatFrameBlockIndex j => coe_toUnit_of_isUnit (sh_unit (C := Bool × Fin (c.J j)) (B := Φ.E) (μ := μ) ok i)
  let s : Multiplicative (c.FlatFrameBlockIndex j) →* (c.AffineMapsAtLevel j)ˣ := MonoidHom.mk' (fun μ => PeriodBoundGradedLattices.unitOrOne₂ (m.sh Φ.E μ.toAdd)) fun a b => Units.ext (by
    rw [Units.val_mul, u, u, u, toAdd_mul, sh_add ok i])
  obtain ⟨T, _, e, h⟩ := free_fac (c.eF j) s ((injective_iff_map_eq_one s).2 fun a b =>
    show a.toAdd = 0 from sh_inj ok i c.E_unit ((u a.toAdd).symm.trans (congrArg Units.val b)))
  have q : ∀ x, (exP (c := c) m j x).rank ≤ card T := fun x => by
    obtain ⟨U, C, q⟩ := h ℂ (exP m j x) _ fun μ => ex_mul ok i x μ
    rw [q]; exact (rank_mul_le_right U C).trans (rank_le_card_height C)
  rw [← e, ← mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  induction B using Finset.cons_induction with
  | empty => simp
  | cons x B n a => rw [Finset.sum_cons, Finset.card_cons, add_mul, one_mul, add_comm (B.card * _)]; exact (MumfordTateTateForms.N.rk_add _ _).trans (add_le_add (q x) a)
variable (v) in
def b₁ : (c.FlatFrameBlockIndex j → SS (g + g) n) →+* Matrix ((FrameProductIndex v).ι j) ((FrameProductIndex v).ι j) (PS n ℂ) :=
  blkH ((ex_idem ok i).map (MvPowerSeries.C (σ := Fin n)).mapMatrix) ((oneP ok i Φ.E Φ.E⁻¹).hs _)
theorem b₁_eq (G) : b₁ v ok i G = ∑ x, (exP m j x).map MvPowerSeries.C ⊗ₖ (oneP (v := v) ok i Φ.E Φ.E⁻¹).hs _ (G x) := rfl
theorem b₁_C (a : c.FlatFrameBlockIndex j → ℂ) (F : PS n ℂ) (G : MvPowerSeries _ ℂ) : b₁ v ok i (fun x => .C (F * .C (a x)) * MvPowerSeries.map MvPowerSeries.C G) =
    F • ((∑ x, a x • exP m j x) ⊗ₖ (oneP (v := v) ok i Φ.E Φ.E⁻¹).hs _ G).map MvPowerSeries.C := by
  have e := fun s : PS n ℂ => show (oneP (v := v) ok i Φ.E Φ.E⁻¹).hs _ (.C s) = _ from (oneP ok i _ _).C s
  refine (b₁_eq ok i _).trans ((Finset.sum_congr rfl fun x _ => by rw [map_mul, e, ← OneP.hs_map]).trans ?_)
  ext1 y x
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, map_apply, smul_eq_mul, map_mul, map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable (v) (o : BoxSides c.b (Fin n))
def bt : (c.Gx.ι j × c.FlatFrameBlockIndex j → SS (g + g) n) →+* Matrix ((FrameJetIndex v o).ι j) ((FrameJetIndex v o).ι j) ℂ :=
  (sheetBlockHom (o.e j) _ _).comp (Pi.ringHom fun σ => (b₁ v ok i).comp (Pi.ringHom fun x => Pi.evalRingHom _ (σ, x)))
theorem blockMatrix_C_mul_map_C (a : c.FlatFrameBlockIndex j → ℂ) (F : PS n ℂ) (G : MvPowerSeries _ ℂ) : bt v ok i o (fun b => .C (F * .C (a b.2)) * MvPowerSeries.map MvPowerSeries.C G) =
    ((∑ x, a x • exP m j x) ⊗ₖ (oneP (v := v) ok i Φ.E Φ.E⁻¹).hs _ G) ⊗ₖ ((1 : Matrix (c.Gx.ι j) _ ℂ) ⊗ₖ jm (o.e j) F) :=
  (congrArg (sheetBlockHom (o.e j) _ _) (funext fun _ => b₁_C ok i a F G)).trans (sheetBlockHom_smul_C _ _ _)
theorem blockMatrix_const_eq_kronecker (F) : bt v ok i o (fun _ => .C F) = (1 : Matrix ((FrameProductIndex v).ι j) _ ℂ) ⊗ₖ ((1 : Matrix (c.Gx.ι j) _ ℂ) ⊗ₖ jm (o.e j) F) := by
  simpa [(ex_idem ok i).complete] using blockMatrix_C_mul_map_C v ok i o 1 F 1
theorem rank_block_indicator_mul_card_le (B : Finset (c.FlatFrameBlockIndex j)) : (bt v ok i o fun b => if b.2 ∈ B then 1 else 0).rank * card (c.FlatFrameBlockIndex j) ≤ B.card * card ((FrameJetIndex v o).ι j) := by
  have e := blockMatrix_C_mul_map_C v ok i o (fun x => if x ∈ B then 1 else 0) 1 1
  simp only [map_one, mul_one, one_mul, apply_ite MvPowerSeries.C, map_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] at e
  rw [e, MumfordTateTateForms.N.rk_kron, MumfordTateTateForms.N.rk_kron, card_prod, card_prod, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc B.card, ← mul_assoc (rank 1), mul_comm (_ * _) (card _), ← mul_assoc]
  exact Nat.mul_le_mul (ex_rk ok i B) (Nat.mul_le_mul (rank_le_card_height _) (rank_le_card_height _))
theorem blockMatrix_character_eq_kronecker (lam : ℕ → Fin (g + g) → ℤ) : bt v ok i o (fun b => bi (px b.2) fun p => Complex.exp (𝔱 * (zc (lam j) ⬝ᵥ p.2))) =
    both v ℂ (shE m fun j => Φ.E⁻¹ *ᵥ lam j) j ⊗ₖ (1 : Matrix ((c.Gx.mul o.ix).ι j) _ ℂ) := by
  have a : ∀ x, (bi (n := n) x fun p => Complex.exp (𝔱 * (zc (lam j) ⬝ᵥ p.2))) =
      .C (1 * .C (Complex.exp (𝔱 * (zc (lam j) ⬝ᵥ x)))) * MvPowerSeries.map MvPowerSeries.C (tc fun y => Complex.exp (zc (lam j) ⬝ᵥ y)) := fun x =>
    MvPowerSeries.ext fun d => by
      rw [bi_coeff (analyticAt_exp_character _ _), MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, one_mul, ← map_mul, ← MumfordTateTateForms.coeff_taylorSeries_const_mul, ← MumfordTateTateForms.taylorSeries_const₂]
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, mul_add, Complex.exp_add, mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero]
  have s : ∀ (S C : Type) [CommRing S] (μ : Fin (g + g) → ℤ), (Aff.lin ((1 + m.nil Φ.E μ).map (↑)) : Aff (c.LevelRowIndex j) C S) = m.sh Φ.E (fun s => (μ s : S)) := fun S C _ μ =>
    congrArg Aff.lin (congrArg Aff.a (sh_map (C := C) (δ := δ) (J := c.J j) (m := m) (B := Φ.E) (μ := μ) (Int.castRingHom S)))
  simp only [a]
  rw [blockMatrix_C_mul_map_C v ok i o fun x => Complex.exp (𝔱 * (zc (lam j) ⬝ᵥ px x)), show jm (o.e j) (1 : PS n ℂ) = 1 from (jH _).map_one, one_kronecker_one, both, s, s]
  congr 2
  · rw [← one_mul (c.pm ℂ _), ← (ex_idem ok i).complete, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have q : Φ.E.map (↑) *ᵥ (fun s => ((Φ.E⁻¹ *ᵥ lam j) s : c.Zn j)) = fun s => (lam j s : c.Zn j) := funext fun s => by
      refine ((Int.castRingHom (c.Zn j)).map_mulVec Φ.E _ s).symm.trans ?_
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 c.E_unit), one_mulVec]; rfl
    rw [ex_mul ok i, q, show (8 • x ⬝ᵥ fun s => (lam j s : c.Zn j)) = (∑ s, lam j s * ((8 • x) s).val : ℤ) by simp [dotProduct, mul_comm], zetaP]
    refine congrArg (fun u => Complex.exp (𝔱 * u) • _) ?_
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [px, rc, pt, zc, Int.cast_mul, Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, mul_div_assoc]
  · refine .trans (?_ : _ = (Tm v m j Φ.E Φ.E⁻¹).map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (zc (lam j)))) ?_
    · ext y x; exact (pairing_dividedPowers_eq_pairing_map _ _).trans ((MumfordTateTateForms.LU.seriesPairing_taylorSeries_exp _ _).trans (MvPolynomial.eval_map _ _ _))
    · rw [shearPolynomialMatrix_map]; congr 2; ext s; simp [mulVec, dotProduct, zc]
theorem norm_blockMatrix_entry_le {H : ℝ} (H0 : 0 ≤ H) (h : ∀ y x : c.LevelRowIndex j, IsLowPolynomial H (m.nil Φ.E (Φ.E⁻¹.map (↑) *ᵥ MvPolynomial.X) y x)) (G) (M : ℝ) (M0 : 0 ≤ M) {w} (we : w = c.wt (Rc.pw v 1) j)
    (b : ∀ b (d : _ →₀ ℕ) (i : _ →₀ ℕ), d.degree ≤ w → (∀ s, i s < o.e j s) → ‖coeff i (coeff d (G b))‖ ≤ M) (y x) :
    ‖bt v ok i o G y x‖ ≤ card (c.FlatFrameBlockIndex j) * (((card (c.LevelEntryIndex j) + 1) * (card (Fin (g + g)) + 1) * (1 + H)) ^ w * (w + 1) ^ w * M) := by
  refine (congrArg norm (sheetBlockHom_apply _ _ y x)).trans_le ?_
  rw [jm, MvPowerSeries.coeff_mul_monomial]
  split_ifs
  any_goals rw [norm_zero]; positivity
  change ‖coeff _ (b₁ v ok i _ y.1 x.1) * 1‖ ≤ _
  rw [mul_one, b₁_eq, Matrix.sum_apply, map_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine norm_sum_le_of_le _ fun s _ => ?_
  rw [kroneckerMap_apply, map_apply, MvPowerSeries.coeff_C_mul, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (ex_le _ _ _)).trans ?_
  obtain ⟨p, q⟩ := shearPolynomialMatrix_degree_norm_le H0 h we y.1.2 x.1.2 _ rfl
  refine le_trans (le_of_eq ?_) (MumfordTateTateForms.LU.norm_coeff_seriesPairing_le _ (G (y.2.1, s)) _ p q M0 fun d' a =>
    b _ d' (mon y.2.2 - mon x.2.2) a fun s => (Nat.sub_le _ _).trans_lt (y.2.2 s).2)
  rw [map_apply, MvPolynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom _), ← pairing_dividedPowers_eq_pairing_map]; rfl
end Cx

end TranscendenceDegreeOne.E
