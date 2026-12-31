import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.IntegralModuleValues
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.DigitMatrices
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.AllLaws

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MvPolynomial hiding funext
open Vl
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open Lg BoxFamily MumfordTateTateForms.AW
theorem sum_pow_mem {R σ : Type} [CommRing R] [Fintype σ] {I : Ideal R} {a N : ℕ} (u f : σ → R) (h : ∀ i, f i ^ a ∈ I) (l : card σ * a < N) : (∑ i, u i * f i) ^ N ∈ I :=
  I.pow_mem_of_pow_mem (Ideal.span_le.2 (by
    rintro _ ⟨i, -, rfl⟩
    exact (mul_pow (u i) _ _).symm.subst (motive := (· ∈ I)) (I.mul_mem_left _ (I.pow_mem_of_pow_mem (h i) a.le_succ)))
    (Ideal.sum_pow_mem_span_pow Finset.univ (fun i => u i * f i) a)) l
theorem blockMatrixSubstitutionHom_diagonal {𝔞 R ι μ : Type} [CommRing 𝔞] [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (r : 𝔞 →+* Matrix μ μ R) (w : ι → ℤ) :
    blockMatrixSubstitutionHom r (diagonal fun s => (w s : 𝔞)) = diagonal fun z => (w z.1 : R) := by
  have := blockSubst_intCast_eq_kronecker r (diagonal w)
  rw [diagonal_map (map_zero _), diagonal_map (map_zero _), ← diagonal_one, diagonal_kronecker_diagonal] at this
  exact this.trans (by simp)
section
variable {X Y : Type} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]
theorem map_iteratedMean_of_isometry {f : X → Y} (h : Iso f) (u : ℕ → X) (N) : f (sN u N) = sN (fun i => f (u i)) N := (h.2.1 _ _).trans (congrArg _ (by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact (h.2.2 _ _).trans (congr_left_arg (· ⊞₂ ·) ih)))
theorem iteratedMean_mem_of_convex {K : Set X} (h : IsClosedUnderAddSmul K) {u : ℕ → X} (m : ∀ i, u i ∈ K) (N) : sN u N ∈ K := h.2.1 _ _ (by
  induction N with
  | zero => exact h.1
  | succ N ih => exact h.2.2 _ ih _ (m N))
end
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {j r : ℕ} {R : Type} [CommRing R]
abbrev LevelPolynomialType (c : Rc A 𝕂 k ℛ 𝒞) (j : ℕ) (R : Type) [CommRing R] := Pu (2 * k) (c.LevelEntryIndex j) R
variable (v j R) in
structure InducedPolynomialMap where
  𝔟 : Type
  [ring : CommRing 𝔟]
  ρ : c.LevelPolynomialType j R →+* 𝔟
  r : 𝔟 →+* Matrix ((WindowMonomialIndex v).ι j) ((WindowMonomialIndex v).ι j) R
  L : c.LevelPolynomialType j R →ₗ[R] (WindowMonomialIndex v).ι j → R
  mul : ∀ p p', L (p * p') = r (ρ p) *ᵥ L p'
attribute [instance] InducedPolynomialMap.ring
abbrev InducedPolynomialMap.M (p : InducedPolynomialMap v j R) : Matrix ((WindowMonomialIndex v).ι j) ((WindowMonomialIndex v).ι j) R := cy Pm.mo p.L
abbrev InducedPolynomialMap.comp (p : InducedPolynomialMap v j R) (α : c.LevelPolynomialType j R →ₐ[R] c.LevelPolynomialType j R) : InducedPolynomialMap v j R :=
  { 𝔟 := p.𝔟, ρ := p.ρ.comp α.toRingHom, r := p.r, L := p.L ∘ₗ α.toLinearMap, mul := fun a b => (congrArg p.L (map_mul α a b)).trans (p.mul _ _) }
theorem InducedPolynomialMap.M_comp (p : InducedPolynomialMap v j R) {α} (h : PreservesWeight (v j).p.1 α) : (p.comp α).M = p.M * matP _ _ α := Matrix.ext fun y e => (monomialMatrix_mul_apply monomialExponent_injective _ _ (on_mo h e) y).symm
variable (v j R) in
abbrev prE : InducedPolynomialMap v j R where
  𝔟 := (WindowMonomialIndex v).ι j → R
  ρ := Pi.ringHom fun s => (aeval fun y => ((s.1 y : ℕ) : R)).toRingHom
  r := diagonalRingHom _ _
  L := evL R Pm.mo
  mul p p' := funext fun s => (map_mul (aeval fun y => ((s.1 y : ℕ) : R)) p p').trans (mulVec_diagonal (fun s : (WindowMonomialIndex v).ι j => aeval (fun y => ((s.1 y : ℕ) : R)) p) (evL R Pm.mo p') s).symm
abbrev Dg (c : Rc A 𝕂 k ℛ 𝒞) (j : ℕ) := c.LevelEntryIndex j × Fin (2 * k) → ℕ
def jmR (b : c.Dg j → c.LevelPolynomialType j R) : Matrix ((WindowMonomialIndex v).ι j) ((WindowMonomialIndex v).ι j) R := fun s s' => if indexDigit s = indexDigit s' then (b (indexDigit s) * monomial (res s') 1).coeff (res s) else 0
theorem sum_mulMatrix_mul_coeff_digit_residue (b p : c.Dg j → c.LevelPolynomialType j R) (s : (WindowMonomialIndex v).ι j) : ∑ s', jmR b s s' * (p (indexDigit s')).coeff (res s') = (b (indexDigit s) * p (indexDigit s)).coeff (res s) := by
  refine Eq.trans ?_ (low_sum (mo := fun s' : {s' : (WindowMonomialIndex v).ι j // indexDigit s = indexDigit s'} => res s'.1) (fun a a' e => Subtype.ext (eq_of_digit_eq_of_res_eq (a.2.symm.trans a'.2) e))
    (lcoeff R (res s) ∘ₗ LinearMap.mulLeft R (b (indexDigit s))) (p (indexDigit s)) fun t _ => or_iff_not_imp_right.2 fun z => ?_)
  · simp only [jmR, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.sum_subtype _ (p := fun s' => indexDigit s = indexDigit s') (by simp)]
    exact Finset.sum_congr rfl fun a _ => by rw [← a.2, mul_comm]; rfl
  have l := (le_of_coeff z).1
  obtain ⟨a, e⟩ := lower_property s (Finsupp.equivFunOnFinite.symm fun y => pw v (2 * k - 1 - y.2) j * indexDigit s y + t y) fun y =>
    (Nat.add_le_add_left (l y) _).trans_eq (Nat.div_add_mod _ _)
  have e : ∀ y, (a.1 y : ℕ) = pw v (2 * k - 1 - y.2) j * indexDigit s y + t y := fun y => DFunLike.congr_fun e y
  have o := fun y => (l y).trans_lt (res_lt s y)
  exact ⟨⟨a, funext fun y => by rw [indexDigit.eq_1 a, e, Nat.mul_add_div (Nat.zero_lt_of_lt (o y)), Nat.div_eq_of_lt (o y), add_zero]⟩,
    Finsupp.ext fun y => (congr_left_arg HMod.hMod (e y)).trans ((Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt (o y)))⟩
theorem jetMulMatrix_C (w : c.Dg j → R) : jmR (v := v) (fun d => MvPolynomial.C (w d)) = diagonal fun s => w (indexDigit s) := Matrix.ext fun s s' => by
  rw [jmR, C_mul_monomial, coeff_monomial, diagonal_apply]
  by_cases e : s = s'
  · simp [e]
  · rw [if_neg e]; split_ifs with a a'; exacts [(e (eq_of_digit_eq_of_res_eq a a'.symm)).elim, rfl, rfl]
variable (v j R) in
abbrev prJ : InducedPolynomialMap v j R where
  𝔟 := c.Dg j → c.LevelPolynomialType j R
  ρ := Pi.ringHom fun d => (digitShift₂ v j R d).toRingHom
  r :=
    { toFun := jmR
      map_one' := jetMulMatrix_C 1
      map_zero' := Matrix.ext fun s s' => by rw [jmR, Pi.zero_apply, zero_mul]; exact ite_self _
      map_add' := fun a b => Matrix.ext fun s s' => by simp only [jmR, Matrix.add_apply, Pi.add_apply, add_mul]; split_ifs <;> simp
      map_mul' := fun a b => Matrix.ext fun s s' => Eq.trans (by simp only [jmR]; split_ifs <;> simp [mul_assoc])
        ((sum_mulMatrix_mul_coeff_digit_residue a (fun d => if d = indexDigit s' then b d * monomial (res s') 1 else 0) s).symm.trans
          (Finset.sum_congr rfl fun t _ => congrArg _ (apply_ite (fun p : c.LevelPolynomialType j R => p.coeff (res t)) _ _ _))) }
  L := jetL v j R
  mul p p' := funext fun s => (congrArg (fun p : c.LevelPolynomialType j R => p.coeff (res s)) (map_mul (digitShift₂ v j R (indexDigit s)) p p')).trans (sum_mulMatrix_mul_coeff_digit_residue (fun d => digitShift₂ v j R d p) (fun d => digitShift₂ v j R d p') s).symm
def rw₀ (e : c.LevelRowIndex j → R) (u : c.LevelEntryIndex j → R) (s : c.Co j) : R := ∑ y, e y * u (y, s)
theorem form_eq (u : c.LevelEntryIndex j → ℤ) (e) : form j u e = c.lin j (rw₀ e u) := by
  ext; simp only [form, lin, rw₀, Fintype.sum_prod_type_right, Finset.sum_mul]
variable (hr : r < 2 * k)
variable (R) in
def γ (e : c.LevelRowIndex j → ℤ) : c.Co j → c.LevelPolynomialType j R := rw₀ (e ·) fun y => X (y, ⟨r, hr⟩)
theorem γ_wt (q) (e) {N} {P : MvPolynomial (c.Co j) ℤ} (h : ∀ s, P.degreeOf s ≤ N) : av (γ R hr e) P ∈ weightedDegreeSubgroup R (MumfordTateTateForms.AW.wt q _) (q ^ r * (card (c.Co j) * N)) := by
  have F := isFiltration_weightedDegreeSubgroup (R := R) (MumfordTateTateForms.AW.wt (σ := c.LevelEntryIndex j) q (2 * k))
  have i : ∀ (a : ℤ) {d y}, y ∈ weightedDegreeSubgroup R (MumfordTateTateForms.AW.wt (σ := c.LevelEntryIndex j) q (2 * k)) d → (a : c.LevelPolynomialType j R) * y ∈ weightedDegreeSubgroup R (MumfordTateTateForms.AW.wt (σ := c.LevelEntryIndex j) q (2 * k)) d :=
    fun a _ _ h => by rw [← zsmul_eq_mul]; exact zsmul_mem h a
  rw [P.as_sum, map_sum]; simp only [evalAt_monomial₂]
  refine sum_mem fun d hd => i _ (F.1 ?_ (F.prod _ fun s _ => F.pow (a := q ^ r) (sum_mem fun y _ => i _ (X_mem_weightedDegreeSubgroup (MumfordTateTateForms.AW.wt (σ := c.LevelEntryIndex j) q (2 * k)) ((y, s), ⟨r, hr⟩))) _))
  rw [← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (Finset.sum_le_card_nsmul _ _ _ fun s _ => (monomial_le_degreeOf s hd).trans (h s))
variable (h : c.WindowInRange v) (o : c.CommutativeCoefficients₂ c.K.K) (e : ∀ j, c.LevelRowIndex j → ℤ)
abbrev Prs (v : Win c.F) (o : c.CommutativeCoefficients₂ c.K.K) := ∀ j, InducedPolynomialMap v j (o.𝔞 j)
variable {o} (p : Prs v o)
abbrev Prs.InducedMatrix₃ : Mat c.K.K ((WindowMonomialIndex v).mul o.ν) ((WindowMonomialIndex v).mul o.ν) := o.on (M := WindowMonomialIndex v) fun j => (p j).M
abbrev Prs.φ : PolynomialHomFamily (fun j => c.Co j) c.K.K ((WindowMonomialIndex v).mul o.ν) := fun j => ((blockMatrixSubstitutionHom (o.r j)).comp (p j).r).comp (av fun s => (p j).ρ (γ _ hr (e j) s))
include h
variable (o) in
theorem exists_intertwines_induced : ∃ M E, (((WindowMonomialIndex v).mul o.ν).Lil fun j => Set.ncard {z | E j z}) ∧ ∀ p : Prs v o, IntertwinesOnGoodColumns (c.bo (2 * k - 1 - r)).n M E (p.φ hr e) p.InducedMatrix₃ := by
  let d := fun j => c.sc 4 j * c.τ j ^ (c.C + 3)
  refine ⟨fun j P => thr (o.r j) (cy Pm.mo (monomialCoefficientMap₂ _ Pm.mo ∘ₗ LinearMap.mulLeft _ (av (γ _ hr (e j)) P))),
    fun j z => c.wt (pw v 1) j < ∑ y, pw v y.2 j * z.1.1 y + pw v (2 * k - 1) j * d j, (((thin h d ((c.sc_sc (c.C + 4) (r := 0) (i := 4) (i' := 2) (by first | omega | (have := c.lam_ge; omega))
      (by have := c.E_pos; omega)).lt.mono fun j a => by simpa [d, mul_assoc, ← pow_succ] using a.le)).mul o.ν).1).congr fun j => ?_, fun p => ?_⟩
  · rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← Nat.cast_mul, ← Set.ncard_prod, Set.prod_univ]; rfl
  filter_upwards [h.wt, h.eventually_windowPower_bounds₂ (2 * k - 1 - r), co_τ.lt, c.τ_top.eventually_ge_atTop 2, (c.sc_top (i := 4) (by first | omega | (have := c.lam_ge; omega))).eventually_gt_atTop 0,
    c.Q_top.eventually_gt_atTop 0] with j w b a t s q P dP y z E
  have u : (p.φ hr e j) P = thr (o.r j) ((p j).r ((p j).ρ (av (γ _ hr (e j)) P))) :=
    congrArg (fun t => thr (o.r j) ((p j).r t)) (polynomialValue_map _ _ _).symm
  rw [u, ← blockSubst_mul, ← blockSubst_mul]
  refine congrArg (o.r j · y.2 z.2) ((congrFun ((p j).mul _ _) y.1).symm.trans (monomialMatrix_mul_apply monomialExponent_injective (p j).L (LinearMap.mulLeft _ (av (γ _ hr (e j)) P)) (on_iff.2 ((isFiltration_weightedDegreeSubgroup _).1 ?_
    ((isFiltration_weightedDegreeSubgroup _).2.2 _ _ _ (γ_wt hr (v j).p.1 (e j) (N := c.ν₁ (2 * k - 1 - r) 1 j + 1) dP) _ (monomial_mem_weightedDegreeSubgroup _ (Pm.mo z.1) 1)))) y.1).symm)
  rw [wt_eq, add_comm]
  refine le_trans (Nat.add_le_add_left ?_ _) ((not_lt.1 E).trans_eq (w.1.trans w.2.symm))
  rw [show pw v (2 * k - 1) j = pw v r j * pw v (2 * k - 1 - r) j from (congrArg ((v j).p.1 ^ ·) (show 2 * k - 1 = r + (2 * k - 1 - r) by omega)).trans (pow_add _ _ _), mul_assoc]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul a.le (show c.ν₁ (2 * k - 1 - r) 1 j + 1 ≤ c.τ j * c.ν₁ (2 * k - 1 - r) 1 j from ?_)).trans
    (le_trans (le_of_eq (by simp only [ν₁, d]; ring)) (Nat.mul_le_mul_right _ b.1)))
  have : 0 < c.ν₁ (2 * k - 1 - r) 1 j := by positivity
  nlinarith
theorem q_ev : IsQuasiIsomorphism₂ (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => evM v j (c.F.L j) := .unit (.of_forall fun j => (alg h).ev j _ fun _ p _ => Nat.cast_ne_zero.2 p.ne')
omit h in
theorem on_int {t : ∀ j (R : Type) [CommRing R], Matrix ((WindowMonomialIndex v).ι j) ((WindowMonomialIndex v).ι j) R} (m : ∀ j R [CommRing R], (t j ℤ).map (Int.castRingHom R) = t j R) :
    (o.on (M := WindowMonomialIndex v) fun j => t j _) = fun j => t j (c.F.L j) ⊗ₖ (1 : Matrix (o.ν.ι j) (o.ν.ι j) (c.F.L j)) := funext fun j => by rw [← m, ← blockSubst_intCast_eq_kronecker (o.r j), m]
omit h in
theorem on_ev : Prs.InducedMatrix₃ (o := o) (fun j => prE v j _) = fun j => evM v j (c.F.L j) ⊗ₖ (1 : Matrix (o.ν.ι j) (o.ν.ι j) (c.F.L j)) := by
  rw [← on_int (t := evM v) fun j _ _ => evM_map v j _]; simp only [evM_eq]
omit h in
def Prs.F (y : c.K.S.X (WindowMonomialIndex v)) := c.K.S.op p.InducedMatrix₃ (c.K.S.cp 1 (inv _ (c.K.S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) fun j => evM v j _) y))
theorem Prs.F_ev (y) : p.F (c.K.S.op (ι := WindowMonomialIndex v) (κ := WindowMonomialIndex v) (fun j => evM v j _) y) = c.K.S.op p.InducedMatrix₃ (c.K.S.cp 1 y) := by rw [Prs.F, (inv_eq _ (op_bij _ (q_ev h))).2 rfl]
variable (q : IsQuasiIsomorphism₂ p.InducedMatrix₃)
include q
theorem Prs.F_iso : Iso p.F := by
  obtain ⟨η, a, b, -⟩ := (q_ev h).inv
  rw [show p.F = fun y => c.K.S.op p.InducedMatrix₃ (c.K.S.cp 1 (c.K.S.op η y)) from funext ((op_bij _ (q_ev h)).2.forall.2 fun y => by
    rw [p.F_ev h, ← c.K.S.op_mul _ _ a (q_ev h), c.K.S.op_nr _ _ .one b, c.K.S.op_one])]
  exact (c.K.S.op_iso _ q).comp ((c.K.S.cp_iso _).comp (c.K.S.op_iso _ a))
variable (κ : c.Kit)
omit h q in
theorem copy_star_eq {ι μ : ExponentialSizeIndexSets c.b} (V : U.IndexedVariables ι) : c.K.S.cp (ν := μ) 1 (κ.st r V) = κ.st (ι := ι.mul μ) r fun j s => V j s.1 := par_cp1 ((κ.y r).tight _ _)
omit h q in
theorem op_st {ι μ : ExponentialSizeIndexSets c.b} {θ : Mat c.K.K μ ι} (q : IsQuasiIsomorphism₂ θ) (V : ℕ → NameSampleSpace → ℤ) : c.K.S.op θ (κ.st r fun j _ => V j) = κ.st r fun j _ => V j :=
  c.K.S.par_op _ _ _ q ((κ.y r).tight _ _) ((κ.y r).tight _ _) (.of_forall fun _ _ _ _ => rfl)
theorem Prs.F_const (V : ℕ → NameSampleSpace → ℤ) : p.F (κ.st r fun j _ => V j) = κ.st r fun j _ => V j := by
  rw [← op_st κ (q_ev h), p.F_ev h, copy_star_eq, op_st κ q]
variable {G 𝓘 f i} (s : c.StarredFamilyCondition 𝓘 f) (b : VectorDataBound (ι := WindowMonomialIndex v) i fun j s => rw₀ (e j) (ur v r j s))
include s b
theorem Prs.val (g : ∀ j, nm (c.LP 10 j) (G j) ∉ 𝓘 j) : ∃ (X₀ : c.K.S.X (c.bo (2 * k - 1 - r)).ix) (t : RenamingFamily _),
    Uni c.K.S (fun j _ => c.Q j ^ (2 * k - 1 - r) * c.τ j ^ (c.C + 1)) (fun _ => bin ℤ _ _) X₀ ∧ (∀ ι (w : IntegerVectorData ι) i, VectorDataBound i w → Val X₀ t (vectorDataHom _ w) (κ.st (2 * k - 1 - r) (FamilyOfVectorData G f w))) ∧
    Val X₀ t (p.φ hr e) (p.F (κ.st (2 * k - 1 - r) (FamilyOfVectorData G f fun j s => rw₀ (e j) (ur v r j s)))) := by
  obtain ⟨X₀, t, u, a⟩ := fam κ (r := 2 * k - 1 - r) (by first | omega | (have := c.lam_ge; omega)) s g
  obtain ⟨M, E, L, tw⟩ := exists_intertwines_induced hr h o e
  refine ⟨X₀, t, u, a, Val.tw eventually_isUnit_boxValueMatrix ?_ (on_ev (o := o) ▸ (q_ev h).kron .one) q (tw fun j => prE v j _) (tw p) L⟩
  rw [on_ev, operator_kronecker_copies _ (q_ev h), ← (inv_eq _ (op_bij _ (q_ev h))).1 rfl, copy_star_eq]
  refine (a ((WindowMonomialIndex v).mul o.ν) (fun j s => rw₀ (e j) (ur v r j s.1)) i (b.mono fun _ b s => b s.1)).congr eventually_isUnit_boxValueMatrix (.of_forall fun j u => ?_)
  simp only [RingHom.comp_apply, evalAt_X₂]
  exact (blockMatrixSubstitutionHom_diagonal (o.r j) fun s => rw₀ (e j) (ur v r j s) u).symm.trans (congrArg (fun t => blockMatrixSubstitutionHom (o.r j) (diagonal t)) (funext fun s =>
    show ((rw₀ (e j) (ur v r j s) u : ℤ) : o.𝔞 j) = aeval (fun y => ((s.1 y : ℕ) : o.𝔞 j)) (γ (o.𝔞 j) hr (e j) u) by simp [γ, rw₀, ur, hr]))
variable (S : StarS κ) {y} (a : At (ι := WindowMonomialIndex v) (2 * k - 1 - r) (fun j s => c.lin j (rw₀ (e j) (ur v r j s)) + f j) y)
  (H : Has (ι := WindowMonomialIndex v) fun j s => c.lin j (rw₀ (e j) (ur v r j s)) + f j)
omit h q s b in
theorem fresh (𝓘 : ℕ → Finset Name) (j) : (∀ i, nm (c.LP 10 j) ((𝓘 j).sup (·.2) + 1 + i) ∉ 𝓘 j) ∧ Function.Injective ((𝓘 j).sup (·.2) + 1 + ·) := ⟨fun i h => by
  have : (𝓘 j).sup (·.2) + 1 + i ≤ _ := Finset.le_sup (f := fun n : Name => n.2) h
  omega, add_right_injective _⟩
omit h q s b in
include S in
theorem stars (𝓘 : ℕ → Finset Name) : ∃ G : ℕ → ℕ → ℕ, (∀ i j, nm (c.LP 10 j) (G i j) ∉ 𝓘 j) ∧ ∀ r < 2 * k, ∀ ι (V : U.IndexedVariables ι) y, Has V → Bdd 𝓘 V → At r V y →
    Tendsto (sN fun i => κ.st r (fun j s => c.star (G i) j + V j s) ⊞₂ κ.st r fun j _ => c.star (G i) j) atTop (𝓝 y) :=
  ⟨_, fun i j => (fresh 𝓘 j).1 i, fun r l ι V y H b a => let ⟨_, _, a', t⟩ := S r l ι V 𝓘 _ H b (fresh 𝓘)
    eq_of_red hiP a'.1 a.1 ((a'.2.and a.2).mono fun _ e => e.1.2.trans e.2.2.symm) ▸ t⟩
include S a H hr
theorem Prs.gr (d : ∀ j, ((WindowMonomialIndex v).mul o.ν).ι j → ℕ) (D : ∀ j t y z, thr (o.r j) ((p j).r t) y z ≠ 0 → d j y = d j z) : c.K.S.gr d 1 (p.F y) = p.F y := by
  obtain ⟨G, g, t⟩ := stars κ S 𝓘
  have k := cone_and_isClosed_fixedPoints (Γ := {c.K.S.gr d 1}) fun _ e => e ▸ (moduleSystemLawsStatement_holds _ _ _ c.g.m.ms).gr_lip d 1
  refine k.2.mem_of_tendsto ((((p.F_iso h q).1.continuous.tendsto _).comp (t _ (by first | omega | (have := c.lam_ge; omega)) _ _ y H (s.bdd b) a))) (.of_forall fun N => ?_) _ rfl
  rw [Function.comp, map_iteratedMean_of_isometry (p.F_iso h q)]
  refine iteratedMean_mem_of_convex k.1 (fun i => ?_) N
  obtain ⟨_, _, -, -, u⟩ := p.val hr h e q κ s b (g i)
  rw [(p.F_iso h q).2.2, p.F_const h q]
  exact k.1.2.2 _ (fun _ z => z ▸ u.gr eventually_isUnit_boxValueMatrix d (.of_forall fun j _ => D j _)) _ fun _ z => z ▸
    (c.K.S.gr_par _ _ _ (fun _ _ _ _ => rfl) ((κ.y _).tight _ _)).trans (congrArg _ (funext₂ fun _ _ => one_smul Ren _))
theorem Prs.mv {w : IntegerVectorData (WindowMonomialIndex v)} {i' y'} (b' : VectorDataBound i' w) (a' : At (2 * k - 1 - r) (fun j s => c.lin j (w j s) + f j) y') (H' : Has fun j s => c.lin j (w j s) + f j)
    (N : ∀ᶠ j in c.UU, ∀ u, ∃ t, (p j).r t = diagonal (fun s => (w j s u : o.𝔞 j)) ∧
      (p j).r (((p j).ρ (γ _ hr (e j) u) - t) ^ (c.Q j ^ (2 * k - 1 - r) * c.τ j ^ (c.C + 1))) = 0) : p.F y = c.K.S.cp 1 y' := by
  obtain ⟨G, g, t⟩ := stars κ S 𝓘
  obtain ⟨z, N⟩ := eventually_dependent_choice (N.mono fun _ => Classical.skolem.1)
  refine tendsto_nhds_unique (((p.F_iso h q).1.continuous.tendsto _).comp (t _ (by first | omega | (have := c.lam_ge; omega)) _ _ y H (s.bdd b) a))
    ((((c.K.S.cp_iso _).1.continuous.tendsto _).comp (t _ (by first | omega | (have := c.lam_ge; omega)) _ _ y' H' (s.bdd b') a')).congr fun M => ?_)
  rw [Function.comp, Function.comp, map_iteratedMean_of_isometry (p.F_iso h q), map_iteratedMean_of_isometry (c.K.S.cp_iso _)]
  refine congrArg (sN · M) (funext fun i => ?_)
  obtain ⟨_, _, u, u', u''⟩ := p.val hr h e q κ s b (g i)
  rw [(p.F_iso h q).2.2, p.F_const h q, (c.K.S.cp_iso _).2.2, copy_star_eq, copy_star_eq]
  refine congr_left_arg (· ⊞₂ ·) (Val.uniq (Val.congr eventually_isUnit_boxValueMatrix (Val.nil eventually_isUnit_boxValueMatrix (fun j => (blockMatrixSubstitutionHom (o.r j)).comp (p j).r) z (fun j u => (p j).ρ (γ _ hr (e j) u) - z j u) u
    (N.mono fun j N u => (congrArg (blockMatrixSubstitutionHom _) (N u).2).trans (map_zero _)) ((u' ((WindowMonomialIndex v).mul o.ν) (fun j s => w j s.1) i' (b'.mono fun _ b s => b s.1)).congr eventually_isUnit_boxValueMatrix
      (N.mono fun j N u => ?_))) (.of_forall fun j u => by simp)) u'')
  simp only [RingHom.comp_apply, evalAt_X₂, (N u).1]
  exact (blockMatrixSubstitutionHom_diagonal (o.r j) fun s => w j s u).symm
end Rc

end TranscendenceDegreeOne.E
