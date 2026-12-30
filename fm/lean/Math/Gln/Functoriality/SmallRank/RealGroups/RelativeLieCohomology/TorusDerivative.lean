import Gln.Functoriality.SmallRank.AutomorphicForms.GL2Eisenstein.ArchimedeanTorus
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.Statements
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FockNumberOperators
open GLTwoDatum GLTwoArchimedeanDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}

variable (C : Cusps u.S u.Γ (KfTwo E) 1) (w : u.ι ≃ AutomorphicRepresentationsGL.CP E × F2 × F2)

def dl (p : AutomorphicRepresentationsGL.CP E) : AutomorphicRepresentationsGL.CP E → ℝ := Pi.single p 1
abbrev dc (p : AutomorphicRepresentationsGL.CP E) : AutomorphicRepresentationsGL.CP E → ℂ := fun i => (dl p i : ℂ)

theorem placeDelta_self (p : AutomorphicRepresentationsGL.CP E) : dl p p = 1 := by simp [dl]
theorem placeDelta_of_ne {p q : AutomorphicRepresentationsGL.CP E} (h : q ≠ p) : dl p q = 0 := by simp [dl, Pi.single_eq_of_ne h]

theorem decomp {i : u.ι} {p : AutomorphicRepresentationsGL.CP E} (hi : u.pl i = p) :
    (u.S.Y i).1 = (2 * (matrixTraceCoordinate 0 0 ((u.S.Y i).1 p)).re) • dG (dc p) 0 + ((u.S.Y i).1 p 1 1).re • dG (dc p) (dc p) +
      (Pi.single p (Matrix.single 0 1 (2 * (u.S.Y i).1 p 0 1) + Matrix.single 1 0 0) : AA E) -
      (Pi.single p (Matrix.single 0 1 ((u.S.Y i).1 p 0 1) + Matrix.single 1 0 (-(starRingEnd ℂ) ((u.S.Y i).1 p 0 1))) : AA E) := by
  funext q
  by_cases hq : q = p
  · subst hq
    obtain ⟨h1, h2, h3⟩ := ent_re _ (Y_herm (u := u) i q)
    ext a b
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Pi.single_eq_same, dG]
    rcases f2c a with rfl | rfl
    all_goals rcases f2c b with rfl | rfl
    · simp [placeDelta_self, matrixTraceCoordinate]
      apply Complex.ext <;> simp [h2, h3, placeDelta_self]
      ring
    · simp [placeDelta_self]; ring
    · simp [placeDelta_self, h1]
    · simp [placeDelta_self]
      apply Complex.ext <;> simp [h3, placeDelta_self]
  · have e : (u.S.Y i).1 q = 0 := u.plY i q (by rw [hi]; exact hq)
    rw [e]
    have hd : dc p q = 0 := by simp [placeDelta_of_ne hq]
    ext a b
    rcases f2c a with rfl | rfl
    all_goals rcases f2c b with rfl | rfl
    all_goals simp [dG, Pi.single_eq_of_ne hq, hd]

theorem frameCoordinates_derivative_eq (hC : u.IsCuspGL2 C) {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelAdelicUnipotent u C) L c)
    (hb : u.z.Bas c) {F : Matrix u.ι u.ι ℂ} (hGF : FrameCoordinateMatrix w * F = 1) (hFG : F * FrameCoordinateMatrix w = 1) {q : GiTwo E} (hq : q ∈ (C.par 0).P)
    (y : GLTwoFiniteAdelic E) {Lx : AA E →ₗ[ℝ] (Finset u.ι → ℂ)} (hLx : ∀ Z : u.S.g, dRight u.S Z c (q, y) = Lx Z.1)
    {p : AutomorphicRepresentationsGL.CP E} {i : u.ι} (hi : u.pl i = p) :
    Lam (FrameCoordinateMatrix w) *ᵥ Lx (u.S.Y i).1 = (2 * FrameCoordinateMatrix w (hh w p) i) • (Lam (FrameCoordinateMatrix w) *ᵥ Lx (dG (dc p) 0)) +
      (2 * FrameCoordinateMatrix w (mm w p) i) • (dLam (UpperNilpotentActionMatrix w p) *ᵥ (Lam (FrameCoordinateMatrix w) *ᵥ c (q, y))) -
      (2 * FrameCoordinateMatrix w (pp w p) i) • (dLam (LowerNilpotentActionMatrix w p) *ᵥ (Lam (FrameCoordinateMatrix w) *ᵥ c (q, y))) := by
  obtain ⟨h1, h2, h3⟩ := ent_re _ (Y_herm (u := u) i p)
  set x := (u.S.Y i).1 p 0 1 with hx
  have descentField1 : Lx (dG (dc p) (dc p)) = 0 := (hLx (gZ u _)).symm.trans (cen_zero hb (dl p) q y)
  have hN : ∀ j, (Pi.single p (Matrix.single 0 1 (2 * x) + Matrix.single 1 0 0) : AA E) j 0 0 = 0 ∧
      (Pi.single p (Matrix.single 0 1 (2 * x) + Matrix.single 1 0 0) : AA E) j 1 0 = 0 ∧
      (Pi.single p (Matrix.single 0 1 (2 * x) + Matrix.single 1 0 0) : AA E) j 1 1 = 0 := fun j => by
    by_cases hj : j = p
    · subst hj; rw [Pi.single_eq_same]; simp
    · rw [Pi.single_eq_of_ne hj]; simp
  have hnil : Lx (Pi.single p (Matrix.single 0 1 (2 * x) + Matrix.single 1 0 0) : AA E) = 0 :=
    (hLx (gZ u _)).symm.trans (nil_zero C hC hc hq y (gZ u _) hN)
  have hX : InCompactLieAlgebra₂ u.S (Pi.single p (Matrix.single 0 1 x + Matrix.single 1 0 (-(starRingEnd ℂ) x)) : AA E) := by
    refine (u.lie.skew _).2 ⟨mem_g _, fun j => ?_⟩
    by_cases hj : j = p
    · subst hj
      ext a b
      rcases f2c a with rfl | rfl
      all_goals rcases f2c b with rfl | rfl
      all_goals simp [Matrix.conjTranspose_apply]
    · simp [Pi.single_eq_of_ne hj]
  obtain ⟨D, hD1, hD2⟩ := skew_eq hc hLx hX
  have hG := G_ad w (fun W r => ad_hat w p x (-(starRingEnd ℂ) x) W r) hD1
  have hK := hatK hGF hFG hG (c (q, y))
  have hd : dLam (x • UpperNilpotentActionMatrix w p + (-(starRingEnd ℂ) x) • LowerNilpotentActionMatrix w p) = x • dLam (UpperNilpotentActionMatrix w p) + (-(starRingEnd ℂ) x) • dLam (LowerNilpotentActionMatrix w p) := by
    simp only [← exteriorDerivationLinear_apply, map_add, map_smul]
  have rs : ∀ (r : ℝ) (v : Finset u.ι → ℂ), r • v = (r : ℂ) • v := fun r v => by funext P; simp
  have g1 : ((2 * (matrixTraceCoordinate 0 0 ((u.S.Y i).1 p)).re : ℝ) : ℂ) = 2 * FrameCoordinateMatrix w (hh w p) i := by
    have : FrameCoordinateMatrix w (hh w p) i = matrixTraceCoordinate 0 0 ((u.S.Y i).1 p) := by simp [Gm_apply, gf_eq_matrixTraceCoordinate, hh]
    rw [this]
    apply Complex.ext <;> simp [matrixTraceCoordinate, h2, h3]
  have g2 : x = 2 * FrameCoordinateMatrix w (mm w p) i := by
    have : FrameCoordinateMatrix w (mm w p) i = matrixTraceCoordinate 0 1 ((u.S.Y i).1 p) := by simp [Gm_apply, gf_eq_matrixTraceCoordinate, mm]
    rw [this]; simp [matrixTraceCoordinate, hx]; ring
  have g3 : (starRingEnd ℂ) x = 2 * FrameCoordinateMatrix w (pp w p) i := by
    have : FrameCoordinateMatrix w (pp w p) i = matrixTraceCoordinate 1 0 ((u.S.Y i).1 p) := by simp [Gm_apply, gf_eq_matrixTraceCoordinate, pp]
    rw [this]; simp [matrixTraceCoordinate, hx, h1]; ring
  rw [decomp hi, map_sub, map_add, map_add, map_smul, map_smul, descentField1, hnil, hD2, rs, smul_zero, add_zero, add_zero,
    sub_neg_eq_add, Matrix.mulVec_add, Matrix.mulVec_smul, hK, hd, g1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rw [g3, g2]
  funext P
  simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  ring
end FockNumberOperators
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FockNumberOperators
open GLTwoDatum GLTwoArchimedeanDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}

variable (C : Cusps u.S u.Γ (KfTwo E) 1) (w : u.ι ≃ AutomorphicRepresentationsGL.CP E × F2 × F2)

theorem sum_hat {ν : Type} [Fintype ν] {Q : Type} [Fintype Q] [DecidableEq Q] (Mt : ν → Matrix Q Q ℂ) (K : ν → ν → ℂ) (g1 g2 g3 : ν → ℂ)
    (v1 v2 v3 : Q → ℂ) :
    ∑ i, (∑ s, K s i • Mt s) *ᵥ (g1 i • v1 + g2 i • v2 - g3 i • v3) =
      ∑ s, ((∑ i, K s i * g1 i) • (Mt s *ᵥ v1) + (∑ i, K s i * g2 i) • (Mt s *ᵥ v2) - (∑ i, K s i * g3 i) • (Mt s *ᵥ v3)) := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have h : ∀ (g : ν → ℂ) (v : Q → ℂ), ∑ i, ∑ s, (g i * K s i) • (Mt s *ᵥ v) = ∑ s, ∑ i, (K s i * g i) • (Mt s *ᵥ v) := fun g v => by
    rw [Finset.sum_comm]
    simp only [mul_comm]
  simp only [Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul, h]

theorem pick {ν : Type} [Fintype ν] [DecidableEq ν] {V : Type} [AddCommGroup V] [Module ℂ V] (A B D : ν → V) (a b d : ν) (x y z : ℂ) :
    ∑ s, ((if s = a then x else 0) • A s + (if s = b then y else 0) • B s - (if s = d then z else 0) • D s) =
      x • A a + y • B b - z • D d := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def nI (r : u.ι) (P : Finset u.ι) : ℂ := if r ∈ P then 1 else 0
def kap (p : AutomorphicRepresentationsGL.CP E) (P : Finset u.ι) : ℂ :=
  if hh w p ∈ P then 2 - ((if pp w p ∈ P then 1 else 0) + (if mm w p ∈ P then 1 else 0))
    else (if pp w p ∈ P then 1 else 0) + (if mm w p ∈ P then 1 else 0)

theorem dLam_raising_eq (p : AutomorphicRepresentationsGL.CP E) : dLam (UpperNilpotentActionMatrix w p) = (2 : ℂ) • (eps ℂ (hh w p) * (eps ℂ (pp w p))ᵀ) - eps ℂ (mm w p) * (eps ℂ (hh w p))ᵀ := by
  simp only [UpperNilpotentActionMatrix, ← exteriorDerivationLinear_apply, map_sub, map_smul]
  simp only [exteriorDerivationLinear_apply, dLam_single]
theorem dLam_lowering_eq (p : AutomorphicRepresentationsGL.CP E) : dLam (LowerNilpotentActionMatrix w p) = eps ℂ (pp w p) * (eps ℂ (hh w p))ᵀ - (2 : ℂ) • (eps ℂ (hh w p) * (eps ℂ (mm w p))ᵀ) := by
  simp only [LowerNilpotentActionMatrix, ← exteriorDerivationLinear_apply, map_sub, map_smul]
  simp only [exteriorDerivationLinear_apply, dLam_single]
theorem dLam_rotation_eq (p : AutomorphicRepresentationsGL.CP E) : dLam (Mrt w p) = Complex.I • (eps ℂ (mm w p) * (eps ℂ (mm w p))ᵀ) - Complex.I • (eps ℂ (pp w p) * (eps ℂ (pp w p))ᵀ) := by
  simp only [Mrt, ← exteriorDerivationLinear_apply, map_sub, map_smul]
  simp only [exteriorDerivationLinear_apply, dLam_single]

theorem weight (hC : u.IsCuspGL2 C) {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelAdelicUnipotent u C) L c)
    (hb : u.z.Bas c) (hH : PlacewiseHarmonic u c) {F : Matrix u.ι u.ι ℂ} (hGF : FrameCoordinateMatrix w * F = 1) (hFG : F * FrameCoordinateMatrix w = 1) {q : GiTwo E}
    (hq : q ∈ (C.par 0).P) (y : GLTwoFiniteAdelic E) {Lx : AA E →ₗ[ℝ] (Finset u.ι → ℂ)} (hLx : ∀ Z : u.S.g, dRight u.S Z c (q, y) = Lx Z.1)
    (p : AutomorphicRepresentationsGL.CP E) (P : Finset u.ι) :
    (Lam (FrameCoordinateMatrix w) *ᵥ Lx (dG (dc p) 0)) P = kap w p P * (Lam (FrameCoordinateMatrix w) *ᵥ c (q, y)) P := by
  obtain ⟨ν, hν, hg⟩ := gram w
  set a := Lam (FrameCoordinateMatrix w) *ᵥ Lx (dG (dc p) 0) with ha
  set cc := Lam (FrameCoordinateMatrix w) *ᵥ c (q, y) with hcc
  set d1 := dLam (UpperNilpotentActionMatrix w p) *ᵥ cc with hd1
  set d2 := dLam (LowerNilpotentActionMatrix w p) *ᵥ cc with hd2
  set t : u.ι → Finset u.ι → ℂ := fun i => (2 * FrameCoordinateMatrix w (hh w p) i) • a + (2 * FrameCoordinateMatrix w (mm w p) i) • d1 - (2 * FrameCoordinateMatrix w (pp w p) i) • d2 with ht
  have htz : ∀ i, u.pl i ≠ p → t i = 0 := fun i hi => by
    simp only [ht, hh, mm, pp, Gm_zero w hi]
    simp
  have hY : ∀ i, u.pl i = p → Lam (FrameCoordinateMatrix w) *ᵥ dRight u.S (u.S.Y i) c (q, y) = t i := fun i hi => by
    rw [hLx]
    exact frameCoordinates_derivative_eq C w hC hc hb hGF hFG hq y hLx hi
  have c1 := (hH p (q, y)).1
  have c2 := (hH p (q, y)).2
  have E1 : ∑ i, (∑ s, FrameCoordinateMatrix w s i • eps ℂ s) *ᵥ t i = 0 := by
    have := congrArg (fun v => Lam (FrameCoordinateMatrix w) *ᵥ v) c1
    simp only [Matrix.mulVec_zero, Matrix.mulVec_sum] at this
    rw [← this, ← Finset.sum_subset (Finset.filter_subset (fun i => u.pl i = p) Finset.univ)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Matrix.mulVec_mulVec, Lam_eps, ← Matrix.mulVec_mulVec, hY i (Finset.mem_filter.1 hi).2]
    · intro i _ hi
      rw [htz i (by simpa using hi), Matrix.mulVec_zero]
  have E2 : ∑ i, (∑ s, F i s • (eps ℂ s)ᵀ) *ᵥ t i = 0 := by
    have := congrArg (fun v => Lam (FrameCoordinateMatrix w) *ᵥ v) c2
    simp only [Matrix.mulVec_zero, Matrix.mulVec_sum] at this
    rw [← this, ← Finset.sum_subset (Finset.filter_subset (fun i => u.pl i = p) Finset.univ)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Matrix.mulVec_mulVec, exteriorMap_mul_contraction_of_leftInverse hFG, ← Matrix.mulVec_mulVec, hY i (Finset.mem_filter.1 hi).2]
    · intro i _ hi
      rw [htz i (by simpa using hi), Matrix.mulVec_zero]
  have S1 := sum_hat (fun s => eps ℂ s) (FrameCoordinateMatrix w) (fun i => 2 * FrameCoordinateMatrix w (hh w p) i) (fun i => 2 * FrameCoordinateMatrix w (mm w p) i)
    (fun i => 2 * FrameCoordinateMatrix w (pp w p) i) a d1 d2
  have S2 := sum_hat (fun s => (eps ℂ s)ᵀ) (fun s i => F i s) (fun i => 2 * FrameCoordinateMatrix w (hh w p) i) (fun i => 2 * FrameCoordinateMatrix w (mm w p) i)
    (fun i => 2 * FrameCoordinateMatrix w (pp w p) i) a d1 d2
  rw [show _ = _ from E1] at S1
  rw [show _ = _ from E2] at S2
  have tw : ∀ (f g : u.ι → ℂ), ∑ i, f i * (2 * g i) = 2 * ∑ i, f i * g i := fun f g => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have k1 : ∀ s, ∑ i, FrameCoordinateMatrix w s i * (2 * FrameCoordinateMatrix w (hh w p) i) = if s = hh w p then 4 * ν else 0 := fun s => by
    have h : ∑ i, FrameCoordinateMatrix w s i * FrameCoordinateMatrix w (hh w p) i = if s = hh w p then 2 * ν else 0 := (hg p s).1
    rw [tw, h]; split_ifs <;> ring
  have k2 : ∀ s, ∑ i, FrameCoordinateMatrix w s i * (2 * FrameCoordinateMatrix w (mm w p) i) = if s = pp w p then 2 * ν else 0 := fun s => by
    have h : ∑ i, FrameCoordinateMatrix w s i * FrameCoordinateMatrix w (mm w p) i = if s = pp w p then ν else 0 := (hg p s).2.1
    rw [tw, h]; split_ifs <;> ring
  have k3 : ∀ s, ∑ i, FrameCoordinateMatrix w s i * (2 * FrameCoordinateMatrix w (pp w p) i) = if s = mm w p then 2 * ν else 0 := fun s => by
    have h : ∑ i, FrameCoordinateMatrix w s i * FrameCoordinateMatrix w (pp w p) i = if s = mm w p then ν else 0 := (hg p s).2.2
    rw [tw, h]; split_ifs <;> ring
  have kF : ∀ s r, ∑ i, F i s * (2 * FrameCoordinateMatrix w r i) = if s = r then 2 else 0 := fun s r => by
    have h : ∑ i, FrameCoordinateMatrix w r i * F i s = (1 : Matrix u.ι u.ι ℂ) r s := by rw [← hGF, Matrix.mul_apply]
    have h' : ∑ i, F i s * FrameCoordinateMatrix w r i = if s = r then 1 else 0 := by
      simp only [mul_comm (F _ s)]
      rw [h, Matrix.one_apply]
      simp only [eq_comm]
    rw [tw, h']; split_ifs <;> ring
  simp only [k1, k2, k3] at S1
  simp only [kF] at S2
  rw [pick] at S1 S2
  have e1 : eps ℂ (hh w p) *ᵥ ((2 : ℂ) • a) + eps ℂ (pp w p) *ᵥ (((2 : ℂ) • (eps ℂ (hh w p) * (eps ℂ (pp w p))ᵀ) - eps ℂ (mm w p) * (eps ℂ (hh w p))ᵀ) *ᵥ cc) -
      eps ℂ (mm w p) *ᵥ ((eps ℂ (pp w p) * (eps ℂ (hh w p))ᵀ - (2 : ℂ) • (eps ℂ (hh w p) * (eps ℂ (mm w p))ᵀ)) *ᵥ cc) = 0 := by
    rw [← dLam_raising_eq, ← dLam_lowering_eq, ← hd1, ← hd2]
    have h2 : (2 * ν) ≠ 0 := mul_ne_zero two_ne_zero hν
    refine (smul_eq_zero.1 ?_).resolve_left h2
    rw [smul_sub, smul_add, Matrix.mulVec_smul, smul_smul, show 2 * ν * 2 = 4 * ν by ring]
    exact S1.symm
  have e2 : (eps ℂ (hh w p))ᵀ *ᵥ a + (eps ℂ (mm w p))ᵀ *ᵥ (((2 : ℂ) • (eps ℂ (hh w p) * (eps ℂ (pp w p))ᵀ) - eps ℂ (mm w p) * (eps ℂ (hh w p))ᵀ) *ᵥ cc) -
      (eps ℂ (pp w p))ᵀ *ᵥ ((eps ℂ (pp w p) * (eps ℂ (hh w p))ᵀ - (2 : ℂ) • (eps ℂ (hh w p) * (eps ℂ (mm w p))ᵀ)) *ᵥ cc) = 0 := by
    rw [← dLam_raising_eq, ← dLam_lowering_eq, ← hd1, ← hd2]
    refine (smul_eq_zero.1 ?_).resolve_left (two_ne_zero (α := ℂ))
    rw [smul_sub, smul_add]
    exact S2.symm
  have n1 : hh w p ≠ pp w p := by simp [hh, pp]
  have n2 : hh w p ≠ mm w p := by simp [hh, mm]
  have n3 : pp w p ≠ mm w p := by simp [pp, mm]
  exact core n1 n2 n3 a cc e1 e2 P

theorem dG_I_mul_dc_eq_single (p : AutomorphicRepresentationsGL.CP E) : dG (fun i => Complex.I * dc p i) 0 = (Pi.single p (Matrix.single 0 0 Complex.I) : AA E) := by
  funext q
  by_cases hq : q = p
  · subst hq
    rw [Pi.single_eq_same]
    ext a b
    rcases f2c a with rfl | rfl
    all_goals rcases f2c b with rfl | rfl
    all_goals simp [dG, placeDelta_self]
  · rw [Pi.single_eq_of_ne hq]
    have hd : dc p q = 0 := by simp [placeDelta_of_ne hq]
    ext a b
    rcases f2c a with rfl | rfl
    all_goals rcases f2c b with rfl | rfl
    all_goals simp [dG, hd]

theorem rot_eq {Γ : Subgroup (ArchimedeanTimesFiniteGL2 E)} {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S Γ L c)
    {F : Matrix u.ι u.ι ℂ} (hGF : FrameCoordinateMatrix w * F = 1) (hFG : F * FrameCoordinateMatrix w = 1) {x : GiTwo E} {y : GLTwoFiniteAdelic E}
    {Lx : AA E →ₗ[ℝ] (Finset u.ι → ℂ)} (hLx : ∀ Z : u.S.g, dRight u.S Z c (x, y) = Lx Z.1) (p : AutomorphicRepresentationsGL.CP E) (P : Finset u.ι) :
    (Lam (FrameCoordinateMatrix w) *ᵥ Lx (dG (fun i => Complex.I * dc p i) 0)) P =
      (Complex.I * (nI (pp w p) P - nI (mm w p) P)) * (Lam (FrameCoordinateMatrix w) *ᵥ c (x, y)) P := by
  have hX : InCompactLieAlgebra₂ u.S (Pi.single p (Matrix.single 0 0 Complex.I) : AA E) := by
    refine (u.lie.skew _).2 ⟨mem_g _, fun j => ?_⟩
    by_cases hj : j = p
    · subst hj
      rw [Pi.single_eq_same]
      ext a b
      rcases f2c a with rfl | rfl
      all_goals rcases f2c b with rfl | rfl
      all_goals simp [Matrix.conjTranspose_apply]
    · rw [Pi.single_eq_of_ne hj]; simp
  obtain ⟨D, hD1, hD2⟩ := skew_eq hc hLx hX
  have hG := G_ad w (fun W r => rot_hat w p W r) hD1
  have hK := hatK hGF hFG hG (c (x, y))
  rw [dG_I_mul_dc_eq_single, hD2, Matrix.mulVec_neg, hK, dLam_rotation_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.neg_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, num_apply, num_apply]
  simp only [nI, smul_eq_mul]
  split_ifs <;> ring
end FockNumberOperators
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FockNumberOperators
open GLTwoDatum GLTwoArchimedeanDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}

variable (C : Cusps u.S u.Γ (KfTwo E) 1) (w : u.ι ≃ AutomorphicRepresentationsGL.CP E × F2 × F2)

def mu (l : AutomorphicRepresentationsGL.CP E → ℂ) (P : Finset u.ι) : ℂ :=
  ∑ p, (((l p).re : ℂ) * kap w p P + ((l p).im : ℂ) * (Complex.I * (nI (pp w p) P - nI (mm w p) P)))

theorem dG_eq_sum_re_im (l : AutomorphicRepresentationsGL.CP E → ℂ) : dG l 0 = ∑ p, ((l p).re • dG (dc p) 0 + (l p).im • dG (fun i => Complex.I * dc p i) 0) := by
  have hs : ∀ q, ∑ p, (((l p).re : ℂ) * dc p q + ((l p).im : ℂ) * (Complex.I * dc p q)) = l q := fun q => by
    rw [Finset.sum_eq_single q]
    · have hd : dc q q = 1 := by simp [placeDelta_self]
      rw [hd, mul_one, mul_one, Complex.re_add_im]
    · intro p _ hp
      have : dc p q = 0 := by simp [placeDelta_of_ne hp.symm]
      simp [this]
    · simp
  funext q
  ext a b
  simp only [Finset.sum_apply, Matrix.sum_apply, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply]
  rcases f2c a with rfl | rfl
  all_goals rcases f2c b with rfl | rfl
  · simp only [dG, Matrix.diagonal_apply_eq, Complex.real_smul]
    simpa using (hs q).symm
  all_goals simp [dG]

theorem frameCoordinates_torus_derivative_diagonal (hC : u.IsCuspGL2 C) {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelAdelicUnipotent u C) L c)
    (hb : u.z.Bas c) (hH : PlacewiseHarmonic u c) {F : Matrix u.ι u.ι ℂ} (hGF : FrameCoordinateMatrix w * F = 1) (hFG : F * FrameCoordinateMatrix w = 1) {q : GiTwo E}
    (hq : q ∈ (C.par 0).P) (y : GLTwoFiniteAdelic E) {Lx : AA E →ₗ[ℝ] (Finset u.ι → ℂ)} (hLx : ∀ Z : u.S.g, dRight u.S Z c (q, y) = Lx Z.1)
    (l : AutomorphicRepresentationsGL.CP E → ℂ) (P : Finset u.ι) :
    (Lam (FrameCoordinateMatrix w) *ᵥ Lx (dG l 0)) P = mu w l P * (Lam (FrameCoordinateMatrix w) *ᵥ c (q, y)) P := by
  have rs : ∀ (r : ℝ) (v : Finset u.ι → ℂ), r • v = (r : ℂ) • v := fun r v => by funext P; simp
  rw [dG_eq_sum_re_im, map_sum, Matrix.mulVec_sum, Finset.sum_apply, mu, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_add, map_smul, map_smul, rs, rs, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, weight C w hC hc hb hH hGF hFG hq y hLx, rot_eq w hc hGF hFG hLx]
  simp only [smul_eq_mul]
  ring

theorem flow (hC : u.IsCuspGL2 C) {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelAdelicUnipotent u C) L c)
    (hb : u.z.Bas c) (hH : PlacewiseHarmonic u c) {F : Matrix u.ι u.ι ℂ} (hGF : FrameCoordinateMatrix w * F = 1) (hFG : F * FrameCoordinateMatrix w = 1) {q : GiTwo E}
    (hq : q ∈ (C.par 0).P) (y : GLTwoFiniteAdelic E) (l : AutomorphicRepresentationsGL.CP E → ℂ) (P : Finset u.ι) (t : ℝ) :
    (Lam (FrameCoordinateMatrix w) *ᵥ c (q * u.S.ex (gZ u (dG l 0)) t, y)) P = Complex.exp (t * mu w l P) * (Lam (FrameCoordinateMatrix w) *ᵥ c (q, y)) P := by
  set Z := gZ u (dG l 0) with hZ
  set m := mu w l P with hm
  set g : ℝ → ℂ := fun t => (Lam (FrameCoordinateMatrix w) *ᵥ c (q * u.S.ex Z t, y)) P with hg
  have hmem : ∀ t, q * u.S.ex Z t ∈ (C.par 0).P := fun t => by
    refine mul_mem hq ((hC.par _).2 fun i => ?_)
    have := (u.r _ _).symm.trans (r_exp_diag_eq_diagonal_exp (u := u) l 0 t i)
    rw [this]
    simp [Matrix.diagonal]
  have hder : ∀ t, HasDerivAt g (m * g t) t := fun t => by
    obtain ⟨Lx, hLx⟩ := lin_exists (hc.2 y) (q * u.S.ex Z t)
    have h1 := (hc.2 y).hR Z (q * u.S.ex Z t)
    have h2 : HasDerivAt (fun τ => c (q * u.S.ex Z τ, y)) (UnitaryBaseChange.rightLieDerivative₂ u.S.toLG Z (fun x => c (x, y)) (q * u.S.ex Z t)) t := by
      have h3 : HasDerivAt (fun s => c (q * u.S.ex Z t * u.S.ex Z s, y)) (UnitaryBaseChange.rightLieDerivative₂ u.S.toLG Z (fun x => c (x, y)) (q * u.S.ex Z t)) (t - t) := by
        rw [sub_self]; exact h1
      have h4 := h3.comp_sub_const t t
      refine h4.congr_of_eventuallyEq (.of_forall fun τ => ?_)
      show c (q * u.S.ex Z τ, y) = c (q * u.S.ex Z t * u.S.ex Z (τ - t), y)
      rw [mul_assoc, ← u.S.toLG.ex_add]
      simp
    have h5 : HasDerivAt g ((Lam (FrameCoordinateMatrix w) *ᵥ UnitaryBaseChange.rightLieDerivative₂ u.S.toLG Z (fun x => c (x, y)) (q * u.S.ex Z t)) P) t := by
      simp only [hg, Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum fun Q _ => ((hasDerivAt_pi.1 h2 Q).const_mul _)
    have e := frameCoordinates_torus_derivative_diagonal C w hC hc hb hH hGF hFG (hmem t) y (Lx := Lx) (fun Z' => hLx Z') l P
    rw [hLx] at h5
    have h6 : (Lam (FrameCoordinateMatrix w) *ᵥ Lx Z.1) P = m * g t := e
    rw [h6] at h5
    exact h5
  have hf : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => Complex.exp (τ * (-m)) * g τ) 0 τ := fun τ => by
    have h0 : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 τ := (hasDerivAt_id τ).ofReal_comp
    have h1 := ((h0.mul_const (-m)).cexp).fun_mul (hder τ)
    refine h1.congr_deriv ?_
    ring
  have hc0 := is_const_of_deriv_eq_zero (fun τ => (hf τ).differentiableAt) (fun τ => (hf τ).deriv) t 0
  have e0 : g 0 = (Lam (FrameCoordinateMatrix w) *ᵥ c (q, y)) P := by
    simp only [hg, u.S.toLG.ex_zero, mul_one]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at hc0
  rw [e0] at hc0
  rw [← hc0, ← mul_assoc, ← Complex.exp_add]
  have : (t : ℂ) * m + t * -m = 0 := by ring
  rw [this, Complex.exp_zero, one_mul]

def eC (l : AutomorphicRepresentationsGL.CP E → ℂ) : AutomorphicRepresentationsGL.CP E → ℂˣ := fun i => Units.mk0 (Complex.exp (l i)) (Complex.exp_ne_zero _)

theorem ex_one (l : AutomorphicRepresentationsGL.CP E → ℂ) : u.S.ex (gZ u (dG l 0)) 1 = aG (eC l) := by
  refine u.S.toLG.emb.injective ?_
  funext i
  rw [r_exp_diag_eq_diagonal_exp, r_archTorus_eq_diagonal]
  simp [eC]
end FockNumberOperators
end LocallySymmetricDeRham
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open UnitaryTraceFormula (A0 StandardMatrixAlgebra e0)
open ArithmeticGroupCohomology (IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace FockNumberOperators
open GLTwoDatum GLTwoArchimedeanDatum
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (GiTwo E)] [LG (GLTwoFiniteAdelic E)] {u : GLTwoHarmonicDatum E}

variable (C : Cusps u.S u.Γ (KfTwo E) 1) (w : u.ι ≃ AutomorphicRepresentationsGL.CP E × F2 × F2)

def iP (P : Finset u.ι) (p : AutomorphicRepresentationsGL.CP E) : ℤ := if pp w p ∈ P then 1 else 0
def iM (P : Finset u.ι) (p : AutomorphicRepresentationsGL.CP E) : ℤ := if mm w p ∈ P then 1 else 0
def mX (P : Finset u.ι) (p : AutomorphicRepresentationsGL.CP E) : ℤ := if hh w p ∈ P then 1 - iM w P p else iP w P p
def mY (P : Finset u.ι) (p : AutomorphicRepresentationsGL.CP E) : ℤ := if hh w p ∈ P then 1 - iP w P p else iM w P p

theorem chi_eq (l : AutomorphicRepresentationsGL.CP E → ℂ) (P : Finset u.ι) : chI (mX w P) (mY w P) (eC l) = Complex.exp (mu w l P) := by
  rw [mu, Complex.exp_sum, chI]
  refine Finset.prod_congr rfl fun p _ => ?_
  have e1 : ((eC l p).val) = Complex.exp (l p) := rfl
  rw [e1, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  obtain ⟨a, b, hab⟩ : ∃ a b : ℝ, l p = a + b * Complex.I := ⟨_, _, (Complex.re_add_im _).symm⟩
  rw [hab]
  simp only [mX, mY, kap, nI, iP, iM, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  split_ifs <;> push_cast <;> ring_nf

theorem chi_mul (m m' : AutomorphicRepresentationsGL.CP E → ℤ) (z z' : AutomorphicRepresentationsGL.CP E → ℂˣ) : chI m m' (z * z') = chI m m' z * chI m m' z' := by
  simp only [chI, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [Pi.mul_apply, Units.val_mul, mul_zpow, star_mul']
  ring

variable (u) in
abbrev TorusTranslation₂ (z : AutomorphicRepresentationsGL.CP E → ℂˣ) : Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) := formLeftTranslation (aH E ((1, z), 1))

theorem T_T (z y : AutomorphicRepresentationsGL.CP E → ℂˣ) (f : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) : TorusTranslation₂ u y (TorusTranslation₂ u z f) = TorusTranslation₂ u (z * y) f := by
  simp only [TorusTranslation₂, adelicTorus_arch_eq]
  rw [← leftTranslate_mul]
  congr 2
  exact Prod.ext (archTorus_mul z y).symm (one_mul _)

def Phi (f : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) (x : ArchimedeanTimesFiniteGL2 E) : Finset u.ι → ℂ :=
  Lam (FrameCoordinateMatrix w) *ᵥ (complexify₂ (Lam (u.S.adp ((C.par 0).kk x.1))) *ᵥ f x)

theorem Phi_comb (f g : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) (s : ℂ) (x) : Phi C w (f - s • g) x = Phi C w f x - s • Phi C w g x := by
  simp only [Phi, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_sub, Matrix.mulVec_smul]

theorem eig (hC : u.IsCuspGL2 C) {L : ArithmeticGroupCohomology.Level ℂ (GLTwoFiniteAdelic E)} {c : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι} (hc : Form u.S (RationalBorelAdelicUnipotent u C) L c)
    (hb : u.z.Bas c) (hH : PlacewiseHarmonic u c) {F : Matrix u.ι u.ι ℂ} (hGF : FrameCoordinateMatrix w * F = 1) (hFG : F * FrameCoordinateMatrix w = 1)
    (z : AutomorphicRepresentationsGL.CP E → ℂˣ) (x : ArchimedeanTimesFiniteGL2 E) (P : Finset u.ι) :
    Phi C w (TorusTranslation₂ u z c) x P = chI (mX w P) (mY w P) z * Phi C w c x P := by
  obtain ⟨x1, y⟩ := x
  obtain ⟨q, hq, hk, hx⟩ := exists_parabolic_mul_compact_part (C.par 0) x1
  set k := (C.par 0).kk x1 with hkd
  have hz : eC (fun i => Complex.log (z i).val) = z := by
    funext i
    ext
    exact Complex.exp_log (z i).ne_zero
  have e1 : TorusTranslation₂ u z c (x1, y) = c (q * (aG z * k), y) := by
    show formLeftTranslation (aH E ((1, z), 1)) c (x1, y) = _
    rw [adelicTorus_arch_eq, leftTranslateForm_apply]
    show c (aG z * x1, 1 * y) = _
    rw [one_mul, ← inv_P C hC hc z hq (aG z * k) y]
    congr 2
    rw [hx]; group
  have e3 := hc.1.eqK k hk (q * aG z, y)
  have e4 := hc.1.eqK k hk (q, y)
  simp only at e3 e4
  rw [← hx] at e4
  have fl := flow C w hC hc hb hH hGF hFG hq y (fun i => Complex.log (z i).val) P 1
  rw [ex_one, hz, Complex.ofReal_one, one_mul, ← chi_eq, hz] at fl
  simp only [Phi]
  rw [e1, ← mul_assoc q, e3, e4]
  exact fl

def IsTorusEigenform (f : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) : Prop :=
  ∀ z x P, Phi C w (TorusTranslation₂ u z f) x P = chI (mX w P) (mY w P) z * Phi C w f x P

theorem prod_eig : ∀ {n : ℕ} (z : Fin n → AutomorphicRepresentationsGL.CP E → ℂˣ) (χ : Fin n → ℂ) (f : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι), IsTorusEigenform C w f →
    IsTorusEigenform C w ((List.ofFn fun j => TorusTranslation₂ u (z j) - algebraMap ℂ (Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι)) (χ j)).prod f) ∧
    ∀ x P, Phi C w ((List.ofFn fun j => TorusTranslation₂ u (z j) - algebraMap ℂ (Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι)) (χ j)).prod f) x P =
      (∏ j, (chI (mX w P) (mY w P) (z j) - χ j)) * Phi C w f x P
  | 0, z, χ, f, h => by simpa using h
  | n + 1, z, χ, f, h => by
    obtain ⟨h1, h2⟩ := prod_eig (fun j => z j.succ) (fun j => χ j.succ) f h
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply]
    set g := (List.ofFn fun j : Fin n => TorusTranslation₂ u (z j.succ) - algebraMap ℂ (Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι)) (χ j.succ)).prod f with hg
    have eg : (TorusTranslation₂ u (z 0) - algebraMap ℂ (Module.End ℂ (Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι)) (χ 0)) g = TorusTranslation₂ u (z 0) g - χ 0 • g := by
      simp only [LinearMap.sub_apply, Module.algebraMap_end_apply]
    rw [eg]
    refine ⟨fun y x P => ?_, fun x P => ?_⟩
    · rw [map_sub, map_smul, T_T, Phi_comb, Phi_comb, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, Pi.smul_apply, h1, h1, h1, chi_mul]
      simp only [smul_eq_mul]
      ring
    · rw [Phi_comb, Pi.sub_apply, Pi.smul_apply, h1, h2, Fin.prod_univ_succ]
      simp only [smul_eq_mul]
      ring

theorem Phi_inj {F : Matrix u.ι u.ι ℂ} (hFG : F * FrameCoordinateMatrix w = 1) (f : Frm (GiTwo E) (GLTwoFiniteAdelic E) u.ι) (x : ArchimedeanTimesFiniteGL2 E)
    (h : Phi C w f x = 0) : f x = 0 := by
  obtain ⟨q, hq, hk, hx⟩ := exists_parabolic_mul_compact_part (C.par 0) x.1
  set k := u.S.adp ((C.par 0).kk x.1) with hkd
  have e1 : Lam F * Lam (FrameCoordinateMatrix w) = 1 := by rw [← Lam_mul, hFG, Lam_one]
  have e2 : complexify₂ (Lam kᵀ) * complexify₂ (Lam k) = 1 := by
    have e0 : Lam kᵀ * Lam k = 1 := by rw [← Lam_mul, u.S.adjointP_orthogonal _ hk, Lam_one]
    calc complexify₂ (Lam kᵀ) * complexify₂ (Lam k) = complexify₂ (Lam kᵀ * Lam k) := (Matrix.map_mul (f := Complex.ofRealHom)).symm
      _ = 1 := by rw [e0]; exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have a1 : complexify₂ (Lam k) *ᵥ f x = 0 := by
    have h1 := congrArg (fun v => Lam F *ᵥ v) h
    simp only [Phi, Matrix.mulVec_zero] at h1
    rwa [Matrix.mulVec_mulVec, e1, Matrix.one_mulVec] at h1
  have a2 := congrArg (fun v => complexify₂ (Lam kᵀ) *ᵥ v) a1
  simp only [Matrix.mulVec_zero] at a2
  rwa [Matrix.mulVec_mulVec, e2, Matrix.one_mulVec] at a2

theorem archH_main : ArchimedeanTorusAlgebraicCharacters := by
  intro E _ _ _ _ u C hC
  have hw : Nonempty (u.ι ≃ AutomorphicRepresentationsGL.CP E × F2 × F2) := ⟨Fintype.equivOfCardEq (by simp [u.dim, mul_comm])⟩
  obtain ⟨w⟩ := hw
  let e : Fin (Fintype.card (Finset u.ι)) ≃ Finset u.ι := (Fintype.equivFin _).symm
  refine ⟨_, fun j => mX w (e j), fun j => mY w (e j), fun L z c hc hb hH => ?_⟩
  obtain ⟨F, hGF, hFG⟩ := Gm_unit w
  have hV : IsTorusEigenform C w c := fun z x P => eig C w hC hc hb hH hGF hFG z x P
  have h2 := (prod_eig C w z (fun j => chI (mX w (e j)) (mY w (e j)) (z j)) c hV).2
  funext x
  refine Phi_inj C w hFG _ x (funext fun P => ?_)
  rw [h2, Finset.prod_eq_zero (Finset.mem_univ (e.symm P)) (by simp), zero_mul]
  rfl
end FockNumberOperators
theorem archH_holds : ArchimedeanTorusAlgebraicCharacters := FockNumberOperators.archH_main
end LocallySymmetricDeRham
end
end
