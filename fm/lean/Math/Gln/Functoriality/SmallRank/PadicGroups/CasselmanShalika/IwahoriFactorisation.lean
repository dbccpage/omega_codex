import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.IwahoriStatements
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
namespace Pg
def th (g : GL (OddUnitaryIndex n) (Fv F v)) : GL (OddUnitaryIndex n) (Fv F v) :=
  ⟨OddFormMatrix n _ * (g⁻¹).valᴴ * OddFormMatrix n _, OddFormMatrix n _ * g.valᴴ * OddFormMatrix n _, by
    rw [show OddFormMatrix n _ * (g⁻¹).valᴴ * OddFormMatrix n _ * (OddFormMatrix n _ * g.valᴴ * OddFormMatrix n _) =
      OddFormMatrix n _ * ((g⁻¹).valᴴ * (OddFormMatrix n _ * OddFormMatrix n _) * g.valᴴ) * OddFormMatrix n (Fv F v) by simp only [Matrix.mul_assoc],
      oddFormMatrix_mul_self, Matrix.mul_one, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one, Matrix.mul_one, oddFormMatrix_mul_self], by
    rw [show OddFormMatrix n _ * g.valᴴ * OddFormMatrix n _ * (OddFormMatrix n _ * (g⁻¹).valᴴ * OddFormMatrix n _) =
      OddFormMatrix n _ * (g.valᴴ * (OddFormMatrix n _ * OddFormMatrix n _) * (g⁻¹).valᴴ) * OddFormMatrix n (Fv F v) by simp only [Matrix.mul_assoc],
      oddFormMatrix_mul_self, Matrix.mul_one, ← conjTranspose_mul, Units.inv_mul, conjTranspose_one, Matrix.mul_one, oddFormMatrix_mul_self]⟩
theorem th_apply (g : GL (OddUnitaryIndex n) (Fv F v)) (i j) : (th g).val i j = star ((g⁻¹).val (sw j) (sw i)) := form_mul_mul_form_apply_swap _ i j
theorem th_mul (g h : GL (OddUnitaryIndex n) (Fv F v)) : th (g * h) = th g * th h := Units.ext (by
  show OddFormMatrix n _ * ((g * h)⁻¹).valᴴ * OddFormMatrix n _ = OddFormMatrix n _ * (g⁻¹).valᴴ * OddFormMatrix n _ * (OddFormMatrix n _ * (h⁻¹).valᴴ * OddFormMatrix n _)
  rw [_root_.mul_inv_rev, Units.val_mul, conjTranspose_mul, show OddFormMatrix n _ * (g⁻¹).valᴴ * OddFormMatrix n _ * (OddFormMatrix n _ * (h⁻¹).valᴴ * OddFormMatrix n _) =
      OddFormMatrix n _ * ((g⁻¹).valᴴ * (OddFormMatrix n _ * OddFormMatrix n _) * (h⁻¹).valᴴ) * OddFormMatrix n (Fv F v) by simp only [Matrix.mul_assoc], oddFormMatrix_mul_self,
    Matrix.mul_one])
theorem th_iff {g : GL (OddUnitaryIndex n) (Fv F v)} : g ∈ UG (OddFormMatrix n (Fv F v)) ↔ th g = g := by
  constructor
  · intro h
    have := inv_val (⟨g, h⟩ : GG n (Fv F v))
    exact inv_injective (Units.ext this.symm)
  · intro h
    have e : OddFormMatrix n _ * g.valᴴ * OddFormMatrix n _ = (g⁻¹).val := congrArg (fun x => (x⁻¹).val) h
    show g.val * OddFormMatrix n _ * g.valᴴ = OddFormMatrix n _
    calc _ = g.val * (OddFormMatrix n _ * g.valᴴ * OddFormMatrix n _) * OddFormMatrix n (Fv F v) := by
          simp only [Matrix.mul_assoc]; rw [oddFormMatrix_mul_self, Matrix.mul_one]
      _ = _ := by rw [e, Units.mul_inv, Matrix.one_mul]
variable {μ : OddUnitaryIndex n → ℤ} (hμ : ∀ i, μ (sw i) = -μ i)
include hμ
theorem th_par {g} (h : g ∈ weightParabolicGL v μ) : th g ∈ weightParabolicGL v μ := fun a b e => by
  rw [th_apply, inv_mem h (sw b) (sw a) (by rw [hμ, hμ]; omega), star_zero]
theorem th_rad {g} (h : g ∈ unipotentRadicalGL μ (Fv F v)) : th g ∈ unipotentRadicalGL μ (Fv F v) := mem_unipotentRadicalGL.2 fun a b e => by
  rw [th_apply, mem_unipotentRadicalGL.1 (inv_mem h) (sw b) (sw a) (by rw [hμ, hμ]; omega)]
  by_cases k : a = b
  · rw [k, one_apply_eq, one_apply_eq, star_one]
  · rw [one_apply_ne k, one_apply_ne fun e => k (by rw [← indexSwap_indexSwap a, ← e, indexSwap_indexSwap]), star_zero]
theorem cell {u p} (hu : u ∈ unipotentRadicalGL μ (Fv F v)) (hp : p ∈ weightParabolicGL v (-μ)) (h : u * p ∈ UG (OddFormMatrix n (Fv F v))) :
    u ∈ UG (OddFormMatrix n (Fv F v)) := by
  have e := th_iff.1 h
  rw [th_mul] at e
  have e' : u⁻¹ * th u = p * (th p)⁻¹ := by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e]; group
  have := rad_opp (mul_mem (inv_mem hu) (th_rad hμ hu))
    (e' ▸ mul_mem hp (inv_mem (th_par (μ := -μ) (fun i => by simp [hμ]) hp)))
  exact th_iff.2 (inv_mul_eq_one.1 this).symm
omit hμ
theorem pp_eq_sub_ixE (i : OddUnitaryIndex n) : pp i = n - (ixE n i : ℕ) := by
  rcases i with (i | i) | i <;> simp [pp, wG, wtB, ixE]
  have := i.2; omega
end Pg
open Pg
theorem fact : StFact v n := fun k h => by
  let B : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv F v) := of fun i j => if pp i < pp j then 0 else mat k i j
  have h1 := mem_I.1 h
  have d : ‖B.det‖ = 1 := by
    rw [← det_submatrix_equiv_self (ixE n).symm, det_of_isUpperTriangular fun i j l => by
      simp only [B, submatrix_apply, of_apply]; exact if_pos (by simpa [pp_eq_sub_ixE] using l), norm_prod]
    exact Finset.prod_eq_one fun i _ => by simpa [B] using I_diag h _
  let b : GL (OddUnitaryIndex n) (Fv F v) := Matrix.GeneralLinearGroup.mkOfDetNeZero B fun z => by simp [z] at d
  have bK : b ∈ IntegralGLSubgroup v (OddUnitaryIndex n) := mem_integralGL_iff_norm_det.2 ⟨fun i j => by
    show ‖B i j‖ ≤ 1; simp only [B, of_apply]; split_ifs; simp; exact h1.1 i j, d⟩
  have bP : b ∈ weightParabolicGL v pp := fun i j l => if_pos l
  have hj : b⁻¹ * k.1 ∈ PrincipalCongruenceSubgroupGL v (OddUnitaryIndex n) 1 := (mem_principalCongruenceSubgroupGL_pos one_pos).2 fun i j => by
    rw [show (b⁻¹ * k.1).val - 1 = (b⁻¹).val * (mat k - B) by
      rw [Matrix.mul_sub, Units.val_mul]; congr 1; exact b.inv_mul.symm, ← one_mul (_ ^ 1)]
    refine norm_mul_entry_le_nonarchimedean zero_le_one (by simpa using (residueCard_pos₃ v).le) (mem_integralGLSubgroup.1 bK).2 (fun i j => ?_) i j
    simp only [B, Matrix.sub_apply, of_apply]; split_ifs with l
    · simpa using h1.2 i j l
    · simpa using (residueCard_pos₃ v).le
  obtain ⟨u, u1, u2, u3⟩ := iwahori one_pos pp hj
  obtain ⟨x, x1, l, l1, e, -, l2⟩ := (glD v (OddUnitaryIndex n)).dec (μ := pp) trivial (p := b * u⁻¹)
    (mul_mem bP (inv_mem (rad_le_par u1)))
  have pK : b * u⁻¹ ∈ IntegralGLSubgroup v (OddUnitaryIndex n) := mul_mem bK (inv_mem (principalCongruenceSubgroupGL_le₄ 1 u2))
  have lK : l ∈ IntegralGLSubgroup v (OddUnitaryIndex n) := principalCongruenceSubgroupGL_le₄ 0 (l2 0 (show _ ∈ PrincipalCongruenceSubgroupGL v _ 0 from principalCongruenceSubgroupGL_zero (v := v) (ι := OddUnitaryIndex n) ▸ pK))
  have e2 : k.1 = x * (l * (u * (b⁻¹ * k.1))) := by rw [← mul_assoc x, ← e]; group
  have xU := cell pp_sw x1 (mul_mem l1.2 u3) (e2 ▸ k.2)
  let y : OddUnitaryAtPlace n v := ⟨x, xU⟩
  have xK : x ∈ IntegralGLSubgroup v (OddUnitaryIndex n) := by
    rw [show x = b * u⁻¹ * l⁻¹ from eq_mul_inv_of_mul_eq e.symm]; exact mul_mem pK (inv_mem lK)
  have yI : y ∈ UnitaryIwahori n v := mem_I.2 ⟨(mem_integralGLSubgroup.1 xK).1, fun i j l => by
    rw [show mat y i j = _ from mem_unipotentRadicalGL.1 x1 i j l.le, one_apply_ne (eq_iff_position_eq.not.2 l.ne), norm_zero]
    exact (inv_pos.2 (residueCard_pos₃ v)).le⟩
  refine ⟨y, x1, yI, y⁻¹ * k, mul_mem (inv_mem yI) h, fun i j z => ?_, by group⟩
  have : (y⁻¹ * k).1 = l * (u * (b⁻¹ * k.1)) := inv_mul_eq_of_eq_mul e2
  exact (this ▸ mul_mem l1.2 u3 : (y⁻¹ * k).1 ∈ weightParabolicGL v (-pp)) i j (by simpa using z)
theorem low : StLow v n := fun l h hl => by
  have lP : l.1 ∈ weightParabolicGL v (-pp) := fun i j e => hl i j (by simpa using e)
  obtain ⟨z, z1, e1, -, hu⟩ := LocalHarmonicAnalysis.Jac.exists_lev lP
  have uU := cell (μ := -pp) (fun i => by simp [pp_sw]) hu (p := z) (by rw [neg_neg]; simpa using z1.2)
    (by simpa using l.2)
  have zU : z ∈ UG (OddFormMatrix n (Fv F v)) := by simpa using mul_mem (inv_mem uU) l.2
  refine ⟨⟨z, zU⟩, mem_oddUnitaryIntegralSubgroup_iff.2 fun i j => ?_, fun i j e => mem_weightLeviGL.1 z1 i j fun e' => e (eq_iff_position_eq.2 (neg_injective e')), ?_⟩
  · show ‖z.val i j‖ ≤ 1
    rw [e1]; simp only [leviPartMatrix, of_apply]; split_ifs
    · exact (mem_I.1 h).1 i j
    · simp
  · have := par_norm (inv_mem z1.1) hu
    show z⁻¹ * l.1 ∈ unipotentRadicalGL (-pp) _
    simpa [mul_assoc] using this
end UnitaryLift.UnitaryCasselmanShalika₂
