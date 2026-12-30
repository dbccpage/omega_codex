import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
open scoped Polynomial
namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubHecke
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc

variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem cyc_coe {z : K} (hz : z ≠ 0) : (ArtinAllFields.EF.Op.cyc z : ℚ_[p]) =
    Algebra.norm ℚ_[p] z / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] z).valuation :=
  Function.invFun_eq (f := fun w : ℤ_[p] => (w : ℚ_[p]))
    ⟨⟨_, by rw [norm_div, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation (Algebra.norm_ne_zero_iff.2 hz)]
            exact div_self_le_one _⟩, rfl⟩

theorem cycPow_mul (k : ℤ) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : cycPow k (x * y) = cycPow k x * cycPow k y := by
  unfold cycPow
  rw [mul_zpow, ← map_mul]
  refine congrArg _ (PadicInt.ext ?_)
  have a := zpow_ne_zero k hx
  have b := zpow_ne_zero k hy
  rw [PadicInt.coe_mul, cyc_coe (mul_ne_zero a b), cyc_coe a, cyc_coe b, map_mul,
    Padic.valuation_mul (Algebra.norm_ne_zero_iff.2 a) (Algebra.norm_ne_zero_iff.2 b),
    zpow_add₀ (NeZero.ne (p : ℚ_[p])), mul_div_mul_comm]

theorem ori_involutive {R : Type} [CommRing R] (o : Bool) (x : GL (Fin N) R) : idOrInverseTranspose o (idOrInverseTranspose o x) = x := by
  cases o
  · exact Units.ext (Matrix.transpose_transpose x.val)
  · rfl

theorem continuous_ori_generalLinear (o : Bool) : Continuous (idOrInverseTranspose o : GL (Fin N) K → GL (Fin N) K) := by
  cases o
  · exact Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩
  · exact continuous_id

variable {B : Type} [Ring B] [HasQuad K] [Algebra (NormalClosureIntegers K)[X] B] [NeZero N] {P : Par N} {ρ : GL (Fin N) K → B}

theorem heckeFunction_one_apply (ρ : GL (Fin N) K → B) {h : GL (Fin N) K} (hh : h ∈ P.J K) :
    P.hk ρ 1 h = integersToAlgebraHom K B (cycPow P.k h.val.det) * ρ (idOrInverseTranspose P.o h) :=
  if_pos ⟨_, Subgroup.mem_comap.1 hh, 1, one_mem _, by simp⟩

theorem key_map_mul_three_mul_rearrange (a b c : Z2 p) (u v w : B) :
    integersToAlgebraHom K B (a * b * c) * (w * (v * u)) = integersToAlgebraHom K B c * w * (integersToAlgebraHom K B b * v) * (integersToAlgebraHom K B a * u) := by
  have cm : ∀ t r, Commute (integersToAlgebraHom K B t) r := fun t r => Algebra.commutes _ r
  rw [(cm b w).symm.mul_mul_mul_comm, (cm a (w * v)).symm.mul_mul_mul_comm, ← map_mul, ← map_mul, mul_assoc w,
    show c * b * a = a * b * c by ring]

theorem heckeFunction_mul_mul (h : P.IsSub ρ) {y : GL (Fin N) K} (hy : y ∈ mon K N) {g k : GL (Fin N) K} (hg : g ∈ P.J K)
    (hk : k ∈ P.J K) (x : GL (Fin N) K) : P.hk ρ y (g * x * k) = P.hk ρ 1 k * P.hk ρ y x * P.hk ρ 1 g := by
  rw [heckeFunction_one_apply ρ hg, heckeFunction_one_apply ρ hk]
  have hg' : idOrInverseTranspose P.o g ∈ iwahoriSubgroup₈ K N := hg
  have hk' : idOrInverseTranspose P.o k ∈ iwahoriSubgroup₈ K N := hk
  have iff : (∃ a ∈ iwahoriSubgroup₈ K N, ∃ b ∈ iwahoriSubgroup₈ K N, idOrInverseTranspose P.o (g * x * k) = a * y * b) ↔
      ∃ a ∈ iwahoriSubgroup₈ K N, ∃ b ∈ iwahoriSubgroup₈ K N, idOrInverseTranspose P.o x = a * y * b := by
    constructor <;> rintro ⟨a, ha, b, hb, e⟩
    · refine ⟨(idOrInverseTranspose P.o g)⁻¹ * a, mul_mem (inv_mem hg') ha, b * (idOrInverseTranspose P.o k)⁻¹, mul_mem hb (inv_mem hk'), ?_⟩
      calc idOrInverseTranspose P.o x = (idOrInverseTranspose P.o g)⁻¹ * idOrInverseTranspose P.o (g * x * k) * (idOrInverseTranspose P.o k)⁻¹ := by simp [mul_assoc]
        _ = _ := by rw [e]; simp only [mul_assoc]
    · refine ⟨idOrInverseTranspose P.o g * a, mul_mem hg' ha, b * idOrInverseTranspose P.o k, mul_mem hb hk', ?_⟩
      rw [map_mul, map_mul, e]; simp only [mul_assoc]
  unfold Par.hk
  by_cases c : ∃ a ∈ iwahoriSubgroup₈ K N, ∃ b ∈ iwahoriSubgroup₈ K N, idOrInverseTranspose P.o x = a * y * b
  · rw [if_pos c, if_pos (iff.2 c)]
    obtain ⟨a, ha, b, hb, e⟩ := c
    have mx : idOrInverseTranspose P.o x ∈ mon K N := e ▸ mul_mem (mul_mem (iwahori_le_monoid ha) hy) (iwahori_le_monoid hb)
    have nz : ∀ z : GL (Fin N) K, z.val.det ≠ 0 := fun z => ((Matrix.isUnit_iff_isUnit_det _).1 z.isUnit).ne_zero
    rw [map_mul, map_mul, h.mul _ (mul_mem (iwahori_le_monoid hg') mx) _ (iwahori_le_monoid hk'), h.mul _ (iwahori_le_monoid hg') _ mx,
      Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, cycPow_mul _ (mul_ne_zero (nz g) (nz x)) (nz k),
      cycPow_mul _ (nz g) (nz x)]
    exact key_map_mul_three_mul_rearrange ..
  · rw [if_neg c, if_neg (mt iff.1 c), mul_zero, zero_mul]

theorem hk_support (ρ : GL (Fin N) K → B) (y : GL (Fin N) K) :
    ∃ C : Set (GL (Fin N) K), IsCompact C ∧ ∀ x ∉ C, P.hk ρ y x = 0 := by
  refine ⟨(fun ab : GL (Fin N) K × GL (Fin N) K => idOrInverseTranspose P.o (ab.1 * y * ab.2)) '' (iwahoriSubgroup₈ K N : Set _) ×ˢ (iwahoriSubgroup₈ K N : Set _),
    (isCompact_iwahori₅.prod isCompact_iwahori₅).image ((continuous_ori_generalLinear _).comp (by fun_prop)), fun x hx => if_neg ?_⟩
  rintro ⟨a, ha, b, hb, e⟩
  exact hx ⟨(a, b), ⟨ha, hb⟩, by simp only [← e, ori_involutive]⟩

theorem isHecke_heckeFunction (h : P.IsSub ρ) {y : GL (Fin N) K} (hy : y ∈ mon K N) : IsHecke (P.J K) (P.hk ρ 1) (P.hk ρ y) :=
  let ⟨_, hC, hs⟩ := hk_support (P := P) ρ y
  ⟨HasCompactSupport.intro hC hs, fun _ hg _ hk x => heckeFunction_mul_mul h hy hg hk x⟩

theorem commute_dg_zero (z : Kˣ) (g : GL (Fin N) K) : Commute (dg N 0 z) g :=
  Units.ext (by simp [IwAux.stepDiagonal_val, ← Matrix.smul_eq_diagonal_mul, ← Matrix.smul_eq_mul_diagonal])

theorem isHecke_central (h : P.IsSub ρ) (z : Kˣ) : IsHecke (P.J K) (P.hk ρ 1) (P.ctr ρ z) := by
  obtain ⟨C, hC, hs⟩ := hk_support (P := P) ρ 1
  refine ⟨HasCompactSupport.intro (hC.image (continuous_const_mul (dg N 0 z))) fun x hx =>
    hs _ fun m => hx ⟨_, m, mul_inv_cancel_left _ _⟩, fun g hg k hk x => ?_⟩
  show P.hk ρ 1 ((dg N 0 z)⁻¹ * (g * x * k)) = _
  rw [← mul_assoc, ← mul_assoc, ((commute_dg_zero z g).inv_left).eq, mul_assoc g]
  exact heckeFunction_mul_mul h (one_mem _) hg hk _

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubHecke
