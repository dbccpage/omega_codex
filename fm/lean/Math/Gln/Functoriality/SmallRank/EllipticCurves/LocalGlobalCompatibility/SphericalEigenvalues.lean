import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueStatements
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
section
open scoped Matrix Classical NumberField
open IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.LocalGLTwoMatrices
open TameTaylorWilesSystems
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

abbrev ttM (ϖ : (Fv v)ˣ) : Gv v 2 := diagonalPowerOnSet ϖ (firstS 2 1)
abbrev ssM (ϖ : (Fv v)ˣ) : Gv v 2 := diagonalPowerOnSet ϖ {1}
def weylElementGL2 : Gv v 2 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
def lowerUnipotentGL2 (c : Fv v) : Gv v 2 := ⟨!![1, 0; c, 1], !![1, 0; -c, 1], by simp [Matrix.one_fin_two],
  by simp [Matrix.one_fin_two]⟩

theorem tt_val (ϖ : (Fv v)ˣ) : (ttM ϖ).val = !![(ϖ : Fv v), 0; 0, 1] := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [diagonalPowerOnSet, uniformiserDiagonal₂, firstS]
theorem tt_inv_val (ϖ : (Fv v)ˣ) : ((ttM ϖ)⁻¹).val = !![(ϖ : Fv v)⁻¹, 0; 0, 1] := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [diagonalPowerOnSet, uniformiserDiagonal₂, firstS]
theorem diag_one_uniformizer_val (ϖ : (Fv v)ˣ) : (ssM ϖ).val = !![1, 0; 0, (ϖ : Fv v)] := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [diagonalPowerOnSet, uniformiserDiagonal₂]
theorem diag_one_uniformizer_inv_val (ϖ : (Fv v)ˣ) : ((ssM ϖ)⁻¹).val = !![1, 0; 0, (ϖ : Fv v)⁻¹] := by
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [diagonalPowerOnSet, uniformiserDiagonal₂]
theorem conj_t (ϖ : (Fv v)ˣ) (g : Gv v 2) : ((ttM ϖ)⁻¹ * g * ttM ϖ).val =
    !![g.val 0 0, (ϖ : Fv v)⁻¹ * g.val 0 1; g.val 1 0 * ϖ, g.val 1 1] := by
  rw [Units.val_mul, Units.val_mul, tt_val, tt_inv_val]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
theorem conj_s (ϖ : (Fv v)ˣ) (g : Gv v 2) : ((ssM ϖ)⁻¹ * g * ssM ϖ).val =
    !![g.val 0 0, g.val 0 1 * ϖ; (ϖ : Fv v)⁻¹ * g.val 1 0, g.val 1 1] := by
  rw [Units.val_mul, Units.val_mul, diag_one_uniformizer_val, diag_one_uniformizer_inv_val]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
theorem diag_mul_diag_eq_scalar (ϖ : (Fv v)ˣ) : ttM ϖ * ssM ϖ = Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ := by
  refine Units.ext (Matrix.ext fun i j => ?_); rw [Units.val_mul, tt_val, diag_one_uniformizer_val]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp
theorem wt_eq (ϖ : (Fv v)ˣ) : weylElementGL2 * ttM ϖ = ssM ϖ * weylElementGL2 := by
  refine Units.ext (Matrix.ext fun i j => ?_); rw [Units.val_mul, Units.val_mul, tt_val, diag_one_uniformizer_val]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [weylElementGL2]
theorem conj_low (ϖ : (Fv v)ˣ) (c : Fv v) : (ttM ϖ)⁻¹ * lowerUnipotentGL2 c * ttM ϖ = lowerUnipotentGL2 (c * (ϖ : Fv v)) := by
  refine Units.ext (Matrix.ext fun i j => ?_); rw [conj_t]; fin_cases i <;> fin_cases j <;> simp [lowerUnipotentGL2]
end ModularityOverCMFields.LocalGLTwoMatrices
end
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.LocalGLTwoMatrices
open TameTaylorWilesSystems
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

theorem mem_kx' {g : Gv v 2} : g ∈ Kx v 2 ↔ (∀ i j, Valued.v (g.val i j) ≤ 1) ∧ ∀ i j, Valued.v (g⁻¹.val i j) ≤ 1 := by
  rw [(ParahoricHeckeTheory.finIdx K v 2 (fun _ => 0) (fun _ => 0) 1).2.1 g]
  exact ⟨fun h => ⟨fun i j => (h.1 i j).1, fun i j => (h.1 i j).2⟩,
    fun h => ⟨fun i j => ⟨h.1 i j, h.2 i j⟩, fun _ _ c => absurd c (lt_irrefl 0)⟩⟩
theorem unif_lt {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) : Valued.v (ϖ : Fv v) < 1 := by
  rw [hϖ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
theorem unif_inv_mul {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {d : Fv v} (h : Valued.v d < 1) :
    Valued.v ((ϖ : Fv v)⁻¹ * d) ≤ 1 := by
  have := ParahoricBlocks.le_of_unif hϖ h; rwa [Units.val_inv_eq_inv_val] at this
theorem lt_of_inv_mul {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {d : Fv v} (h : Valued.v ((ϖ : Fv v)⁻¹ * d) ≤ 1) :
    Valued.v d < 1 := ParahoricBlocks.lt_of_unif hϖ (by rwa [Units.val_inv_eq_inv_val])
theorem mul_le1 {a b : Fv v} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb
theorem valuation_mul_lt_one_of_le_of_lt₃ {a b : Fv v} (ha : Valued.v a ≤ 1) (hb : Valued.v b < 1) : Valued.v (a * b) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' ha le_rfl) (by rwa [one_mul])
theorem valuation_mul_lt_one_of_lt_of_le₃ {a b : Fv v} (ha : Valued.v a ≤ 1) (hb : Valued.v b < 1) : Valued.v (b * a) < 1 := by
  rw [mul_comm]; exact valuation_mul_lt_one_of_le_of_lt₃ ha hb
theorem det_le {M : Matrix (Fin 2) (Fin 2) (Fv v)} (h : ∀ i j, Valued.v (M i j) ≤ 1) : Valued.v M.det ≤ 1 := by
  rw [Matrix.det_fin_two]
  exact (Valuation.map_sub _ _ _).trans (max_le (mul_le1 (h 0 0) (h 1 1)) (mul_le1 (h 0 1) (h 1 0)))
theorem valued_det_eq_one_of_mem {g : Gv v 2} (hg : g ∈ Kx v 2) : Valued.v g.val.det = 1 := by
  obtain ⟨h1, h2⟩ := mem_kx'.1 hg
  have e : g.val.det * (g⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have e' := congrArg Valued.v e
  rw [map_mul, map_one] at e'
  refine le_antisymm (det_le h1) (not_lt.1 fun c => ?_)
  have := lt_of_le_of_lt (mul_le_mul' le_rfl (det_le h2)) (by rwa [mul_one])
  rw [e'] at this; exact lt_irrefl _ this
theorem valuation_inv_entry_zero_one₂ {g : Gv v 2} (hg : g ∈ Kx v 2) : Valued.v ((g⁻¹).val 0 1) = Valued.v (g.val 0 1) := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  simp [valued_det_eq_one_of_mem hg]
theorem conj_le {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {g : Gv v 2} (h : ∀ i j, Valued.v (g.val i j) ≤ 1)
    (h01 : Valued.v (g.val 0 1) < 1) : ∀ i j, Valued.v (((ttM ϖ)⁻¹ * g * ttM ϖ).val i j) ≤ 1 := by
  intro i j; rw [conj_t]
  fin_cases i <;> fin_cases j
  · exact h 0 0
  · exact unif_inv_mul hϖ h01
  · exact mul_le1 (h 1 0) (unif_lt hϖ).le
  · exact h 1 1
theorem conj_mem_maximalCompact_iff₂ {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {g : Gv v 2} (hg : g ∈ Kx v 2) :
    (ttM ϖ)⁻¹ * g * ttM ϖ ∈ Kx v 2 ↔ Valued.v (g.val 0 1) < 1 := by
  constructor
  · intro h
    have := (mem_kx'.1 h).1 0 1
    rw [conj_t] at this
    exact lt_of_inv_mul hϖ this
  · intro h
    obtain ⟨h1, h2⟩ := mem_kx'.1 hg
    refine mem_kx'.2 ⟨conj_le hϖ h1 h, ?_⟩
    have e : ((ttM ϖ)⁻¹ * g * ttM ϖ)⁻¹ = (ttM ϖ)⁻¹ * g⁻¹ * ttM ϖ := by group
    rw [e]
    exact conj_le hϖ h2 (by rw [valuation_inv_entry_zero_one₂ hg]; exact h)
theorem mem_iwahori_iff₅ {g : Gv v 2} : g ∈ IwahoriSubgroup₃ v 2 ↔ g ∈ Kx v 2 ∧ Valued.v (g.val 1 0) < 1 := by
  rw [(ParahoricHeckeTheory.finIdx K v 2 (fun i => i.val) (fun i => i.val) 1).2.1 g, mem_kx']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun i j => (h1 i j).1, fun i j => (h1 i j).2⟩, h2 1 0 (by decide)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun i j => ⟨h1 i j, h2 i j⟩, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
theorem mem_Kx_of_mem_Iw {g : Gv v 2} (h : g ∈ IwahoriSubgroup₃ v 2) : g ∈ Kx v 2 := (mem_iwahori_iff₅.1 h).1
theorem conj_mem_iwahori {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {g : Gv v 2} (hg : g ∈ Kx v 2) (h : (ttM ϖ)⁻¹ * g * ttM ϖ ∈ Kx v 2) :
    (ttM ϖ)⁻¹ * g * ttM ϖ ∈ IwahoriSubgroup₃ v 2 :=
  mem_iwahori_iff₅.2 ⟨h, by rw [conj_t]; exact valuation_mul_lt_one_of_le_of_lt₃ ((mem_kx'.1 hg).1 1 0) (unif_lt hϖ)⟩
theorem valuation_diag_conj_entry_le_one {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {g : Gv v 2} (h : ∀ i j, Valued.v (g.val i j) ≤ 1)
    (h10 : Valued.v (g.val 1 0) < 1) : ∀ i j, Valued.v (((ssM ϖ)⁻¹ * g * ssM ϖ).val i j) ≤ 1 := by
  intro i j; rw [conj_s]
  fin_cases i <;> fin_cases j
  · exact h 0 0
  · exact mul_le1 (h 0 1) (unif_lt hϖ).le
  · exact unif_inv_mul hϖ h10
  · exact h 1 1
theorem s_conj {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {u : Gv v 2} (hu : u ∈ IwahoriSubgroup₃ v 2) : (ssM ϖ)⁻¹ * u * ssM ϖ ∈ Kx v 2 := by
  have hu' := (IwahoriSubgroup₃ v 2).inv_mem hu
  refine mem_kx'.2 ⟨valuation_diag_conj_entry_le_one hϖ (mem_kx'.1 (mem_Kx_of_mem_Iw hu)).1 (mem_iwahori_iff₅.1 hu).2, ?_⟩
  have e : ((ssM ϖ)⁻¹ * u * ssM ϖ)⁻¹ = (ssM ϖ)⁻¹ * u⁻¹ * ssM ϖ := by group
  rw [e]; exact valuation_diag_conj_entry_le_one hϖ (mem_kx'.1 (mem_Kx_of_mem_Iw hu')).1 (mem_iwahori_iff₅.1 hu').2
theorem lowerUnipotentGL2_mem_maximalCompact {c : Fv v} (hc : Valued.v c ≤ 1) : lowerUnipotentGL2 c ∈ Kx v 2 := by
  refine mem_kx'.2 ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;> simp [lowerUnipotentGL2, hc]
theorem weylElementGL2_mem_Kx : (weylElementGL2 : Gv v 2) ∈ Kx v 2 := by
  refine mem_kx'.2 ⟨fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;> simp [weylElementGL2]
theorem weylElementGL2_notMem_Iw : (weylElementGL2 : Gv v 2) ∉ IwahoriSubgroup₃ v 2 := fun h => by
  have := (mem_iwahori_iff₅.1 h).2; simp [weylElementGL2] at this
theorem col_ne {g : Gv v 2} (hg : g ∈ Kx v 2) (h1 : Valued.v (g.val 0 1) < 1) (h2 : Valued.v (g.val 1 1) < 1) : False := by
  have d := valued_det_eq_one_of_mem hg
  have h := (mem_kx'.1 hg).1
  rw [Matrix.det_fin_two] at d
  have := (Valuation.map_sub _ _ _).trans_lt (max_lt (valuation_mul_lt_one_of_le_of_lt₃ (h 0 0) h2) (valuation_mul_lt_one_of_lt_of_le₃ (h 1 0) h1))
  rw [d] at this; exact lt_irrefl _ this
end ModularityOverCMFields.LocalGLTwoMatrices
end
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.LocalGLTwoMatrices
open TameTaylorWilesSystems
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

theorem weyl_inv_mul_apply_zero_one (u : Gv v 2) : ((weylElementGL2⁻¹ * u).val 0 1) = u.val 1 1 := by
  rw [Units.val_mul]; simp [weylElementGL2, Matrix.mul_apply, Fin.sum_univ_two]
theorem unipotent_inv_mul_apply_one_one {x : Gv v 2} (hx : x ∈ (IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (Gv v 2))) (u : Gv v 2) :
    ((x⁻¹ * u).val 1 1) = u.val 1 1 := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hx.2.1 1 0 (by decide), hx.2.2.1 1]; simp
theorem reps_maximalCompact_insert_weylElement {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {X : Finset (Gv v 2)} (hX : IwahoriCharacters.Reps (IwahoriSubgroup₃ v 2) (ttM ϖ) X)
    (hN : ∀ x ∈ X, x ∈ (IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (Gv v 2))) : IwahoriCharacters.Reps (Kx v 2) (ttM ϖ) (insert weylElementGL2 X) := by
  have XK : ∀ x ∈ X, x ∈ Kx v 2 := fun x hx => mem_Kx_of_mem_Iw (hX.1 x hx)
  refine ⟨fun x hx => ?_, fun u hu => ?_⟩
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact weylElementGL2_mem_Kx
    · exact XK x hx
  have P : ∀ x ∈ Kx v 2, (ttM ϖ)⁻¹ * (x⁻¹ * u) * ttM ϖ ∈ Kx v 2 ↔ Valued.v ((x⁻¹ * u).val 0 1) < 1 :=
    fun x hx => conj_mem_maximalCompact_iff₂ hϖ (mul_mem (inv_mem hx) hu)
  have Pw := P _ weylElementGL2_mem_Kx
  rw [weyl_inv_mul_apply_zero_one] at Pw
  by_cases h11 : Valued.v (u.val 1 1) < 1
  · refine ⟨weylElementGL2, ⟨Finset.mem_insert_self _ _, Pw.2 h11⟩, fun y ⟨hy, hPy⟩ => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rfl
    · exfalso
      refine col_ne (mul_mem (inv_mem (XK y hy)) hu) ((P y (XK y hy)).1 hPy) ?_
      rw [unipotent_inv_mul_apply_one_one (hN y hy)]; exact h11
  have e11 : Valued.v (u.val 1 1) = 1 := le_antisymm ((mem_kx'.1 hu).1 1 1) (not_lt.1 h11)
  have n11 : u.val 1 1 ≠ 0 := fun z => by rw [z, map_zero] at e11; exact zero_ne_one e11
  set c : Fv v := -(u.val 1 0 * (u.val 1 1)⁻¹)
  have hc : Valued.v c ≤ 1 := by
    simp only [c, Valuation.map_neg, map_mul, map_inv₀, e11, inv_one, mul_one]; exact (mem_kx'.1 hu).1 1 0
  have mK := lowerUnipotentGL2_mem_maximalCompact hc
  have mT : (ttM ϖ)⁻¹ * lowerUnipotentGL2 c * ttM ϖ ∈ Kx v 2 := by
    rw [conj_low]; exact lowerUnipotentGL2_mem_maximalCompact (mul_le1 hc (unif_lt hϖ).le)
  have hu' : u * lowerUnipotentGL2 c ∈ IwahoriSubgroup₃ v 2 := by
    refine mem_iwahori_iff₅.2 ⟨mul_mem hu mK, ?_⟩
    rw [Units.val_mul]
    simp only [lowerUnipotentGL2, Matrix.mul_apply, Fin.sum_univ_two]
    have : u.val 1 0 + u.val 1 1 * c = 0 := by simp only [c]; field_simp; ring
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, mul_one, mul_zero, add_zero]
    simp [this]
  have Q : ∀ x, (ttM ϖ)⁻¹ * (x⁻¹ * u) * ttM ϖ ∈ Kx v 2 ↔ (ttM ϖ)⁻¹ * (x⁻¹ * (u * lowerUnipotentGL2 c)) * ttM ϖ ∈ Kx v 2 := by
    intro x
    have e : (ttM ϖ)⁻¹ * (x⁻¹ * (u * lowerUnipotentGL2 c)) * ttM ϖ = ((ttM ϖ)⁻¹ * (x⁻¹ * u) * ttM ϖ) * ((ttM ϖ)⁻¹ * lowerUnipotentGL2 c * ttM ϖ) := by
      group
    rw [e, Subgroup.mul_mem_cancel_right _ mT]
  obtain ⟨x0, ⟨hx0, hq0⟩, hU⟩ := hX.2 _ hu'
  refine ⟨x0, ⟨Finset.mem_insert_of_mem hx0, (Q x0).2 (mem_Kx_of_mem_Iw hq0)⟩, fun y ⟨hy, hPy⟩ => ?_⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact absurd (Pw.1 hPy) h11
  · exact hU y ⟨hy, conj_mem_iwahori hϖ (mul_mem (inv_mem (XK y hy)) (mem_Kx_of_mem_Iw hu')) ((Q y).1 hPy)⟩
end ModularityOverCMFields.LocalGLTwoMatrices
end
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ModularityOverCMFields.LocalGLTwoMatrices
open TameTaylorWilesSystems
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (Gv v 2) V)

theorem u_sum {ϖ : (Fv v)ˣ} {X : Finset (Gv v 2)} {I : Subgroup (Gv v 2)} (hX : IwahoriCharacters.Reps I (ttM ϖ) X) {m : V}
    (hm : m ∈ Iso ρ I 1) : hkR ρ I I 1 (ttM ϖ) m = ∑ x ∈ X, ρ (x * ttM ϖ) m := by
  rw [IwahoriCharacters.heckeOp_eq_sum_reps ρ (I := I) (ψ := 1) ⟨rfl, fun _ _ _ _ => (mul_one _).symm⟩ (fun _ _ _ => rfl) hX hm]
  simp

theorem fix_of {I : Subgroup (Gv v 2)} {m : V} (hm : m ∈ Iso ρ I 1) {g : Gv v 2} (hg : g ∈ I) : ρ g m = m := by
  simpa using (IwahoriCharacters.mem_Iso ρ).1 hm g hg

theorem u_phi_psi {ϖ : (Fv v)ˣ} (hϖ : Unif ϖ) {φ : V} (hφ : φ ∈ Iso ρ (Kx v 2) 1) {lam : ℂ}
    (hT : hkR ρ (Kx v 2) (Kx v 2) 1 (ttM ϖ) φ = lam • φ)
    (hZ : ρ (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ) φ = φ) :
    ρ (ssM ϖ) φ ∈ Iso ρ (IwahoriSubgroup₃ v 2) 1 ∧ φ ∈ Iso ρ (IwahoriSubgroup₃ v 2) 1 ∧
    hkR ρ (IwahoriSubgroup₃ v 2) (IwahoriSubgroup₃ v 2) 1 (ttM ϖ) φ = lam • φ - ρ (ssM ϖ) φ ∧
    hkR ρ (IwahoriSubgroup₃ v 2) (IwahoriSubgroup₃ v 2) 1 (ttM ϖ) (ρ (ssM ϖ) φ) = ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) • φ := by
  obtain ⟨X, hX, hN, hcard⟩ := ParahoricBlocks.reps_first ParahoricHeckeTheory.finIdx hϖ (a := 2) (j := 1) (by norm_num)
  have fK : ∀ g ∈ Kx v 2, ρ g φ = φ := fun g hg => fix_of ρ hφ hg
  have φI : φ ∈ Iso ρ (IwahoriSubgroup₃ v 2) 1 := (IwahoriCharacters.mem_Iso ρ).2 fun u hu => by simp [fK u (mem_Kx_of_mem_Iw hu)]
  have ψI : ρ (ssM ϖ) φ ∈ Iso ρ (IwahoriSubgroup₃ v 2) 1 := (IwahoriCharacters.mem_Iso ρ).2 fun u hu => by
    have e : u * ssM ϖ = ssM ϖ * ((ssM ϖ)⁻¹ * u * ssM ϖ) := by group
    rw [Pi.one_apply, one_smul, ← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply,
      fK _ (s_conj hϖ hu)]
  have wX : weylElementGL2 ∉ X := fun h => weylElementGL2_notMem_Iw (hX.1 _ h)
  refine ⟨ψI, φI, ?_, ?_⟩
  · have hT' := u_sum ρ (reps_maximalCompact_insert_weylElement hϖ hX hN) hφ
    rw [Finset.sum_insert wX, hT, wt_eq, map_mul, Module.End.mul_apply, fK _ weylElementGL2_mem_Kx] at hT'
    rw [u_sum ρ hX φI, hT']; abel
  · rw [u_sum ρ hX ψI]
    have : ∀ x ∈ X, ρ (x * ttM ϖ) (ρ (ssM ϖ) φ) = φ := fun x hx => by
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, diag_mul_diag_eq_scalar, map_mul, Module.End.mul_apply, hZ,
        fK _ (mem_Kx_of_mem_Iw (hX.1 x hx))]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard]
    simp [Nat.cast_smul_eq_nsmul]

theorem eigenvector_in_span_pair {U : Module.End ℂ V} {φ ψ : V} {lam q r1 r2 : ℂ} (h1 : r1 + r2 = lam) (h2 : r1 * r2 = q)
    (hU1 : U φ = lam • φ - ψ) (hU2 : U ψ = q • φ) :
    (ψ - r1 • φ ≠ 0 ∧ U (ψ - r1 • φ) = r1 • (ψ - r1 • φ)) ∨ U φ = r2 • φ := by
  by_cases h : ψ - r1 • φ = 0
  · right
    rw [hU1, ← h1, sub_eq_zero.1 h]; module
  · left
    refine ⟨h, ?_⟩
    rw [map_sub, map_smul, hU1, hU2, ← h1, ← h2]; module
end ModularityOverCMFields.LocalGLTwoMatrices
end
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ModularityOverCMFields.LocalGLTwoMatrices
open TameTaylorWilesSystems

theorem esymm_pair (a b : ℂ) : ({a, b} : Multiset ℂ).esymm 1 = a + b := by
  simp [Multiset.esymm, Multiset.powersetCard_one, Multiset.map_map, Function.comp_def, add_comm]

theorem sqrt_sq (n : ℕ) : ((√(n : ℝ) : ℝ) : ℂ) * ((√(n : ℝ) : ℝ) : ℂ) = (n : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]; simp

theorem half_pow (n : ℕ) : (n : ℂ) ^ (((2 : ℂ) - 1) / 2) = ((√(n : ℝ) : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg n)]; norm_num
theorem one_loc (K : Fld) [NumberField K] (w : AdelicSymplecticBasics.Pl K) (x : (AdelicSymplecticBasics.Fv K w)ˣ) :
    (((Hecke.one K).loc w x : ℂˣ) : ℂ) = 1 := by
  rw [Hecke.loc_apply]; simp [Hecke.one]
end ModularityOverCMFields.LocalGLTwoMatrices

namespace ModularityOverCMFields.Z
open ModularityOverCMFields.LocalGLTwoMatrices TameTaylorWilesSystems

theorem psU : PsU := by
  intro K _ π P hP α hcc hS hsat
  obtain ⟨hP', hs⟩ := hS
  have hs' : (π.loc (pt K P hP).v).Sph := hs
  obtain ⟨a1, -, -, -, -, a6, -⟩ := LocalCoefficients.locF_holds K 2 π (pt K P hP).v
  have hg := a1.1
  obtain ⟨φ, φ0, hφK⟩ := hs'
  have hϖ : Unif (SymplecticTransfer.unif (pt K P hP).v) := UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif
  have hφ : φ ∈ Iso (π.loc (pt K P hP).v).π (Kx (pt K P hP).v 2) 1 :=
    (IwahoriCharacters.mem_Iso _).2 fun k hk => by rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hk; simp [hφK k hk]
  have hT := spherical_hecke_eq_esymm_satake hg ⟨φ, φ0, hφK⟩ hϖ (j := 1) (by norm_num) hφ
  obtain ⟨α', hα', e⟩ := sat_spec hg ⟨φ, φ0, hφK⟩
  have h6 := LinearMap.congr_fun (a6 _ hcc (SymplecticTransfer.unif (pt K P hP).v)) φ
  have h7 : (((Hecke.one K).loc (pt K P hP).v (SymplecticTransfer.unif (pt K P hP).v) : ℂˣ) : ℂ) = 1 := by
    exact one_loc K _ _
  rw [h7, one_smul, Module.End.one_apply] at h6
  obtain ⟨ψI, φI, hU1, hU2⟩ := u_phi_psi (π.loc (pt K P hP).v).π hϖ hφ hT h6
  have hq : GaloisComparison.qq K P = Ideal.absNorm (pt K P hP).v.asIdeal := by
    simp only [GaloisComparison.qq, Ideal.absNorm_apply, Submodule.cardQuot_apply, (pt K P hP).ov]; rfl
  have α0 : α ≠ 0 := by
    have m : α ∈ AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) := by rw [hsat]; simp
    rw [e] at m
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨-, z, -, hz⟩ := hα'
    rw [hz]; intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact (SymplecticTransfer.residueCard_pos₃ (pt K P hP).v).ne' (by exact_mod_cast h.1)
  have hd : ((SymplecticTransfer.δnh (pt K P hP).v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 1)) : ℝ) : ℂ) =
      ((√(Ideal.absNorm (pt K P hP).v.asIdeal : ℝ) : ℝ) : ℂ) := by
    have := ParahoricBlocks.delta_one (pt K P hP).v (a := 2) (by norm_num)
    rw [← half_pow]; exact_mod_cast this
  rw [hsat, esymm_pair] at hU1
  have h2 : ((√(Ideal.absNorm (pt K P hP).v.asIdeal : ℝ) : ℝ) : ℂ) * α *
      (((√(Ideal.absNorm (pt K P hP).v.asIdeal : ℝ) : ℝ) : ℂ) * α⁻¹) = (Ideal.absNorm (pt K P hP).v.asIdeal : ℂ) := by
    rw [mul_mul_mul_comm, sqrt_sq, mul_inv_cancel₀ α0, mul_one]
  have h1 : ((√(Ideal.absNorm (pt K P hP).v.asIdeal : ℝ) : ℝ) : ℂ) * α +
      ((√(Ideal.absNorm (pt K P hP).v.asIdeal : ℝ) : ℝ) : ℂ) * α⁻¹ =
      (SymplecticTransfer.δnh (pt K P hP).v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj 2 1)) : ℂ) * (α + α⁻¹) := by
    rw [← mul_add]; exact congrArg (· * (α + α⁻¹)) hd.symm
  rw [hq]
  rcases eigenvector_in_span_pair h1 h2 hU1 hU2 with ⟨h0, hE⟩ | hE
  · exact Or.inl ⟨SymplecticTransfer.unif _, _, hϖ, h0, sub_mem ψI (Submodule.smul_mem _ _ φI), hE⟩
  · exact Or.inr ⟨SymplecticTransfer.unif _, φ, hϖ, φ0, φI, hE⟩
end ModularityOverCMFields.Z
end
end
