import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.HeckeIsomorphisms
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Parahoric
import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.GroupAlgebraOperators
import Gln.Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeOperatorPowers
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ} [NeZero N]

def m1 (N : ℕ) [NeZero N] : Fin N → ℤ := fun a => if a = 0 then 1 else 0
theorem m1_lt {a b : Fin N} : m1 N a < m1 N b ↔ a ≠ 0 ∧ b = 0 := by
  unfold m1; split_ifs <;> simp [*]
abbrev LineParahoric (v : Pl F) (N : ℕ) [NeZero N] : Subgroup (GLv (Fin N) v) := AutomorphicTensorProduct.ParahoricSubgroups.ParahoricSubgroup₂ v (m1 N)
theorem mem_parahoric_iff_norm_lt_one {g : GLv (Fin N) v} : g ∈ LineParahoric v N ↔ g ∈ IntegralGLSubgroup v (Fin N) ∧ ∀ i, i ≠ 0 → ‖g.val i 0‖ < 1 :=
  AutomorphicTensorProduct.ParahoricSubgroups.mem_parahoricSubgroup₂.trans (and_congr_right fun _ =>
    ⟨fun h i hi => h i 0 (m1_lt.2 ⟨hi, rfl⟩), fun h a b e => by
      obtain ⟨x, rfl⟩ := m1_lt.1 e; exact h a x⟩)
theorem iwahori_le_parahoric₂ : AutomorphicRepresentationsGL.Iw v N ≤ LineParahoric v N := by
  rw [AutomorphicTensorProduct.ParahoricSubgroups.iwahori_eq_parahoricSubgroup]
  refine AutomorphicTensorProduct.ParahoricSubgroups.parahoricSubgroup_mono fun a b e => ?_
  obtain ⟨x, rfl⟩ := m1_lt.1 e
  have : (a : ℕ) ≠ 0 := fun h => x (Fin.ext (by simpa using h))
  have h0 : ((0 : Fin N) : ℕ) = 0 := by simp
  simp only [AutomorphicTensorProduct.ParahoricSubgroups.m0]; omega
theorem parahoric_le_integralGL₂ : LineParahoric v N ≤ IntegralGLSubgroup v (Fin N) := AutomorphicTensorProduct.ParahoricSubgroups.parahoricSubgroup_le_integralGL
theorem isOpen_parahoric₃ : IsOpen (LineParahoric v N : Set (GLv (Fin N) v)) := AutomorphicTensorProduct.ParahoricSubgroups.isOpen_parahoric₂
theorem isCompact_parahoric₃ : IsCompact (LineParahoric v N : Set (GLv (Fin N) v)) := AutomorphicTensorProduct.ParahoricSubgroups.isCompact_parahoric₂
theorem permGL_mem_parahoric {s : Equiv.Perm (Fin N)} (h : s 0 = 0) : permGL (Fv F v) s ∈ LineParahoric v N :=
  mem_parahoric_iff_norm_lt_one.2 ⟨permGL_mem s, fun i hi => by
    show ‖(1 : Matrix (Fin N) (Fin N) (Fv F v)) i (s 0)‖ < 1
    rw [h, one_apply_ne hi, norm_zero]; exact one_pos⟩
def cm (v : Pl F) (a : Fin N) : GLv (Fin N) v := permGL (Fv F v) (Equiv.swap 0 a)
def Cl (a : Fin N) (g : GLv (Fin N) v) : Prop := ∃ b ∈ weightParabolicGL v (mu N), ∃ k ∈ LineParahoric v N, g = b * cm v a * k
theorem Cl_ex (g : GLv (Fin N) v) : ∃ a, Cl a g := by
  obtain ⟨w, b, hb, i, hi, rfl⟩ := exists_Ce g
  refine ⟨w 0, b, hb, permGL _ (Equiv.swap 0 (w 0) * w) * i, mul_mem (permGL_mem_parahoric (by simp)) (iwahori_le_parahoric₂ hi), ?_⟩
  have e : permGL (Fv F v) w = cm v (w 0) * permGL _ (Equiv.swap 0 (w 0) * w) := by
    rw [cm, ← perm_mul, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  rw [e]; simp only [mul_assoc]
theorem Cl_l {b g : GLv (Fin N) v} {a : Fin N} (hb : b ∈ weightParabolicGL v (mu N)) : Cl a (b * g) ↔ Cl a g :=
  ⟨fun ⟨c, x, i, y, e⟩ => ⟨_, mul_mem (inv_mem hb) x, i, y, by rw [mul_assoc, mul_assoc, ← mul_assoc c, ← e]; group⟩,
   fun ⟨c, x, i, y, e⟩ => ⟨_, mul_mem hb x, i, y, by rw [e]; group⟩⟩
theorem Cl_r {k g : GLv (Fin N) v} {a : Fin N} (hk : k ∈ LineParahoric v N) : Cl a (g * k) ↔ Cl a g :=
  ⟨fun ⟨c, x, i, y, e⟩ => ⟨c, x, _, mul_mem y (inv_mem hk), by rw [← mul_assoc, ← e]; group⟩,
   fun ⟨c, x, i, y, e⟩ => ⟨c, x, _, mul_mem y hk, by rw [e]; group⟩⟩
theorem Cl_cm (a : Fin N) : Cl a (cm v a) := ⟨1, one_mem _, 1, one_mem _, by simp⟩
def IsOnFirstLineModUniformizer (c : Fin N → Fv F v) : Prop := ‖c 0‖ = 1 ∧ ∀ j, j ≠ 0 → ‖c j‖ < 1
theorem k00 {k : GLv (Fin N) v} (hk : k ∈ LineParahoric v N) : ‖k.val 0 0‖ = 1 := by
  obtain ⟨h1, h2⟩ := mem_parahoric_iff_norm_lt_one.1 hk
  have hi := mem_integralGLSubgroup.1 h1
  refine le_antisymm (hi.1 0 0) (not_lt.1 fun h => ?_)
  have e : ((k⁻¹).val * k.val) 0 0 = 1 := by rw [Units.inv_mul]; simp
  have t : ‖((k⁻¹).val * k.val) 0 0‖ ≤ (qv v)⁻¹ := by
    rw [mul_apply]
    refine norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun l _ => ?_
    rw [norm_mul]
    have : ‖k.val l 0‖ ≤ (qv v)⁻¹ := (norm_lt_one_iff _).1 (by
      by_cases e : l = 0
      · rw [e]; exact h
      · exact h2 l e)
    exact (mul_le_of_le_one_left (norm_nonneg _) (hi.2 0 l)).trans this
  rw [e, norm_one] at t
  exact absurd t (not_le.2 (inv_residueCard_lt_one₂ v))
theorem IsOnFirstLineModUniformizer.act {k : GLv (Fin N) v} (hk : k ∈ LineParahoric v N) {c : Fin N → Fv F v} (hc : IsOnFirstLineModUniformizer c) : IsOnFirstLineModUniformizer (k.val *ᵥ c) := by
  obtain ⟨h1, h2⟩ := mem_parahoric_iff_norm_lt_one.1 hk
  have hi := mem_integralGLSubgroup.1 h1
  have rest : ∀ j, ‖∑ l ∈ Finset.univ.erase 0, k.val j l * c l‖ ≤ (qv v)⁻¹ := fun j =>
    norm_sum_le_of_le_local _ _ (inv_residueCard_pos₂ v).le fun l hl => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hi.1 j l)).trans
        ((norm_lt_one_iff _).1 (hc.2 l (Finset.ne_of_mem_erase hl)))
  have sp : ∀ j, (k.val *ᵥ c) j = k.val j 0 * c 0 + ∑ l ∈ Finset.univ.erase 0, k.val j l * c l := fun j => by
    show ∑ l, k.val j l * c l = _
    rw [Finset.add_sum_erase _ (fun l => k.val j l * c l) (Finset.mem_univ _)]
  refine ⟨?_, fun j hj => ?_⟩
  · rw [sp]
    have e1 : ‖k.val 0 0 * c 0‖ = 1 := by rw [norm_mul, k00 hk, hc.1, one_mul]
    have l1 := (rest 0).trans_lt (inv_residueCard_lt_one₂ v)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [e1]; exact l1.ne'), e1]
    exact max_eq_left l1.le
  · rw [sp, norm_lt_one_iff]
    refine norm_add_le_of_le_local ?_ (rest j)
    rw [norm_mul, hc.1, mul_one]
    exact (norm_lt_one_iff _).1 (h2 j hj)
def ParahoricCellCondition (i : Fin N) (g : GLv (Fin N) v) : Prop := ∃ c : Fin N → Fv F v, IsOnFirstLineModUniformizer c ∧ ∀ j, i < j → (g.val *ᵥ c) j = 0
theorem Pc_of_Pc_mul_Kp {k g : GLv (Fin N) v} {i : Fin N} (hk : k ∈ LineParahoric v N) : ParahoricCellCondition i (g * k) → ParahoricCellCondition i g := fun ⟨c, h, e⟩ =>
  ⟨_, h.act hk, fun j l => by rw [mulVec_mulVec, ← Units.val_mul]; exact e j l⟩
theorem Pc_mul_Kp_iff {k g : GLv (Fin N) v} {i : Fin N} (hk : k ∈ LineParahoric v N) : ParahoricCellCondition i (g * k) ↔ ParahoricCellCondition i g :=
  ⟨Pc_of_Pc_mul_Kp hk, fun h => Pc_of_Pc_mul_Kp (inv_mem hk) (by simpa using h)⟩
theorem Pc_parGL_mul_of_Pc {b g : GLv (Fin N) v} {i : Fin N} (hb : b ∈ weightParabolicGL v (mu N)) : ParahoricCellCondition i g → ParahoricCellCondition i (b * g) := fun ⟨c, h, e⟩ =>
  ⟨c, h, fun j l => by
    rw [Units.val_mul, ← mulVec_mulVec]
    show ∑ m, b.val j m * (g.val *ᵥ c) m = 0
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases lt_or_ge m j with e1 | e1
    · rw [hb j m (by simp [mu]; omega), zero_mul]
    · rw [e m (l.trans_le e1), mul_zero]⟩
theorem Pc_parGL_mul_iff {b g : GLv (Fin N) v} {i : Fin N} (hb : b ∈ weightParabolicGL v (mu N)) : ParahoricCellCondition i (b * g) ↔ ParahoricCellCondition i g :=
  ⟨fun h => by simpa using Pc_parGL_mul_of_Pc (inv_mem hb) h, Pc_parGL_mul_of_Pc hb⟩
theorem perm_mv (s : Equiv.Perm (Fin N)) (c : Fin N → Fv F v) (j : Fin N) :
    ((permGL (Fv F v) s).val *ᵥ c) j = c (s.symm j) := by
  show ∑ l, (1 : Matrix (Fin N) (Fin N) (Fv F v)) j (s l) * c l = _
  rw [Finset.sum_eq_single (s.symm j) (fun l _ h => by
    rw [one_apply_ne (fun e => h (by simp [e])), zero_mul]) (by simp)]
  rw [Equiv.apply_symm_apply, one_apply_eq, one_mul]
theorem Pc_permGL_iff (s : Equiv.Perm (Fin N)) (i : Fin N) : ParahoricCellCondition i (permGL (Fv F v) s) ↔ s 0 ≤ i := by
  constructor
  · rintro ⟨c, h, e⟩
    by_contra l
    have := e (s 0) (not_le.1 l)
    rw [perm_mv, Equiv.symm_apply_apply] at this
    simpa [this] using h.1
  · intro l
    refine ⟨Pi.single 0 1, ⟨by simp, fun j hj => by simp [hj]⟩, fun j e => ?_⟩
    rw [perm_mv, Pi.single_apply, if_neg]
    intro e'
    rw [Equiv.symm_apply_eq] at e'
    rw [e'] at e
    exact absurd e (not_lt.2 l)
theorem iff_le_of_inBorelParahoricCell {a i : Fin N} {g : GLv (Fin N) v} (h : Cl a g) : ParahoricCellCondition i g ↔ a ≤ i := by
  obtain ⟨b, hb, k, hk, rfl⟩ := h
  rw [Pc_mul_Kp_iff hk, Pc_parGL_mul_iff hb, cm, Pc_permGL_iff]; simp
theorem inBorelParahoricCell_unique {a a' : Fin N} {g : GLv (Fin N) v} (h : Cl a g) (h' : Cl a' g) : a = a' :=
  le_antisymm ((iff_le_of_inBorelParahoricCell h).1 ((iff_le_of_inBorelParahoricCell h').2 le_rfl)) ((iff_le_of_inBorelParahoricCell h').1 ((iff_le_of_inBorelParahoricCell h).2 le_rfl))
end HeckeOperatorPowers
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeOperatorPowers
variable {N : ℕ}

def HasNonzeroEntries (y : Fin N → ℂ) : Prop := ∀ i, y i ≠ 0

def IsLaurentPolynomialFunction₂ (f : (Fin N → ℂ) → ℂ) : Prop :=
  ∃ (p : MvPolynomial (Fin N) ℂ) (k : ℕ), ∀ y, HasNonzeroEntries y → f y * (∏ i, y i) ^ k = MvPolynomial.eval y p

theorem IsLaurentPolynomialFunction₂.const (c : ℂ) : IsLaurentPolynomialFunction₂ (N := N) fun _ => c := ⟨MvPolynomial.C c, 0, fun y _ => by simp⟩

theorem IsLaurentPolynomialFunction₂.add {f g : (Fin N → ℂ) → ℂ} (hf : IsLaurentPolynomialFunction₂ f) (hg : IsLaurentPolynomialFunction₂ g) : IsLaurentPolynomialFunction₂ fun y => f y + g y := by
  obtain ⟨p, k, h⟩ := hf
  obtain ⟨p', k', h'⟩ := hg
  refine ⟨p * (∏ i, MvPolynomial.X i) ^ k' + p' * (∏ i, MvPolynomial.X i) ^ k, k + k', fun y hy => ?_⟩
  simp only [map_add, map_mul, map_pow, map_prod, MvPolynomial.eval_X, ← h y hy, ← h' y hy]
  ring

theorem IsLaurentPolynomialFunction₂.mul {f g : (Fin N → ℂ) → ℂ} (hf : IsLaurentPolynomialFunction₂ f) (hg : IsLaurentPolynomialFunction₂ g) : IsLaurentPolynomialFunction₂ fun y => f y * g y := by
  obtain ⟨p, k, h⟩ := hf
  obtain ⟨p', k', h'⟩ := hg
  refine ⟨p * p', k + k', fun y hy => ?_⟩
  simp only [map_mul, ← h y hy, ← h' y hy]
  ring

theorem IsLaurentPolynomialFunction₂.sum {ι : Type} (s : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (hf : ∀ i ∈ s, IsLaurentPolynomialFunction₂ (f i)) :
    IsLaurentPolynomialFunction₂ fun y => ∑ i ∈ s, f i y := by
  induction s using Finset.induction_on with
  | empty => simpa using IsLaurentPolynomialFunction₂.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsLaurentPolynomialFunction₂.coord (i : Fin N) : IsLaurentPolynomialFunction₂ (N := N) fun y => y i := ⟨MvPolynomial.X i, 0, fun y _ => by simp⟩

theorem IsLaurentPolynomialFunction₂.inv (i : Fin N) : IsLaurentPolynomialFunction₂ (N := N) fun y => (y i)⁻¹ :=
  ⟨∏ j ∈ Finset.univ.erase i, MvPolynomial.X j, 1, fun y hy => by
    rw [pow_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), inv_mul_cancel_left₀ (hy i)]
    simp [map_prod]⟩

theorem IsLaurentPolynomialFunction₂.zpow (i : Fin N) (m : ℤ) : ∃ f : (Fin N → ℂ) → ℂ, IsLaurentPolynomialFunction₂ f ∧ ∀ y, HasNonzeroEntries y → f y = y i ^ m := by
  obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
  · refine ⟨fun y => y i ^ k, ?_, fun y _ => by simp⟩
    induction k with
    | zero => simpa using IsLaurentPolynomialFunction₂.const 1
    | succ k ih => simpa [pow_succ] using ih.mul (IsLaurentPolynomialFunction₂.coord i)
  · refine ⟨fun y => (y i)⁻¹ ^ k, ?_, fun y _ => by simp⟩
    induction k with
    | zero => simpa using IsLaurentPolynomialFunction₂.const 1
    | succ k ih => simpa [pow_succ] using ih.mul (IsLaurentPolynomialFunction₂.inv i)

theorem IsLaurentPolynomialFunction₂.congr {f g : (Fin N → ℂ) → ℂ} (hf : IsLaurentPolynomialFunction₂ f) (h : ∀ y, HasNonzeroEntries y → g y = f y) : IsLaurentPolynomialFunction₂ g := by
  obtain ⟨p, k, e⟩ := hf
  exact ⟨p, k, fun y hy => by rw [h y hy, e y hy]⟩

theorem IsLaurentPolynomialFunction₂.prod {ι : Type} (s : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (hf : ∀ i ∈ s, IsLaurentPolynomialFunction₂ (f i)) :
    IsLaurentPolynomialFunction₂ fun y => ∏ i ∈ s, f i y := by
  induction s using Finset.induction_on with
  | empty => simpa using IsLaurentPolynomialFunction₂.const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsLaurentPolynomialFunction₂.mono (m : Fin N → ℤ) (c : ℂ) : IsLaurentPolynomialFunction₂ (N := N) fun y => c * ∏ i, y i ^ m i := by
  choose f hf hf' using fun i => IsLaurentPolynomialFunction₂.zpow (N := N) i (m i)
  exact ((IsLaurentPolynomialFunction₂.const c).mul (IsLaurentPolynomialFunction₂.prod Finset.univ fun i _ => hf i)).congr fun y hy => by
    simp only [hf' _ y hy]

theorem IsLaurentPolynomialFunction₂.perm {f : (Fin N → ℂ) → ℂ} (hf : IsLaurentPolynomialFunction₂ f) (s : Equiv.Perm (Fin N)) : IsLaurentPolynomialFunction₂ fun y => f (y ∘ s) := by
  obtain ⟨p, k, e⟩ := hf
  refine ⟨MvPolynomial.rename s p, k, fun y hy => ?_⟩
  have := e (y ∘ s) fun i => hy _
  rw [MvPolynomial.eval_rename, ← this]
  congr 2
  exact (Equiv.prod_comp s y).symm

theorem IsLaurentPolynomialFunction₂.dense {q : ℂ} (hq : q ≠ 1) {f : (Fin N → ℂ) → ℂ} (hf : IsLaurentPolynomialFunction₂ f)
    (h : ∀ y, HasNonzeroEntries y → (∀ i j, y i ≠ q * y j) → f y = 0) : ∀ y, HasNonzeroEntries y → f y = 0 := by
  obtain ⟨p, k, e⟩ := hf
  let D : MvPolynomial (Fin N) ℂ := ∏ i, ∏ j, (MvPolynomial.X i - MvPolynomial.C q * MvPolynomial.X j)
  let P : MvPolynomial (Fin N) ℂ := ∏ i, MvPolynomial.X i
  have hD : D ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ hz => ?_
    by_cases hij : i = j
    · subst hij
      have := congrArg (MvPolynomial.eval (fun _ : Fin N => (1 : ℂ))) hz
      simp at this
      exact hq (sub_eq_zero.1 this).symm
    · have := congrArg (MvPolynomial.eval (fun l : Fin N => if l = i then (1 : ℂ) else 0)) hz
      simp [Ne.symm hij] at this
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i
  have hz : p * D * P = 0 := by
    refine MvPolynomial.funext fun y => ?_
    rw [map_zero, map_mul, map_mul]
    by_cases hy : HasNonzeroEntries y
    · by_cases hl : ∀ i j, y i ≠ q * y j
      · rw [← e y hy, h y hy hl]; simp
      · push Not at hl
        obtain ⟨i, j, hij⟩ := hl
        have : MvPolynomial.eval y D = 0 := by
          simp only [D, map_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
          simp [hij]
        rw [this]; simp
    · obtain ⟨i, hi⟩ := not_forall_not.1 hy
      have : MvPolynomial.eval y P = 0 := by
        simp only [P, map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi)
      rw [this, mul_zero]
  have hp : p = 0 := by
    rcases mul_eq_zero.1 hz with h1 | h1
    · exact (mul_eq_zero.1 h1).resolve_right hD
    · exact absurd h1 hP
  intro y hy
  have := e y hy
  rw [hp, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => hy i))
theorem IsLaurentPolynomialFunction₂.sub {f g : (Fin N → ℂ) → ℂ} (hf : IsLaurentPolynomialFunction₂ f) (hg : IsLaurentPolynomialFunction₂ g) : IsLaurentPolynomialFunction₂ fun y => f y - g y :=
  (hf.add ((IsLaurentPolynomialFunction₂.const (-1)).mul hg)).congr fun y _ => by ring

def LPm (M : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ) : Prop := ∀ a b, IsLaurentPolynomialFunction₂ fun y => M y a b

theorem LPm.mul {M M' : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} (h : LPm M) (h' : LPm M') :
    LPm fun y => M y * M' y := fun a b => by
  simp only [Matrix.mul_apply]
  exact IsLaurentPolynomialFunction₂.sum _ fun l _ => (h a l).mul (h' l b)

theorem LPm.pow {M : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} (h : LPm M) (k : ℕ) : LPm fun y => M y ^ k := by
  induction k with
  | zero => intro a b; simpa using IsLaurentPolynomialFunction₂.const _
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem LPm.sub {M M' : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} (h : LPm M) (h' : LPm M') :
    LPm fun y => M y - M' y := fun a b => by
  simp only [Matrix.sub_apply]
  exact (h a b).sub (h' a b)

theorem LPm.smul {f : (Fin N → ℂ) → ℂ} {M : (Fin N → ℂ) → Matrix (Fin N) (Fin N) ℂ} (hf : IsLaurentPolynomialFunction₂ f) (h : LPm M) :
    LPm fun y => f y • M y := fun a b => by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hf.mul (h a b)

theorem pow_ker (M : Matrix (Fin N) (Fin N) ℂ) (s : ℕ) {c : Fin N → ℂ} (h : (M ^ s).mulVec c = 0) :
    (M ^ N).mulVec c = 0 := by
  have := Module.End.ker_pow_le_ker_pow_finrank (Matrix.toLin' M) s
  have h1 : c ∈ LinearMap.ker (Matrix.toLin' M ^ s) := by
    rw [LinearMap.mem_ker, ← Matrix.toLin'_pow, Matrix.toLin'_apply, h]
  have h2 := this h1
  rwa [Module.finrank_fin_fun, LinearMap.mem_ker, ← Matrix.toLin'_pow, Matrix.toLin'_apply] at h2
end HeckeOperatorPowers
end UnitarySimilitudeShimura
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw
open MeasureTheory PiTensorProduct LocalHarmonicAnalysis.Sph
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeOperatorPowers
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ} [NeZero N] {z : Fin N → ℂ}

def fa (v : Pl F) (z : Fin N → ℂ) (a : Fin N) : (RP v z).Y :=
  have r : ∀ k ∈ LineParahoric v N, SymplecticTransfer.rt k (fun g => ε.symm (if Cl a g then iwasawaSphericalFunction (al v z) g else 0)) =
      fun g => (ε.symm (if Cl a g then iwasawaSphericalFunction (al v z) g else 0) : TrivialBorelTensor v N) := fun k hk => funext fun g => by
    simp only [SymplecticTransfer.rt, Cl_r hk, (isPhi_iwasawaSphericalFunction _).right k (parahoric_le_integralGL₂ hk)]
  ⟨_, mem_principalSeries.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, isOpen_parahoric₃, r⟩, fun b hb g => by
    rw [Cl_l hb, spherical_borel_mul hb, ← map_smul]; split_ifs <;> simp⟩⟩
theorem fa_val_apply (a : Fin N) (g : GLv (Fin N) v) :
    (fa v z a).1 g = ε.symm (if Cl a g then iwasawaSphericalFunction (al v z) g else 0) := rfl
theorem cm_K (a : Fin N) : cm v a ∈ IntegralGLSubgroup v (Fin N) := permGL_mem _
theorem eps_symm (x : ℂ) : (ε : TrivialBorelTensor v N ≃ₗ[ℂ] ℂ) ((ε : TrivialBorelTensor v N ≃ₗ[ℂ] ℂ).symm x) = x :=
  LinearEquiv.apply_symm_apply _ _
theorem fa_mem_fx_Kp (a : Fin N) : fa v z a ∈ fx (RP v z).π (LineParahoric v N) := fun k hk => Subtype.ext (funext fun g => by
  show (fa v z a).1 (g * k) = (fa v z a).1 g
  simp only [fa_val_apply, Cl_r hk, (isPhi_iwasawaSphericalFunction _).right k (parahoric_le_integralGL₂ hk)])
def evalAtCellRepresentatives (v : Pl F) (z : Fin N → ℂ) : (RP v z).Y →ₗ[ℂ] Fin N → ℂ :=
  ⟨⟨fun f a => ε (f.1 (cm v a)), fun _ _ => funext fun _ => map_add ε _ _⟩, fun _ _ => funext fun _ => map_smul ε _ _⟩
theorem cellEvaluation_apply (f : (RP v z).Y) (a : Fin N) : evalAtCellRepresentatives v z f a = ε (f.1 (cm v a)) := rfl
theorem cellEvaluation_action (f : (RP v z).Y) (g : GLv (Fin N) v) (a : Fin N) : evalAtCellRepresentatives v z ((RP v z).π g f) a = ε (f.1 (cm v a * g)) := rfl
theorem evz_fa_eq_single (a : Fin N) : evalAtCellRepresentatives v z (fa v z a) = Pi.single a 1 := funext fun b => by
  rw [cellEvaluation_apply, fa_val_apply, eps_symm, iwasawaSphericalFunction_of_integral (cm_K _), Pi.single_apply]
  exact if_congr ⟨fun h => inBorelParahoricCell_unique (Cl_cm b) h, fun e => e ▸ Cl_cm b⟩ rfl rfl
theorem val_Y {f : (RP v z).Y} (hf : f ∈ fx (RP v z).π (LineParahoric v N)) {a : Fin N} {g : GLv (Fin N) v} (h : Cl a g) :
    ε (f.1 g) = iwasawaSphericalFunction (al v z) g * ε (f.1 (cm v a)) := by
  obtain ⟨b, hb, k, hk, rfl⟩ := h
  have h1 : f.1 (b * cm v a * k) = f.1 (b * cm v a) := congrFun (congrArg Subtype.val (hf k hk)) _
  have h2 : iwasawaSphericalFunction (al v z) (b * cm v a * k) = ch z b := by
    rw [mul_assoc, spherical_borel_mul hb, iwasawaSphericalFunction_of_integral (mul_mem (cm_K _) (parahoric_le_integralGL₂ hk)), mul_one]
  rw [h1, (mem_principalSeries.1 f.2).2 b hb, h2, map_smul, smul_eq_mul]
theorem val_sum {f : (RP v z).Y} (hf : f ∈ fx (RP v z).π (LineParahoric v N)) (g : GLv (Fin N) v) :
    ε (f.1 g) = ∑ b, (if Cl b g then iwasawaSphericalFunction (al v z) g else 0) * evalAtCellRepresentatives v z f b := by
  obtain ⟨a, ha⟩ := Cl_ex g
  rw [Finset.sum_eq_single a (fun b _ e => by rw [if_neg fun h => e (inBorelParahoricCell_unique h ha), zero_mul]) (by simp),
    if_pos ha, cellEvaluation_apply, val_Y hf ha]
theorem eq_zero_of_cellEvaluation_eq_zero {f : (RP v z).Y} (hf : f ∈ fx (RP v z).π (LineParahoric v N)) (h : evalAtCellRepresentatives v z f = 0) : f = 0 :=
  Subtype.ext (funext fun g => ε.map_eq_zero_iff.1 (by rw [val_sum hf, h]; simp))
def ParahoricHeckeMatrix (φ : GLv (Fin N) v → ℤ) (S : Finset (GLv (Fin N) v ⧸ LineParahoric v N)) (y : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  of fun a b => ∑ δ ∈ S, (φ δ.out : ℂ) * if Cl b (cm v a * δ.out) then iwasawaSphericalFunction y (cm v a * δ.out) else 0
theorem evz_hk_eq_Am_mulVec {φ : GLv (Fin N) v → ℤ} (hφ : HFn (LineParahoric v N) φ) {f : (RP v z).Y} (hf : f ∈ fx (RP v z).π (LineParahoric v N)) :
    evalAtCellRepresentatives v z (hk (LineParahoric v N) (RP v z).π φ f) = (ParahoricHeckeMatrix φ (Hk.sup hφ) (al v z)).mulVec (evalAtCellRepresentatives v z f) := funext fun a => by
  rw [Hk.hk_eq hφ, LinearMap.sum_apply, map_sum, Finset.sum_apply]
  simp only [LinearMap.smul_apply, map_zsmul, Pi.smul_apply, cellEvaluation_action, val_sum hf, mulVec, dotProduct, ParahoricHeckeMatrix, of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, Finset.mul_sum]
  simp only [mul_assoc]
theorem parahoricCellAlgebra_parahoricHeckeMatrix (φ : GLv (Fin N) v → ℤ) (S : Finset (GLv (Fin N) v ⧸ LineParahoric v N)) : LPm (ParahoricHeckeMatrix φ S) := fun a b => by
  simp only [ParahoricHeckeMatrix, of_apply]
  refine IsLaurentPolynomialFunction₂.sum _ fun δ _ => (IsLaurentPolynomialFunction₂.const _).mul ?_
  by_cases h : Cl b (cm v a * δ.out)
  · simp only [if_pos h]
    exact IsLaurentPolynomialFunction₂.mono _ _
  · simpa only [if_neg h] using IsLaurentPolynomialFunction₂.const 0
theorem cellEvaluation_hecke_pow {φ : GLv (Fin N) v → ℤ} (hφ : HFn (LineParahoric v N) φ) (k : ℕ) {f : (RP v z).Y} (hf : f ∈ fx (RP v z).π (LineParahoric v N)) :
    evalAtCellRepresentatives v z ((hk (LineParahoric v N) (RP v z).π φ ^ k) f) = (ParahoricHeckeMatrix φ (Hk.sup hφ) (al v z) ^ k).mulVec (evalAtCellRepresentatives v z f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have h1 : hk (LineParahoric v N) (RP v z).π φ f ∈ fx (RP v z).π (LineParahoric v N) := fun a ha =>
      Hk.mem_subgroupFixedVectors₂.1 (Hk.heckeOperator_mem_fixedVectors₃ hφ (Hk.mem_subgroupFixedVectors₂.2 hf)) a ha
    rw [pow_succ, Module.End.mul_apply, ih h1, evz_hk_eq_Am_mulVec hφ hf, pow_succ, Matrix.mulVec_mulVec]
theorem ex_f (c : Fin N → ℂ) : ∃ f : (RP v z).Y, f ∈ fx (RP v z).π (LineParahoric v N) ∧ evalAtCellRepresentatives v z f = c :=
  ⟨∑ a, c a • fa v z a, sum_mem fun a _ => Submodule.smul_mem _ _ (fa_mem_fx_Kp a), by
    simp only [map_sum, map_smul, evz_fa_eq_single]; ext; simp [Pi.single_apply]⟩
def sp (v : Pl F) (z : Fin N → ℂ) : (RP v z).Y :=
  have r : ∀ k ∈ IntegralGLSubgroup v (Fin N), SymplecticTransfer.rt k (fun g => ε.symm (iwasawaSphericalFunction (al v z) g)) =
      fun g => (ε.symm (iwasawaSphericalFunction (al v z) g) : TrivialBorelTensor v N) := fun k hk => funext fun g => by
    simp only [SymplecticTransfer.rt, (isPhi_iwasawaSphericalFunction _).right k hk]
  ⟨_, mem_principalSeries.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, r⟩, fun b hb g => by rw [spherical_borel_mul hb, ← map_smul, smul_eq_mul]⟩⟩
theorem sp_val_apply_eq_sphF (g : GLv (Fin N) v) : (sp v z).1 g = ε.symm (iwasawaSphericalFunction (al v z) g) := rfl
theorem sphericalVector_val (g : GLv (Fin N) v) : ε ((sp v z).1 g) = iwasawaSphericalFunction (al v z) g := by
  rw [sp_val_apply_eq_sphF, eps_symm]
theorem sphericalVector_mem_fixed : sp v z ∈ fx (RP v z).π (IntegralGLSubgroup v (Fin N)) := fun k hk => Subtype.ext (funext fun g => by
  show (sp v z).1 (g * k) = (sp v z).1 g
  rw [sp_val_apply_eq_sphF, sp_val_apply_eq_sphF, (isPhi_iwasawaSphericalFunction _).right k hk])
theorem sphericalVector_ne_zero : sp v z ≠ 0 := fun e => by
  have := sphericalVector_val (v := v) (z := z) 1
  rw [e, iwasawaSphericalFunction_of_integral (one_mem _)] at this
  have h0 : ε ((0 : (RP v z).Y).1 1) = 0 := map_zero ε
  exact zero_ne_one (h0.symm.trans this)
theorem rig {f : (RP v z).Y} (hf : f ∈ fx (RP v z).π (IntegralGLSubgroup v (Fin N))) : f = ε (f.1 1) • sp v z := by
  refine Subtype.ext (funext fun g => ε.injective ?_)
  obtain ⟨w, b, hb, i, hi, rfl⟩ := exists_Ce g
  have h1 : f.1 (b * permGL _ w * i) = f.1 b := by
    have : (b * permGL _ w * i) = b * (permGL _ w * i) := mul_assoc _ _ _
    rw [this]
    exact congrFun (congrArg Subtype.val (hf _ (mul_mem (permGL_mem _) (I_le hi)))) b
  have h2 : f.1 b = ch z b • f.1 1 := by simpa using (mem_principalSeries.1 f.2).2 b hb 1
  have h3 : iwasawaSphericalFunction (al v z) (b * permGL _ w * i) = ch z b := by
    rw [mul_assoc, spherical_borel_mul hb, iwasawaSphericalFunction_of_integral (mul_mem (permGL_mem _) (I_le hi)), mul_one]
  show ε (f.1 _) = ε ((ε (f.1 1) • sp v z).1 _)
  rw [h1, h2, map_smul, smul_eq_mul]
  show _ = ε (ε (f.1 1) • (sp v z).1 _)
  rw [map_smul, sphericalVector_val, h3, smul_eq_mul, mul_comm]
def Sat (φ : GLv (Fin N) v → ℤ) (S : Finset (GLv (Fin N) v ⧸ IntegralGLSubgroup v (Fin N))) (y : Fin N → ℂ) : ℂ :=
  ∑ δ ∈ S, (φ δ.out : ℂ) * iwasawaSphericalFunction y δ.out
theorem satakeTransform_isLaurentPolynomial (φ : GLv (Fin N) v → ℤ) (S : Finset (GLv (Fin N) v ⧸ IntegralGLSubgroup v (Fin N))) : IsLaurentPolynomialFunction₂ (Sat φ S) :=
  IsLaurentPolynomialFunction₂.sum _ fun δ _ => (IsLaurentPolynomialFunction₂.const _).mul (IsLaurentPolynomialFunction₂.mono _ _)
def ev1 (v : Pl F) (z : Fin N → ℂ) : (RP v z).Y →ₗ[ℂ] ℂ :=
  ⟨⟨fun f => ε (f.1 1), fun _ _ => map_add ε _ _⟩, fun _ _ => map_smul ε _ _⟩
theorem hecke_sphericalVector_eq_satake_smul {φ : GLv (Fin N) v → ℤ} (hφ : HFn (IntegralGLSubgroup v (Fin N)) φ) :
    hk (IntegralGLSubgroup v (Fin N)) (RP v z).π φ (sp v z) = Sat φ (Hk.sup hφ) (al v z) • sp v z := by
  have h1 : hk (IntegralGLSubgroup v (Fin N)) (RP v z).π φ (sp v z) ∈ fx (RP v z).π (IntegralGLSubgroup v (Fin N)) := fun a ha =>
    Hk.mem_subgroupFixedVectors₂.1 (Hk.heckeOperator_mem_fixedVectors₃ hφ (Hk.mem_subgroupFixedVectors₂.2 sphericalVector_mem_fixed)) a ha
  conv_lhs => rw [rig h1]
  congr 1
  show ev1 v z _ = _
  rw [Hk.hk_eq hφ, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [LinearMap.smul_apply, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
  congr 1
  show ε ((sp v z).1 (1 * δ.out)) = _
  rw [one_mul, sphericalVector_val]
end HeckeOperatorPowers
end UnitarySimilitudeShimura
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw SimpleTraceFormula
open MeasureTheory PiTensorProduct LocalHarmonicAnalysis.Sph
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeOperatorPowers
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ} [NeZero N] {z : Fin N → ℂ}

structure Hy (U Fn T : GLv (Fin N) v → ℤ) (r : ℕ) : Prop where
  hU : HFn (LineParahoric v N) U
  hF : HFn (LineParahoric v N) Fn
  hT : HFn (IntegralGLSubgroup v (Fin N)) T
  d3 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : GLv (Fin N) v →* Module.End ℂ V),
    Smooth (ρ : Representation ℂ (GLv (Fin N) v) V) → ∀ B, GroupAlgebraOperatorPair (LineParahoric v N) (IntegralGLSubgroup v (Fin N)) B →
    ∀ x ∈ subgroupFixedVectors (IntegralGLSubgroup v (Fin N)) ρ, ∃ s : ℕ, (hk (LineParahoric v N) ρ U ^ s) (hk (LineParahoric v N) ρ Fn (hk (IntegralGLSubgroup v (Fin N)) ρ B x)) =
      (hk (LineParahoric v N) ρ U ^ (s + r)) (hk (IntegralGLSubgroup v (Fin N)) ρ B (hk (IntegralGLSubgroup v (Fin N)) ρ T x))
  d2 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : GLv (Fin N) v →* Module.End ℂ V),
    Smooth (ρ : Representation ℂ (GLv (Fin N) v) V) → ∀ x ∈ subgroupFixedVectors (LineParahoric v N) ρ, ∀ k : ℕ,
    (hk (LineParahoric v N) ρ U ^ k) x = 0 → (hk (LineParahoric v N) ρ Fn ^ k) x = 0

variable {U Fn T : GLv (Fin N) v → ℤ} {r : ℕ}

def HeckeRelationMatrix (h : Hy U Fn T r) (y : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ParahoricHeckeMatrix U (Hk.sup h.hU) y ^ N * (ParahoricHeckeMatrix Fn (Hk.sup h.hF) y - Sat T (Hk.sup h.hT) y • ParahoricHeckeMatrix U (Hk.sup h.hU) y ^ r)

theorem parahoricCellAlgebra_Xm (h : Hy U Fn T r) : LPm (HeckeRelationMatrix h) :=
  ((parahoricCellAlgebra_parahoricHeckeMatrix _ _).pow N).mul ((parahoricCellAlgebra_parahoricHeckeMatrix _ _).sub (LPm.smul (satakeTransform_isLaurentPolynomial _ _) ((parahoricCellAlgebra_parahoricHeckeMatrix _ _).pow r)))

theorem principalSeries_irreducible_of_unlinked (hu : IsUnlinkedParameter (qv v) (al v z)) : (RP v z).Good :=
  AutomorphicComparison.good_sub principalSeries_rightInvariant (fun f hf => AutomorphicComparison.smooth_of_mem_parabolicInducedSpace f hf) (irr hu).1 (irr hu).2

theorem matrix_eq_zero_of_mulVec_eq_zero {M : Matrix (Fin N) (Fin N) ℂ} (h : ∀ c, M.mulVec c = 0) : M = 0 := by
  ext a b
  have := congrFun (h (Pi.single b 1)) a
  simpa using this

abbrev HeckeDifferenceOperator (h : Hy U Fn T r) (z : Fin N → ℂ) : Module.End ℂ (RP v z).Y :=
  hk (LineParahoric v N) (RP v z).π Fn - Sat T (Hk.sup h.hT) (al v z) • hk (LineParahoric v N) (RP v z).π U ^ r

theorem Ao_mem_fx_Kp (h : Hy U Fn T r) {f : (RP v z).Y} (hf : f ∈ fx (RP v z).π (LineParahoric v N)) :
    HeckeDifferenceOperator h z f ∈ fx (RP v z).π (LineParahoric v N) := by
  have h1 := Hk.heckeOperator_mem_fixedVectors₃ h.hF (Hk.mem_subgroupFixedVectors₂.2 hf)
  have h2 := hk_pow_mem_fixK h.hU r (Hk.mem_subgroupFixedVectors₂.2 hf)
  intro a ha
  simp only [HeckeDifferenceOperator, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
  rw [Hk.mem_subgroupFixedVectors₂.1 h1 a ha, Hk.mem_subgroupFixedVectors₂.1 h2 a ha]

theorem evz_Ao_eq_mulVec (h : Hy U Fn T r) {f : (RP v z).Y} (hf : f ∈ fx (RP v z).π (LineParahoric v N)) :
    evalAtCellRepresentatives v z (HeckeDifferenceOperator h z f) = (ParahoricHeckeMatrix Fn (Hk.sup h.hF) (al v z) -
      Sat T (Hk.sup h.hT) (al v z) • ParahoricHeckeMatrix U (Hk.sup h.hU) (al v z) ^ r).mulVec (evalAtCellRepresentatives v z f) := by
  simp only [HeckeDifferenceOperator, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, evz_hk_eq_Am_mulVec h.hF hf, cellEvaluation_hecke_pow h.hU r hf,
    Matrix.sub_mulVec, Matrix.smul_mulVec]

theorem heckeRelationMatrix_eq_zero (h : Hy U Fn T r) (hu : IsUnlinkedParameter (qv v) (al v z)) : HeckeRelationMatrix h (al v z) = 0 := by
  refine matrix_eq_zero_of_mulVec_eq_zero fun c => ?_
  obtain ⟨f, hf, rfl⟩ := ex_f (v := v) (z := z) c
  have g := principalSeries_irreducible_of_unlinked hu
  have hs : Smooth (RP v z).π := g.1
  set t := Sat T (Hk.sup h.hT) (al v z) with ht
  have key : f ∈ PowCompKernel (hk (LineParahoric v N) (RP v z).π U) (HeckeDifferenceOperator h z) := by
    refine gen_all (ρ := (RP v z).π) isCompact_parahoric₃ integralGLSubgroup_open hs g.2 (Hk.mem_subgroupFixedVectors₂.2 sphericalVector_mem_fixed) sphericalVector_ne_zero _ (fun B LB hB => ?_)
      (Hk.mem_subgroupFixedVectors₂.2 hf)
    obtain ⟨s, e⟩ := h.d3 _ (RP v z).π hs B LB _ (Hk.mem_subgroupFixedVectors₂.2 sphericalVector_mem_fixed)
    refine ⟨s, ?_⟩
    rw [hecke_sphericalVector_eq_satake_smul h.hT, map_smul, map_smul, pow_add, Module.End.mul_apply] at e
    simp only [HeckeDifferenceOperator, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul]
    rw [e, sub_self]
  obtain ⟨s, e⟩ := key
  have e1 := congrArg (evalAtCellRepresentatives v z) e
  rw [cellEvaluation_hecke_pow h.hU s (Ao_mem_fx_Kp h hf), map_zero, evz_Ao_eq_mulVec h hf, Matrix.mulVec_mulVec] at e1
  have e2 := pow_ker _ s (c := (ParahoricHeckeMatrix Fn (Hk.sup h.hF) (al v z) -
      Sat T (Hk.sup h.hT) (al v z) • ParahoricHeckeMatrix U (Hk.sup h.hU) (al v z) ^ r).mulVec (evalAtCellRepresentatives v z f)) (by
    rw [Matrix.mulVec_mulVec]; exact e1)
  rwa [Matrix.mulVec_mulVec] at e2

theorem ex_z {y : Fin N → ℂ} (hy : HasNonzeroEntries y) : ∃ z : Fin N → ℂ, al v z = y := by
  have q1 : (qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v)
  have lq : Complex.log (qv v : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_log (residueCard_pos₃ v).le]
    exact Complex.ofReal_ne_zero.2 (Real.log_ne_zero_of_pos_of_ne_one (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne')
  refine ⟨fun a => -(Complex.log (y a) / Complex.log (qv v : ℂ)), funext fun a => ?_⟩
  simp only [al, neg_neg]
  rw [Complex.cpow_def_of_ne_zero q1, mul_div_cancel₀ _ lq, Complex.exp_log (hy a)]

theorem q_ne : (qv v : ℂ) ≠ 1 := by
  exact_mod_cast (one_lt_residueCard₇ v).ne'

theorem X_all (h : Hy U Fn T r) (z : Fin N → ℂ) : HeckeRelationMatrix h (al v z) = 0 := by
  ext a b
  refine IsLaurentPolynomialFunction₂.dense (q_ne (v := v)) (parahoricCellAlgebra_Xm h a b) (fun y hy hl => ?_) _ fun i => al0 i
  obtain ⟨z, rfl⟩ := ex_z (v := v) hy
  rw [heckeRelationMatrix_eq_zero h hl]; rfl

theorem hecke_pow_heckeDifferenceOperator_eq_zero (h : Hy U Fn T r) {f : (RP v z).Y} (hf : f ∈ fx (RP v z).π (LineParahoric v N)) :
    (hk (LineParahoric v N) (RP v z).π U ^ N) (HeckeDifferenceOperator h z f) = 0 := by
  have h1 : (hk (LineParahoric v N) (RP v z).π U ^ N) (HeckeDifferenceOperator h z f) ∈ fx (RP v z).π (LineParahoric v N) := fun a ha =>
    Hk.mem_subgroupFixedVectors₂.1 (hk_pow_mem_fixK h.hU N (Hk.mem_subgroupFixedVectors₂.2 (Ao_mem_fx_Kp h hf))) a ha
  refine eq_zero_of_cellEvaluation_eq_zero h1 ?_
  rw [cellEvaluation_hecke_pow h.hU N (Ao_mem_fx_Kp h hf), evz_Ao_eq_mulVec h hf, Matrix.mulVec_mulVec]
  have := X_all h z
  rw [HeckeRelationMatrix] at this
  rw [this, Matrix.zero_mulVec]

theorem hecke_pow_hecke_eq_zero_of_satake_eq_zero (h : Hy U Fn T r) (ht : Sat T (Hk.sup h.hT) (al v z) = 0) {f : (RP v z).Y}
    (hf : f ∈ fx (RP v z).π (LineParahoric v N)) : (hk (LineParahoric v N) (RP v z).π U ^ N) (hk (LineParahoric v N) (RP v z).π Fn f) = 0 := by
  have := hecke_pow_heckeDifferenceOperator_eq_zero h hf
  simpa only [HeckeDifferenceOperator, ht, zero_smul, sub_zero] using this
end HeckeOperatorPowers
end UnitarySimilitudeShimura
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw SimpleTraceFormula
open MeasureTheory PiTensorProduct LocalHarmonicAnalysis.Sph
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeOperatorPowers
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ} [NeZero N] {z z' : Fin N → ℂ}

theorem Sat_conv {Ψ D : GLv (Fin N) v → ℤ} (hΨ : HFn (IntegralGLSubgroup v (Fin N)) Ψ) (hD : HFn (IntegralGLSubgroup v (Fin N)) D)
    (hT : HFn (IntegralGLSubgroup v (Fin N)) (conv (IntegralGLSubgroup v (Fin N)) Ψ D)) (z : Fin N → ℂ) :
    Sat (conv (IntegralGLSubgroup v (Fin N)) Ψ D) (Hk.sup hT) (al v z) =
      Sat Ψ (Hk.sup hΨ) (al v z) * Sat D (Hk.sup hD) (al v z) := by
  have := Hk.heckeOperator_conv (ρ := (RP v z).π) hΨ hD (x := sp v z) (Hk.mem_subgroupFixedVectors₂.2 sphericalVector_mem_fixed)
  rw [hecke_sphericalVector_eq_satake_smul hT, hecke_sphericalVector_eq_satake_smul hD, map_smul, hecke_sphericalVector_eq_satake_smul hΨ, smul_smul] at this
  rw [smul_left_injective ℂ sphericalVector_ne_zero this, mul_comm]

theorem Sat_iso {φ : GLv (Fin N) v → ℤ} (hφ : HFn (IntegralGLSubgroup v (Fin N)) φ) (h : AutomorphicRepresentationsGL.IsIsomorphicRep (RP v z) (RP v z')) :
    Sat φ (Hk.sup hφ) (al v z) = Sat φ (Hk.sup hφ) (al v z') := by
  obtain ⟨e, he⟩ := h
  have x0 : e (sp v z) ≠ 0 := e.map_ne_zero_iff.2 sphericalVector_ne_zero
  have hx : e (sp v z) ∈ fx (RP v z').π (IntegralGLSubgroup v (Fin N)) := fun k hk => by rw [← he, sphericalVector_mem_fixed k hk]
  have h1 := hecke_map_of_linear_intertwiner e.toLinearMap he hφ (sp v z)
  have h2 : hk (IntegralGLSubgroup v (Fin N)) (RP v z').π φ (e (sp v z)) =
      Sat φ (Hk.sup hφ) (al v z') • e (sp v z) := by
    conv_lhs => rw [rig hx, map_smul, hecke_sphericalVector_eq_satake_smul hφ, smul_comm, ← rig hx]
  simp only [LinearEquiv.coe_coe] at h1
  rw [hecke_sphericalVector_eq_satake_smul hφ, map_smul, h2] at h1
  exact smul_left_injective ℂ x0 h1

theorem Sat_comp_perm_of_Unl (ht : IwahoriDoubleCosetTrace) {φ : GLv (Fin N) v → ℤ} (hφ : HFn (IntegralGLSubgroup v (Fin N)) φ)
    (hu : IsUnlinkedParameter (qv v) (al v z)) (s : Equiv.Perm (Fin N)) :
    Sat φ (Hk.sup hφ) (al v z ∘ s) = Sat φ (Hk.sup hφ) (al v z) := by
  let m : MeasurableSpace (GLv (Fin N) v) := borel _
  have : BorelSpace (GLv (Fin N) v) := ⟨rfl⟩
  have : LG (GLv (Fin N) v) := locallyCompactGroup_generalLinear
  obtain ⟨μ, uμ⟩ := exists_isTwoSidedHaarMeasure_generalLinear (v := v) (n := N)
  have g := principalSeries_irreducible_of_unlinked hu
  obtain ⟨M, -, -, -, h4, h5⟩ := ht F v N μ (Nat.pos_of_ne_zero (NeZero.ne N)) (RP v z) g
  have hm : HeckeM (RP v z) (al v z) := ⟨sph_RP, z, ⟨PS v z, le_rfl, principalSeries_rightInvariant, AutomorphicComparison.quo_self principalSeries_rightInvariant⟩, fun _ => rfl⟩
  have hu' : IsUnlinkedParameter (qv v) (al v z ∘ s) := fun i j => hu _ _
  have mem : al v z ∘ s ∈ M := by
    rw [h4 _ hm hu]
    exact Multiset.mem_map.2 ⟨s, Finset.mem_univ_val _, rfl⟩
  obtain ⟨-, z', sq, e'⟩ := h5 _ mem hu'
  have e2 : al v z' = al v z ∘ s := funext fun a => (e' a).symm
  have hu2 : IsUnlinkedParameter (qv v) (al v z') := by rw [e2]; exact hu'
  rw [← e2]
  exact (Sat_iso hφ (sub_iso g (irr hu2) sq)).symm

theorem Sat_perm (ht : IwahoriDoubleCosetTrace) {φ : GLv (Fin N) v → ℤ} (hφ : HFn (IntegralGLSubgroup v (Fin N)) φ) (s : Equiv.Perm (Fin N))
    {y : Fin N → ℂ} (hy : HasNonzeroEntries y) : Sat φ (Hk.sup hφ) (y ∘ s) = Sat φ (Hk.sup hφ) y := by
  refine sub_eq_zero.1 (IsLaurentPolynomialFunction₂.dense (q_ne (v := v)) (((satakeTransform_isLaurentPolynomial φ _).perm s).sub (satakeTransform_isLaurentPolynomial φ _)) (fun y hy hl => ?_) y hy)
  obtain ⟨z, rfl⟩ := ex_z (v := v) hy
  rw [Sat_comp_perm_of_Unl ht hφ hl, sub_self]
end HeckeOperatorPowers
end UnitarySimilitudeShimura
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw SimpleTraceFormula
open MeasureTheory PiTensorProduct LocalHarmonicAnalysis.Sph
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeOperatorPowers
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ} [NeZero N] {z z' : Fin N → ℂ}

theorem norm_le_one_iff_valuation_le_one (x : Fv F v) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := Valued.toNormedField.norm_le_one_iff
theorem integralSubgroup_eq_integralGL : KOs v N = IntegralGLSubgroup v (Fin N) := by
  unfold KOs SymplecticTransfer.IntegralGLSubgroup
  congr 1
  ext g
  simp only [IntegralGLSet, UnitarySimilitudeShimura.IsIntegralLocalMatrix₂, SymplecticTransfer.IsIntegralMatrix₃, Set.mem_ofPred_eq, norm_le_one_iff_valuation_le_one]

def e1 (hN : 2 ≤ N) : Fin N := ⟨1, by omega⟩
theorem e1_ne (hN : 2 ≤ N) : e1 hN ≠ 0 := fun h => by
  have := congrArg Fin.val h
  simp [e1] at this
theorem two_le (hN : 2 ≤ N) {j : Fin N} (h0 : j ≠ 0) (h1 : j ≠ e1 hN) : 2 ≤ (j : ℕ) := by
  by_contra l
  have : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
  rcases this with e | e
  · exact h0 (Fin.ext (by simpa using e))
  · exact h1 (Fin.ext (by simpa [e1] using e))
def FirstCoordinatePlane (v : Pl F) (hN : 2 ≤ N) : Submodule (Fv F v) (Fin N → Fv F v) where
  carrier := {x | ∀ j, j ≠ 0 → j ≠ e1 hN → x j = 0}
  add_mem' := fun ha hb j h h' => by simp [ha j h h', hb j h h']
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c x hx j h h' => by simp [hx j h h']
theorem W_up (hN : 2 ≤ N) {b : GLv (Fin N) v} (hb : b ∈ weightParabolicGL v (mu N)) {x : Fin N → Fv F v} (hx : x ∈ FirstCoordinatePlane v hN) :
    b.val *ᵥ x ∈ FirstCoordinatePlane v hN := fun j h0 h1 => by
  show ∑ m, b.val j m * x m = 0
  have hj := two_le hN h0 h1
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases lt_or_ge m j with e | e
  · rw [hb j m (by simp [mu]; omega), zero_mul]
  · have e' : (j : ℕ) ≤ m := e
    rw [hx m (fun h => by subst h; simp at e'; omega) (fun h => by subst h; simp [e1] at e'; omega), mul_zero]
theorem W_rank (hN : 2 ≤ N) : 2 ≤ Module.finrank (Fv F v) (FirstCoordinatePlane v hN) := by
  let f : (Fin 2 → Fv F v) →ₗ[Fv F v] FirstCoordinatePlane v hN :=
    { toFun := fun a => ⟨a 0 • Pi.single 0 1 + a 1 • Pi.single (e1 hN) 1, fun j h0 h1 => by simp [h0, h1]⟩
      map_add' := fun a b => Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun c a => Subtype.ext (by simp [mul_smul, smul_add]) }
  have hf : Function.Injective f := (injective_iff_map_eq_zero _).2 fun a e => by
    have e' := congrArg Subtype.val e
    have h0 := congrFun e' 0
    have h1 := congrFun e' (e1 hN)
    simp [f, e1_ne hN, (e1_ne hN).symm] at h0 h1
    ext i
    fin_cases i <;> simp [h0, h1]
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa using this
theorem diag_mul {x y : GLv (Fin N) v} (hx : x ∈ weightParabolicGL v (mu N)) (hy : y ∈ weightParabolicGL v (mu N)) (i : Fin N) :
    (x * y).val i i = x.val i i * y.val i i := by
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single i (fun l _ e => ?_) (by simp)]
  rcases lt_or_gt_of_ne e with e | e
  · rw [hx i l (by simp [mu]; omega), zero_mul]
  · rw [hy l i (by simp [mu]; omega), mul_zero]
theorem inv_diag {b : GLv (Fin N) v} (hb : b ∈ weightParabolicGL v (mu N)) (i : Fin N) : (b⁻¹).val i i * b.val i i = 1 := by
  rw [← diag_mul (inv_mem hb) hb]; simp
theorem dec (g : GLv (Fin N) v) (z : Fin N → ℂ) :
    ∃ b ∈ weightParabolicGL v (mu N), ∃ k ∈ IntegralGLSubgroup v (Fin N), g = b * k ∧ iwasawaSphericalFunction (al v z) g = ch z b := by
  obtain ⟨w, b, hb, i, hi, rfl⟩ := exists_Ce g
  have hk := mul_mem (permGL_mem (v := v) w) (I_le hi)
  exact ⟨b, hb, _, hk, mul_assoc _ _ _, by rw [mul_assoc, spherical_borel_mul hb, iwasawaSphericalFunction_of_integral hk, mul_one]⟩
theorem diag_le (hN : 2 ≤ N) {b₁ b₂ k₁ k₂ : GLv (Fin N) v} (hb₁ : b₁ ∈ weightParabolicGL v (mu N)) (hb₂ : b₂ ∈ weightParabolicGL v (mu N))
    (hk₁ : k₁ ∈ IntegralGLSubgroup v (Fin N)) (hk₂ : k₂ ∈ IntegralGLSubgroup v (Fin N))
    (h : (FirstCoordinatePlane v hN).mkQ '' lat v N (b₁ * k₁) ⊆ (FirstCoordinatePlane v hN).mkQ '' lat v N (b₂ * k₂)) {i : Fin N} (h0 : i ≠ 0)
    (h1 : i ≠ e1 hN) : ‖b₁.val i i‖ ≤ ‖b₂.val i i‖ := by
  set y : Fin N → Fv F v := (k₁⁻¹).val *ᵥ Pi.single i 1 with hy
  have hyi : ∀ j, Valued.v (y j) ≤ 1 := fun j => (norm_le_one_iff_valuation_le_one _).1 (by
    simpa [hy] using (mem_integralGLSubgroup.1 hk₁).2 j i)
  have hx : (b₁ * k₁).val *ᵥ y = b₁.val *ᵥ Pi.single i 1 := by
    rw [hy, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_right]
  obtain ⟨x', ⟨y', hy', rfl⟩, e⟩ := h ⟨_, ⟨y, hyi, rfl⟩, rfl⟩
  have m : (b₂ * k₂).val *ᵥ y' - (b₁ * k₁).val *ᵥ y ∈ FirstCoordinatePlane v hN := (Submodule.Quotient.eq _).1 e
  have m2 := W_up hN (inv_mem hb₂) m i h0 h1
  have c1 : (b₂⁻¹).val *ᵥ ((b₂ * k₂).val *ᵥ y') = k₂.val *ᵥ y' := by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_left]
  have c2 : ((b₂⁻¹).val *ᵥ ((b₁ * k₁).val *ᵥ y)) i = (b₂⁻¹ * b₁).val i i := by
    rw [hx, mulVec_mulVec, ← Units.val_mul]; simp
  rw [mulVec_sub, Pi.sub_apply, c1, c2, diag_mul (inv_mem hb₂) hb₁] at m2
  have n1 : ‖(k₂.val *ᵥ y') i‖ ≤ 1 := norm_sum_le_of_le_local _ _ zero_le_one fun l _ => by
    rw [norm_mul]
    exact mul_le_one₀ ((mem_integralGLSubgroup.1 hk₂).1 i l) (norm_nonneg _) ((norm_le_one_iff_valuation_le_one _).2 (hy' l))
  have e3 : b₁.val i i = b₂.val i i * ((k₂.val *ᵥ y') i) := by
    rw [sub_eq_zero.1 m2, ← mul_assoc, mul_comm (b₂.val i i), inv_diag hb₂, one_mul]
  rw [e3, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) n1
end HeckeOperatorPowers
end UnitarySimilitudeShimura
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw SimpleTraceFormula
open MeasureTheory PiTensorProduct LocalHarmonicAnalysis.Sph
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeOperatorPowers
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ} [NeZero N] {z z' : Fin N → ℂ}

theorem nrm_k {x : Fv F v} (hx : x ≠ 0) : ∃ k : ℤ, ‖x‖ = qv v ^ (-k) ∧
    ∀ w : ℂ, (‖x‖ : ℂ) ^ w = ((qv v : ℂ) ^ (-w)) ^ k := by
  obtain ⟨k, u, hu, e⟩ := exists_unif_zpow (Units.mk0 x hx)
  have e' : x = (unif v ^ k).val * u.val := by simpa using congrArg Units.val e
  have n : ‖x‖ = ‖(unif v ^ k).val‖ := by rw [e', norm_mul, hu, mul_one]
  exact ⟨k, n.trans (norm_unif_zpow v k), fun w => by rw [n]; exact npow k w⟩

theorem norm_eq_of_valuation_eq₂ {x y : Fv F v} (h : Valued.v x = Valued.v y) : ‖x‖ = ‖y‖ := by
  by_cases hx : x = 0
  · subst hx
    rw [map_zero] at h
    have : y = 0 := (map_eq_zero _).1 h.symm
    rw [this]
  · have h0 : Valued.v x ≠ 0 := (map_ne_zero _).2 hx
    rw [norm_of_val v (k := WithZero.log (Valued.v x)) (WithZero.exp_log h0).symm,
      norm_of_val v (x := y) (k := WithZero.log (Valued.v x)) (by rw [← h, WithZero.exp_log h0])]

theorem borelCharacter_eq_of_norm_diag_eq (hN : 2 ≤ N) (hz : al v z 0 = (qv v : ℂ) * al v z (e1 hN)) {b₁ b₂ : GLv (Fin N) v}
    (n₁ : ∀ i, b₁.val i i ≠ 0) (n₂ : ∀ i, b₂.val i i ≠ 0) (hd : ∀ i, i ≠ 0 → i ≠ e1 hN → ‖b₁.val i i‖ = ‖b₂.val i i‖)
    (hp : ‖b₁.val 0 0‖ * ‖b₁.val (e1 hN) (e1 hN)‖ = ‖b₂.val 0 0‖ * ‖b₂.val (e1 hN) (e1 hN)‖) : ch z b₁ = ch z b₂ := by
  have q1 : (qv v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (residueCard_ne_zero₄ v)
  set e := e1 hN with he
  set A : ℂ := (qv v : ℂ) ^ (-(z 0 + rhoB N 0)) with hA
  have A0 : A ≠ 0 := by simp [hA, Complex.cpow_eq_zero_iff, q1]
  have hA1 : (qv v : ℂ) ^ (-(z e + rhoB N e)) = A := by
    have r : rhoB N e = rhoB N 0 - 1 := by simp [rhoB, he, e1]
    have e2 : -(z e + rhoB N e) = -z e + (-rhoB N 0 + 1) := by rw [r]; ring
    have e3 : -(z 0 + rhoB N 0) = -z 0 + -rhoB N 0 := by ring
    rw [e2, hA, e3, Complex.cpow_add _ _ q1, Complex.cpow_add _ _ q1, Complex.cpow_add _ _ q1, Complex.cpow_one]
    have : (qv v : ℂ) ^ (-z 0) = (qv v : ℂ) * (qv v : ℂ) ^ (-z e) := hz
    rw [this]; ring
  have pair : ∀ b : GLv (Fin N) v, (∀ i, b.val i i ≠ 0) → ∃ k : ℤ, ‖b.val 0 0‖ * ‖b.val e e‖ = qv v ^ (-k) ∧
      (‖b.val 0 0‖ : ℂ) ^ (z 0 + rhoB N 0) * (‖b.val e e‖ : ℂ) ^ (z e + rhoB N e) = A ^ k := fun b nb => by
    obtain ⟨k, a1, a2⟩ := nrm_k (nb 0)
    obtain ⟨l, c1, c2⟩ := nrm_k (nb e)
    refine ⟨k + l, by rw [a1, c1, neg_add, zpow_add₀ (residueCard_ne_zero₄ v)], ?_⟩
    rw [a2, c2, hA1, zpow_add₀ A0]
  obtain ⟨k, x1, x2⟩ := pair b₁ n₁
  obtain ⟨l, y1, y2⟩ := pair b₂ n₂
  have hkl : k = l := by
    rw [hp, y1] at x1
    exact neg_injective (zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' x1.symm)
  have mem : e ∈ Finset.univ.erase (0 : Fin N) := Finset.mem_erase.2 ⟨e1_ne hN, Finset.mem_univ _⟩
  have sp : ∀ b : GLv (Fin N) v, ch z b = (‖b.val 0 0‖ : ℂ) ^ (z 0 + rhoB N 0) * (‖b.val e e‖ : ℂ) ^ (z e + rhoB N e) *
      ∏ a ∈ (Finset.univ.erase (0 : Fin N)).erase e, (‖b.val a a‖ : ℂ) ^ (z a + rhoB N a) := fun b => by
    rw [ch, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N)), ← Finset.mul_prod_erase _ _ mem, mul_assoc]
  rw [sp, sp, x2, y2, hkl]
  congr 1
  refine Finset.prod_congr rfl fun a h => ?_
  have h1 := Finset.ne_of_mem_erase h
  have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)
  rw [hd a h2 h1]

theorem norm_det_up {b : GLv (Fin N) v} (hb : b ∈ weightParabolicGL v (mu N)) : ‖b.val.det‖ = ∏ i, ‖b.val i i‖ := by
  rw [det_of_upperTriangular (fun i j e => hb i j (by simp [mu]; exact e)), norm_prod]

theorem sph_cl (hN : 2 ≤ N) (hz : al v z 0 = (qv v : ℂ) * al v z (e1 hN)) {g₁ g₂ : GLv (Fin N) v}
    (hl : (FirstCoordinatePlane v hN).mkQ '' lat v N g₁ = (FirstCoordinatePlane v hN).mkQ '' lat v N g₂)
    (hd : Valued.v g₁.val.det = Valued.v g₂.val.det) : iwasawaSphericalFunction (al v z) g₁ = iwasawaSphericalFunction (al v z) g₂ := by
  obtain ⟨b₁, hb₁, k₁, hk₁, rfl, e₁⟩ := dec g₁ z
  obtain ⟨b₂, hb₂, k₂, hk₂, rfl, e₂⟩ := dec g₂ z
  rw [e₁, e₂]
  have n₁ : ∀ i, b₁.val i i ≠ 0 := fun i => right_ne_zero_of_mul_eq_one (inv_diag hb₁ i)
  have n₂ : ∀ i, b₂.val i i ≠ 0 := fun i => right_ne_zero_of_mul_eq_one (inv_diag hb₂ i)
  have d : ∀ i, i ≠ 0 → i ≠ e1 hN → ‖b₁.val i i‖ = ‖b₂.val i i‖ := fun i h0 h1 =>
    le_antisymm (diag_le hN hb₁ hb₂ hk₁ hk₂ hl.le h0 h1) (diag_le hN hb₂ hb₁ hk₂ hk₁ hl.ge h0 h1)
  refine borelCharacter_eq_of_norm_diag_eq hN hz n₁ n₂ d ?_
  have dt : ‖b₁.val.det‖ = ‖b₂.val.det‖ := by
    have := norm_eq_of_valuation_eq₂ hd
    simpa [Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup hk₁, norm_det_integralGLSubgroup hk₂] using this
  rw [norm_det_up hb₁, norm_det_up hb₂] at dt
  have mem : e1 hN ∈ Finset.univ.erase (0 : Fin N) := Finset.mem_erase.2 ⟨e1_ne hN, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N)), ← Finset.mul_prod_erase _ _ mem,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin N)), ← Finset.mul_prod_erase _ _ mem, ← mul_assoc, ← mul_assoc,
    Finset.prod_congr rfl (g := fun a => ‖b₂.val a a‖) fun a h =>
      d a (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) (Finset.ne_of_mem_erase h)] at dt
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun a _ => norm_ne_zero_iff.2 (n₂ a)) dt

theorem Sat_kill (hN : 2 ≤ N) {D : GLv (Fin N) v → ℤ} (hD : HFn (IntegralGLSubgroup v (Fin N)) D) (hK : VanishesOnLatticeClassesMod v N D)
    (hz : al v z 0 = (qv v : ℂ) * al v z (e1 hN)) : Sat D (Hk.sup hD) (al v z) = 0 := by
  have A : ∀ δ ∉ Hk.sup hD, D δ.out = 0 := fun δ h => by by_contra h'; exact h ((Hk.mem_sup hD).2 h')
  let cl : GLv (Fin N) v ⧸ IntegralGLSubgroup v (Fin N) → Set _ × _ := fun δ =>
    ((FirstCoordinatePlane v hN).mkQ '' lat v N δ.out, Valued.v δ.out.val.det)
  have hk : ∀ δ₀ : GLv (Fin N) v ⧸ IntegralGLSubgroup v (Fin N), ∑ δ ∈ (Hk.sup hD).filter (fun δ => cl δ = cl δ₀), D δ.out = 0 := fun δ₀ => by
    have h := hK (FirstCoordinatePlane v hN) (W_rank hN) δ₀.out
    rw [integralSubgroup_eq_integralGL] at h
    rw [finsum_eq_sum_of_support_subset (s := Hk.sup hD) _ fun δ h' => by
      by_contra h2
      exact (Function.mem_support.1 h') (by rw [A δ h2]; simp)] at h
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun δ _ => ?_) h
    simp only [cl, Prod.mk.injEq]
  unfold Sat
  rw [← Finset.sum_fiberwise_of_maps_to (g := cl) (t := (Hk.sup hD).image cl) fun δ h => Finset.mem_image_of_mem _ h]
  refine Finset.sum_eq_zero fun c hc => ?_
  obtain ⟨δ₀, -, rfl⟩ := Finset.mem_image.1 hc
  rw [Finset.sum_congr rfl (g := fun δ => (D δ.out : ℂ) * iwasawaSphericalFunction (al v z) δ₀.out) fun δ h => by
    have e := (Finset.mem_filter.1 h).2
    rw [sph_cl hN hz (congrArg Prod.fst e) (congrArg Prod.snd e)], ← Finset.sum_mul, ← Int.cast_sum, hk, Int.cast_zero,
    zero_mul]

theorem Sat_link (ht : IwahoriDoubleCosetTrace) {D : GLv (Fin N) v → ℤ} (hD : HFn (IntegralGLSubgroup v (Fin N)) D) (hK : VanishesOnLatticeClassesMod v N D)
    {i j : Fin N} (h : al v z i = (qv v : ℂ) * al v z j) : Sat D (Hk.sup hD) (al v z) = 0 := by
  have hij : i ≠ j := fun e => by
    subst e
    have : ((qv v : ℂ) - 1) * al v z i = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
    exact (mul_ne_zero (sub_ne_zero.2 q_ne) (al0 i)) this
  have hN : 2 ≤ N := by
    have := i.2; have := j.2
    have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
    omega
  set j' := (Equiv.swap 0 i) j with hj'
  have j0 : j' ≠ 0 := fun e => hij (by
    have := congrArg (Equiv.swap 0 i) e
    simpa [hj'] using this.symm)
  let s : Equiv.Perm (Fin N) := Equiv.swap 0 i * Equiv.swap (e1 hN) j'
  have s0 : s 0 = i := by
    show Equiv.swap 0 i (Equiv.swap (e1 hN) j' 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (e1_ne hN).symm j0.symm, Equiv.swap_apply_left]
  have s1 : s (e1 hN) = j := by
    show Equiv.swap 0 i (Equiv.swap (e1 hN) j' (e1 hN)) = j
    rw [Equiv.swap_apply_left, hj', Equiv.swap_apply_self]
  have k := Sat_kill (z := z ∘ s) hN hD hK (by
    show al v z (s 0) = _ * al v z (s (e1 hN))
    rw [s0, s1, h])
  have e : al v (z ∘ s) = al v z ∘ s := rfl
  rwa [e, Sat_perm ht hD s fun i => al0 i] at k
end HeckeOperatorPowers
end UnitarySimilitudeShimura
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw SimpleTraceFormula
open MeasureTheory PiTensorProduct LocalHarmonicAnalysis.Sph
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeOperatorPowers
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ} [NeZero N] {U Fn T : GLv (Fin N) v → ℤ} {r : ℕ}

theorem hecke_pow_hecke_eq_zero_on_subquotient (h : Hy U Fn T r) {z : Fin N → ℂ} (ht : Sat T (Hk.sup h.hT) (al v z) = 0) {σ : Rp (GLv (Fin N) v)}
    (hσ : Smooth σ.π) (sq : AutomorphicComparison.IsSubquotientRep (PS v z) σ) {x : σ.Y} (hx : x ∈ subgroupFixedVectors (LineParahoric v N) σ.π) :
    (hk (LineParahoric v N) σ.π U ^ N) (hk (LineParahoric v N) σ.π Fn x) = 0 := by
  obtain ⟨A, hA, hR, T', hm, hi⟩ := sq
  let ρA := AutomorphicComparison.invariantSubrepresentation A hR
  have hs : Smooth ρA.π := AutomorphicComparison.smooth_sub hR fun f hf => AutomorphicComparison.smooth_of_mem_parabolicInducedSpace f (hA hf)
  let T₁ : ρA.Y →ₗ[ℂ] σ.Y := T' ∘ₗ A.subtype
  have i1 : ∀ g y, T₁ (ρA.π g y) = σ.π g (T₁ y) := fun g y => hi g y.1 y.2
  let ι : ρA.Y →ₗ[ℂ] (RP v z).Y := Submodule.inclusion hA
  have i2 : ∀ g y, ι (ρA.π g y) = (RP v z).π g (ι y) := fun g y => rfl
  have hι : Function.Injective ι := Submodule.inclusion_injective hA
  obtain ⟨f₀, e₀⟩ : ∃ f₀ : ρA.Y, T₁ f₀ = x := by
    have : x ∈ A.map T' := by rw [hm]; trivial
    obtain ⟨f, hf, e⟩ := this
    exact ⟨⟨f, hf⟩, e⟩
  set f := ej hs (isCompact_parahoric₃ (v := v) (N := N)) f₀ with hf
  have ff : f ∈ subgroupFixedVectors (LineParahoric v N) ρA.π := Hk.mem_subgroupFixedVectors₂.2 fun a ha => ej_mem_fx hs isCompact_parahoric₃ f₀ a ha
  have ex : T₁ f = x := by
    have e : EqOn ρA.π σ.π ⊤ T₁ := fun g y _ => i1 g y
    rw [hf, e.ej hs isCompact_parahoric₃ hσ, e₀]
    exact ej_eq_self_of_mem_fx hσ isCompact_parahoric₃ fun a ha => Hk.mem_subgroupFixedVectors₂.1 hx a ha
  have fi : ι f ∈ fx (RP v z).π (LineParahoric v N) := fun a ha => by
    rw [← i2, Hk.mem_subgroupFixedVectors₂.1 ff a ha]
  have z1 := hecke_pow_hecke_eq_zero_of_satake_eq_zero h ht fi
  have z2 : (hk (LineParahoric v N) ρA.π U ^ N) (hk (LineParahoric v N) ρA.π Fn f) = 0 := hι (by
    rw [map_hk_pow_of_intertwining ι i2 h.hU, hecke_map_of_linear_intertwiner ι i2 h.hF, z1, map_zero])
  have z3 := congrArg T₁ z2
  rwa [map_hk_pow_of_intertwining T₁ i1 h.hU, hecke_map_of_linear_intertwiner T₁ i1 h.hF, map_zero, ex] at z3

theorem core (h : Hy U Fn T r) (ht : IwahoriDoubleCosetTrace)
    (hl : ∀ (z : Fin N → ℂ) (i j : Fin N), al v z i = (qv v : ℂ) * al v z j → Sat T (Hk.sup h.hT) (al v z) = 0)
    (σ : Rp (GLv (Fin N) v)) (g : σ.Good) (hK : subgroupFixedVectors (IntegralGLSubgroup v (Fin N)) σ.π = ⊥) {x : σ.Y}
    (hx : x ∈ subgroupFixedVectors (LineParahoric v N) σ.π) : ∃ k : ℕ, (hk (LineParahoric v N) σ.π Fn ^ k) x = 0 := by
  by_cases x0 : x = 0
  · exact ⟨0, by simp [x0]⟩
  let m : MeasurableSpace (GLv (Fin N) v) := borel _
  have : BorelSpace (GLv (Fin N) v) := ⟨rfl⟩
  have : LG (GLv (Fin N) v) := locallyCompactGroup_generalLinear
  obtain ⟨μ, uμ⟩ := exists_isTwoSidedHaarMeasure_generalLinear (v := v) (n := N)
  obtain ⟨M, m1, m2, -, -, h5⟩ := ht F v N μ (Nat.pos_of_ne_zero (NeZero.ne N)) σ g
  have eI : fx σ.π (AutomorphicRepresentationsGL.Iw v N) = Representation.invariants (σ.π.comp (AutomorphicRepresentationsGL.Iw v N).subtype) :=
    Submodule.ext fun x => ⟨fun h a => h a.1 a.2, fun h a ha => h ⟨a, ha⟩⟩
  have : FiniteDimensional ℂ (fx σ.π (AutomorphicRepresentationsGL.Iw v N)) := fd_adm (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL v σ.π g.1 g.2) I_open
  have xI : x ∈ fx σ.π (AutomorphicRepresentationsGL.Iw v N) := fun a ha => Hk.mem_subgroupFixedVectors₂.1 hx a (iwahori_le_parahoric₂ ha)
  have : Nontrivial (fx σ.π (AutomorphicRepresentationsGL.Iw v N)) := ⟨⟨⟨x, xI⟩, 0, fun e => x0 (congrArg Subtype.val e)⟩⟩
  have pos : 0 < Module.finrank ℂ (fx σ.π (AutomorphicRepresentationsGL.Iw v N)) := Module.finrank_pos
  rw [eI, ← m2] at pos
  obtain ⟨α, hα⟩ := Multiset.card_pos_iff_exists_mem.1 pos
  obtain ⟨z, hz, sq⟩ := m1 α hα
  obtain rfl : α = al v z := funext hz
  have hs : Sat T (Hk.sup h.hT) (al v z) = 0 := by
    by_cases hu : IsUnlinkedParameter (qv v) (al v z)
    · obtain ⟨⟨y, y0, hy⟩, -⟩ := h5 _ hα hu
      have : y ∈ subgroupFixedVectors (IntegralGLSubgroup v (Fin N)) σ.π := Hk.mem_subgroupFixedVectors₂.2 hy
      rw [hK] at this
      exact absurd ((Submodule.mem_bot ℂ).1 this) y0
    · simp only [IsUnlinkedParameter, not_forall, not_not] at hu
      obtain ⟨i, j, e⟩ := hu
      exact hl z i j e
  have z1 := hecke_pow_hecke_eq_zero_on_subquotient h hs g.1 sq hx
  have fx' := Hk.heckeOperator_mem_fixedVectors₃ (ρ := σ.π) h.hF hx
  refine ⟨N + 1, ?_⟩
  rw [pow_succ, Module.End.mul_apply]
  exact h.d2 _ σ.π g.1 _ fx' N z1
end HeckeOperatorPowers
end UnitarySimilitudeShimura
end
end
section
open NumberField Matrix Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw SimpleTraceFormula
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitarySimilitudeShimura
namespace HeckeOperatorPowers
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} [NeZero N]

theorem nlt (x : Fv E w) : ‖x‖ < 1 ↔ Valued.v x < 1 := Valued.toNormedField.norm_lt_one_iff

theorem mem_integralGLSet₂ {g : GLv (Fin N) w} : g ∈ IntegralGLSet w N ↔ g ∈ IntegralGLSubgroup w (Fin N) := by
  rw [mem_integralGLSubgroup]
  simp only [IntegralGLSet, UnitarySimilitudeShimura.IsIntegralLocalMatrix₂, SymplecticTransfer.IsIntegralMatrix₃, Set.mem_ofPred_eq, norm_le_one_iff_valuation_le_one]

theorem lineStabilizer_eq_parahoric : ParahoricTrace₂.KPw w N = LineParahoric w N := by
  rw [← Subgroup.closure_eq (LineParahoric w N), ParahoricTrace₂.KPw]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_parahoric_iff_norm_lt_one, mem_integralGLSet₂, nlt]

theorem first_col_row_entries_eq_zero_of_mem_Mw {t : GLv (Fin N) w} (h : t ∈ ParahoricTrace₂.Mw w N) : ∀ i, i ≠ 0 → t.val i 0 = 0 ∧ t.val 0 i = 0 := by
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => intro i hi; simp [one_apply_ne hi, one_apply_ne hi.symm]
  | mul x y _ _ hx hy =>
    intro i hi
    constructor
    · rw [Units.val_mul, mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases e : l = 0
      · rw [e, (hx i hi).1, zero_mul]
      · rw [(hy l e).1, mul_zero]
    · rw [Units.val_mul, mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases e : l = 0
      · rw [e, (hy i hi).2, mul_zero]
      · rw [(hx l e).2, zero_mul]
  | inv x _ hx =>
    have a1 : x.val 0 0 * (x⁻¹).val 0 0 = 1 := by
      have e : (x.val * (x⁻¹).val) 0 0 = 1 := by rw [Units.mul_inv]; simp
      rwa [mul_apply, Finset.sum_eq_single 0 (fun l _ h => by rw [(hx l h).2, zero_mul]) (by simp)] at e
    have x0 : x.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one a1
    intro i hi
    constructor
    · have e : ((x⁻¹).val * x.val) i 0 = 0 := by rw [Units.inv_mul, one_apply_ne hi]
      rw [mul_apply, Finset.sum_eq_single 0 (fun l _ h => by rw [(hx l h).1, mul_zero]) (by simp)] at e
      exact (mul_eq_zero.1 e).resolve_right x0
    · have e : (x.val * (x⁻¹).val) 0 i = 0 := by rw [Units.mul_inv, one_apply_ne hi.symm]
      rw [mul_apply, Finset.sum_eq_single 0 (fun l _ h => by rw [(hx l h).2, zero_mul]) (by simp)] at e
      exact (mul_eq_zero.1 e).resolve_left x0

theorem val_eq_diagonal_of_isDiagFirstEntryValuation {t : GLv (Fin N) w} (h : ParahoricTrace₂.IsDiagFirstEntryValuation w N 1 t) :
    t.val = diagonal fun i => if i = 0 then t.val 0 0 else 1 := by
  ext i j
  obtain ⟨m, -, h3⟩ := h
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj; simp
    · rw [(first_col_row_entries_eq_zero_of_mem_Mw m j hj).2, diagonal_apply_ne _ (Ne.symm hj)]
  · by_cases hj : j = 0
    · subst hj
      rw [(first_col_row_entries_eq_zero_of_mem_Mw m i hi).1, diagonal_apply_ne _ hi]
    · rw [h3 i j hi hj]
      by_cases e : i = j
      · subst e; simp [hi]
      · rw [if_neg e, diagonal_apply_ne _ e]

theorem exists_mem_Kp_eq_mul_of_isDiagFirstEntryValuation {t t₀ : GLv (Fin N) w} (h : ParahoricTrace₂.IsDiagFirstEntryValuation w N 1 t) (h₀ : ParahoricTrace₂.IsDiagFirstEntryValuation w N 1 t₀) : ∃ d ∈ LineParahoric w N, t = t₀ * d := by
  have v1 : Valued.v (t.val 0 0) = Valued.v (t₀.val 0 0) := h.2.1.trans h₀.2.1.symm
  have n0 : t₀.val 0 0 ≠ 0 := fun e => by
    have := h₀.2.1
    rw [e, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  have n1 : t.val 0 0 ≠ 0 := fun e => by
    have := h.2.1
    rw [e, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  have nn : ‖t.val 0 0‖ = ‖t₀.val 0 0‖ := norm_eq_of_valuation_eq₂ v1
  let s : Fin N → (Fv E w)ˣ := fun i => if i = 0 then Units.mk0 (t.val 0 0 / t₀.val 0 0) (div_ne_zero n1 n0) else 1
  have hs : ∀ i, ‖(s i).val‖ = 1 := fun i => by
    by_cases e : i = 0
    · simp only [s, if_pos e, Units.val_mk0, norm_div, nn]
      exact div_self (norm_ne_zero_iff.2 n0)
    · simp [s, e]
  refine ⟨dg s, iwahori_le_parahoric₂ (dg_mem_iwahori_of_norm_eq_one hs), Units.ext ?_⟩
  rw [Units.val_mul, diagonalGL_val, val_eq_diagonal_of_isDiagFirstEntryValuation h, val_eq_diagonal_of_isDiagFirstEntryValuation h₀, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases e : i = 0
  · subst e
    simp [s, mul_div_cancel₀ _ n0]
  · simp [s, e]

theorem hFn_Kp_Uf : HFn (LineParahoric w N) (ParahoricTrace₂.ParahoricDoubleCosetIndicator w N) := by
  unfold ParahoricTrace₂.ParahoricDoubleCosetIndicator
  rw [lineStabilizer_eq_parahoric]
  set S : Set (GLv (Fin N) w) := {g | ∃ a ∈ LineParahoric w N, ∃ b ∈ LineParahoric w N, ∃ t, ParahoricTrace₂.IsDiagFirstEntryValuation w N 1 t ∧ g = a * t * b} with hS
  have l : ∀ c ∈ LineParahoric w N, ∀ g, g ∈ S → c * g ∈ S := fun c hc g ⟨a, ha, b, hb, t, ht, e⟩ =>
    ⟨c * a, mul_mem hc ha, b, hb, t, ht, by rw [e]; group⟩
  have r : ∀ c ∈ LineParahoric w N, ∀ g, g ∈ S → g * c ∈ S := fun c hc g ⟨a, ha, b, hb, t, ht, e⟩ =>
    ⟨a, ha, b * c, mul_mem hb hc, t, ht, by rw [e]; group⟩
  refine ⟨fun c hc g => ⟨?_, ?_⟩, ?_⟩
  · have : c * g ∈ S ↔ g ∈ S := ⟨fun h => by simpa using l c⁻¹ (inv_mem hc) _ h, l c hc g⟩
    simp only [Set.indicator_apply, this, Pi.one_apply]
  · have : g * c ∈ S ↔ g ∈ S := ⟨fun h => by simpa using r c⁻¹ (inv_mem hc) _ h, r c hc g⟩
    simp only [Set.indicator_apply, this, Pi.one_apply]
  · by_cases ex : ∃ t₀, ParahoricTrace₂.IsDiagFirstEntryValuation w N 1 t₀
    · obtain ⟨t₀, h₀⟩ := ex
      have : DiscreteTopology (GLv (Fin N) w ⧸ LineParahoric w N) := QuotientGroup.discreteTopology isOpen_parahoric₃
      refine ((isCompact_parahoric₃.image (continuous_quotient_mk'.comp (continuous_mul_right t₀))).finite_of_discrete).subset
        fun δ hδ => ?_
      have : δ.out ∈ S := by
        by_contra e
        exact hδ (by simp [e])
      obtain ⟨a, ha, b, hb, t, ht, e⟩ := this
      obtain ⟨d, hd, rfl⟩ := exists_mem_Kp_eq_mul_of_isDiagFirstEntryValuation ht h₀
      refine ⟨a, ha, ?_⟩
      show ((a * t₀ : GLv (Fin N) w) : GLv (Fin N) w ⧸ LineParahoric w N) = δ
      rw [← QuotientGroup.out_eq' δ, e, QuotientGroup.eq]
      have : (a * t₀)⁻¹ * (a * (t₀ * d) * b) = d * b := by group
      rw [this]
      exact mul_mem hd hb
    · refine Set.finite_empty.subset fun δ hδ => hδ ?_
      rw [Set.indicator_of_notMem]
      rintro ⟨a, ha, b, hb, t, ht, e⟩
      exact ex ⟨t, ht⟩

end HeckeOperatorPowers
namespace ParahoricTrace₂
open HeckeOperatorPowers
theorem l3 (h1 : L1) (ht : SimpleTraceFormula.IwahoriDoubleCosetTrace) : L3 := by
  intro E _ _ w N _ V _ _ ρ Ψ D F r u hA hK hD hΨ hr hu hE
  have eP : KPw w N = LineParahoric w N := lineStabilizer_eq_parahoric
  have eK : KOs w N = IntegralGLSubgroup w (Fin N) := integralSubgroup_eq_integralGL
  have hDf : HFn (IntegralGLSubgroup w (Fin N)) D := eK ▸ hD.hf
  have hΨf : HFn (IntegralGLSubgroup w (Fin N)) Ψ := eK ▸ hΨ
  have hT := Hk.conv_heckeFunction hΨf hDf
  have hT' : HFn (KOs w N) (conv (KOs w N) Ψ D) := Hk.conv_heckeFunction hΨ hD.hf
  have hy : Hy (v := w) (ParahoricDoubleCosetIndicator w N) F (conv (IntegralGLSubgroup w (Fin N)) Ψ D) r := by
    refine ⟨hFn_Kp_Uf, eP ▸ hE.hF, hT, fun V' _ _ ρ' sm B LB x hx => ?_, fun V' _ _ ρ' sm x hx k hk0 => ?_⟩
    · obtain ⟨-, -, c3⟩ := h1 E w N V' ρ' (conv (KOs w N) Ψ D) F r u sm hT' hr hu hE
      have LB' : LR w N B := by
        unfold LR
        rw [eP, eK]
        exact ⟨LB.l, LB.r, LB.f⟩
      have := c3 B LB' x (by rw [eK]; exact hx)
      rw [eP, eK] at this
      exact this
    · obtain ⟨-, c2, -⟩ := h1 E w N V' ρ' (conv (KOs w N) Ψ D) F r u sm hT' hr hu hE
      have := c2 x (by rw [eP]; exact hx) k
      rw [eP] at this
      exact this hk0
  rw [eP]
  have hl : ∀ (z : Fin N → ℂ) (i j : Fin N), SimpleTraceFormula.Iw.al w z i = (SymplecticTransfer.qv w : ℂ) * SimpleTraceFormula.Iw.al w z j →
      Sat (conv (IntegralGLSubgroup w (Fin N)) Ψ D) (Hk.sup hy.hT) (SimpleTraceFormula.Iw.al w z) = 0 := fun z i j e => by
    rw [Sat_conv hΨf hDf hy.hT z, Sat_link ht hDf hD.kill e, mul_zero]
  exact nil_of isCompact_parahoric₃ isOpen_parahoric₃ integralGLSubgroup_compact hy.hF (fun σ g hσ x hx => core hy ht hl σ g hσ hx) _ V ρ
    ⟨hA.1, hA.2⟩ (by rw [← eK]; exact hK) le_rfl
end ParahoricTrace₂
end UnitarySimilitudeShimura
end
end
section
namespace UnitarySimilitudeShimura
namespace ParahoricTrace₂
theorem l3' (h1 : L1) : L3 := l3 h1 (SimpleTraceFormula.iwahoriDoubleCosetTrace_of_smoothOperatorCalculus SimpleTraceFormula.operatorDatum)
end ParahoricTrace₂
end UnitarySimilitudeShimura
end
