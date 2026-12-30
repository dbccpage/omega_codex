import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.GammaFactors.ProductReindexing

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

def HasCountableZeros (F : ℂ → ℂ) : Prop := {s | F s = 0}.Countable

theorem cz_gc_const_sub (c : ℂ) : HasCountableZeros fun s => gc (c - s) := by
  refine (Set.countable_range fun n : ℕ => c + n).mono fun s hs => ?_
  have h1 : Gammaℂ (c - s) = 0 := inv_eq_zero.mp hs
  rw [Gammaℂ_def] at h1
  have h2 : (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-(c - s)) ≠ 0 := by
    refine mul_ne_zero two_ne_zero ?_
    rw [Ne, Complex.cpow_eq_zero_iff]
    intro h
    exact (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) h.1
  obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).mp ((mul_eq_zero.mp h1).resolve_left h2)
  exact ⟨m, by linear_combination hm⟩

theorem cz_multiset_prod {ι : Type} (M : Multiset ι) (F : ι → ℂ → ℂ) (h : ∀ i, HasCountableZeros (F i)) : HasCountableZeros fun s => (M.map fun i => F i s).prod := by
  induction M using Multiset.induction with
  | empty => simp [HasCountableZeros]
  | cons a M ih =>
    refine ((h a).union ih).mono fun s hs => ?_
    have : F a s * (M.map fun i => F i s).prod = 0 := by simpa using hs
    exact mul_eq_zero.mp this

theorem cancel (f g D : ℂ → ℂ) (hf : Continuous f) (hg : Continuous g) (hD : HasCountableZeros D) (h : ∀ s, f s * D s = g s * D s) : f = g :=
  Continuous.ext_on (hD.dense_compl ℝ) hf hg fun s hs => mul_right_cancel₀ hs (h s)

theorem ciL (i : ℤ) (c : ℂ) (e : ℂ) : Continuous fun s : ℂ => iL ℝ (i, e * s + c) := by
  unfold iL
  split_ifs
  · exact differentiable_Gammaℝ_inv.continuous.comp (by fun_prop)
  · exact differentiable_Gammaℂ_inv.continuous.comp (by fun_prop)

theorem cEL (M : Multiset CharacterEntry) : Continuous (GaussianGammaProductLeft ℝ M) := by
  unfold GaussianGammaProductLeft
  refine continuous_multiset_prod _ fun x _ => ?_
  have := ciL x.1 x.2 1
  simp only [one_mul] at this
  exact (by fun_prop : Continuous fun s : ℂ => exp ((s + x.2) ^ 2)).mul this

theorem cER (M : Multiset CharacterEntry) : Continuous (GaussianGammaProductRight ℝ M) := by
  unfold GaussianGammaProductRight
  refine continuous_multiset_prod _ fun x _ => ?_
  have h := ciL (-x.1) (1 - x.2) (-1)
  have e : (fun s : ℂ => iR ℝ (x.1, s + x.2)) = fun s => I ^ (-(wt ℝ x.1 : ℤ)) * iL ℝ (-x.1, -1 * s + (1 - x.2)) := by
    funext s; simp only [iR]; congr 3; ring
  have : Continuous fun s : ℂ => iR ℝ (x.1, s + x.2) := by rw [e]; exact continuous_const.mul h
  exact (by fun_prop : Continuous fun s : ℂ => exp ((s + x.2) ^ 2)).mul this

theorem continuous_reciprocalGamma (P : Multiset ℂ) : Continuous (rg P) := by
  unfold rg
  exact continuous_multiset_prod _ fun x _ => differentiable_Gammaℂ_inv.continuous.comp (by fun_prop)

theorem shiftedList_map_fst (L : List (ℤ × ℂ)) : ∀ (v : List ℂ) (z : ℂ), v.length = L.length → (ShiftedAlongLine L v z).map Prod.fst = L.map Prod.fst := by
  induction L with
  | nil => intro v z _; simp [ShiftedAlongLine]
  | cons x L ih =>
    intro v z hv
    cases v with
    | nil => simp at hv
    | cons w v =>
      have : ShiftedAlongLine (x :: L) (w :: v) z = (x.1, x.2 + z * w) :: ShiftedAlongLine L v z := rfl
      rw [this, List.map_cons, List.map_cons, ih v z (by simpa using hv)]

theorem main : BlockCharacterGammaIdentity → St_gr → GammaIdentityUniformInShifts := by
  intro hgbc hgr L₀ X p hp1 hp2
  choose u₀ hu₀ hgb using hgbc
  let Ux : ℤ → ℂ := fun i => ((X : Multiset CharacterEntry).map fun y => u₀ i y.1).prod
  let εx : ℤ → ℂ := fun i => (p.map fun q => sg' ((i.natAbs : ℤ) + q.1)).prod
  have hU : ∀ i, Ux i ≠ 0 := fun i => Multiset.prod_ne_zero (by
    intro h; obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp h; exact hu₀ _ _ hy)
  have hε : ∀ i, εx i ≠ 0 := fun i => Multiset.prod_ne_zero (by
    intro h; obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp h; exact signFactor_ne_zero _ hy)
  have blkid : ∀ (x : ℤ × ℂ) (s : ℂ), ((X : Multiset CharacterEntry).map fun y => GaussianGammaProductRight ℝ (entrySums (pr x) {y}) s).prod * (p.map fun q => gc (ShiftedExponentSum x q s + ((|kk x q| : ℤ) : ℂ) / 2)).prod * (p.map fun q => gc (1 - ShiftedExponentSum x q s + (kk x q : ℂ) / 2)).prod =
      Ux x.1 / εx x.1 * ((X : Multiset CharacterEntry).map fun y => GaussianGammaProductLeft ℝ (entrySums (pr x) {y}) s).prod * (p.map fun q => gc (1 - ShiftedExponentSum x q s + ((|kk x q| : ℤ) : ℂ) / 2)).prod * (p.map fun q => gc (1 - ShiftedExponentSum x q s + (kk x q : ℂ) / 2)).prod := by
    intro x s
    have h1 : ((X : Multiset CharacterEntry).map fun y => GaussianGammaProductRight ℝ (entrySums (pr x) {y}) s).prod * (p.map fun q => gc (ShiftedExponentSum x q s + (kk x q : ℂ) / 2)).prod =
        Ux x.1 * ((X : Multiset CharacterEntry).map fun y => GaussianGammaProductLeft ℝ (entrySums (pr x) {y}) s).prod * (p.map fun q => gc (1 - ShiftedExponentSum x q s + (kk x q : ℂ) / 2)).prod := by
      rw [← ax p hp2 X hp1 x s, ← bx p hp2 X hp1 x s, ← Multiset.prod_map_mul, ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
      exact congrArg _ (Multiset.map_congr rfl fun y _ => hgb x.1 y.1 x.2 y.2 s)
    have h2 : (p.map fun q => gc (ShiftedExponentSum x q s + (kk x q : ℂ) / 2)).prod * (p.map fun q => gc (1 - ShiftedExponentSum x q s + ((|kk x q| : ℤ) : ℂ) / 2)).prod =
        εx x.1 * ((p.map fun q => gc (1 - ShiftedExponentSum x q s + (kk x q : ℂ) / 2)).prod * (p.map fun q => gc (ShiftedExponentSum x q s + ((|kk x q| : ℤ) : ℂ) / 2)).prod) := by
      rw [← Multiset.prod_map_mul, ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
      exact congrArg _ (Multiset.map_congr rfl fun q _ => tw hgr _ _)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (hε x.1)]
    linear_combination (p.map fun q => gc (1 - ShiftedExponentSum x q s + ((|kk x q| : ℤ) : ℂ) / 2)).prod * h1 - ((X : Multiset CharacterEntry).map fun y => GaussianGammaProductRight ℝ (entrySums (pr x) {y}) s).prod * h2
  have glob : ∀ (L : List (ℤ × ℂ)) (s : ℂ), GaussianGammaProductRight ℝ (entrySums (bL L) X) s * rg (lR (tR L p)) s = ((L.map Prod.fst).map fun i => Ux i / εx i).prod * GaussianGammaProductLeft ℝ (entrySums (bL L) X) s * rg (lR (dualParameter (tR L p))) (1 - s) := by
    intro L
    have hrg : ∀ s, rg (lR (tR L p)) s = (L.map fun x => (p.map fun q => gc (ShiftedExponentSum x q s + ((|kk x q| : ℤ) : ℂ) / 2)).prod).prod := by
      intro s
      have : rg (lR (tR L p)) s = ((tR (L : Multiset (ℤ × ℂ)) p).map fun x => gc (s + (((|x.1| : ℤ) : ℂ) / 2 + x.2))).prod := by
        simp only [rg, lR, Multiset.map_map]; rfl
      rw [this, rgp]
      exact congrArg _ (List.map_congr_left fun x _ => rgx p hp2 x s)
    have hrd : ∀ s, rg (lR (dualParameter (tR L p))) (1 - s) = (L.map fun x => (p.map fun q => gc (1 - ShiftedExponentSum x q s + ((|kk x q| : ℤ) : ℂ) / 2)).prod).prod := by
      intro s
      have : rg (lR (dualParameter (tR L p))) (1 - s) = ((tR (L : Multiset (ℤ × ℂ)) p).map fun x => gc (1 - s + (((|(-x.1)| : ℤ) : ℂ) / 2 + -x.2))).prod := by
        simp only [rg, lR, dualParameter, Multiset.map_map]; rfl
      rw [this, rgp]
      exact congrArg _ (List.map_congr_left fun x _ => prod_dualGammaComplex_eq p hp2 x s)
    let D : ℂ → ℂ := fun s => (L.map fun x => (p.map fun q => gc (1 - ShiftedExponentSum x q s + (kk x q : ℂ) / 2)).prod).prod
    have hD : HasCountableZeros D := by
      have : D = fun s => ((L : Multiset (ℤ × ℂ)).map fun x => (p.map fun q => gc (1 - ShiftedExponentSum x q s + (kk x q : ℂ) / 2)).prod).prod := by
        funext s; simp [D]
      rw [this]
      refine cz_multiset_prod _ _ fun x => cz_multiset_prod _ _ fun q => ?_
      have : (fun s => gc (1 - ShiftedExponentSum x q s + (kk x q : ℂ) / 2)) = fun s => gc ((1 - x.2 - q.2 + (kk x q : ℂ) / 2) - s) := by
        funext s; simp only [ShiftedExponentSum]; congr 1; ring
      rw [this]; exact cz_gc_const_sub _
    have key := cancel (fun s => GaussianGammaProductRight ℝ (entrySums (bL L) X) s * rg (lR (tR L p)) s) (fun s => ((L.map Prod.fst).map fun i => Ux i / εx i).prod * GaussianGammaProductLeft ℝ (entrySums (bL L) X) s * rg (lR (dualParameter (tR L p))) (1 - s)) D
      ((cER _).mul (continuous_reciprocalGamma _)) ((continuous_const.mul (cEL _)).mul ((continuous_reciprocalGamma _).comp (by fun_prop))) hD ?_
    · exact fun s => congrFun key s
    · intro s
      simp only [D]
      rw [hrg, hrd, ERp, ELp, List.map_map, ← List.prod_map_mul, ← List.prod_map_mul, ← List.prod_map_mul, ← List.prod_map_mul, ← List.prod_map_mul]
      exact congrArg _ (List.map_congr_left fun x _ => blkid x s)
  refine ⟨((L₀.map Prod.fst).map fun i => Ux i / εx i).prod, ?_, fun v z s hv => ?_⟩
  · refine List.prod_ne_zero ?_
    intro h
    obtain ⟨i, -, hi⟩ := List.mem_map.mp h
    exact div_ne_zero (hU i) (hε i) hi
  · rw [glob (ShiftedAlongLine L₀ v z) s, shiftedList_map_fst L₀ v z hv]

end GeneralLinearForms.Proofs₂.ComplexGammaFactorComparison
