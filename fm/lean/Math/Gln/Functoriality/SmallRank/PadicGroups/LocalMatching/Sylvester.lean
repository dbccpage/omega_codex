import Gln.Functoriality.SmallRank.PadicGroups.LocalMatching.Contraction
open Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.LocalDoubleCosetMatching
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι] [StarRing (Fv F v)]
  {s : IndexInvolution ι} {J : Subgroup (GL ι (Fv F v))} {ν : ι → ℤ} {hν : ∀ a, ν (s.σ a) = -ν a} {τ τs : ι → (Fv F v)ˣ}
  {t : (PermutedInvolutionMatrix s (Fv F v))ˣ} {j₀ : ℕ}
theorem blk_of_lev {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} (h : tg s g ∈ weightLeviGL v ν) : Blk ν g.val.m := fun a b e => mem_weightLeviGL.1 h a b e
theorem lev_of_blk {g : (PermutedInvolutionMatrix s (Fv F v))ˣ} (h : Blk ν g.val.m) : tg s g ∈ weightLeviGL v ν := mem_weightLeviGL.2 fun a b e => h a b e
theorem Setup.block_of_sylvester_intertwine (S : Setup s J ν hν τ τs t j₀) {m₁ m₂ : (PermutedInvolutionMatrix s (Fv F v))ˣ} (h₁ : tg s m₁ ∈ J ⊓ weightLeviGL v ν)
    (h₂ : tg s m₂ ∈ J ⊓ weightLeviGL v ν) {w : Matrix ι ι (Fv F v)}
    (e : w * (twistedNorm₂ t * m₁).val.m = (twistedNorm₂ t * m₂).val.m * w) : Blk ν w := fun a b hab =>
  sylvester_offBlock_eq_zero S.Cs.ctr S.Cs.blk (S.C.le (Subgroup.mem_inf.1 h₁).1) (Subgroup.mem_inf.1 h₁).2 (S.C.le (Subgroup.mem_inf.1 h₂).1)
    (Subgroup.mem_inf.1 h₂).2 (by rw [← S.hs]; exact e) a b hab
def middleBlockUnit (hν : ∀ a, ν (s.σ a) = -ν a) (g : (PermutedInvolutionMatrix s (Fv F v))ˣ) (hg : Blk ν g.val.m) (hg' : Blk ν (g⁻¹).val.m) :
    (PermutedInvolutionMatrix (zeroWeightInvolution s hν) (Fv F v))ˣ where
  val := res ν g.val.m
  inv := res ν (g⁻¹).val.m
  val_inv := by
    show res ν g.val.m * res ν (g⁻¹).val.m = 1
    rw [← res_mul hg]; exact (congrArg (res ν) (congrArg PermutedInvolutionMatrix.m (congrArg Units.val (mul_inv_cancel g)))).trans res_one
  inv_val := by
    show res ν (g⁻¹).val.m * res ν g.val.m = 1
    rw [← res_mul hg']; exact (congrArg (res ν) (congrArg PermutedInvolutionMatrix.m (congrArg Units.val (inv_mul_cancel g)))).trans res_one
theorem middleBlockUnit_val (g : (PermutedInvolutionMatrix s (Fv F v))ˣ) (hg : Blk ν g.val.m) (hg' : Blk ν (g⁻¹).val.m) :
    (middleBlockUnit hν g hg hg').val.m = res ν g.val.m := rfl
theorem res_stM (X : Matrix ι ι (Fv F v)) : res ν (stM s X) = stM (zeroWeightInvolution s hν) (res ν X) := by
  ext a b; simp only [res, submatrix_apply, stM_apply]; rfl
theorem ext_mul (Z W : Matrix (I0 ν) (I0 ν) (Fv F v)) : ext ν (Z * W) = ext ν Z * ext ν W := by
  refine Matrix.ext fun a b => ?_
  by_cases ha : ν a = 0
  · have hZ := Blk.ext (ν := ν) Z
    rw [mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun c => ν c = 0), Finset.sum_eq_zero
      (s := (Finset.univ : Finset {c // ¬ ν c = 0})) fun c _ => by rw [hZ a c.1 (by rw [ha]; exact Ne.symm c.2), zero_mul],
      add_zero]
    by_cases hb : ν b = 0
    · simp only [UnitaryBaseChange.LocalDoubleCosetMatching.ext, of_apply, dif_pos (And.intro ha hb), mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [dif_pos (And.intro ha c.2), dif_pos (And.intro c.2 hb)]
    · simp only [UnitaryBaseChange.LocalDoubleCosetMatching.ext, of_apply, dif_neg (fun h : ν a = 0 ∧ ν b = 0 => hb h.2)]
      rw [one_apply_ne (by rintro rfl; exact hb ha)]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      rw [dif_neg (fun h : ν c.1 = 0 ∧ ν b = 0 => hb h.2)]
      rw [one_apply_ne (fun e : c.1 = b => hb (e ▸ c.2))]
      rw [mul_zero]
  · have e1 : ∀ c, ext ν Z a c = (1 : Matrix ι ι (Fv F v)) a c := fun c => by
      simp only [UnitaryBaseChange.LocalDoubleCosetMatching.ext, of_apply, dif_neg (fun h : ν a = 0 ∧ ν c = 0 => ha h.1)]
    rw [mul_apply]; simp only [e1]
    rw [← mul_apply, Matrix.one_mul]
    simp only [UnitaryBaseChange.LocalDoubleCosetMatching.ext, of_apply, dif_neg (fun h : ν a = 0 ∧ ν b = 0 => ha h.1)]
theorem stM_ext (Z : Matrix (I0 ν) (I0 ν) (Fv F v)) : stM s (ext ν Z) = ext ν (stM (zeroWeightInvolution s hν) Z) := by
  refine Matrix.ext fun a b => ?_
  rw [stM_apply]
  by_cases h : ν a = 0 ∧ ν b = 0
  · have h' : ν (s.σ b) = 0 ∧ ν (s.σ a) = 0 := ⟨by rw [hν, h.2, neg_zero], by rw [hν, h.1, neg_zero]⟩
    simp only [UnitaryBaseChange.LocalDoubleCosetMatching.ext, of_apply, dif_pos h, dif_pos h', stM_apply]; rfl
  · have h' : ¬ (ν (s.σ b) = 0 ∧ ν (s.σ a) = 0) := fun h' => h ⟨by
      have := h'.2; rw [hν] at this; omega, by have := h'.1; rw [hν] at this; omega⟩
    simp only [UnitaryBaseChange.LocalDoubleCosetMatching.ext, of_apply, dif_pos h, dif_neg h, dif_neg h']
    by_cases e : a = b
    · subst e; simp
    · rw [one_apply_ne (fun e' => e (by rw [← s.inv a, ← e', s.inv])), one_apply_ne e, star_zero]
end UnitaryBaseChange.LocalDoubleCosetMatching
