import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.SlopeBound
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.IndicatorFourierTransform
import Gln.AnabelianGeometry.Foundations.Adeles.ReductionTheory.UnipotentCovering
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part02
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k a : ℕ}

def WhittakerColumnMatching := AllF fun ka K Om _ _ _ _ _ _ om ψ k => ∀ N (φ : Fam ka K (k + 1 + 1) → Om), IsMirabolicCuspidal₂ N φ → ∃ φ₁ W : Fam ka K (k + 1 + 1) → Om, IsWhittakerFunction₂ om ψ φ W ∧ ∀ g, IsAdelicFamily g →
  (∃ N', IsMirabolicCuspidal₂ N' fun h : Fam ka K (k + 1) => φ₁ (bd h (1 : Fam ka K 1) * g)) ∧ (φ₁ g ≠ 0 → ∃ n : Fam ka K _, IsUnipotentTrivialColumns₃ (k + 1) n ∧ φ (n * g) ≠ 0) ∧
  IsWhittakerFunction₂ om ψ (fun h : Fam ka K (k + 1) => φ₁ (bd h (1 : Fam ka K 1) * g)) fun h => W (bd h (1 : Fam ka K 1) * g)

theorem adelic_one : IsAdelicFamily (1 : Fam ka K k) := adelic_of_finite_support ∅ fun _ _ => rfl

theorem isAdelicFamily_mul_of_isAdelicFamily {g h : Fam ka K k} (hg : IsAdelicFamily g) (hh : IsAdelicFamily h) : IsAdelicFamily (g * h) :=
  (Set.Finite.union hg hh).subset fun V hV => by
    by_contra q
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at q
    exact hV (mul_mem q.1 q.2)

theorem cast_blockDiag_one (e : a + 0 = a) (x : Fam ka K a) : cs e (bd x (1 : Fam ka K 0)) = x := by
  funext V
  ext i j
  rw [cast_family_val_apply, blockDiagonal_one_apply_eq_upperLeftEmbedding, upperLeftEmbedding_apply, dif_pos ⟨i.2, j.2⟩]; rfl

theorem cast_blockDiagonal_one_succ {m b : ℕ} (e' : a + m = b) (e : a + (m + 1) = b + 1) (x : Fam ka K a) :
    cs e (bd x (1 : Fam ka K (m + 1))) = bd (cs e' (bd x (1 : Fam ka K m))) (1 : Fam ka K 1) := by
  funext V
  ext i j
  rw [cast_family_val_apply, blockDiagonal_one_apply_eq_upperLeftEmbedding, blockDiagonal_one_apply_eq_upperLeftEmbedding, upperLeftEmbedding_apply, upperLeftEmbedding_apply]
  simp only [cast_family_val_apply, blockDiagonal_one_apply_eq_upperLeftEmbedding, upperLeftEmbedding_apply, Fin.val_cast]
  split_ifs <;> first | rfl | omega

theorem uc_mul₃ {n n' : Fam ka K k} (h : IsUnipotentTrivialColumns₃ a n) (h' : IsUnipotentTrivialColumns₃ a n') : IsUnipotentTrivialColumns₃ a (n * n') :=
  ⟨⟨isAdelicFamily_mul_of_isAdelicFamily h.1.1 h'.1.1, fun V => upperUnipotent_mul₃ (h.1.2 V) (h'.1.2 V)⟩, fun V i j e t => by
    rw [Pi.mul_apply, Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases q : l = j
    · rw [q, h.2 V i j e t, zero_mul]
    · rw [h'.2 V l j q t, mul_zero]⟩

theorem uc_bd_one {n : Fam ka K k} (h : IsUnipotentTrivialColumns₃ a n) : IsUnipotentTrivialColumns₃ a (bd n (1 : Fam ka K 1)) :=
  ⟨⟨isAdelicFamily_blockDiagonal_iff.2 ⟨h.1.1, adelic_one⟩, fun V => (unipotent_upperLeftEmbedding_iff 1).2 (h.1.2 V)⟩, fun V i j e t => by
    have : (i : ℕ) ≠ j := fun q => e (Fin.ext q)
    rw [blockDiagonal_one_apply_eq_upperLeftEmbedding, upperLeftEmbedding_apply]
    split_ifs
    · exact h.2 V _ _ (fun q => this (Fin.mk.inj q)) t
    · rfl⟩

theorem whittakerPartialMean_of_columnMatching (st : WhittakerColumnMatching) (wu : WhittakerFunctionUniqueness₂) : WhittakerPartialMean := by
  intro ka K Om _ _ _ _ gen K0 om ψ a fr m
  induction m with
  | zero =>
    intro k e N φ W g _ hW hg
    obtain rfl : a = k := by omega
    simp only [cast_blockDiag_one]
    refine ⟨_, (wu ka K Om gen K0 om ψ a fr φ W φ W hW).2.2 g hg, fun h _ h0 => ⟨1, ⟨⟨adelic_one, fun V i j _ => ?_⟩, fun V i j q _ => ?_⟩, by rwa [one_mul]⟩⟩
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply, q]
  | succ m ih =>
    intro k e N φ W g hM hW hg
    obtain rfl : k = a + m + 1 := by omega
    have e' : a + 1 + m = a + m + 1 := by omega
    obtain ⟨φ₁, W', hW', H⟩ := st ka K Om gen K0 om ψ (a + m) fr N φ hM
    have w := wu ka K Om gen K0 om ψ (a + m + 1) fr
    obtain rfl : W = W' := by
      have := (w _ _ φ W ((w φ W _ _ hW).2.1 (-1) hW')).1 fun g _ => by simp
      rwa [neg_one_smul, neg_add_eq_zero] at this
    obtain ⟨⟨N', hM'⟩, -, h3⟩ := H g hg
    obtain ⟨φ', h4, h5⟩ := ih _ e' N' _ _ 1 hM' h3 adelic_one
    simp only [mul_one] at h4 h5
    simp only [cast_blockDiagonal_one_succ e']
    refine ⟨φ', h4, fun h ah h0 => ?_⟩
    obtain ⟨n', u', h6⟩ := h5 h ah h0
    have ax : ∀ b (e : a + 1 + m = b), IsAdelicFamily (cs e (bd h (1 : Fam ka K m))) := by
      rintro _ rfl; exact isAdelicFamily_blockDiagonal_iff.2 ⟨ah, adelic_one⟩
    obtain ⟨n, u, h7⟩ := (H _ (isAdelicFamily_mul_of_isAdelicFamily (isAdelicFamily_blockDiagonal_iff.2 ⟨isAdelicFamily_mul_of_isAdelicFamily u'.1.1 (ax _ e'), adelic_one⟩) hg)).2.1 h6
    refine ⟨n * bd n' (1 : Fam ka K 1), uc_mul₃ ⟨u.1, fun V i j q t => u.2 V i j q (by omega)⟩ (uc_bd_one u'), ?_⟩
    simpa only [blockDiagonal_mul_one, mul_assoc] using h7
end PadicSections.G.FunctionFieldLanglands.B2
