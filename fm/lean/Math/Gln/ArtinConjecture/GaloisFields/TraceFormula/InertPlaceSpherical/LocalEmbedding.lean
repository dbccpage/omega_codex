import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemPieces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InertOutsideComparison
open DworkFamily.St ArtinGalois.PW ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {k : Fld} [NumberField k] [IsCMField k]

def io (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : RamanujanSelberg.Ad k :=
  (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) w y)

theorem localEmbedding_apply_self₂ (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (io w y).2 w = y :=
  RestrictedProduct.single_eq_same _ _ y

theorem localEmbedding_apply_of_ne {w w' : RamanujanSelberg.Pl k} (h : w' ≠ w) (y : w.adicCompletion k) : (io w y).2 w' = 0 :=
  RestrictedProduct.single_eq_of_ne _ y h

theorem localEmbedding_fst (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (io w y).1 = 0 := rfl

theorem ad_ext (a b : RamanujanSelberg.Ad k) (h1 : a.1 = b.1) (h2 : ∀ w, a.2 w = b.2 w) : a = b :=
  Prod.ext h1 (RestrictedProduct.ext _ _ h2)

theorem fst_mul (a b : RamanujanSelberg.Ad k) : (a * b).1 = a.1 * b.1 := rfl
theorem fst_add (a b : RamanujanSelberg.Ad k) : (a + b).1 = a.1 + b.1 := rfl
theorem fst_sub (a b : RamanujanSelberg.Ad k) : (a - b).1 = a.1 - b.1 := rfl
theorem snd_mul (a b : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) : (a * b).2 w = a.2 w * b.2 w := rfl
theorem snd_add (a b : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) : (a + b).2 w = a.2 w + b.2 w := rfl
theorem snd_sub (a b : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k) : (a - b).2 w = a.2 w - b.2 w := rfl
theorem snd_one (w : RamanujanSelberg.Pl k) : (1 : RamanujanSelberg.Ad k).2 w = 1 := rfl
theorem snd_zero (w : RamanujanSelberg.Pl k) : (0 : RamanujanSelberg.Ad k).2 w = 0 := rfl

theorem localEmbedding_mul₃ (w : RamanujanSelberg.Pl k) (x y : w.adicCompletion k) : io w (x * y) = io w x * io w y := by
  refine ad_ext _ _ (by simp only [fst_mul, fst_add, fst_sub, localEmbedding_fst, mul_zero, add_zero, sub_zero]) fun w' => ?_
  rw [snd_mul]
  by_cases h : w' = w
  · subst h; simp only [localEmbedding_apply_self₂]
  · simp only [localEmbedding_apply_of_ne h, mul_zero]

theorem localEmbedding_add (w : RamanujanSelberg.Pl k) (x y : w.adicCompletion k) : io w (x + y) = io w x + io w y := by
  refine ad_ext _ _ (by simp only [fst_mul, fst_add, fst_sub, localEmbedding_fst, mul_zero, add_zero, sub_zero]) fun w' => ?_
  rw [snd_add]
  by_cases h : w' = w
  · subst h; simp only [localEmbedding_apply_self₂]
  · simp only [localEmbedding_apply_of_ne h, add_zero]

theorem localEmbedding_zero (w : RamanujanSelberg.Pl k) : io w 0 = 0 := by
  refine ad_ext _ _ rfl fun w' => ?_
  by_cases h : w' = w
  · subst h; rw [localEmbedding_apply_self₂]; rfl
  · rw [localEmbedding_apply_of_ne h]; rfl

theorem localEmbedding_sub (w : RamanujanSelberg.Pl k) (x y : w.adicCompletion k) : io w x - io w y = io w (x - y) := by
  refine ad_ext _ _ (by simp only [fst_mul, fst_add, fst_sub, localEmbedding_fst, mul_zero, add_zero, sub_zero]) fun w' => ?_
  rw [snd_sub]
  by_cases h : w' = w
  · subst h; simp only [localEmbedding_apply_self₂]
  · simp only [localEmbedding_apply_of_ne h, sub_zero]

theorem mul_localEmbedding_one (w : RamanujanSelberg.Pl k) (a : RamanujanSelberg.Ad k) : a * io w 1 = io w (a.2 w) := by
  refine ad_ext _ _ (by simp only [fst_mul, fst_add, fst_sub, localEmbedding_fst, mul_zero, add_zero, sub_zero]) fun w' => ?_
  rw [snd_mul]
  by_cases h : w' = w
  · subst h; simp only [localEmbedding_apply_self₂, mul_one]
  · simp only [localEmbedding_apply_of_ne h, mul_zero]

section conj
variable (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hinv : ∀ x, c (c x) = x)
  (hn : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(c x).2 w‖ = ‖x.2 (conjOf w)‖)
  (hi : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (c x).1 = 0) (w : RamanujanSelberg.Pl k) (hw : conjOf w = w)
include hinv hn hi hw

theorem c_e : c (io w 1) = io w 1 := by
  have hE : c (io w 1) * c (io w 1) = c (io w 1) := by rw [← map_mul, ← localEmbedding_mul₃, one_mul]
  refine ad_ext _ _ (by rw [hi _ rfl]; rfl) fun w' => ?_
  have h01 : ∀ w'', (c (io w 1)).2 w'' = 0 ∨ (c (io w 1)).2 w'' = 1 := fun w'' => by
    have hc : (c (io w 1)).2 w'' * (c (io w 1)).2 w'' = (c (io w 1)).2 w'' := by
      rw [← snd_mul, hE]
    rcases eq_or_ne ((c (io w 1)).2 w'') 0 with h | h
    · exact Or.inl h
    · right; exact mul_left_cancel₀ h (hc.trans (mul_one _).symm)
  have hnw : ‖(c (io w 1)).2 w‖ = 1 := by rw [hn, hw, localEmbedding_apply_self₂, norm_one]
  by_cases h : w' = w
  · subst h
    rw [localEmbedding_apply_self₂]
    rcases h01 w' with h0 | h1
    · rw [h0, norm_zero] at hnw; exact absurd hnw zero_ne_one
    · exact h1
  · rw [localEmbedding_apply_of_ne h]
    rcases h01 w' with h0 | h1
    · exact h0
    exfalso
    have h1n : ‖(c (io w 1)).2 w'‖ = 1 := by rw [h1, norm_one]
    rw [hn] at h1n
    have hcw : conjOf w' = w := by
      by_contra hne; rw [localEmbedding_apply_of_ne hne, norm_zero] at h1n; exact zero_ne_one h1n
    have := hn (c (io w 1)) w'
    rw [hinv, hcw, hnw, localEmbedding_apply_of_ne h, norm_zero] at this
    exact zero_ne_one this

theorem c_comp (a : RamanujanSelberg.Ad k) : (c a).2 w = (c (io w (a.2 w))).2 w := by
  rw [← mul_localEmbedding_one, map_mul, c_e c hinv hn hi w hw, snd_mul, localEmbedding_apply_self₂, mul_one]

theorem norm_conj_localEmbedding_apply (y : w.adicCompletion k) : ‖(c (io w y)).2 w‖ = ‖y‖ := by
  rw [hn, hw, localEmbedding_apply_self₂]

theorem conj_localEmbedding_apply_sub (x y : w.adicCompletion k) :
    (c (io w x)).2 w - (c (io w y)).2 w = (c (io w (x - y))).2 w := by
  rw [← snd_sub, ← map_sub, localEmbedding_sub]

end conj

section sig
variable (g : GlobalChoices k) (Q : QL g.G) (hinv : ∀ x, g.c (g.c x) = x)
    (hn : ∀ (x : RamanujanSelberg.Ad k) (w : RamanujanSelberg.Pl k), ‖(g.c x).2 w‖ = ‖x.2 (conjOf w)‖)
    (hi : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0) (hw : conjOf Q.w = Q.w)
include hinv hn hi hw

theorem conj_localEmbedding_apply_eq_sigma (y : Q.w.adicCompletion k) : (g.c (io Q.w y)).2 Q.w = Q.σ y := by
  let f : Q.w.adicCompletion k → Q.w.adicCompletion k := fun y => (g.c (io Q.w y)).2 Q.w
  have hf : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    show ‖(g.c (io Q.w x)).2 Q.w - (g.c (io Q.w y)).2 Q.w‖ ≤ _
    rw [conj_localEmbedding_apply_sub g.c hinv hn hi Q.w hw, norm_conj_localEmbedding_apply g.c hinv hn hi Q.w hw]; simp
  have heq : f ∘ algebraMap k (Q.w.adicCompletion k) = Q.σ ∘ algebraMap k (Q.w.adicCompletion k) := by
    funext a
    have h1 : io Q.w (algebraMap k (Q.w.adicCompletion k) a) = algebraMap k (RamanujanSelberg.Ad k) a * io Q.w 1 := by
      rw [mul_localEmbedding_one]; rfl
    show (g.c (io Q.w _)).2 Q.w = _
    rw [h1, map_mul, c_e g.c hinv hn hi Q.w hw, snd_mul, localEmbedding_apply_self₂, mul_one, g.hc.2 a]
    have := Q.ext a
    rw [g.hG] at this
    exact this.symm
  exact congrFun ((IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (K := k) (v := Q.w)).equalizer hf Q.cont heq) y

theorem c_snd (a : RamanujanSelberg.Ad k) : (g.c a).2 Q.w = Q.σ (a.2 Q.w) := by
  rw [c_comp g.c hinv hn hi Q.w hw, conj_localEmbedding_apply_eq_sigma g Q hinv hn hi hw]

theorem conj_localEmbedding₂ (y : Q.w.adicCompletion k) : g.c (io Q.w y) = io Q.w (Q.σ y) := by
  have h := congrArg g.c (show io Q.w y * io Q.w 1 = io Q.w y by rw [← localEmbedding_mul₃, mul_one])
  rw [map_mul, c_e g.c hinv hn hi Q.w hw, mul_localEmbedding_one, conj_localEmbedding_apply_eq_sigma g Q hinv hn hi hw] at h
  exact h.symm

end sig
end ArtinGaloisProofs.InertOutsideComparison
