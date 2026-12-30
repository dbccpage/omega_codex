import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.SupersingularFrobenius.Specialization
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open WeierstrassCurve.Affine

section E4D
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem pointDegree_zero (hPG : H.DegreeParallelogramLaw) [IsAlgClosed κ] {a : κ} (hF : IsFunField κ F) (ha : IsLegendreParameter a) :
    H.dg a (0 : PtL a F) = 0 := by
  have h := (hPG κ F a hF ha 0 0).1
  simp only [add_zero, sub_zero] at h
  linarith

theorem pointDegree_nsmul (hPG : H.DegreeParallelogramLaw) [IsAlgClosed κ] {a : κ} (hF : IsFunField κ F) (ha : IsLegendreParameter a) (u : PtL a F)
    (n : ℕ) : H.dg a (n • u) = (n : ℤ) ^ 2 * H.dg a u := by
  have key : ∀ n : ℕ, H.dg a (n • u) = (n : ℤ) ^ 2 * H.dg a u ∧
      H.dg a ((n + 1) • u) = ((n + 1 : ℕ) : ℤ) ^ 2 * H.dg a u := by
    intro n
    induction n with
    | zero => refine ⟨by simp [pointDegree_zero hPG hF ha], by simp⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := (hPG κ F a hF ha ((n + 1) • u) u).1
      rw [← succ_nsmul, show (n + 1) • u - u = n • u by rw [succ_nsmul, add_sub_cancel_right], ih.1, ih.2] at h
      push_cast at h ⊢
      linarith
  exact (key n).1

theorem isPointPullback_eq_single {a : κ} {u : PtL a F} {P : Pt a} {E : HDiv κ F} (h : IsPointPullback a u P E) {Q₁ : HPlace κ F}
    (hQ : ∀ Q, vp a u Q = P ↔ Q = Q₁) : E = Finsupp.single Q₁ (E Q₁) := by
  ext Q
  by_cases hq : Q = Q₁
  · subst hq; simp
  · rw [Finsupp.single_apply, if_neg (Ne.symm hq)]
    exact (h Q).1 (fun e => hq ((hQ Q).1 e))

theorem divisorDeg_single [IsAlgClosed κ] (hF : IsFunField κ F) (Q : HPlace κ F) (n : ℤ) :
    HDiv.deg (Finsupp.single Q n) = n := by
  have hdeg := (PadicSections.V.CBaseT_base κ F hF).2.2.2.2.2.1 Q
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hdeg]; simp

theorem isDivOf_mul₆ {f g : F} {D E : HDiv κ F} (hf : IsDivOf κ F f D) (hg : IsDivOf κ F g E) :
    IsDivOf κ F (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_inv₆ {f : F} {D : HDiv κ F} (hf : IsDivOf κ F f D) : IsDivOf κ F f⁻¹ (-D) := fun V t ht => by
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem isDivOf_pow₅ {f : F} {D : HDiv κ F} (hf : IsDivOf κ F f D) (n : ℕ) : IsDivOf κ F (f ^ n) (n • D) := by
  induction n with
  | zero => intro V t ht; simp
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isDivOf_mul₆ ih hf

theorem exists_eq_algebraMap_of_isDivOf_zero₂ [IsAlgClosed κ] (hF : IsFunField κ F) {f : F} (hf : IsDivOf κ F f 0) :
    ∃ c : κ, f = algebraMap κ F c := by
  have hB := PadicSections.V.CBaseT_base κ F hF
  have h1 : Module.finrank κ (LSp (0 : HDiv κ F)) = 1 := hB.2.2.2.1
  have hinL : ∀ g : F, IsDivOf κ F g 0 → g ∈ LSp (0 : HDiv κ F) := fun g hg =>
    Submodule.subset_span fun V t ht => by rw [hg V t ht]; simp
  have hone : (1 : F) ∈ LSp (0 : HDiv κ F) := hinL 1 fun V t ht => by simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, hone⟩ : LSp (0 : HDiv κ F))
    (by intro h; exact one_ne_zero (congrArg Subtype.val h))).1 h1 ⟨f, hinL f hf⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.smul_def, mul_one]

theorem deg_principalDivisor_eq_zero [IsAlgClosed κ] (hF : IsFunField κ F) {f : F} {D : HDiv κ F} (hf : PadicSections.G.ArtinSchreierPicard.IsPrincipalDivisorOf f D) :
    HDiv.deg D = 0 :=
  PadicSections.K.deg_principal_eq_zero κ F hF D ⟨f, hf.1, hf.2⟩

end E4D
end PadicSections.G.LocalCurveModels
