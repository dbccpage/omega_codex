import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
noncomputable section
open Classical
namespace PadicSections.G.ComapPlaceValuation
open PadicSections.B PadicSections.G.LocalCurveModels

section PuAlg
variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]

theorem val_e_ne {e : F →ₐ[k] E} (W : HPlace k E) {t : F} (ht : t ≠ 0) : W.1.valuation (e t) ≠ 0 := by
  rw [Ne, Valuation.zero_iff]; exact (map_ne_zero e).2 ht

theorem unif_ne0 (V : HPlace k F) {t : F} (ht : IsUnif V t) : t ≠ 0 := by
  intro h; apply Voc_unif_ne_zero V ht; rw [h, map_zero]

theorem pu_zero_zero₂ (e : F →ₐ[k] E) : ZarhinThetaJacobians.IsDivisorPullback₂ e 0 0 := by
  intro W V t u _ _ _; simp

theorem pu_add_add₂ {e : F →ₐ[k] E} {D1 D2 : HDiv k F} {D1' D2' : HDiv k E} (h1 : ZarhinThetaJacobians.IsDivisorPullback₂ e D1 D1') (h2 : ZarhinThetaJacobians.IsDivisorPullback₂ e D2 D2') :
    ZarhinThetaJacobians.IsDivisorPullback₂ e (D1 + D2) (D1' + D2') := by
  intro W V t u hWV ht hu
  rw [Finsupp.add_apply, Finsupp.add_apply, zpow_add₀ (val_e_ne W (unif_ne0 V ht)), zpow_add₀ (Voc_unif_ne_zero W hu),
    h1 W V t u hWV ht hu, h2 W V t u hWV ht hu]

theorem pu_zsmul_zsmul₂ {e : F →ₐ[k] E} {D : HDiv k F} {D' : HDiv k E} (h : ZarhinThetaJacobians.IsDivisorPullback₂ e D D') (n : ℤ) :
    ZarhinThetaJacobians.IsDivisorPullback₂ e (n • D) (n • D') := by
  intro W V t u hWV ht hu
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm n, mul_comm n, zpow_mul, zpow_mul,
    h W V t u hWV ht hu]

theorem pu_finsupp_sum_of_single {e : F →ₐ[k] E} (P : HPlace k F → HDiv k E) (hP : ∀ V, ZarhinThetaJacobians.IsDivisorPullback₂ e (Finsupp.single V 1) (P V)) :
    ∀ D : HDiv k F, ZarhinThetaJacobians.IsDivisorPullback₂ e D (D.sum fun V n => n • P V) := by
  intro D
  induction D using Finsupp.induction_linear with
  | zero => simpa using pu_zero_zero₂ e
  | add D1 D2 h1 h2 =>
    rw [Finsupp.sum_add_index' (h := fun V (n : ℤ) => n • P V) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    exact pu_add_add₂ h1 h2
  | single V n =>
    rw [Finsupp.sum_single_index (h := fun V (n : ℤ) => n • P V) (zero_smul _ _)]
    have := pu_zsmul_zsmul₂ (hP V) n
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at this

end PuAlg

section PuExp
variable {K L : Type} [Field K] [Field L] [Algebra K L] {a : K}

theorem pu_mk_eq_sum_smul_vp {u : PtL a L} (h : LocalCurveModels.IsPointPushforward a u (pu a u)) (D : HDiv K L) :
    pu a u (QuotientAddGroup.mk D) = D.sum fun Q n => n • vp a u Q := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D1 D2 h1 h2 =>
    rw [QuotientAddGroup.mk_add, map_add, h1, h2,
      Finsupp.sum_add_index' (h := fun Q (n : ℤ) => n • vp a u Q) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  | single Q n =>
    rw [Finsupp.sum_single_index (h := fun Q (n : ℤ) => n • vp a u Q) (zero_smul _ _), ← Finsupp.smul_single_one,
      QuotientAddGroup.mk_zsmul, map_zsmul, h]

end PuExp

section Res
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem res_of_deg1 (W : HPlace k E) (hW : W.deg = 1) (f : E) (hf : f ∈ W.1) :
    ∃ c : k, W.1.valuation (f - algebraMap k E c) < 1 := by
  set R := W.ring
  set Mx := (W.max).comap R.subtype
  have h1 : (1 : E) ∈ R := W.1.one_mem
  have hne : (Submodule.Quotient.mk (⟨1, h1⟩ : R) : R ⧸ Mx) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    change ¬ W.1.valuation 1 < 1
    simp
  have hfr : Module.finrank k (R ⧸ Mx) = 1 := hW
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hfr (Submodule.Quotient.mk (⟨f, hf⟩ : R))
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hc
  have : W.1.valuation ((⟨f, hf⟩ - c • ⟨1, h1⟩ : R) : E) < 1 := hc
  simpa [Algebra.smul_def] using this

theorem comap_ne_top {L : Type} [Field L] [Algebra k L] (b : L →ₐ[k] E) (W : HPlace k E) (hW : W.deg = 1)
    (X : L) (hX : X ∉ Set.range (algebraMap k L)) : W.1.comap b.toRingHom ≠ ⊤ := by
  intro htop
  have hmem : ∀ z : L, b z ∈ W.1 := fun z => by
    have : z ∈ W.1.comap b.toRingHom := by rw [htop]; exact ValuationSubring.mem_top _
    exact this
  obtain ⟨c, hc⟩ := res_of_deg1 W hW (b X) (hmem X)
  have hXc : X - algebraMap k L c ≠ 0 := fun h => hX ⟨c, (sub_eq_zero.1 h).symm⟩
  have e1 : b (X - algebraMap k L c) = b X - algebraMap k E c := by simp
  have h2 := hmem (X - algebraMap k L c)⁻¹
  have h3 : W.1.valuation (b (X - algebraMap k L c)) * W.1.valuation (b (X - algebraMap k L c)⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hXc, map_one, map_one]
  rw [e1] at h3
  have h4 : W.1.valuation (b (X - algebraMap k L c)⁻¹) ≤ 1 := (W.1.valuation_le_one_iff _).2 h2
  have h5 : W.1.valuation (b X - algebraMap k E c) * W.1.valuation (b (X - algebraMap k L c)⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hc h4
  rw [h3] at h5; exact lt_irrefl _ h5

end Res

end PadicSections.G.ComapPlaceValuation
