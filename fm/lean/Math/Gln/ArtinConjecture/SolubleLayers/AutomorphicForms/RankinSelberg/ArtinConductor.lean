import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.ArchimedeanRestriction
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.UnramifiedAdditiveCharacter
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.RamificationSlopes
noncomputable section
namespace ArtinSoluble.X.A12
open LocalCorrespondence LocalCorrespondence.LF Matrix Module
open ArtinGalois.AutomorphicAnalyticInputs (weilDeligneArtinConductor)

theorem artinConductor_identification : ArtinGalois.BaseChangeLemmaOfInputs.CAw := fun C llc a ε r L x n V => by
  have q : (1 : ℝ) < x.q := Nat.one_lt_cast.2 (Slope.one_lt_q x)
  have key : ∀ (D : Ms x) Φ, deg Φ = -1 → (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) →
      ∃ c ≠ 0, ∀ s, V.eps ε Φ D.ψ s = c * (x.q : ℂ) ^ (-(WeilDeligneDictionary.cond V * s)) := fun D Φ d h => by
    obtain ⟨f, c, hf, c0, e⟩ := (C.2.2 a ε r L).1 x D n V Φ 0 d ⟨(h 0).2 le_rfl, fun m => (h m).1⟩
    exact ⟨c, c0, by simpa only [Slope.cond_eq hf, Int.cast_zero, mul_zero, add_zero] using e⟩
  obtain ⟨D, hD⟩ := ArtinGaloisProofs.UnramifiedAdditiveCharacter₂.exists_unr (by unfold LLC at llc; tauto) x
  replace hD : ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0 := fun m =>
    let ⟨b, l, ne⟩ := hD.2
    ⟨fun h => le_of_not_gt fun k => ne (h b (l.trans ((zpow_one _).ge.trans (zpow_le_zpow_right₀ q.le k)))),
      fun k y l => hD.1 y (l.trans (zpow_le_one_of_nonpos₀ q.le k))⟩
  obtain ⟨Φ, d⟩ : ∃ Φ : x.W, deg Φ = -1 := (llc.2.1.1 x).2.2
  obtain ⟨f, -, hf, -⟩ := (C.2.2 a ε r L).1 x D n V Φ 0 d ⟨(hD 0).2 le_rfl, fun m => (hD m).1⟩
  suffices e : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V = WeilDeligneDictionary.cond V by rw [e, Slope.cond_eq hf]; exact ⟨hf, rfl⟩
  obtain ⟨c, -, e⟩ := key D Φ d hD
  refine IsLeast.csInf_eq ⟨⟨D, Φ, c, d, hD, e⟩, fun k ⟨D, Φ, b, d, hD, e'⟩ => ?_⟩
  obtain ⟨c, c0, e⟩ := key D Φ d hD
  obtain rfl : c = b := by simpa using (e 0).symm.trans (e' 0)
  have : (x.q : ℂ) ^ WeilDeligneDictionary.cond V = x.q ^ k := by simpa [c0] using (e (-1)).symm.trans (e' (-1))
  exact (Nat.pow_right_injective (Slope.one_lt_q x) (by exact_mod_cast this)).le

theorem conductorRestrictionOfLanglands_holds : ArtinGalois.BaseChangeLemmaOfInputs.ConductorRestrictionOfLanglands := fun _ _ h a ε r L x y e d n V U res =>
  Slope.cond_res e (by omega) (fun w _ => by
    obtain ⟨M, M', -, -, dg, -, H⟩ := LocalCorrespondence.exAll' x y e
    exact ⟨M'.θ.symm ⟨_, Subgroup.relIndex_eq_one.1 (dg.symm.trans d) (M.θ w).2⟩, (H _ _).2 (by simp)⟩) res (h a ε r L _ _ V).1 (h a ε r L _ _ U).1

theorem ArtinConductor₂.codim {n m} {t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin (n * m) → ℂ} (sp : Submodule.span ℂ {c | ∃ a b, c = t a b} = ⊤)
    (A : Submodule ℂ _) (B : Submodule ℂ _) (C : Submodule ℂ _) (h : ∀ a ∈ A, ∀ b ∈ B, t a b ∈ C)
    (k : (∀ a, a ∈ A) → ∀ c ∈ C, ∀ y, (∀ (P : Mat (n * m)) (Q : Mat m) (z : ℂ), (∀ a b, P *ᵥ t a b = t a (Q *ᵥ b)) → P *ᵥ c = z • c → Q *ᵥ y = z • y) → y ∈ B) :
    Slope.cd C ≤ m * Slope.cd A + n * Slope.cd B ∧ n * Slope.cd B ≤ Slope.cd C + n * (m * Slope.cd A) := by
  have sj : Function.Surjective (TensorProduct.lift t) := LinearMap.range_eq_top.1
    (eq_top_mono (Submodule.span_le.2 (by rintro _ ⟨a, b, rfl⟩; exact ⟨a ⊗ₜ b, rfl⟩)) sp)
  obtain ⟨T, hT⟩ : ∃ T : TensorProduct ℂ _ _ ≃ₗ[ℂ] _, ∀ a b, t a b = T (a ⊗ₜ b) :=
    ⟨.ofBijective _ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 sj, sj⟩, fun _ _ => rfl⟩
  have lo : (finrank ℂ A * finrank ℂ B : ℚ) ≤ finrank ℂ C := by
    norm_cast
    rw [← finrank_tensorProduct, ← LinearMap.finrank_range_of_inj (f := T.toLinearMap ∘ₗ TensorProduct.map A.subtype B.subtype)
      (T.injective.comp (TensorProduct.map_injective_of_flat_flat _ _ A.injective_subtype B.injective_subtype))]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul a b => simpa [hT] using h a a.2 b b.2
    | add _ _ a b => rw [map_add]; exact add_mem a b
  have := mul_nonneg (Slope.codim_nonneg₂ A) (Slope.codim_nonneg₂ B)
  have c0 := Slope.codim_nonneg₂ C
  simp only [Slope.cd, Nat.cast_mul] at *
  refine ⟨by linarith, ?_⟩
  by_cases top : A = ⊤
  · obtain ⟨F, hF⟩ : ∃ F : _ ≃ₗ[ℂ] (Fin n → Fin m → ℂ), ∀ a b i, F (t a b) i = a i • b :=
      ⟨T.symm ≪≫ₗ TensorProduct.comm .. ≪≫ₗ TensorProduct.piScalarRight ℂ ℂ _ _, by simp [hT]⟩
    have mem : ∀ (i) (c : C), F c i ∈ B := fun i c => k (by simp [top]) c c.2 _ fun P Q z h e => by
      have := LinearMap.ext_on sp (f := Q.mulVecLin ∘ₗ .proj i ∘ₗ F.toLinearMap) (g := .proj i ∘ₗ F.toLinearMap ∘ₗ P.mulVecLin)
        (by rintro _ ⟨a, b, rfl⟩; simp [h, hF])
      simpa [e] using LinearMap.congr_fun this c
    have := LinearMap.finrank_le_finrank_of_injective (f := LinearMap.pi fun i => (.proj i ∘ₗ F.toLinearMap ∘ₗ C.subtype).codRestrict B (mem i))
      fun a b e => Subtype.ext (F.injective (funext fun i => congrArg Subtype.val (congrFun e i)))
    have : (finrank ℂ C : ℚ) ≤ n * finrank ℂ B := by norm_cast; simpa [finrank_pi_fintype] using this
    rw [top, finrank_top, finrank_fin_fun]; linarith
  · have : (finrank ℂ A + 1 : ℚ) ≤ n := by norm_cast; simpa using Submodule.finrank_lt top
    linarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℚ) ≤ n * m), (by positivity : (0 : ℚ) ≤ n * finrank ℂ B)]

open Slope in
theorem conductorTensorOfArtin_holds : ArtinGalois.BaseChangeLemmaOfInputs.ConductorTensorOfArtin := fun h a ε r hL x n m V V' U ⟨_, t, sp, ht⟩ => by
  have c := fun {n} (V : WD x n) => (h a ε r hL x n V).1
  suffices k : weilDeligneArtinConductor ε U ≤ m * weilDeligneArtinConductor ε V + n * weilDeligneArtinConductor ε V' ∧ n * weilDeligneArtinConductor ε V' ≤ weilDeligneArtinConductor ε U + n * (m * weilDeligneArtinConductor ε V) by
    refine and_assoc.1 ⟨k, fun u => ?_⟩
    rw [← cond_eq (c V), cond_eq ((WeilDeligneDictionary.condZero' x n V).2 u)] at k; simpa [le_antisymm_iff] using k
  obtain ⟨L, t1, t2, t3⟩ := ((through V).and ((through V').and (through U))).exists
  obtain ⟨b, e1, e2, e3⟩ := ((formula (c V) t1).and ((formula (c V') t2).and (formula (c U) t3))).exists
  have k0 := ArtinConductor₂.codim sp V.inertiaInvariantsKerMonodromy V'.inertiaInvariantsKerMonodromy U.inertiaInvariantsKerMonodromy (by simp +contextual [Slope.mem_inertiaInvariants_ker_monodromy, ht]) fun top c hc y k => by
    simp only [Slope.mem_inertiaInvariants_ker_monodromy] at top hc ⊢
    exact ⟨fun w d => by simpa using k (U.ρ w) (V'.ρ w) 1 (by simp [ht, (top _).1 w d]) (by simp [hc.1 w d]),
      by simpa using k U.N V'.N 0 (by simp [ht, (top _).2]) (by simp [hc.2])⟩
  have ki := fun i => ArtinConductor₂.codim sp (WeilDeligneDictionary.ramFix V L i) (WeilDeligneDictionary.ramFix V' L i) (WeilDeligneDictionary.ramFix U L i) (by simp +contextual [mem_ramFix, ht]) fun top c hc y k => by
    simp only [mem_ramFix] at top hc ⊢
    exact fun w d => by simpa using k (U.ρ w) (V'.ρ w) 1 (by simp [ht, top _ w d]) (by simp [hc w d])
  qify; rw [e1, e2, e3]; clear e1 e2 e3
  induction b with
  | zero => simpa using k0
  | succ b ih =>
    simp only [Finset.sum_range_succ]
    have := (ki (b + 1)).imp (mul_le_mul_of_nonneg_left · (wt_pos L.1 (b + 1)).le) (mul_le_mul_of_nonneg_left · (wt_pos L.1 (b + 1)).le)
    constructor <;> linarith [this.1, this.2, ih.1, ih.2]

end ArtinSoluble.X.A12
