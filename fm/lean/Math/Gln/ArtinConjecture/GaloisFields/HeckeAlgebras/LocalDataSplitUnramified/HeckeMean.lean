import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalDataSplitUnramified.SymmetricMonomials
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitUnramifiedTestFunctions
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.HeckeMeanIdentity ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.SliceCentralCharacter
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace (conjugateMaximalCompactTestFunction phiNu cocharacterDiagonal casselmanShalikaValue₂ FamHyp)

set_option maxHeartbeats 800000 in
theorem kMeanHk : MeanIdentityHeckeCombinations := by
  intro F k _ _ _ _ _ G Q hD hDy n sp hsp hμ hprob hinv t ht c ζ W₁ W₂ e hyp ω hω hbase ν J cc l hid
  obtain ⟨hψ, hright, hone, hcs, heig, hchar, hmeas⟩ := hyp
  refine ⟨locMono_le ζ ν, fun g₁ g₂ => ?_⟩
  let A : grp n sp → GL (Fin (2 * n + 1)) (Q.w.adicCompletion k) → ℂ := fun o y => W₁ o (g₁ * y * t⁻¹)
  let B : grp n sp → GL (Fin (2 * n + 1)) (Q.w.adicCompletion k) → ℂ := fun o y => W₂ o (g₂ * y * t⁻¹)
  have hA : ∀ o, IsRightIntegralInvariant₂ Q.w (A o) := fun o y κ hκ => by
    show W₁ o (g₁ * (y * κ) * t⁻¹) = W₁ o (g₁ * y * t⁻¹)
    have e1 : g₁ * (y * κ) * t⁻¹ = (g₁ * y * t⁻¹) * (t * κ * t⁻¹) := by group
    rw [e1]; exact (hright o _ κ hκ).1
  have hB : ∀ o, IsRightIntegralInvariant₂ Q.w (B o) := fun o y κ hκ => by
    show W₂ o (g₂ * (y * κ) * t⁻¹) = W₂ o (g₂ * y * t⁻¹)
    have e1 : g₂ * (y * κ) * t⁻¹ = (g₂ * y * t⁻¹) * (t * κ * t⁻¹) := by group
    rw [e1]; exact (hright o _ κ hκ).2
  have eA : ∀ o g y, hkLoc Q.w g (A o) y = sphericalHeckeEigenvalue₂ Q.w (e o) g * A o y := fun o g y => by
    have h1 := hkLoc_left (w := Q.w) g g₁ y (fun x => W₁ o (x * t⁻¹))
    have h2 : A o = fun z => (fun x => W₁ o (x * t⁻¹)) (g₁ * z) := rfl
    rw [h2, h1, (heig o g (g₁ * y)).1]
  have eB : ∀ o g y, hkLoc Q.w g (B o) y = sphericalHeckeEigenvalue₂ Q.w (fun i => (starRingEnd ℂ) (e o i)) g * B o y := fun o g y => by
    have h1 := hkLoc_left (w := Q.w) g g₂ y (fun x => W₂ o (x * t⁻¹))
    have h2 : B o = fun z => (fun x => W₂ o (x * t⁻¹)) (g₂ * z) := rfl
    rw [h2, h1, (heig o g (g₂ * y)).2]
  have hAB : ∀ o, IsRightIntegralInvariantPair (w := Q.w) (fun x => A o x.1 * B o x.2) := fun o y₁ y₂ κ hκ =>
    ⟨by simp only [hA o y₁ κ hκ], by simp only [hB o y₂ κ hκ]⟩
  have hAt : ∀ o, A o t = W₁ o g₁ := fun o => by simp only [A, mul_inv_cancel_right]
  have hBt : ∀ o, B o t = W₂ o g₂ := fun o => by simp only [B, mul_inv_cancel_right]
  have hsym : ∀ o, ∑ j, cc j * Fold (w := Q.w) (l j) (fun x => A o x.1 * B o x.2) (t, t) =
      locMono n sp ζ ν o * W₁ o g₁ * W₂ o g₂ := by
    intro o
    have hf : ∀ j, Fold (w := Q.w) (l j) (fun x => A o x.1 * B o x.2) (t, t) =
        ((l j).map fun p => sphericalHeckeEigenvalue₂ Q.w (if p.1 then (fun i => (starRingEnd ℂ) (e o i)) else e o) p.2).prod *
          (W₁ o g₁ * W₂ o g₂) := by
      intro j
      rw [fold_eig (hA o) (hB o) _ _ (eA o) (eB o), hAt, hBt]
      congr 2
      refine List.map_congr_left fun p _ => ?_
      split_ifs <;> rfl
    simp only [hf, ← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hne : ∀ b, e o b ≠ 0 := eig_ne ζ o (hchar o)
    rw [hid (e o) (fun i => (starRingEnd ℂ) (e o i)) hne (fun b => by simpa using hne b), sym_loc hsp ζ o (hchar o) ν]
  have hIo : ∀ x : GL (Fin (2 * n + 1)) (Q.w.adicCompletion k) × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k),
      Integrable (fun o => A o x.1 * B o x.2) hμ := fun x => (hbase _ _).1
  have hFo := fold_integral hμ hAB hIo
  let Fb : (QL.Tri (2 * n + 1) → Q.x.K) → GL (Fin (2 * n + 1)) (Q.w.adicCompletion k) × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k) → ℂ :=
    fun b x => (starRingEnd ℂ) (Q.splitUnipotentCharacter b) * HeckeTermFunction Q n t c ω (Q.uT b)⁻¹ (g₁ * x.1, g₂ * x.2)
  have hFbrk : ∀ b, IsRightIntegralInvariantPair (w := Q.w) (Fb b) := fun b y₁ y₂ κ hκ => by
    have h := fs_rk (Q := Q) (n := n) (t := t) (c := c) hω (Q.uT b)⁻¹ (g₁ * y₁) (g₂ * y₂) κ hκ
    constructor
    · show _ * HeckeTermFunction Q n t c ω (Q.uT b)⁻¹ (g₁ * (y₁ * κ), g₂ * y₂) = _ * HeckeTermFunction Q n t c ω (Q.uT b)⁻¹ (g₁ * y₁, g₂ * y₂)
      rw [← mul_assoc g₁, h.1]
    · show _ * HeckeTermFunction Q n t c ω (Q.uT b)⁻¹ (g₁ * y₁, g₂ * (y₂ * κ)) = _ * HeckeTermFunction Q n t c ω (Q.uT b)⁻¹ (g₁ * y₁, g₂ * y₂)
      rw [← mul_assoc g₂, h.2]
  have hFbI : ∀ x : GL (Fin (2 * n + 1)) (Q.w.adicCompletion k) × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k),
      Integrable (fun b => Fb b x) (Measure.pi fun _ => Q.splitQuotientMeasure) := fun x => by
    have := integrand_int (c := c) hω ht ((g₁ * x.1) * t⁻¹) ((g₂ * x.2) * t⁻¹)
    refine this.congr (Eventually.of_forall fun b => ?_)
    show _ = (starRingEnd ℂ) (Q.splitUnipotentCharacter b) * conjugateMaximalCompactTestFunction Q n t c ω (((g₁ * x.1) * t⁻¹).val⁻¹ * (Q.uT b)⁻¹ * ((g₂ * x.2) * t⁻¹).val)
    ring
  have hFb := fold_integral (Measure.pi fun _ => Q.splitQuotientMeasure) hFbrk hFbI
  have hFbx : ∀ x : GL (Fin (2 * n + 1)) (Q.w.adicCompletion k) × GL (Fin (2 * n + 1)) (Q.w.adicCompletion k),
      ∫ b, Fb b x ∂(Measure.pi fun _ => Q.splitQuotientMeasure) = ∫ o, A o x.1 * B o x.2 ∂hμ := fun x => by
    rw [← (hbase ((g₁ * x.1) * t⁻¹) ((g₂ * x.2) * t⁻¹)).2]
    unfold QS.SplitWhittakerOfTestFunction
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    show (starRingEnd ℂ) (Q.splitUnipotentCharacter b) * conjugateMaximalCompactTestFunction Q n t c ω (((g₁ * x.1) * t⁻¹).val⁻¹ * (Q.uT b)⁻¹ * ((g₂ * x.2) * t⁻¹).val) = _
    ring
  have hint : ∀ b, phiNu Q n t (conjugateMaximalCompactTestFunction Q n t c ω) J cc l ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) * (starRingEnd ℂ) (Q.splitUnipotentCharacter b) =
      ∑ j, cc j * Fold (w := Q.w) (l j) (Fb b) (t, t) := fun b => by
    rw [phiNu_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : HeckeTermFunction Q n t c ω ((g₁.val)⁻¹ * (Q.uT b)⁻¹ * g₂.val) = fun x => HeckeTermFunction Q n t c ω (Q.uT b)⁻¹ (g₁ * x.1, g₂ * x.2) :=
      funext (fs_left _ g₁ g₂)
    have e2 : Fb b = fun x => (starRingEnd ℂ) (Q.splitUnipotentCharacter b) * HeckeTermFunction Q n t c ω (Q.uT b)⁻¹ (g₁ * x.1, g₂ * x.2) := rfl
    have hr : IsRightIntegralInvariantPair (w := Q.w) (fun x => HeckeTermFunction Q n t c ω (Q.uT b)⁻¹ (g₁ * x.1, g₂ * x.2)) := fun y₁ y₂ κ hκ => by
      have h := fs_rk (Q := Q) (n := n) (t := t) (c := c) hω (Q.uT b)⁻¹ (g₁ * y₁) (g₂ * y₂) κ hκ
      exact ⟨by simp only [← mul_assoc, h.1], by simp only [← mul_assoc, h.2]⟩
    rw [e1, e2, fold_smul hr]
    ring
  have hmain : Q.SplitWhittakerOfTestFunction (phiNu Q n t (conjugateMaximalCompactTestFunction Q n t c ω) J cc l) g₁ g₂ =
      ∑ j, cc j * ∫ o, Fold (w := Q.w) (l j) (fun x => A o x.1 * B o x.2) (t, t) ∂hμ := by
    unfold QS.SplitWhittakerOfTestFunction
    simp only [hint]
    rw [integral_finset_sum _ fun j _ => ((hFb (l j) (t, t)).1.const_mul (cc j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (hFb (l j) (t, t)).2]
    congr 1
    rw [(hFo (l j) (t, t)).2]
    congr 1
    funext x
    exact hFbx x
  have hIsum : Integrable (fun o => ∑ j, cc j * Fold (w := Q.w) (l j) (fun x => A o x.1 * B o x.2) (t, t)) hμ :=
    integrable_finset_sum _ fun j _ => (hFo (l j) (t, t)).1.const_mul (cc j)
  refine ⟨hIsum.congr (Eventually.of_forall hsym), ?_⟩
  rw [hmain]
  rw [← integral_congr_ae (Eventually.of_forall hsym), integral_finset_sum _ fun j _ => (hFo (l j) (t, t)).1.const_mul (cc j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]

theorem kMeanT (h0 : KMean0T) : KMeanT := by
  intro hB hW F k _ _ _ _ _ G Q hD hDy n sp hsp hμ hprob hinv t₁ ht hψ
  obtain ⟨c, hc0, hc1, hm⟩ := h0 hB hW F k G Q hD hDy n sp hsp hμ hprob hinv t₁ ht hψ
  refine ⟨c, hc0, hc1, fun ζ W₁ W₂ e hyp ω hω hωϖ ν J cc l hid => ?_⟩
  exact kMeanHk F k G Q hD hDy n sp hsp hμ hprob hinv t₁ ht c ζ W₁ W₂ e hyp ω hω (hm ζ W₁ W₂ e hyp ω hω hωϖ) ν J cc l hid
end ArtinGaloisProofs.SplitUnramifiedTestFunctions
