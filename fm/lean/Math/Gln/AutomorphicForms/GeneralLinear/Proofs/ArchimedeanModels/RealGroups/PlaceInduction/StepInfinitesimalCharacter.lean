import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.LocalFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliOnVectors

open Complex Matrix RamanujanSelberg
open scoped Classical ComplexConjugate ContDiff

namespace GeneralLinearForms.Proofs₂.PlaceStepInfinitesimalCharacter
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground

theorem smoothAt_star {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (F : GL (Fin n) 𝕜 → ℂ) (h : SmoothAt (MonoidHom.id _) F) : SmoothAt (MonoidHom.id _) fun g => conj (F g) := by
  intro g
  obtain ⟨Φ, hΦ, he⟩ := h g
  refine ⟨fun x => conj (Φ x), ?_, fun y => congrArg conj (he y)⟩
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp_contDiffOn hΦ

theorem lie_conj_apply {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H) (Xm : Matrix (Fin n) (Fin n) 𝕜) (φ : H → ℂ) (g : H) :
    lie j Xm (fun g => conj (φ g)) g = conj (lie j Xm φ g) := by
  unfold lie
  exact deriv.star (f := fun t : ℝ => φ (g * j (Matrix.isUnit_exp ((t : 𝕜) • Xm)).unit)) (x := 0)

theorem main : GeneralLinearForms.ArchimedeanModels.St_top → SmoothVectorsStableUnderDerivatives → FunctionalCoefficientsSmooth → CapelliOperatorOnVectors → InfinitesimalCharacterOfCoefficients := by
  intro top topA rp2 cpv k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 τ i p p' hU hV hct hinf v hv
  have hR := top k 𝕜 μ ι A f M 𝒰 𝒱 hU hV i
  have tA := topA k 𝕜 μ ι A f M 𝒰 𝒱 hU hV
  have hfn : ∀ w ∈ 𝒱, ∀ q : Fin f.n × Fin f.n × Bool, ⇑(vectorDerivative (RepresentationAtInfinitePlace A i) q w) = lie (jA A i) (single q.1 q.2.1 (if q.2.2 then (RCLike.I : 𝕜) else 1)) w :=
    fun w hw q => ((tA w hw).2.2 i q).2.1
  have hdV : ∀ (ε : ℂ), ∀ w ∈ 𝒱, ∀ a b, dV (RepresentationAtInfinitePlace A i) ε a b w ∈ 𝒱 := fun ε w hw a b =>
    𝒱.smul_mem _ (𝒱.sub_mem (hR.fl w hw _) (𝒱.smul_mem _ (hR.fl w hw _)))
  have hd1 : ∀ w ∈ 𝒱, ∀ a b, ⇑(dV (RepresentationAtInfinitePlace A i) 1 a b w) = elementaryLieDerivative (jA A i) a b w := by
    intro w hw a b
    funext g
    have e1 := congrFun (hfn w hw (a, b, false)) g
    have e2 := congrFun (hfn w hw (a, b, true)) g
    simp only [if_true, Bool.false_eq_true, if_false] at e1 e2
    show ((dd 𝕜 : ℂ))⁻¹ • ((vectorDerivative (RepresentationAtInfinitePlace A i) (a, b, false) w) g - (1 * I) • (vectorDerivative (RepresentationAtInfinitePlace A i) (a, b, true) w) g) = _
    rw [e1, e2]
    unfold elementaryLieDerivative dd
    simp only [smul_eq_mul, one_mul]
    rw [div_eq_inv_mul]
  have hd2 : ∀ w ∈ 𝒱, ∀ a b, (fun g => conj ((dV (RepresentationAtInfinitePlace A i) (-1) a b w) g)) = elementaryLieDerivative (jA A i) a b fun g => conj (w g) := by
    intro w hw a b
    funext g
    have e1 := congrFun (hfn w hw (a, b, false)) g
    have e2 := congrFun (hfn w hw (a, b, true)) g
    simp only [if_true, Bool.false_eq_true, if_false] at e1 e2
    show conj (((dd 𝕜 : ℂ))⁻¹ • ((vectorDerivative (RepresentationAtInfinitePlace A i) (a, b, false) w) g - (-1 * I) • (vectorDerivative (RepresentationAtInfinitePlace A i) (a, b, true) w) g)) = _
    rw [e1, e2]
    unfold elementaryLieDerivative dd
    rw [lie_conj_apply, lie_conj_apply]
    simp only [smul_eq_mul, map_mul, map_sub, map_inv₀, map_natCast, map_neg, map_one, conj_I]
    rw [div_eq_inv_mul]; ring
  have hf1 : ∀ (σ : Equiv.Perm (Fin f.n)) (u : ℂ) (l : List (Fin f.n)), l.foldr (fun b w => dV (RepresentationAtInfinitePlace A i) 1 (σ b) b w + if σ b = b then (u + ((f.n : ℂ) - 1) / 2 - b.val) • w else 0) v ∈ 𝒱 ∧
      ⇑(l.foldr (fun b w => dV (RepresentationAtInfinitePlace A i) 1 (σ b) b w + if σ b = b then (u + ((f.n : ℂ) - 1) / 2 - b.val) • w else 0) v) =
        l.foldr (fun b F x => elementaryLieDerivative (jA A i) (σ b) b F x + if σ b = b then (u + ((f.n : ℂ) - 1) / 2 - b.val) * F x else 0) v := by
    intro σ u l
    induction l with
    | nil => exact ⟨hv, rfl⟩
    | cons b l ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [List.foldr_cons, List.foldr_cons]
      refine ⟨𝒱.add_mem (hdV 1 _ h1 _ _) (by split_ifs; exacts [𝒱.smul_mem _ h1, 𝒱.zero_mem]), ?_⟩
      funext x
      rw [← h2, ← hd1 _ h1]
      split_ifs <;> simp
  have hf2 : ∀ (σ : Equiv.Perm (Fin f.n)) (u : ℂ) (l : List (Fin f.n)), l.foldr (fun b w => dV (RepresentationAtInfinitePlace A i) (-1) (σ b) b w + if σ b = b then (conj u + ((f.n : ℂ) - 1) / 2 - b.val) • w else 0) v ∈ 𝒱 ∧
      (fun g => conj ((l.foldr (fun b w => dV (RepresentationAtInfinitePlace A i) (-1) (σ b) b w + if σ b = b then (conj u + ((f.n : ℂ) - 1) / 2 - b.val) • w else 0) v) g)) =
        l.foldr (fun b F x => elementaryLieDerivative (jA A i) (σ b) b F x + if σ b = b then (u + ((f.n : ℂ) - 1) / 2 - b.val) * F x else 0) fun g => conj (v g) := by
    intro σ u l
    induction l with
    | nil => exact ⟨hv, rfl⟩
    | cons b l ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [List.foldr_cons, List.foldr_cons]
      refine ⟨𝒱.add_mem (hdV (-1) _ h1 _ _) (by split_ifs; exacts [𝒱.smul_mem _ h1, 𝒱.zero_mem]), ?_⟩
      funext x
      rw [← h2, ← hd2 _ h1]
      have h22 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
      split_ifs <;> simp [h22]
  have hc1 : ∀ u, ⇑(capelliDetVector (RepresentationAtInfinitePlace A i) 1 u v) = capelli (jA A i) u v := by
    intro u; funext g
    unfold capelliDetVector capelli
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← (hf1 σ u _).2]
    simp
  have hc2 : ∀ u, (fun g => conj ((capelliDetVector (RepresentationAtInfinitePlace A i) (-1) (conj u) v) g)) = capelli (jA A i) u fun g => conj (v g) := by
    intro u; funext g
    unfold capelliDetVector capelli
    rw [BoundedContinuousFunction.coe_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← (hf2 σ u _).2]
    simp
  have hsm := ((rp2 𝕜 f.n (AdelicBoundedContinuous k f.n) (RepresentationAtInfinitePlace A i) 𝒱 (DerivativeWordsBound A) τ 0 hR hct).1 v hv).1
  obtain ⟨⟨c1, _, i1⟩, ⟨c2, _, i2⟩⟩ := hinf v hv
  refine ⟨⟨c1, hsm, fun u g => ?_⟩, ⟨c2, smoothAt_star _ hsm, fun u g => ?_⟩⟩
  · obtain ⟨_, _, hcp⟩ := cpv 𝕜 f.n (AdelicBoundedContinuous k f.n) (RepresentationAtInfinitePlace A i) 𝒱 (DerivativeWordsBound A) hR v hv u
    rw [(hcp τ 0 hct g).1, add_zero]
    have e : capelliDetVector (RepresentationAtInfinitePlace A i) 1 u v = (p.map (u + ·)).prod • v := by
      ext y
      rw [hc1 u, i1 u y]; rfl
    rw [e]
    unfold TwistedWhittakerCoefficient
    rw [map_smul, map_smul, smul_eq_mul, mul_assoc]
  · obtain ⟨_, _, hcp⟩ := cpv 𝕜 f.n (AdelicBoundedContinuous k f.n) (RepresentationAtInfinitePlace A i) 𝒱 (DerivativeWordsBound A) hR v hv u
    rw [(hcp τ 0 hct g).2, add_zero]
    have e : capelliDetVector (RepresentationAtInfinitePlace A i) (-1) (conj u) v = conj (((p'.map conj).map (u + ·)).prod) • v := by
      ext y
      have h1 := congrFun (hc2 u) y
      rw [i2 u y] at h1
      have h2 := congrArg conj h1
      simp only [conj_conj, map_mul] at h2
      rw [h2]; rfl
    rw [e]
    unfold TwistedWhittakerCoefficient
    rw [map_smul, map_smul, smul_eq_mul, mul_assoc, map_mul, conj_conj]

end GeneralLinearForms.Proofs₂.PlaceStepInfinitesimalCharacter
