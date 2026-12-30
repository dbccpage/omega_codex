import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionRationality.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionRationality.NormalisingRoot
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionRationality.GaloisEquivariantRatios

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem tf_of_parts (hdg : AlgebraicElementsBoundedDegree) (hvb : ValuationBoundedQuotients) (hS3 : S3) (hPs : ThetaFunctionFourthStatement) (hS0d : S0d)
    (hS0b : S0b) (hDv : Dv) (hC0 : C0) (hQz : QuadraticProductRelation) (hNm : ZarhinThetaJacobians.NormalisedThetaValuesBounded) (hSv : ZarhinThetaJacobians.Sv) (hQq : ZarhinThetaJacobians.Qq) : JacobianGaloisAuxiliaryB := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hK F₁ hF₁
  obtain ⟨m, hm, hpm⟩ : ∃ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m := by
    by_cases h2 : p ∣ 2
    · refine ⟨3, by simp, fun h3 => ?_⟩
      exact hp.one_lt.ne' (Nat.dvd_one.mp (by simpa using Nat.dvd_sub h3 h2))
    · exact ⟨2, by simp, h2⟩
  have hm2 : 2 ≤ m := by simp at hm; omega
  obtain ⟨hk0, -, -, hsepC0⟩ := hC0 p K k Ω hp hU
  have hsep := thetaSectionsSeparateJacobian_holds hS3 hPs hS0d hDv hC0
  have hst := thetaRatiosStableUpToConstant_of_separate hsep hS0b hC0 hQz
  obtain ⟨hfin, c, hcov⟩ := exists_isTorsionCoveringFamily hDv hC0 hp hU hT m hpm
  letI : Fintype (T.TorsionQuotient m) := @Fintype.ofFinite _ hfin
  obtain ⟨hsec, hnz, hsp⟩ := hsep p K k Ω hp hU h T hT m hm hpm (T.TorsionQuotient m) c hcov
  obtain ⟨F₂, -, hF₂fg, hF₂⟩ := normalizedThetaTranslate_ratio_galois_equivariant hsep hst hS0b hC0 hp hU hT m hm hpm c hcov
  have hqc : ∀ i, ∃ q ∈ k0 K k Ω, q ≠ 0 ∧ ZarhinThetaJacobians.IsNormalisingRoot p T (c i) q := fun i =>
    exists_normalisingRoot_mem_k0 hC0 hp hU hT (hcov.1 i).2 hpm (hcov.1 i).1
  choose qc hqck hqc0 hqcQ using hqc
  set F : IntermediateField K Ω :=
    (F₁ ⊔ F₂) ⊔ IntermediateField.adjoin K ((Finset.univ.image qc : Finset Ω) : Set Ω) with hFdef
  have hFfg : F.FG := IntermediateField.fg_sup (IntermediateField.fg_sup hF₁ hF₂fg)
    (IntermediateField.fg_adjoin_finset _)
  obtain ⟨δ, hδ⟩ := hdg K Ω F hFfg
  obtain ⟨S, hSk, hS⟩ := hNm p K k Ω hp hU h T hT
  have hBfin := hvb p K k Ω hp hU hK δ S hSk
  set B := {t : Ω | t ∈ k0 K k Ω ∧ (minpoly K t).natDegree ≤ δ ∧ ∃ y₀ ∈ k0 K k Ω, ∃ y₁ ∈ k0 K k Ω,
      y₀ ≠ 0 ∧ t * y₀ = y₁ ∧ ∀ w : ValuationSubring Ω, (∃ γ ∈ S, w.valuation y₀ ≤ w.valuation γ) ∧
        ∃ γ ∈ S, w.valuation y₁ ≤ w.valuation γ} with hBdef
  set Bf : Set Ω := ⋃ i, ⋃ j, (fun t => qc i / qc j * t) '' B with hBf
  have hBf' : Bf.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j => hBfin.image _
  set 𝒳 := {x : ZarhinThetaJacobians.ThetaQuotientGroup T | (∃ m : ℕ, ¬ p ∣ m ∧ m • x = 0) ∧
    ∀ σ : Ω ≃ₐ[K] Ω, Fix F₁ σ → act T σ x = x} with h𝒳
  have hrep : ∀ x ∈ 𝒳, ∃ X, ZarhinThetaJacobians.cl T X = x ∧ T.IsFixedOverSubfield (k0 K k Ω) X ∧ ∃ n, ¬ p ∣ n ∧ n • X ∈ T.Λ := by
    rintro x ⟨⟨n, hpn, hnx⟩, -⟩
    obtain ⟨X₁, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hnX₁ : n • X₁ ∈ T.Λ := (QuotientAddGroup.eq_zero_iff _).1 (by simpa using hnx)
    have hfl := (hDv p K k Ω hp hU h T hT n hpn).2.2 X₁ hnX₁
    obtain ⟨y, hy, hfx⟩ := hT.o6b (k0 K k Ω) hk0 X₁ hfl
    refine ⟨X₁ + y, ?_, hfx, n, hpn, ?_⟩
    · show ZarhinThetaJacobians.cl T (X₁ + y) = ZarhinThetaJacobians.cl T X₁
      rw [QuotientAddGroup.eq]; simpa using T.Λ.neg_mem hy
    · rw [smul_add]; exact T.Λ.add_mem hnX₁ (T.Λ.nsmul_mem hy n)
  choose! Xf hXcl hXF hXn using hrep
  choose jf hjf using hnz
  let Φ : ZarhinThetaJacobians.ThetaQuotientGroup T → T.TorsionQuotient m × (T.TorsionQuotient m → Ω) := fun x =>
    (jf (Xf x), fun i => NormalizedThetaTranslate T m (c i) (Xf x) / NormalizedThetaTranslate T m (c (jf (Xf x))) (Xf x))
  refine Set.Finite.of_finite_image (f := Φ) ?_ ?_
  · refine (Set.finite_univ.prod (Set.Finite.pi (t := fun _ => Bf) fun _ => hBf')).subset ?_
    rintro z ⟨x, hx, rfl⟩
    refine ⟨trivial, fun i _ => ?_⟩
    set X := Xf x with hXdef
    set j := jf X with hjdef
    have hXFx := hXF x hx
    obtain ⟨n, hpn, hnX⟩ := hXn x hx
    obtain ⟨q, hqk, hq0, hqQ⟩ := exists_normalisingRoot_mem_k0 hC0 hp hU hT hXFx hpn hnX
    have hQi := (hQq p K k Ω hp hU h T hT).2 m X (c i) q (qc i) hqQ (hqcQ i) (hcov.1 i).1
    have hQj := (hQq p K k Ω hp hU h T hT).2 m X (c j) q (qc j) hqQ (hqcQ j) (hcov.1 j).1
    have hχmem : ∀ l, T.χx (m • c l) X ∈ k0 K k Ω := by
      intro l
      unfold ThetaVarietyData.χx
      rw [dif_pos (show m • c l ∈ T.Λ from (hcov.1 l).1)]
      exact (latticePairing_and_cocycle_mem_constants hC0 hp hU hT (hcov.1 l).1 (fx_nsmul_of_fx₂ (hcov.1 l).2 m)
        hXFx).1
    have hMapsIntoDomain : ∀ l, T.ϑ (m • X + c l) / (q ^ (m ^ 2) * qc l * T.χx (m • c l) X) ∈ k0 K k Ω := by
      intro l
      refine div_mem (hT.o6a _ hk0 _ (fx_add_of_fx₂ (fx_nsmul_of_fx₂ hXFx m) (hcov.1 l).2)).1
        (mul_mem (mul_mem (pow_mem hqk _) (hqck l)) (hχmem l))
    have hY : ∀ l, T.ϑ (m • X + c l) / (q ^ (m ^ 2) * qc l * T.χx (m • c l) X) =
        NormalizedThetaTranslate T m (c l) X / (q ^ (m ^ 2) * qc l) := by
      intro l
      unfold NormalizedThetaTranslate
      rw [div_div, mul_comm (T.χx (m • c l) X)]
    have hψj := hjf X
    have hϑj : T.ϑ (m • X + c j) ≠ 0 := by
      intro h0; apply hψj; unfold NormalizedThetaTranslate; rw [h0, zero_div]
    have hqm : q ^ (m ^ 2) ≠ 0 := pow_ne_zero _ hq0
    set t := (T.ϑ (m • X + c i) / (q ^ (m ^ 2) * qc i * T.χx (m • c i) X)) /
      (T.ϑ (m • X + c j) / (q ^ (m ^ 2) * qc j * T.χx (m • c j) X)) with htdef
    have htr : t = NormalizedThetaTranslate T m (c i) X / NormalizedThetaTranslate T m (c j) X * (qc j / qc i) := by
      rw [htdef, hY, hY]
      have := hqc0 i; have := hqc0 j
      field_simp
    have hYj0 : T.ϑ (m • X + c j) / (q ^ (m ^ 2) * qc j * T.χx (m • c j) X) ≠ 0 :=
      div_ne_zero hϑj (mul_ne_zero (mul_ne_zero hqm (hqc0 j)) (chix_ne_zero T _ _))
    have hsepK : IsSeparable K t := hSv p K k Ω hp hU h T hT _ _ _ _ hQi hQj hϑj
    have hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ a ∈ F, σ a = a) → σ t = t := by
      intro σ hσ
      have hσ1 : Fix F₁ σ := fun a ha => hσ a ((le_sup_left.trans le_sup_left : F₁ ≤ F) ha)
      have hσ2 : Fix F₂ σ := fun a ha => hσ a ((le_sup_right.trans le_sup_left : F₂ ≤ F) ha)
      have hσq : ∀ l, σ (qc l) = qc l := fun l => hσ _ ((le_sup_right :
        IntermediateField.adjoin K ((Finset.univ.image qc : Finset Ω) : Set Ω) ≤ F)
        (IntermediateField.subset_adjoin K _ (by simp)))
      have hact := hx.2 σ hσ1
      rw [← hXcl x hx, act_class₂ hT] at hact
      have hσX : σ • X - X ∈ T.Λ := by
        have := T.Λ.neg_mem (QuotientAddGroup.eq.1 hact)
        simpa [neg_add_eq_sub] using this
      obtain ⟨-, hr⟩ := hF₂ σ hσ2 X j hψj
      have hr' := hr i
      rw [show σ • X = X + (σ • X - X) by abel,
        normalizedThetaTranslate_ratio_lattice_invariant hS0b hC0 hp hU hT m hm2 (hsec i) (hsec j) X hψj _ hσX] at hr'
      rw [htr, map_mul, map_div₀ σ (qc j) (qc i), hσq, hσq, ← hr']
    have htF : t ∈ F := hsepC0 F t hfix (hsepK.tower_top F)
    have halg : IsAlgebraic K t := hsepK.isIntegral.isAlgebraic
    have htB : t ∈ B := by
      refine ⟨div_mem (hMapsIntoDomain i) (hMapsIntoDomain j), hδ t htF halg, _, hMapsIntoDomain j, _, hMapsIntoDomain i, hYj0,
        div_mul_cancel₀ _ hYj0, fun w => ⟨hS w _ _ hQj, hS w _ _ hQi⟩⟩
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, t, htB, ?_⟩⟩
    show qc i / qc j * t = NormalizedThetaTranslate T m (c i) X / NormalizedThetaTranslate T m (c j) X
    rw [htr]
    have := hqc0 i; have := hqc0 j
    field_simp
  · intro x hx x' hx' hΦ
    have hj : jf (Xf x) = jf (Xf x') := congrArg Prod.fst hΦ
    have hr : ∀ i, NormalizedThetaTranslate T m (c i) (Xf x) / NormalizedThetaTranslate T m (c (jf (Xf x))) (Xf x) =
        NormalizedThetaTranslate T m (c i) (Xf x') / NormalizedThetaTranslate T m (c (jf (Xf x'))) (Xf x') :=
      fun i => congrFun (congrArg Prod.snd hΦ) i
    have h1 := hjf (Xf x)
    have h2 := hjf (Xf x')
    rw [← hj] at h2
    have hdiff := hsp (Xf x) (Xf x')
      (NormalizedThetaTranslate T m (c (jf (Xf x))) (Xf x') / NormalizedThetaTranslate T m (c (jf (Xf x))) (Xf x))
      (fun i => by
        have e := hr i
        rw [← hj] at e
        rw [div_eq_div_iff h1 h2] at e
        field_simp
        linear_combination e.symm)
    rw [← hXcl x hx, ← hXcl x' hx']
    symm
    rw [QuotientAddGroup.eq]
    simpa [neg_add_eq_sub] using T.Λ.neg_mem hdiff

end PadicSections.G.Mv
