import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.LocalFunctionalEquation

open Complex MeasureTheory
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Proofs₂.ProductOperator
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SatakeSystemBackground RamanujanSelberg

theorem main : BumpIsDifferentiableKernel → AdjointOfDifferentiableKernel → KernelOperatorPreservesInvariantSpace → BumpOperatorLinear → BumpOperatorsCommute → BumpProductSymmetricOperator := by
  intro kjc cks cjU adN adC k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 hμ hU β hβ
  let F : ι → GL (Fin f.n) 𝕜 → ℂ := fun i x => (β i x.val : ℂ)
  have hKM : ∀ i, IsRapidlyIntegrableKernel μ (F i) := fun i => by
    obtain ⟨ρ, hρ⟩ := kjc 𝕜 f.n (β i) (hβ i)
    exact (cks 𝕜 μ f.n 0 ρ _ hμ (hρ ρ le_rfl 0)).2
  have hst : ∀ i, (fun x : GL (Fin f.n) 𝕜 => conj (F i x⁻¹)) = F i := fun i => by
    funext x
    show conj ((β i x⁻¹.val : ℝ) : ℂ) = ((β i x.val : ℝ) : ℂ)
    rw [conj_ofReal, (hβ i).2.2.2.2 x]
  have hcj := fun i => cjU k 𝕜 μ ι A f M 𝒰 hμ hU i (F i) (hKM i)
  have hlin := fun i => adN k 𝕜 μ ι A f.n i (β i) hμ (hβ i)
  have hzero : ∀ i, cJ μ A i (F i) ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = 0 := fun i => by
    have := hlin i (-1) 0 0
    simp only [smul_zero, add_zero] at this
    have h2 : cJ μ A i (F i) ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = -cJ μ A i (F i) ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) + cJ μ A i (F i) ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) := by
      simpa using this
    simpa using h2
  choose a0 ha1 ha2 using fun (i : ι) (b : 𝒰) => (hcj i b.1 b.2).1
  let Ai : ι → 𝒰 →ₗ[ℂ] 𝒰 := fun i =>
    { toFun := fun b => ⟨a0 i b, ha1 i b⟩
      map_add' := fun a b => by
        apply Subtype.ext; apply DFunLike.coe_injective
        show (a0 i (a + b) : G k f.n → ℂ) = ((a0 i a + a0 i b : AdelicBoundedContinuous k f.n) : G k f.n → ℂ)
        have := hlin i 1 a.1 b.1
        rw [one_smul, one_smul] at this
        rw [ha2, BoundedContinuousFunction.coe_add, ha2, ha2]
        exact this
      map_smul' := fun c b => by
        apply Subtype.ext; apply DFunLike.coe_injective
        show (a0 i (c • b) : G k f.n → ℂ) = ((c • a0 i b : AdelicBoundedContinuous k f.n) : G k f.n → ℂ)
        have := hlin i c b.1 0
        rw [add_zero, hzero, add_zero] at this
        rw [ha2]
        have e : ((c • a0 i b : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = c • (a0 i b : G k f.n → ℂ) := rfl
        rw [e, ha2]
        exact this }
  have hAi : ∀ i (b : 𝒰), ((Ai i b).1 : G k f.n → ℂ) = cJ μ A i (F i) b.1 := fun i b => ha2 i b
  have hsym : ∀ i (a b : 𝒰), ip ((Ai i a).1 : G k f.n → ℂ) b.1 = ip (a.1 : G k f.n → ℂ) (Ai i b).1 := by
    intro i a b
    rcases (hU.2 b.1 b.2).1 with h0 | hc
    · have hb : b = 0 := Subtype.ext h0
      rw [hb, map_zero]
      simp [ip]
    · rw [hAi, hAi, (hcj i a.1 a.2).2 _ hc, hst]
  have hcomm : ∀ i j, i ≠ j → ∀ b : 𝒰, Ai i (Ai j b) = Ai j (Ai i b) := by
    intro i j hij b
    apply Subtype.ext; apply DFunLike.coe_injective
    rw [hAi, hAi, hAi, hAi]
    exact adC k 𝕜 μ ι A f.n M 0 i j (β i) (β j) hμ hij (hβ i) (hβ j) b.1
  let Tl : List ι → 𝒰 →ₗ[ℂ] 𝒰 := fun l => l.foldr (fun i T => (Ai i).comp T) LinearMap.id
  have hTl : ∀ (l : List ι) (b : 𝒰), ((Tl l b).1 : G k f.n → ℂ) = l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) b.1 := by
    intro l
    induction l with
    | nil => intro b; rfl
    | cons i l ih =>
      intro b
      show ((Ai i (Tl l b)).1 : G k f.n → ℂ) = cJ μ A i (F i) (l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) b.1)
      rw [hAi, ih]
  have hTc : ∀ (l : List ι) (j : ι), j ∉ l → ∀ b : 𝒰, Tl l (Ai j b) = Ai j (Tl l b) := by
    intro l
    induction l with
    | nil => intro j _ b; rfl
    | cons i l ih =>
      intro j hj b
      have hji : j ≠ i := fun h => hj (h ▸ List.mem_cons_self)
      have hjl : j ∉ l := fun h => hj (List.mem_cons_of_mem _ h)
      show Ai i (Tl l (Ai j b)) = Ai j (Ai i (Tl l b))
      rw [ih j hjl b, hcomm i j (Ne.symm hji)]
  have hTs : ∀ l : List ι, l.Nodup → ∀ a b : 𝒰, ip ((Tl l a).1 : G k f.n → ℂ) b.1 = ip (a.1 : G k f.n → ℂ) (Tl l b).1 := by
    intro l
    induction l with
    | nil => intro _ a b; rfl
    | cons i l ih =>
      intro hl a b
      have hi : i ∉ l := (List.nodup_cons.1 hl).1
      show ip ((Ai i (Tl l a)).1 : G k f.n → ℂ) b.1 = ip (a.1 : G k f.n → ℂ) (Ai i (Tl l b)).1
      rw [hsym, ih (List.nodup_cons.1 hl).2, hTc l i hi]
  exact ⟨Tl Finset.univ.toList, fun b => hTl _ b, hTs _ (Finset.nodup_toList _)⟩

end GeneralLinearForms.Proofs₂.ProductOperator
