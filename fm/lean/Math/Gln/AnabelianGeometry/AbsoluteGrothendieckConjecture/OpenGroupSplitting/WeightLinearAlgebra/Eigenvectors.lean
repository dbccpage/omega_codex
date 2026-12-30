import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightLinearAlgebra.StableSubspaceBasis

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorOnFunctions Module Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {K I : Type} [Field K] [Fintype I]

theorem dotProduct_sum_smul_eq_sum_mul {Q : Type} [Fintype Q] (l : I → K) (c : Q → K) (v : Q → I → K) :
    l ⬝ᵥ (∑ q, c q • v q) = ∑ q, c q * (l ⬝ᵥ v q) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem eq_of_pairings_eq_of_span_eq_top {J : Type} (lam : J → I → K) (hsp : Submodule.span K (Set.range lam) = ⊤)
    {v v' : I → K} (h : ∀ j, lam j ⬝ᵥ v = lam j ⬝ᵥ v') : v = v' := by
  classical
  let D : (I → K) →ₗ[K] K :=
    { toFun := fun l => l ⬝ᵥ (v - v'), map_add' := fun x y => add_dotProduct x y _,
      map_smul' := fun c x => by simp [smul_dotProduct, mul_sub] }
  have hD : ⊤ ≤ LinearMap.ker D := by
    rw [← hsp, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp [D, LinearMap.mem_ker, dotProduct_sub, h j]
  funext i
  have h0 := hD (Submodule.mem_top (x := Pi.single i 1))
  simpa [D, LinearMap.mem_ker, sub_eq_zero] using h0
end

theorem weightVectorsOfFunctionals_holds : WeightVectorsOfFunctionals p := by
  intro X I _ a H K ν hν hW hst
  classical
  let Φ : (I → ℂ_[p]) →ₗ[ℂ_[p]] (X → ℂ_[p]) :=
    { toFun := fun l y => l ⬝ᵥ ν y, map_add' := fun x y => funext fun z => add_dotProduct x y _,
      map_smul' := fun c x => funext fun z => by simp [smul_dotProduct] }
  have hΦi : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro l hl
    apply eq_of_pairings_eq_of_span_eq_top ν hν
    intro y
    rw [dotProduct_comm, dotProduct_zero]
    exact congrFun hl y
  have hWS : LinearMap.range Φ ≤ WeightFunctionSpan p a H K := by
    rintro _ ⟨l, rfl⟩
    exact hW l
  have hstE : ∀ σ ∈ H, ∀ f ∈ LinearMap.range Φ, (fun y => σ⁻¹ • f (a σ y)) ∈ LinearMap.range Φ := by
    rintro σ hσ _ ⟨l, rfl⟩
    obtain ⟨l', hl'⟩ := hst σ hσ l
    exact ⟨l', funext fun y => (hl' y).symm⟩
  obtain ⟨m, f, k, hfk, hfli, hfsp⟩ := stableSubspaceWeightBasis_holds p X a H K _ inferInstance hWS hstE
  have hfE : ∀ j, f j ∈ LinearMap.range Φ := fun j => hfsp ▸ Submodule.subset_span ⟨j, rfl⟩
  choose lam hlam using hfE
  have hlsp : Submodule.span ℂ_[p] (Set.range lam) = ⊤ := by
    rw [eq_top_iff]
    intro l _
    have h1 : Φ l ∈ Submodule.span ℂ_[p] (Set.range f) := by
      rw [hfsp]; exact LinearMap.mem_range_self Φ l
    have hr : Set.range f = Φ '' Set.range lam := by
      rw [← Set.range_comp]; exact congrArg Set.range (funext fun j => (hlam j).symm)
    rw [hr, Submodule.span_image] at h1
    obtain ⟨l', hl', he⟩ := Submodule.mem_map.1 h1
    exact hΦi he ▸ hl'
  have hc : Φ ∘ lam = f := funext hlam
  rw [← hc] at hfli
  let bl := Basis.mk hfli.of_comp (le_of_eq hlsp.symm)
  let Tm : (I → ℂ_[p]) →ₗ[ℂ_[p]] (Fin m → ℂ_[p]) :=
    { toFun := fun v j => lam j ⬝ᵥ v, map_add' := fun x y => funext fun j => dotProduct_add _ x y,
      map_smul' := fun c x => funext fun j => by simp [dotProduct_smul] }
  have hTi : Function.Injective Tm := fun x y h => eq_of_pairings_eq_of_span_eq_top lam hlsp fun j => congrFun h j
  have hdim : finrank ℂ_[p] (I → ℂ_[p]) = finrank ℂ_[p] (Fin m → ℂ_[p]) := by
    rw [Module.finrank_eq_card_basis bl, Module.finrank_fintype_fun_eq_card]
  have hTb : Function.Bijective Tm :=
    ⟨hTi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hTi⟩
  let eT := LinearEquiv.ofBijective Tm hTb
  let v : Fin m → I → ℂ_[p] := fun l => eT.symm (Pi.single l 1)
  have hv : ∀ j l, lam j ⬝ᵥ v l = (Pi.single l (1 : ℂ_[p]) : Fin m → ℂ_[p]) j := fun j l => by
    have h0 := congrFun (eT.apply_symm_apply (Pi.single l (1 : ℂ_[p]))) j
    exact h0
  let bv := (Pi.basisFun ℂ_[p] (Fin m)).map eT.symm
  have hbv : ∀ l, bv l = v l := fun l => by simp [bv, v]
  obtain ⟨κ, ay, -, hsp2, hli2⟩ := exists_linearIndependent' ℂ_[p] ν
  have : Finite κ := hli2.finite
  let eκ := Finite.equivFin κ
  let y0 : Fin (Nat.card κ) → X := fun q => ay (eκ.symm q)
  have hy0 : Submodule.span ℂ_[p] (Set.range fun q => ν (y0 q)) = ⊤ := by
    rw [← hν, ← hsp2]
    exact congrArg _ (eκ.symm.surjective.range_comp (ν ∘ ay))
  have hcx : ∀ l, ∃ c : Fin (Nat.card κ) → ℂ_[p], ∑ q, c q • ν (y0 q) = v l := fun l =>
    (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 (hy0 ▸ Submodule.mem_top)
  choose c hcv using hcx
  have h1 : ∀ σ : padicInertiaSubgroup p, σ • (1 : ℂ_[p]) = 1 :=
    fun σ => map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
  refine ⟨m, Nat.card κ, c, fun _ q => y0 q, k, fun l => (hfk l).1, ?_, ?_⟩
  · intro σ hσ l
    beta_reduce
    rw [hcv l]
    apply eq_of_pairings_eq_of_span_eq_top lam hlsp
    intro j
    have hfj : ∀ z, lam j ⬝ᵥ ν z = f j z := fun z => by rw [← hlam j]; rfl
    have hd : ∑ q, c l q * f j (y0 q) = (Pi.single l (1 : ℂ_[p]) : Fin m → ℂ_[p]) j := by
      rw [← hv j l, ← hcv l, dotProduct_sum_smul_eq_sum_mul]
      simp only [hfj]
    rw [dotProduct_sum_smul_eq_sum_mul, dotProduct_smul, hv j l, smul_eq_mul]
    simp only [hfj, (hfk j).2 σ hσ]
    have h2 : ∑ q, σ • c l q * (cyclotomicCharPow p σ (k j) * σ • f j (y0 q)) =
        cyclotomicCharPow p σ (k j) * σ • (∑ q, c l q * f j (y0 q)) := by
      rw [inertia_smul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [AbsoluteGrothendieck.SenOperatorOnFunctions.Top.inertia_smul_mul₃]; ring
    rw [h2, hd]
    by_cases hjl : j = l
    · subst hjl; simp [h1]
    · simp [hjl, AbsoluteGrothendieck.SenOperatorOnFunctions.Top.inertia_smul_zero]
  · beta_reduce
    simp only [hcv]
    have hr : Set.range (fun l => v l) = Set.range bv :=
      congrArg Set.range (funext fun l => (hbv l).symm)
    rw [hr, bv.span_eq]

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra
