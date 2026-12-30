import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.CuspNormalisers

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Lc
open AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {m : ℕ} {x : Fin (m + 3) → E} {K : Type} [Field K] [Algebra k K] {Ω : Type} [Field Ω]
  [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] {ι : Kb k →+* Ω} {N : Subgroup E}
  [N.Normal] {π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N} {M : ℕ+} {l : E → ZMod M} {ε : ℕ+ → Kb k}

theorem mul_inv_mem_geometricGroup {τ δ δ' : Ω ≃ₐ[RatFunc K] Ω} (hδτ : ∀ z : Ω, IsAlgebraic K z → δ z = τ z)
    (hδτ' : ∀ z : Ω, IsAlgebraic K z → δ' z = τ z) : δ * δ'⁻¹ ∈ Geo K Ω := by
  intro z hz
  have h1 : IsAlgebraic K (δ'⁻¹ z) := lc_alg_map δ'⁻¹ hz
  rw [AlgEquiv.mul_apply, hδτ _ h1, ← hδτ' _ h1, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem lc_tau_grp (hm : Mark pr x) (hι : ∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap K Ω (algebraMap k K c))
    (hpr : ∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (e : E), π γ = (e : E ⧸ N) → ∀ z : Kb k, ι (pr e z) = γ (ι z))
    (hl : IsCharacterModOn pr.ker M l) (hN : ∀ u ∈ N, l u = 0) (hnrm : Nrm pr.ker N M x) (hε : ε M ^ (M : ℕ) = 1)
    {i i' : Fin (m + 2)} (hli : l (x i.castSucc) = 0) (hli' : l (x i'.castSucc) = 0)
    {Oi Oi' : ValuationSubring Ω} {fi fi' : E} (hfi : fi ∈ pr.ker) (hfi' : fi' ∈ pr.ker)
    (hii : ∀ e : E, (∃ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K Oi γ ∧ π γ = ((fi * e * fi⁻¹ : E) : E ⧸ N)) ↔
      e ∈ ClosedCyclicSubgroup₂ (x i.castSucc) ⊔ N)
    (hii' : ∀ e : E, (∃ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K Oi' γ ∧ π γ = ((fi' * e * fi'⁻¹ : E) : E ⧸ N)) ↔
      e ∈ ClosedCyclicSubgroup₂ (x i'.castSucc) ⊔ N) {rr : Kb k}
    (hcoc : ∀ e ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x i.castSucc) : Set E),
      ∀ e' ∈ Subgroup.normalizer (ClosedCyclicSubgroup₂ (x i'.castSucc) : Set E), pr e = pr e' →
        pr e rr = ε M ^ (l (e * e'⁻¹)).val * rr)
    {τ δ δ' : Ω ≃ₐ[RatFunc K] Ω} (hδO : ∀ z : Ω, z ∈ Oi ↔ δ z ∈ Oi)
    (hδτ : ∀ z : Ω, IsAlgebraic K z → δ z = τ z) (hδO' : ∀ z : Ω, z ∈ Oi' ↔ δ' z ∈ Oi')
    (hδτ' : ∀ z : Ω, IsAlgebraic K z → δ' z = τ z) :
    ∃ a : ℕ, τ (ι (ε M)) = ι (ε M) ^ a ∧ τ (ι rr) =
      ι (ε M) ^ ((((a : ZMod M) - 1) * (l fi - l fi') + lc_chi π l (δ * δ'⁻¹)).val) * ι rr := by
  set g := Quotient.out (π δ)
  set g' := Quotient.out (π δ')
  have hg : π δ = g := (QuotientGroup.out_eq' _).symm
  have hg' : π δ' = g' := (QuotientGroup.out_eq' _).symm
  have hgg : pr g = pr g' := AlgEquiv.ext fun z => ι.injective (by
    rw [hpr δ g hg z, hpr δ' g' hg' z, hδτ _ (lc_alg hι z), hδτ' _ (lc_alg hι z)])
  obtain ⟨a, ha⟩ := gr_chi (pr g) M
  obtain ⟨e, he, hpe⟩ := hm.onto (pr g) i.castSucc
  obtain ⟨e', he', hpe'⟩ := hm.onto (pr g) i'.castSucc
  have hu : l (fi⁻¹ * g * fi * e⁻¹) = 0 := by
    refine hnrm i.castSucc _ ?_ (mul_mem (lc_norm hii hδO hg) (inv_mem (lc_sup_nz he))) l hl hli
    rw [MonoidHom.mem_ker] at hfi ⊢
    simp [hfi, hpe]
  have hu' : l (fi'⁻¹ * g' * fi' * e'⁻¹) = 0 := by
    refine hnrm i'.castSucc _ ?_ (mul_mem (lc_norm hii' hδO' hg') (inv_mem (lc_sup_nz he'))) l hl hli'
    rw [MonoidHom.mem_ker] at hfi' ⊢
    simp [hfi', hpe', hgg]
  have hG := lc_grp hm hl hfi hfi' hgg hpe (hpe'.trans hgg) ha hu hu'
  have hgeo := mul_inv_mem_geometricGroup hδτ hδτ'
  have hχ : lc_chi π l (δ * δ'⁻¹) = l (g * g'⁻¹) := lc_chi_eq hι hpr hl hN hgeo (by
    rw [map_mul, map_inv, hg, hg', QuotientGroup.mk_mul, QuotientGroup.mk_inv])
  refine ⟨a, ?_, ?_⟩
  · rw [← hδτ _ (lc_alg hι _), ← hpr δ g hg, ha (ε M) hε, map_pow]
  · rw [← hδτ _ (lc_alg hι _), ← hpr δ g hg, ← hpe, hcoc e he e' he' (hpe.trans hpe'.symm), map_mul, map_pow,
      hG, hχ]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Lc
