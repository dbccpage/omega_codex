import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.RamifiedBaseChange.IntermediateFields
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.TiltRoot
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.RamifiedDensity
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.RamifiedExtension
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.RamifiedEmbeddingCount
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem diagEndRamFields (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (m : ℕ) (hm : 0 < m) (hμ : ordCompl[p] m ∣ p ^ ArtinAllFields.EF.EveryFieldAutomorphy.resDeg B.𝒦 - 1) :
    ∃ (d : ℕ) (B' : Base p) (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (hEE : E ≤ E') (ϖ' : OE E')
      (hE' : IsSplittingCoefficientField B' E' ϖ') (hK : B.𝒦 ≤ B'.𝒦) (b : SgK B.𝒦 E × Fin (m * d) ≃ SgK B'.𝒦 E'),
      0 < d ∧ B'.M = B.M ∧ B'.x ^ m = B.x ∧
      (∀ τ c, (b (τ, c)).comp (IntermediateField.inclusion hK) = (IntermediateField.inclusion hEE).comp τ) ∧
      (∀ τ (c : Fin (m * d)), (Finset.univ.filter fun c' : Fin (m * d) =>
          ∀ ζ : B'.𝒦, (∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1) → b (τ, c') ζ = b (τ, c) ζ).card = m) ∧
      ∀ ψ : SpecialFibreComponents E, Nat.card {ψ' : SpecialFibreComponents E' // ψ'.comp (inc hEE) = ψ} = d := by
  classical
  obtain ⟨r, _hr1, hrM, hrr⟩ := B.hM.roots
  obtain ⟨x', hx'm, hunt, hfix', htm⟩ : ∃ x' : Fl p, x' ^ m = B.x ∧
      ((PreTilt.untilt x' : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (r m : ℂ_[p]) ∧ (∀ s ∈ B.M.fixingSubgroup, PadicHodge.σF s x' = x') ∧
      ∀ κ n : ℕ, ∃ a ∈ B.M, ∃ (r₀ : PadicHodge.Ainf p) (d₀ : PadicHodge.BdRPlus p),
        PadicHodge.aD p (PadicHodge.tm x') - PadicHodge.G.fD p a = (p : PadicHodge.BdRPlus p) ^ n * PadicHodge.aD p r₀ + PadicHodge.G.xiBdRPlus p ^ κ * d₀ := by
    obtain ⟨x', h1, h2, h3⟩ := ramRoot B m hm r _hr1 hrM hrr
    exact ⟨x', h1, h2, h3, exists_approx_teichmuller B m hm r _hr1 hrM hrr x' h1 h2 h3⟩
  set π' : Qp p := r m with hπ'
  have hroots' : ∃ r' : ℕ → PadicAlgCl p, r' 1 = π' ∧ (∀ k, 0 < k → r' k ∈ B.M) ∧
      ∀ k j, 0 < k → 0 < j → r' (k * j) ^ j = r' k :=
    ⟨fun k => r (m * k), by simp [hπ'], fun k hk => hrM _ (Nat.mul_pos hm hk),
      fun k j hk hj => by
        show r (m * (k * j)) ^ j = r (m * k)
        rw [← mul_assoc]; exact hrr _ _ (Nat.mul_pos hm hk) hj⟩
  have hD' : ArtinAllFieldsProofs.AuxiliaryFieldChoice.Dense5 x' B.M := ⟨B.hD.DenseInCoefficientPoints, htm⟩
  obtain ⟨d, hd, U, K', fdK', hKU, hUK, hK'M, hunif', hdegU, hdegK, hgen, hresK, E', fdE', hEE, ϖ', hsplit', hunifE',
    hres'⟩ := exists_splitting_ramified_extension B ϖ hE m hm r _hr1 hrM hrr
  have hKK' : B.𝒦 ≤ K' := hKU.trans hUK
  let rs : SgK K' E' → SgK B.𝒦 E := fun σ' =>
    (E'.val.comp (σ'.comp (IntermediateField.inclusion hKK'))).codRestrict E.toSubalgebra
      fun y => hE.split _ y
  have hrs : ∀ σ' : SgK K' E', σ'.comp (IntermediateField.inclusion hKK') =
      (IntermediateField.inclusion hEE).comp (rs σ') := fun σ' => AlgHom.ext fun y => Subtype.ext rfl
  obtain ⟨exists_place_above₆, hroot, hJ⟩ :
          (∀ τ, Nat.card {σ' : SgK K' E' // rs σ' = τ} = m * d) ∧
          (∀ σ' : SgK K' E', Nat.card {σ'' : SgK K' E' // rs σ'' = rs σ' ∧
            ∀ ζ : K', (∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1) → σ'' ζ = σ' ζ} = m) ∧
          ∀ ψ : SpecialFibreComponents E, Nat.card {ψ' : SpecialFibreComponents E' // ψ'.comp (inc hEE) = ψ} = d := by
    obtain ⟨h1, h2, h3⟩ := ramCount B ϖ hE m d hm hd U K' hKU hUK hdegU hdegK hgen hresK E' hEE ϖ' hsplit' hunifE' hres'
    have hinj : ∀ τ₁ τ₂ : SgK B.𝒦 E,
        (IntermediateField.inclusion hEE).comp τ₁ = (IntermediateField.inclusion hEE).comp τ₂ → τ₁ = τ₂ :=
      fun τ₁ τ₂ h => AlgHom.ext fun y => IntermediateField.inclusion_injective hEE (DFunLike.congr_fun h y)
    refine ⟨fun τ => ?_, fun σ' => ?_, h3⟩
    · refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun σ' => ?_)) (h1 τ)
      exact ⟨fun h => by rw [hrs, h], fun h => hinj _ _ (by rw [← hrs, h])⟩
    · refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun σ'' => and_congr_left' ?_)) (h2 σ')
      exact ⟨fun h => by rw [hrs, hrs, h], fun h => hinj _ _ (by rw [← hrs, ← hrs, h])⟩
  have hc : ∀ τ, Nonempty ({σ' : SgK K' E' // rs σ' = τ} ≃ Fin (m * d)) := fun τ =>
    ⟨Finite.equivFinOfCardEq (exists_place_above₆ τ)⟩
  let b : SgK B.𝒦 E × Fin (m * d) ≃ SgK K' E' :=
    (Equiv.sigmaEquivProdOfEquiv fun τ => (hc τ).some).symm.trans (Equiv.sigmaFiberEquiv rs)
  have hbr : ∀ τ c, rs (b (τ, c)) = τ := fun τ c => ((hc τ).some.symm c).2
  have hb1 : ∀ τ c, (b (τ, c)).comp (IntermediateField.inclusion hKK') = (IntermediateField.inclusion hEE).comp τ :=
    fun τ c => by rw [hrs, hbr]
  have hb2 : ∀ τ (c : Fin (m * d)), (Finset.univ.filter fun c' : Fin (m * d) =>
      ∀ ζ : K', (∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1) → b (τ, c') ζ = b (τ, c) ζ).card = m := by
    intro τ c
    have h := hroot (b (τ, c))
    rw [hbr] at h
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Eq.trans (Nat.card_congr ?_) h
    exact ((Equiv.subtypeEquiv (hc τ).some.symm fun _ => Iff.rfl).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun σ'' : SgK K' E' => rs σ'' = τ)
        (fun σ'' : SgK K' E' => ∀ ζ : K', (∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1) → σ'' ζ = b (τ, c) ζ)))
  have hK'P : ArtinAllFields.EF.EveryFieldAutomorphy.Plain K' := ArtinAllFieldsProofs.RamifiedBaseChangeFields.plain_between B.plain B.hM.plain hKK' hK'M
  let B' : Base p :=
    { 𝒦 := K', M := B.M, π := π', x := x', plain := hK'P, unif := hunif',
      h5 := ⟨Or.inr hunif', hunt, ArtinAllFieldsProofs.RamifiedBaseChangeFields.kummerPlainAt_of_fixingSubgroup_fixes hK'P B.hM.plain hK'M hfix'⟩,
      hM := ⟨hK'M, B.hM.plain, ArtinAllFieldsProofs.RamifiedBaseChangeFields.towers_between B.hM.plain hKK' hK'M B.hM.towers, hfix', hroots'⟩,
      hD := hD', rootOfUnity_mem₂ := B.rootOfUnity_mem₂ }
  exact ⟨d, B', E', fdE', hEE, ϖ', ⟨fdE', hsplit', hunifE', hres'⟩, hKK', b, hd, rfl, hx'm, hb1, hb2, hJ⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability
