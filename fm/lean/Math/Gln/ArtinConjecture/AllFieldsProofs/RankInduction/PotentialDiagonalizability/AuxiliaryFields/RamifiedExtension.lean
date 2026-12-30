import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.TotallyRamifiedExtension.UniformiserRoot
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.TotallyRamifiedExtension.Residues
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem exists_splitting_ramified_extension (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ)
    (m : ℕ) (hm : 0 < m) (r : ℕ → PadicAlgCl p) (hr1 : r 1 = B.π) (hrM : ∀ k, 0 < k → r k ∈ B.M)
    (hrr : ∀ k j, 0 < k → 0 < j → r (k * j) ^ j = r k) :
    ∃ d : ℕ, 0 < d ∧ ∃ (U K' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] K') (hKU : B.𝒦 ≤ U) (hUK : U ≤ K'),
      K' ≤ B.M ∧ ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsUnifL K' (r m) ∧
      Module.finrank ℚ_[p] U = d * Module.finrank ℚ_[p] B.𝒦 ∧ Module.finrank ℚ_[p] K' = m * Module.finrank ℚ_[p] U ∧
      U = B.𝒦 ⊔ IntermediateField.adjoin ℚ_[p] {ζ : Qp p | ζ ∈ K' ∧ ∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1} ∧
      ArtinAllFields.EF.EveryFieldAutomorphy.resDeg K' = ArtinAllFields.EF.EveryFieldAutomorphy.resDeg B.𝒦 * d ∧
      ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (hEE : E ≤ E') (ϖ' : OE E'),
        Splits K' E' ∧ IsUnif E' (ϖ' : Qp p) ∧ (∀ a : OE E', ∃ b ∈ K', ‖b‖ ≤ 1 ∧ ‖(a : Qp p) - b‖ < 1) := by
  classical
  have hβ : r m ^ m = B.π := by simpa [hr1] using hrr 1 m one_pos hm
  obtain ⟨d, hd, ζ, N, hN0, hpN, hζ, hUdeg, hUroots, hres, E', hE'fd, hEE, ϖ', hsplit, hunif, hresE⟩ :
      ∃ d : ℕ, 0 < d ∧ ∃ (ζ : Qp p) (N : ℕ), 0 < N ∧ ¬ p ∣ N ∧ ζ ^ N = 1 ∧
        Module.finrank ℚ_[p] (ArtinAllFieldsProofs.RootOfUnityAdjunction.adj B.𝒦 ζ) = d * Module.finrank ℚ_[p] B.𝒦 ∧
        ArtinAllFieldsProofs.RootOfUnityAdjunction.adj B.𝒦 ζ = B.𝒦 ⊔ IntermediateField.adjoin ℚ_[p]
          {η : Qp p | η ∈ ArtinAllFieldsProofs.UniformizerRootAdjunction.adjoinOverSubfield (ArtinAllFieldsProofs.RootOfUnityAdjunction.adj B.𝒦 ζ) (r m) ∧
            ∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ η ^ k = 1} ∧
        ArtinAllFields.EF.EveryFieldAutomorphy.resDeg (ArtinAllFieldsProofs.UniformizerRootAdjunction.adjoinOverSubfield (ArtinAllFieldsProofs.RootOfUnityAdjunction.adj B.𝒦 ζ) (r m)) = ArtinAllFields.EF.EveryFieldAutomorphy.resDeg B.𝒦 * d ∧
        ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (hEE : E ≤ E') (ϖ' : OE E'),
          Splits (ArtinAllFieldsProofs.UniformizerRootAdjunction.adjoinOverSubfield (ArtinAllFieldsProofs.RootOfUnityAdjunction.adj B.𝒦 ζ) (r m)) E' ∧ IsUnif E' (ϖ' : Qp p) ∧
          (∀ a : OE E', ∃ b ∈ ArtinAllFieldsProofs.UniformizerRootAdjunction.adjoinOverSubfield (ArtinAllFieldsProofs.RootOfUnityAdjunction.adj B.𝒦 ζ) (r m), ‖b‖ ≤ 1 ∧
            ‖(a : Qp p) - b‖ < 1) := by
    have hEfd := hE.fd
    let M0 : PadicCoeffField p := IntermediateField.normalClosure ℚ_[p] (IntermediateField.adjoin ℚ_[p] {r m}) (Qp p)
    have hfd1 : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {r m}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (r m))
    have hM0 : FiniteDimensional ℚ_[p] M0 := normalClosure.is_finiteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] {r m}) (Qp p)
    let E' : PadicCoeffField p := E ⊔ M0
    have hE'fd : FiniteDimensional ℚ_[p] E' := IntermediateField.finiteDimensional_sup E M0
    obtain ⟨ζ, N, hN0, hpN, hζ, hζE', hgen⟩ := ArtinAllFieldsProofs.UniformizerRootAdjunction.gen E'
    set U : PadicCoeffField p := ArtinAllFieldsProofs.RootOfUnityAdjunction.adj B.𝒦 ζ with hUdef
    have hUfd : FiniteDimensional ℚ_[p] U := ArtinAllFieldsProofs.RootOfUnityAdjunction.fd_adj B.𝒦 hN0 hζ.pow_eq_one
    have hKU : B.𝒦 ≤ U := ArtinAllFieldsProofs.RootOfUnityAdjunction.le_adj B.𝒦 ζ
    have hζU : ζ ∈ U := ArtinAllFieldsProofs.RootOfUnityAdjunction.self_mem_adj B.𝒦 ζ
    have hUL := ArtinAllFieldsProofs.RootOfUnityAdjunction.isUnifL_adj B.unif hN0 hpN hζ.pow_eq_one
    have hUunif : IsUnif U B.π := ⟨hUL.1, norm_pos_iff.1 hUL.2.1, hUL.2.2.1, hUL.2.2.2⟩
    set K' : PadicCoeffField p := ArtinAllFieldsProofs.UniformizerRootAdjunction.adjoinOverSubfield U (r m) with hK'def
    have hUK : U ≤ K' := ArtinAllFieldsProofs.UniformizerRootAdjunction.le_adjoinOverSubfield U (r m)
    have hK'fd : FiniteDimensional ℚ_[p] K' :=
      Module.finite_of_finrank_pos (by rw [ArtinAllFieldsProofs.UniformizerRootAdjunction.finrank_adjoinOverSubfield U hUunif hβ hm]; exact Nat.mul_pos hm Module.finrank_pos)
    have hK𝒦 : ∀ x ∈ B.𝒦, x ∈ E := fun x hx => hE.split B.𝒦.val ⟨x, hx⟩
    have hUE : U ≤ E' := ArtinAllFieldsProofs.RootOfUnityAdjunction.adj_le (fun x hx => (le_sup_left : E ≤ E') (hK𝒦 x hx)) hζE'
    have hK'E : K' ≤ E' := ArtinAllFieldsProofs.UniformizerRootAdjunction.adjoinOverSubfield_le U (r m) E' hUE ((le_sup_right : M0 ≤ E')
      (IntermediateField.le_normalClosure _ (IntermediateField.mem_adjoin_simple_self ℚ_[p] (r m))))
    have hrt : ∀ η ∈ E', ArtinAllFieldsProofs.UniformizerRootAdjunction.IsPrimeToPRootOfUnity₂ η → η ∈ U := fun η hη h => by
      obtain ⟨i, rfl⟩ := hgen η hη h
      exact pow_mem hζU i
    obtain ⟨d, hd, hdeg, hdk, hmin⟩ := ArtinAllFieldsProofs.UniformizerRootAdjunction.deg_adj B.𝒦 hN0 hpN hζ.pow_eq_one
    obtain ⟨ϖ', hϖ'⟩ := PadicHodge.O.ex_u (E := E')
    have hζr : ArtinAllFieldsProofs.UniformizerRootAdjunction.IsPrimeToPRootOfUnity₂ ζ := ⟨N, hN0, hpN, hζ.pow_eq_one⟩
    refine ⟨d, hd, ζ, N, hN0, hpN, hζ.pow_eq_one, hdeg, ?_, ?_, E', hE'fd, le_sup_left, ϖ', ?_, hϖ', ?_⟩
    ·
      refine le_antisymm (ArtinAllFieldsProofs.RootOfUnityAdjunction.adj_le le_sup_left ((le_sup_right : _ ≤ B.𝒦 ⊔ IntermediateField.adjoin ℚ_[p] _)
        (IntermediateField.subset_adjoin _ _ ⟨hUK hζU, N, hN0, hpN, hζ.pow_eq_one⟩))) (sup_le hKU ?_)
      rw [IntermediateField.adjoin_le_iff]
      exact fun η hη => hrt η (hK'E hη.1) hη.2
    ·
      obtain ⟨h0, h1, h2⟩ := ArtinAllFieldsProofs.UniformizerRootAdjunction.resDeg_spec K'
      refine le_antisymm (h2 _ (Nat.mul_pos (ArtinAllFieldsProofs.UniformizerRootAdjunction.resDeg_spec B.𝒦).1 hd) fun η hη h => ?_)
        (hmin _ h0 (h1 ζ (hUK hζU) hζr) fun η hη h => h1 η (hUK (hKU hη)) h)
      obtain ⟨i, rfl⟩ := hgen η (hK'E hη) h
      rw [← pow_mul, mul_comm, pow_mul, hdk]
    ·
      intro s b
      obtain ⟨g, hg⟩ : ∃ g : Γ p, ∀ x : K', g x = s x :=
        ⟨AlgEquiv.ofBijective (s.liftNormal (Qp p)) (Algebra.IsAlgebraic.algHom_bijective _),
          fun x => s.liftNormal_commutes (Qp p) x⟩
      rw [← hg]
      have h1 : ∀ x ∈ B.𝒦, g x ∈ E' := fun x hx =>
        (le_sup_left : E ≤ E') (hE.split ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp B.𝒦.val) ⟨x, hx⟩)
      have h2 : g ζ ∈ E' := by
        have : NeZero N := ⟨hN0.ne'⟩
        obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
        rw [← hi]; exact pow_mem hζE' i
      have h3 : g (r m) ∈ E' := (le_sup_right : M0 ≤ E') ((AlgHom.fieldRange_le_normalClosure
        ((g : Qp p →ₐ[ℚ_[p]] Qp p).comp (IntermediateField.adjoin ℚ_[p] {r m}).val))
        ⟨⟨r m, IntermediateField.mem_adjoin_simple_self ℚ_[p] (r m)⟩, rfl⟩)
      have h4 : K' ≤ IntermediateField.comap (g : Qp p →ₐ[ℚ_[p]] Qp p) E' :=
        ArtinAllFieldsProofs.UniformizerRootAdjunction.adjoinOverSubfield_le U (r m) _ (ArtinAllFieldsProofs.RootOfUnityAdjunction.adj_le (fun x hx => h1 x hx) h2) h3
      exact h4 b.2
    ·
      intro a
      rcases ArtinAllFieldsProofs.UniformizerRootAdjunction.res_rep a.2.1 a.2.2 with h | ⟨η, hη, hη', hd'⟩
      · exact ⟨0, zero_mem _, by simp, by simpa using h⟩
      · exact ⟨η, hUK (hrt η hη hη'), hη'.norm.le, hd'⟩
  set U : PadicCoeffField p := ArtinAllFieldsProofs.RootOfUnityAdjunction.adj B.𝒦 ζ with hUdef
  have hUfd : FiniteDimensional ℚ_[p] U := ArtinAllFieldsProofs.RootOfUnityAdjunction.fd_adj B.𝒦 hN0 hζ
  have hKU : B.𝒦 ≤ U := ArtinAllFieldsProofs.RootOfUnityAdjunction.le_adj B.𝒦 ζ
  have hUM : U ≤ B.M := ArtinAllFieldsProofs.RootOfUnityAdjunction.adj_le (B.hM.le) (B.rootOfUnity_mem₂ N hN0 hpN ζ hζ)
  have hUL := ArtinAllFieldsProofs.RootOfUnityAdjunction.isUnifL_adj B.unif hN0 hpN hζ
  have hUunif : IsUnif U B.π := ⟨hUL.1, norm_pos_iff.1 hUL.2.1, hUL.2.2.1, hUL.2.2.2⟩
  have hfr := ArtinAllFieldsProofs.UniformizerRootAdjunction.finrank_adjoinOverSubfield U hUunif hβ hm
  have hK'fd : FiniteDimensional ℚ_[p] (ArtinAllFieldsProofs.UniformizerRootAdjunction.adjoinOverSubfield U (r m)) :=
    Module.finite_of_finrank_pos (by rw [hfr]; exact Nat.mul_pos hm Module.finrank_pos)
  have hunifL : ArtinAllFieldsProofs.AuxiliaryFieldChoice.IsUnifL (ArtinAllFieldsProofs.UniformizerRootAdjunction.adjoinOverSubfield U (r m)) (r m) := by
    obtain ⟨h0, h1⟩ := PadicHodge.O.β_lt hUunif hβ
    exact ⟨ArtinAllFieldsProofs.UniformizerRootAdjunction.self_mem_adjoinOverSubfield U (r m), h0, h1, fun y hy hy1 => ArtinAllFieldsProofs.UniformizerRootAdjunction.norm_le_of_mem_adjoinOverSubfield U hUunif hβ hm y hy hy1⟩
  exact ⟨d, hd, U, ArtinAllFieldsProofs.UniformizerRootAdjunction.adjoinOverSubfield U (r m), hK'fd, hKU, ArtinAllFieldsProofs.UniformizerRootAdjunction.le_adjoinOverSubfield U (r m),
    ArtinAllFieldsProofs.UniformizerRootAdjunction.adjoinOverSubfield_le U (r m) B.M hUM (hrM m hm), hunifL, hUdeg, hfr, hUroots, hres,
    E', hE'fd, hEE, ϖ', hsplit, hunif, hresE⟩

end ArtinAllFieldsProofs.PotentialDiagonalisability
