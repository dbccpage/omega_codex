import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.DataAtLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.Reductions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.ArithmeticGaussField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.ExtensionDerivations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.StabilizingOpenSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.AbelRelation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.RankOneRows

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues AbsoluteGrothendieck.GaussFields.OneFormCoordinates Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X}

theorem two_le_prime_of_ctx_atEveryPrime₂ (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h2 : 2 ≤ p := X.hyp.1.1
  have := (Fact.out : p.Prime).two_le
  omega

theorem abel_asm_atEveryPrime (hC : InCAtEveryPrime p) (hG : GaussFieldCocycleHypothesesAtEveryPrime p) (hR1 : LevelEtaRankOneAtEveryPrime p) (hDU : DerivationAgreementNormBound p) (z : PtAtEveryPrime M) (hF : M.IsFull)
    (hLv : z.Level) (hA : AbPAtEveryPrime z) (XX : Finset z.G.CC) (hXX : z.Reps XX) : abelConverseData₂AtEveryPrime z XX := by
  classical
  have hp3 := two_le_prime_of_ctx_atEveryPrime₂ X
  obtain ⟨N, hh, μ, U0, hU0o, hh0, hμ0, hμ, hAb⟩ := hA
  obtain ⟨U, hUo, hUg, hUm, hUμ⟩ := exists_open_subgroup_fixing_forms_multiplicities_atEveryPrime hC z μ U0 hU0o hμ
  obtain ⟨K, i1, i2, i3, i4, iK, hK⟩ := (hG.kex p U hUo).2
  have hdisc := (hG.kex p U hUo).1 K iK hK
  obtain ⟨ι, hιn, hικ, hιθ⟩ := GaussFieldAbelConverse.Ch.exists_isometry_gaussCompletion (CC := z.G.CC) (K := K) M.d (M.d + 1) rfl z.G.C' z.G.θ
    z.G.gauss (z.G.io.comp iK) (fun c => by simp [z.G.io_norm, hK.1])
    (fun c => (z.G.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩)
  have hιθ' : ∀ l, ι (gaussCompletionVar K M.d l) = z.G.θ l := fun l => by simpa using hιθ l
  obtain ⟨A, res, hres, hAio, hAU, hAH, hfix, hOv⟩ := exists_arithmetic_gaussField_atEveryPrime hG hp3 z U hUo K iK hK ι hιn hικ hιθ'
  have hresU : ∀ σ : isometricAutFixing A.H, ((res σ : padicInertiaSubgroup p)) ∈ U := fun σ => hAU ▸ (res σ).2
  let T : Finset z.G.CC := XX.attach.biUnion fun x =>
    Finset.univ.image (fun jk : Fin (M.d + 1) × Fin (M.d + 1) => z.E x jk.1 jk.2)
  have hmemT : ∀ (x : XX) j k, z.E x j k ∈ T := fun x j k =>
    Finset.mem_biUnion.2 ⟨x, Finset.mem_attach _ _, Finset.mem_image.2 ⟨(j, k), Finset.mem_univ _, rfl⟩⟩
  have hTmem : ∀ t ∈ T, ∃ (x : XX) (j k : Fin (M.d + 1)), z.E x j k = t := by
    intro t ht
    obtain ⟨x, -, ht⟩ := Finset.mem_biUnion.1 ht
    obtain ⟨jk, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨x, jk.1, jk.2, rfl⟩
  have hperm : ∀ σ : isometricAutFixing A.H, ∃ π : Equiv.Perm XX, ∀ x, z.m (π x) = z.m x ∧
      ∀ j k, σ.1 (z.E x j k) = z.E (π x) j k := fun σ =>
    exists_perm_classes_of_ov_atEveryPrime hC z U hUg hUm XX hXX σ.1 _ (hresU σ) (hOv σ)
  have hT : ∀ σ ∈ isometricAutFixing A.H, ∀ t ∈ T, σ t ∈ T := by
    intro σ hσ t ht
    obtain ⟨x, j, k, rfl⟩ := hTmem t ht
    obtain ⟨π, hπ⟩ := hperm ⟨σ, hσ⟩
    rw [show σ (z.E x j k) = z.E (π x) j k from (hπ x).2 j k]
    exact hmemT _ j k
  have hιfix : ∀ σ ∈ isometricAutFixing A.H, ∀ f, σ (ι f) = ι f := fun σ hσ f =>
    hσ.2 _ (show ι f ∈ (A.H : Set z.G.CC) by rw [hAH]; exact ⟨f, rfl⟩)
  have hfix' : ∀ c, (∀ σ ∈ isometricAutFixing A.H, σ c = c) → c ∈ Set.range ι := fun c hc => by
    have := hfix c fun σ => hc σ.1 σ.2
    rw [← hAH]
    exact this
  obtain ⟨HH, iF, iA, iFD, iGa, j, hjι, hjT, hjcl, hlift⟩ :=
    exists_galois_extension_of_permuted_finset (GaussCompletion K M.d) ι T (isometricAutFixing A.H) hT hιfix hfix'
  obtain ⟨L, x0, F, hL, hLE⟩ := exists_genOver_class_coordinates_mem_atEveryPrime hC z XX hXX
  have hFFL : ∀ a ∈ z.G.FF, a ∈ L := fun a ha => by
    rw [hL.2.2.2.2]
    exact Subfield.subset_closure (Or.inl ha)
  have hιL : ∀ f, ι f ∈ L := by
    intro f
    apply hFFL
    have h1 : ι f ∈ A.H := by
      show ι f ∈ (A.H : Set z.G.CC)
      rw [hAH]; exact ⟨f, rfl⟩
    exact A.H_le h1
  have hjL : ∀ a, j a ∈ L := by
    intro a
    refine Subfield.closure_le.2 ?_ (hjcl a)
    rintro t (⟨f, rfl⟩ | ht)
    · exact hιL f
    · obtain ⟨x, j', k', rfl⟩ := hTmem t ht
      exact hLE x x.2 j' k'
  have hjn : ∀ f : GaussCompletion K M.d, ‖j (algebraMap _ HH f)‖ = ‖f‖ := fun f => by rw [hjι, hιn]
  have hjκ : ∀ c, j (extensionConstHom K M.d HH c) = z.G.io (iK c) := fun c => by
    simp only [extensionConstHom, RingHom.comp_apply, hjι, hικ]
  have hjθ : ∀ l, j (extensionVar K M.d HH l) = z.G.θ l := fun l => by
    simp only [extensionVar, hjι, hιθ']
  obtain ⟨D', hD'e, hEmb⟩ := extension_derivations_eq_in_gaussField_atEveryPrime hC hDU z K hdisc iK HH j hjn hjκ hjθ
    (fun f => by
      rw [hjι]
      exact A.H_le (show ι f ∈ (A.H : Set z.G.CC) by rw [hAH]; exact ⟨f, rfl⟩)) ⟨L, x0, F, hL, hjL⟩
  have hex : ∀ (x : XX) (a k : Fin (M.d + 1)), ∃ e : HH, j e = z.E x a k := fun x a k =>
    hjT _ (hmemT x a k)
  choose E hE using hex
  obtain ⟨x, hx0, -, hxr⟩ := abel_relation_over_fixed_field_atEveryPrime hC z XX hXX hh μ U hh0 hμ0 hUμ (hAb XX hXX).2 K iK hK
  have hjinj : Function.Injective j := j.injective
  have hθ0 : ∀ l, z.G.θ l ≠ 0 := fun l h =>
    (gaussField_theta_algebraicIndependent z.G).ne_zero l h
  obtain ⟨D, hD⟩ := ((hC.hy (M.d + 1) 0 z.G).2.2 L x0 F hL).1
  have hEmb' := hEmb.2.2.2 L x0 F hL D hD
  have hfeed : ∀ i : XX, (∀ a k, E i a k = 0) ∨ closedFormMatrixHypotheses D' (extensionVar K M.d HH) (E i) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := class_rows_closed_hyperplane_rank_one_atEveryPrime hC hG hR1 z hF hLv i (hXX.1 i i.2)
    by_cases h0 : ∀ a k, E i a k = 0
    · exact Or.inl h0
    right
    push Not at h0
    refine ⟨?_, ?_, ?_, h0⟩
    · intro a k l
      apply hjinj
      have e1 : j (D' l (E i a k)) * z.G.θ l = D l (z.E i a k) := by rw [← hE]; exact hEmb' l _ (hjL _)
      have e2 : j (D' k (E i a l)) * z.G.θ k = D k (z.E i a l) := by rw [← hE]; exact hEmb' k _ (hjL _)
      have e3 := h3 L x0 F hL D hD (fun j k => hLE i i.2 j k) a k l
      exact mul_right_cancel₀ (mul_ne_zero (hθ0 l) (hθ0 k))
        (by linear_combination (z.G.θ k) * e1 - (z.G.θ l) * e2 + e3)
    · intro k
      apply hjinj
      rw [map_sum, map_zero]
      simp only [map_mul, hjθ, hE]
      exact h1 k
    · intro a b k l
      apply hjinj
      simp only [map_mul, hE]
      exact h2 a b k l
  have hperm' : ∀ σ : HH ≃ₐ[GaussCompletion K M.d] HH, ∃ π : Equiv.Perm XX, ∀ i,
      ((z.m (π i) : ℕ) : K) = ((z.m i : ℕ) : K) ∧ ∀ a k, σ (E i a k) = E (π i) a k := by
    intro σ
    obtain ⟨τ, hτ, hτj⟩ := hlift σ
    obtain ⟨π, hπ⟩ := hperm ⟨τ, hτ⟩
    refine ⟨π, fun i => ⟨by rw [(hπ i).1], fun a k => hjinj ?_⟩⟩
    rw [hτj, hE, hE]
    exact (hπ i).2 a k
  have hsum : ∀ a k, ∑ i : XX, extensionConstHom K M.d HH ((z.m i : ℕ) : K) * E i a k = algebraMap _ HH
      (∑ c, gaussCompletionConst K M.d (x c a * x c k) / ∑ l, gaussCompletionConst K M.d (x c l) * gaussCompletionVar K M.d l) := by
    intro a k
    apply hjinj
    rw [map_sum, hjι]
    simp only [map_mul, hE, map_natCast, map_sum, map_div₀, hικ, hιθ', RingHom.comp_apply]
    rw [Finset.sum_coe_sort XX (fun x => (z.m x : z.G.CC) * z.E x a k)]
    rw [hxr a k]
    simp only [map_mul]
  obtain ⟨yv, ρ, hdat⟩ := rankOneDataOfClosedForms_thm K M.d HH D' XX (fun i => ((z.m i : ℕ) : K)) E (Fin N) x hD'e
    hfeed hperm' hx0 hsum
  exact ⟨K, i1, i2, i3, i4, iK, hdisc, hK.1, HH, iF, iA, iFD, iGa, D', j, E, yv, ρ, N, x, hEmb,
    fun i a k => hE i a k, hdat⟩

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Lv
