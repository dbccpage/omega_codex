import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.DifferenceOfSums.LocalCongruenceGroups

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.DifferenceOfSumsFifthPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem temperedAE_of_same {f g : Form k} (h : Same f g) (hg : g.IsTemperedAtAlmostAllPlaces) : f.IsTemperedAtAlmostAllPlaces := by
  filter_upwards [h, hg] with v h1 h2
  obtain ⟨a, h1, h2'⟩ := h1
  obtain ⟨a', h3, h4⟩ := h2
  exact ⟨a, h1, by rw [GeneralLinearForms.Proofs₂.ParameterHeights.sat_uniq g v h2' h3]; exact h4⟩

theorem near_K (hb : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {M : (Ad k)ˣ} (hM : IsModulus₂ S M) {w : Pl k} (hw : w ∉ S)
    {x : GL (Fin n) (w.adicCompletion k)} (hx : x ∈ KO w n) : Near Set.univ 0 M (finitePlaceEmbedding w x) := by
  refine ⟨by rw [(C.jF w x).1]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
  by_cases e : v = w
  · subst e
    rw [(C.jF v x).2.1]
    refine ⟨hx, fun a b => ?_⟩
    rw [hM.2.2 v (by simpa using hw), Matrix.sub_apply, sub_eq_add_neg]
    refine (((hb.nrm v _).2.2 _).2).trans (max_le (((C.ko v x).1 hx a b).1) ?_)
    rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
  · rw [(C.jF w x).2.2 v e]
    exact ⟨one_mem _, fun a b => by simp⟩

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_f1 → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.St_sum → ConverseTheoremPreliminaries.GaugeDominatedZetaHalfPlane → ConverseTheoremPreliminaries.MellinInversionIdentity → SphericalSatakeParametersAgree → St_AB → OperatorAsSumOfRightTranslates → HeckePolynomialKillsBandIntegrals → HeckePolynomialVanishesAtSatake → FourierWhittakerDifferenceProperties → HeckePolynomialAnnihilatesDifference := by
  intro hb hf1 _ hsum hzt hmel hsp hAB hoHS hkil hunt hDc k _ _ _ _ A m h0 S W a₁ b₁ u₀ δ ϖ₀ u u' ϖ ϖ' p f f' P d hm hPr hTwo hGA hNA hGB hNB hFam hWK
    hwa hwb hu₀ hLv hUn hE1 hE2 hN
  have Bs := hb.bas k
  have C := hb.cmp k m
  obtain ⟨cD, CuD, LID, KD, M₀, hM₀, LvD⟩ := hDc k m S W a₁ b₁ u₀ δ ϖ₀ hm hGA hNA hGB hNB hFam hWK hwa hwb hu₀ hLv hUn hE1 hE2
  obtain ⟨m₀, hm₀, hF⟩ := hoHS k m S u u' ϖ ϖ' p f f' P d h0 hTwo
  have KDu := KD u hTwo.off.1
  have KDu' := KD u' hTwo.off.2.1
  obtain ⟨eD', K1, K2⟩ := hF (DD W a₁ b₁) KDu KDu'
  obtain ⟨cD', -, LID', -⟩ := hkil k m S u u' ϖ ϖ' p f f' P d (DD W a₁ b₁) (fun _ => 0) (Multiset.replicate m 1) (Multiset.replicate m 1) h0 hTwo
    cD CuD.1 LID KDu KDu' continuous_const ⟨0, by simp⟩ (fun _ _ _ => rfl) (sat_zero u _ (by simp)) (sat_zero u' _ (by simp))
    (by simp [Multiset.mem_replicate]) (by simp [Multiset.mem_replicate])
  have CuD' : IsCuspidalFunction₂ (oH u u' ϖ ϖ' P (DD W a₁ b₁)) := by
    rw [funext eD']; exact cuspidal_sum_rightTranslate hb.avg m₀ _ cD CuD
  have LvD' := lev_sum C m₀ hm₀ LvD eD' cD' K1 K2
  obtain ⟨X, hX⟩ := exX hf1 Bs C M₀ hM₀.2.1
  have ety : Ety X (fun _ => 1) (oH u u' ϖ ϖ' P (DD W a₁ b₁)) := fun x hx g => by
    rw [one_mul]; exact LvD' x g ((hX x).1 hx)
  refine fun h => congrFun (hAB k A m h0 (oH u u' ϖ ϖ' P (DD W a₁ b₁)) X (fun _ => 1) M₀ (trivialChar_of_mem_iff_near hX) cD' CuD' LID' ety ?_) h
  intro φ hφ M 𝒰 L hCS hEt hL hMdl κ hK v hv F hMv a b
  by_cases hv0 : v = 0
  · subst hv0; simp [bd]
  have hCl := ((hCS.2 v hv).1).resolve_left hv0
  obtain ⟨hcv, hsame, -⟩ := id hCl
  choose β hβ0 hβ using fun w => hsp k w ⟨m, h0, φ, hφ⟩
  have fixK : ∀ v' ∈ 𝒰, ∀ w ∉ S, ∀ x ∈ KO w m, ∀ g, v' (g * finitePlaceEmbedding w x) = v' g := by
    intro v' hv' w hw x hx g
    have := hEt v' hv' (finitePlaceEmbedding w x) ((hX _).2 (near_K Bs C hM₀ hw hx)) g
    simpa using this
  have SatAll : ∀ v' ∈ 𝒰, ∀ w ∉ S, Sat w v' (β w) := by
    intro v' hv' w hw
    by_cases e : v' = 0
    · rw [e, BoundedContinuousFunction.coe_zero]
      exact sat_zero w _ (hβ w v hCl (fixK v hv w hw)).1
    · exact hβ w v' (((hCS.2 v' hv').1).resolve_left e) (fixK v' hv' w hw)
  rw [(hkil k m S u u' ϖ ϖ' p f f' P d (DD W a₁ b₁) v (β u) (β u') h0 hTwo cD CuD.1 LID KDu KDu' v.continuous ⟨‖v‖, v.norm_coe_le_norm⟩
    (fun γ g _ => hcv.inv γ g) (SatAll v hv u hTwo.off.1) (SatAll v hv u' hTwo.off.2.1) (hβ0 u) (hβ0 u')).2.2.2 a b]
  by_cases ht : (⟨m, h0, φ, hφ⟩ : Form k).IsTemperedAtAlmostAllPlaces
  · obtain ⟨E, σ, hFO, hE⟩ := hN φ hφ M 𝒰 L β κ ht hCS SatAll hL hMdl hK v hv F hMv
    have hom := (hb.om k m).lnd
    obtain ⟨hcB, hqB⟩ := hsum k m (-1) (rs (du W) b₁) hGB hNB
    have e : bd (fun h => DD W a₁ b₁ h * v h) (a + d * Real.log p) (b + d * Real.log p) = 0 :=
      GeneralLinearForms.Proofs₂.InverseTransposeChangeOfVariables.pair hb.right hzt hmel hom.1 (GeneralLinearForms.Proofs₂.UnipotentMeasureConjugation.logNormDet_invTranspose (hb.ln k))
        (fun γ g => by rw [hom.2.1, hom.2.2, zero_add]) (rs W a₁) (rs (du W) b₁) hGA hGB hNA hNB hcB hqB v hcv E σ hFO hE _ _
    rw [e, mul_zero]
  · rw [hunt k m S u u' ϖ ϖ' p f f' P d ⟨m, h0, v, hcv⟩ β hTwo hPr rfl (fun w hw => SatAll v hv w hw) fun hg => ht (temperedAE_of_same hsame hg),
      mul_zero, zero_mul]

end GeneralLinearForms.Proofs₂.DifferenceOfSumsFifthPart
