import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.SmoothTransposeInverse

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterListDuality
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂

theorem main : ArchimedeanModels.CapelliOperatorRowDeterminant → ArchimedeanModels.PrincipalSeriesModelExists → St_cs → WhittakerAtOneNonvanishing → ReductionTheory.ReductionTheoryDef5 → GodementJacquet.St_iota → AdelicAnalysis.St_cusp → AdelicAnalysis.St_char → GammaMultiplicativity.DualSatakeParametersInverse → ArchimedeanConverse.LevelOfDualFunction → SatakeUniqueness.SatakeParametersUnique₂ → NumberFieldPlaces.St_q1 → ArchimedeanExponentsOfDual := by
  intro capR hmod hcs hnz hunim hiota hcusp hch hmir hzl hsatU hq1 k _ _ _ _ 𝕜 _ _ _ ι _ A μ f g L L' hμ hL hL' hd w
  have hf : Eigen f := hd.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
  have := (hq1 k).2.1
  obtain ⟨u₀, a₀, s1, s2⟩ := hd.exists
  have hn : f.n = g.n := by rw [← s1.1, ← s2.1, Multiset.card_map]
  obtain ⟨gn, gpos, gφ, gcusp⟩ := g
  simp only at hn
  subst hn
  have hct : Continuous (transposeInverse₃ : G k f.n → G k f.n) := (hunim k f.n).2.1
  obtain ⟨S, a, hp⟩ := eig_par hf
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs k f S a hp
  obtain ⟨L₁, _, κ, ⟨y₀, hy₀, hκ⟩, hm⟩ := hmod k 𝕜 μ ι A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hc0 : (((1 : ℤ) : 𝕜)) ≠ 0 := by simp
  choose F hF hF1 using fun j => hnz 𝕜 μ hμ f.n (((1 : ℤ) : 𝕜)) (L₁ j) hc0
  obtain ⟨v, hv𝒰, _, hSmA, hco⟩ := hm F hF
  have hv0 : v ≠ 0 := by
    intro e
    have t := hco y₀ 1 hy₀
    rw [e] at t
    have z : co (((1 : ℤ) : k)) 0 (⇑(0 : AdelicBoundedContinuous k f.n)) (y₀ * jE 1) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold co; rw [fourier_coeff_zero_eq_zero]; rfl
    rw [z] at t
    refine mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [map_one]; exact hF1 w
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, v g₀ ≠ 0 := by
    by_contra hc; push Not at hc
    exact hv0 (BoundedContinuousFunction.ext hc)
  obtain ⟨hcu, hsame, hlev⟩ := (hCS.2 v hv𝒰).1.resolve_left hv0
  have hcu' : IsCuspForm ((v : G k f.n → ℂ) ∘ transposeInverse₃) := by
    refine (hcusp k f.n _).2 (hcu.cont.comp hct) (hiota k f.n v hcu.cont ((hcusp k f.n v).1 hcu)) (fun z => ?_) ?_ ?_
    · obtain ⟨e, he⟩ := hcu.cen z⁻¹
      exact ⟨e, fun x => by show v (transposeInverse₃ (blockScalarDiagonal f.n z * x)) = e * v (transposeInverse₃ x); rw [transpose_inv_mul, GeneralLinearForms.Proofs₂.WhittakerTransposeInverse.transpose_inv_scalar, he]⟩
    · obtain ⟨C, hC⟩ := hcu.bdd
      exact ⟨C, fun x => hC _⟩
    · intro h0
      apply hcu.ne
      funext x
      have := congrFun h0 (transposeInverse₃ x)
      simpa [Function.comp, transpose_inv_transpose_inv] using this
  have hCl : InCuspidalClass (⟨f.n, gpos, gφ, gcusp⟩ : Form k) ((v : G k f.n → ℂ) ∘ transposeInverse₃) := by
    refine ⟨hcu', ?_, ?_⟩
    · refine (hd.and hsame).mono fun u ⟨⟨a, a1, a2⟩, ⟨b, b1, b2⟩⟩ => ⟨a.map (·⁻¹), a2, ?_⟩
      obtain rfl := hsatU k f u a b a1 b1
      refine hmir k f.n u v a b2 fun h0 => ?_
      obtain ⟨η, _, _, hat⟩ := (hch k).1 f
      have := (hat u a a1).2
      rw [Multiset.prod_eq_zero h0, norm_zero] at this
      exact zero_ne_one this
    · obtain ⟨M₂, m1, m2⟩ := hlev
      exact ⟨M₂, m1, hzl k f.n M₂ v m2⟩
  have i1 := (hL'.2 _ hCl w).2 (smooth_comp_transpose_inv A v hct hSmA)
  have i0 := (hL.2 v ⟨hcu, hsame, hlev⟩ w).2 hSmA
  have hg1 : v (transposeInverse₃ (transposeInverse₃ g₀)) ≠ 0 := by rw [transpose_inv_transpose_inv]; exact hg₀
  refine ⟨inf_uniq (jA A w) _ (transposeInverse₃ g₀) hg1 _ _ i1.1 (inf_t capR (jA A w) transposeInverse₃ transpose_inv_mul (transposeInv_jA A w) _ _ i0.1), ?_⟩
  have e := inf_uniq (jA A w) (fun x => conj (v (transposeInverse₃ x))) (transposeInverse₃ g₀) (by simpa using hg1) _ _ i1.2
    (inf_t capR (jA A w) transposeInverse₃ transpose_inv_mul (transposeInv_jA A w) (fun x => conj (v x)) _ i0.2)
  have e2 := congrArg (Multiset.map conj) e
  simp only [Multiset.map_map] at e2 ⊢
  have c1 : ∀ s : Multiset CharacterEntry, s.map (⇑conj ∘ ⇑conj ∘ rB 𝕜) = s.map (rB 𝕜) := fun s => Multiset.map_congr rfl fun z _ => by simp
  rw [c1] at e2
  rw [e2]
  exact Multiset.map_congr rfl fun z _ => by simp

end GeneralLinearForms.Proofs₂.ParameterListDuality
