import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.SatakeParameters.TranslateProducts
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.Integrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

theorem main : AdelicBasicFactsHold → NumberFieldPlaces.St_q3 → SatakeSystems.St_Hts → RankinSelbergIntegrals.St_herm → HeckePolynomialsAreTranslateSums → St_opc → IsobaricHeckePolynomialOnePlace → IsobaricHeckePolynomialTwoPlaces → EigenvectorFromZeros.TranslateSumWeightVector → RankinSelbergIntegrandIntegrable → RankinSelbergIntegralZeros → PairingVanishingFromProducts := by
  intro K q3 Hts herm peR opc kil1 kil2 ws m5i m4 k _ _ _ _ J c S T u₀ δ ϖ₀ M a l E α Θ Θβ aw v u₁ u₂ u₃ p p' f₂ f₃ P₁ d₁ P₂ d₂ ϖ ϖ₁ ϖ₂ ϖ₃ Q X M₂
    hP hV hC ha hϖ hϖ1 hϖ2 hϖ3 hl hE hRb hlt hNz hX hB hD hVan hHB g hg h0 φ hφ β hPure hβ
  subst hX
  obtain ⟨vT, u2T, u3T, vu2, vu3, u23⟩ := hC.vT
  have cm := K.cmp
  have hq : ∀ w : Pl k, 1 < q w := fun w => by have := (K.q1 k).1 w; linarith
  have nT : ∀ u ∈ T, u ≠ u₁ := fun u hu e => hC.u1 (e ▸ hV.sub hu)
  obtain ⟨μ₁, s₁, e₁⟩ := (peR k (J + 1) v u₂ ϖ ϖ₂ hϖ hϖ2 vu2).1 P₁
  obtain ⟨μ₂, s₂, e₂⟩ := (peR k (J + 1) u₂ u₃ ϖ₂ ϖ₃ hϖ2 hϖ3 u23).2 P₂
  have E2 : op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ = act μ₂ Θ := (e₂ Θ (hV.kH u₂ u2T) (hV.kH u₃ u3T)).2.2
  have kQ : ∀ u ∈ T, ∀ F : G k (J + 1 + 1) → ℂ, IsSmallerCompactInvariant u F → IsSmallerCompactInvariant u (opQ u₁ ϖ₁ Q F) := fun u hu F h => by
    rw [polynomialOperator_eq_act]; exact blockCompact_invariant_act cm (supportedInBlock_polynomialMeasure cm _ _ _) (by simpa using nT u hu) h
  have k2 : IsSmallerCompactInvariant v (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ) := by
    rw [E2]; exact blockCompact_invariant_act cm s₂ (by simp [vu2, vu3]) (hV.kH v vT)
  have E1 : op1 v ϖ P₁ (opQ u₁ ϖ₁ Q Θ) = act μ₁ (opQ u₁ ϖ₁ Q Θ) := (e₁ _ (kQ v vT _ (hV.kH v vT))).2
  have oc := opc k (J + 1) v u₁ u₂ u₃ ϖ ϖ₁ ϖ₂ ϖ₃ P₁ P₂ Q Θ hϖ hϖ2 hϖ3 (nT v vT) vu2 vu3 (nT u₂ u2T).symm (nT u₃ u3T).symm u23
    (hV.kH v vT) (hV.kH u₂ u2T) (hV.kH u₃ u3T)
  have n0 : ∀ u a, Sat u φ a → (0 : ℂ) ∉ a := fun u a h => sat_ne hφ.ne h
  have gv1 : ∀ u ∈ T, gv u g = 1 := fun u hu => hg.2 u (Finset.mem_insert_of_mem (hV.sub hu))
  by_cases hN : (β v).Nodup
  swap
  · left
    intro x y
    obtain ⟨bv, hbv⟩ := ex_fn (hβ v vT).1
    have h1 := kil1 k (J + 1) v ϖ P₁ d₁ _ g h0 φ hφ (β v) hϖ hC.h1 (hHB g hg).1 (kQ v vT _ k2) (gv1 v vT) hPure (hβ v vT) (n0 _ _ (hβ v vT)) x y
    have z : MvPolynomial.eval (fun i : Fin (J + 1) => (β v).esymm (i.val + 1)) P₁ = 0 := by
      rw [← hbv]; exact (hC.z1 bv).2 (not_inj (hbv ▸ hN))
    rw [z, mul_zero, zero_mul] at h1
    exact h1
  obtain ⟨S'', b, hS0, hoff, hPar, hbT, hb1⟩ := exPar q3 ⟨J + 1, h0, φ, hφ⟩ hPure.1 T β hβ (fun r => r = p ∨ r = p') (by
    rintro r (rfl | rfl)
    · exact ⟨hC.pp.1, fun u hu => hC.pp.2.2.2 u (Or.inl hu)⟩
    · exact ⟨hC.pp.2.1, fun u hu => hC.pp.2.2.2 u (Or.inr hu)⟩)
  have vS : v ∉ S'' := hoff v p (Or.inl rfl) hC.pp.2.2.1
  have u2S : u₂ ∉ S'' := hoff u₂ p' (Or.inr rfl) (mem_of_q u₂ hC.qq.2.2.1)
  have u3S : u₃ ∉ S'' := hoff u₃ p' (Or.inr rfl) (mem_of_q u₃ hC.qq.2.2.2)
  have H := Hts k S'' (hP S'' hS0) ⟨J + 1, h0, φ, hφ⟩ b hPar
  by_cases hT : (⟨J + 1, h0, φ, hφ⟩ : Form k).IsTemperedAtAlmostAllPlaces
  swap
  · left
    intro x y
    have hex : ∃ h : ℝ, h ≠ 0 ∧ h ∈ (b u₂).map (ht u₂) := by
      by_contra hall
      refine hT (Filter.eventually_cofinite.2 (S''.finite_toSet.subset fun w hw => ?_))
      by_contra hwS
      refine hw ⟨b w, hPar w hwS, fun z hz => ht_zero (hq w) (fun e => n0 _ _ (hPar w hwS) (e ▸ hz)) ?_⟩
      by_contra hne
      exact hall ⟨ht w z, hne, H w hwS u₂ u2S ▸ Multiset.mem_map_of_mem _ hz⟩
    obtain ⟨h, hh, hm2⟩ := hex
    have hm3 : h ∈ (b u₃).map (ht u₃) := H u₂ u2S u₃ u3S ▸ hm2
    rw [hbT u₂ u2T] at hm2
    rw [hbT u₃ u3T] at hm3
    obtain ⟨b2, hb2⟩ := ex_fn (hβ u₂ u2T).1
    obtain ⟨b3, hb3⟩ := ex_fn (hβ u₃ u3T).1
    have p2 := pair (b := b2) (hq u₂) hC.pp.2.1.pos hC.qq.2.2.1 (by rw [hb2]; exact n0 _ _ (hβ u₂ u2T))
      (by rw [hb2]; exact herm k ⟨J + 1, h0, φ, hφ⟩ u₂ _ (hβ u₂ u2T)) hh (by rw [hb2]; exact hm2)
    have p3 := pair (b := b3) (hq u₃) hC.pp.2.1.pos hC.qq.2.2.2 (by rw [hb3]; exact n0 _ _ (hβ u₃ u3T))
      (by rw [hb3]; exact herm k ⟨J + 1, h0, φ, hφ⟩ u₃ _ (hβ u₃ u3T)) hh (by rw [hb3]; exact hm3)
    have z := hC.z2 b2 b3 _ p2 p3
    rw [hb2, hb3] at z
    have h1 := kil2 k (J + 1) u₂ u₃ ϖ₂ ϖ₃ p' f₂ f₃ P₂ d₂ _ g h0 φ hφ (β u₂) (β u₃) hϖ2 hϖ3 u23 hC.qq.2.2.1 hC.qq.2.2.2 hC.h2 (hHB g hg).2
      (by rw [E1]; exact blockCompact_invariant_act cm s₁ (by simpa using vu2.symm) (kQ u₂ u2T _ (hV.kH u₂ u2T)))
      (by rw [E1]; exact blockCompact_invariant_act cm s₁ (by simpa using vu3.symm) (kQ u₃ u3T _ (hV.kH u₃ u3T)))
      (gv1 u₂ u2T) (gv1 u₃ u3T) hPure (hβ u₂ u2T) (hβ u₃ u3T) (n0 _ _ (hβ u₂ u2T)) (n0 _ _ (hβ u₃ u3T)) x y
    rw [z, mul_zero, zero_mul] at h1
    show bd (fun h => op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) (uh h * g) * φ h) x y = 0
    rw [oc.1]
    exact h1
  right
  refine ⟨hN, ?_⟩
  have EF : act (cv μ₁ μ₂) Θ = op1 v ϖ P₁ (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ) := by rw [act_convolution₂, ← E2]; exact (e₁ _ k2).2.symm
  obtain ⟨aw', hW⟩ := ws k J c S T u₀ δ ϖ₀ M a l Θ Θβ aw (cv μ₁ μ₂) hV
    (supportedInBlock_convolution s₁ s₂ (by simpa using vT) (by intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption)) ha
  rw [EF] at hW
  have norm1 : ∀ z ∈ b v, ‖z‖ = 1 := by
    have hfin : {w : Pl k | ¬ ∃ a, Sat w φ a ∧ ∀ z ∈ a, ‖z‖ = 1}.Finite := hT
    haveI := (K.q1 k).2.1
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (S'' ∪ T ∪ hfin.toFinset)
    simp only [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hw
    intro z hz
    refine ht_zero (hq v) (fun e => n0 _ _ (hPar v vS) (e ▸ hz)) ?_
    have h2 : ht v z ∈ (b w).map (ht w) := H v vS w hw.1.1 ▸ Multiset.mem_map_of_mem _ hz
    obtain ⟨z', hz', e⟩ := Multiset.mem_map.1 h2
    rw [← e]
    exact ht_one (hb1 w hw.1.2 hw.2 z' hz')
  have hk : ∀ x : G k (J + 1), ((nu u₁ ϖ₁ Q g).sum fun y e => e * op1 v ϖ P₁ (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ) (uh x * y)) =
      op1 v ϖ P₁ (opQ u₁ ϖ₁ Q (op2 u₂ u₃ ϖ₂ ϖ₃ P₂ Θ)) (uh x * g) := fun x => by rw [nu_sum, oc.2]
  have h1 := m4 k J v c S a l _ Θβ aw' E α φ hφ S'' b (nu u₁ ϖ₁ Q g) hW hl hE hRb hlt hNz hPure hT hS0 vS hPar (by rw [hbT v vT]; exact hN) norm1
    (nu_supp cm ϖ₁ Q hC.u1 hg) (fun σ => by
      simp only [hk]
      exact m5i k (J + 1) _ φ h0 hB hD hVan hφ.cont hφ.bdd g hg σ)
  simp only [hk] at h1
  rw [hbT v vT] at h1
  exact h1

end GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters
