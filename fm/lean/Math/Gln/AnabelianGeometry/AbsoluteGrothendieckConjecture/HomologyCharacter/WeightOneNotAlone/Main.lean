import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SplitCase
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.WeightOneNotAlone.DeepSubgroupEstimate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.WeightOneNotAlone.MagnusCommutatorHeisenbergFunction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.WeightOneNotAlone.CommutatorDerivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusSeriesIdentities.FreeBasis.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.SenOperatorExistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.FunctionAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.Naturality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.FiniteFunctions.WeightCovectors

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tw_pull_top {G F : Type} [Group G] [TopologicalSpace G] [Group F] [TopologicalSpace F]
    (pr : G →* F) (φ : F → ℂ_[p]) :
    tw_pull p pr ⊤ (fun y : (⊤ : Subgroup F) => φ y) = fun y : G => φ (pr y) :=
  funext fun y => tw_pull_in p pr ⊤ _ (Subgroup.mem_top (pr y))

theorem tw_main : AbsoluteGrothendieck.CharacterOnH2FromWeights.Two_Cut p := by
  intro hL hN H0 F _ _ _ _ _ _ ρ g a b hG hS hOne
  obtain ⟨p2, hH0, hP, hSf, hA, hG1⟩ := hG
  obtain ⟨G, _, _, _, _, _, _, gen, pr, ρt, hPG, hfree, hc, hs, hker, -, -, hAt, hequ⟩ :=
    hL H0 F ρ g a b hH0 hP hS hA
  have hB : IsFreeProPContinuousAction p H0 G ρt (surfaceBasisTop gen) := ⟨p2, hH0, hPG, hfree, hAt⟩
  obtain ⟨hFn, hnrm⟩ := hN H0 G ρt _ _ hB
  obtain ⟨μ, hμ⟩ := MagnusFoxCusps.MagnusSeriesIdentities.magnusIdentityOne_freeBasis_holds p H0 G ρt _ _ hB
  obtain ⟨l, m, f, hl, hm, hf, h, x, y, hfc⟩ := magnus_exists_heisenberg_function_commutator_eq_one p hS.1 gen hμ pr hc hs hker
  have hE := SenOperatorExistence.ext_main p
  have hAL := FiniteFunctionAlgebra.alg_of p (SenOperatorExistence.ext_red p)
  have hWT := FiniteFunctionAlgebra.alg_wt_of p (SenOperatorExistence.ext_red p)
  obtain ⟨T, hT⟩ := hE p2 G (ac p ρt)
  have hio : Continuous (rankOneBaseCp p).ι := (rankOneBaseCp p).ι_cont
  have hto : IsOpen ((⊤ : Subgroup F) : Set F) := isOpen_univ
  have hFt : ∀ j : ℕ, ∀ e ∈ Pol p ((⊤ : Subgroup F).comap pr) j, e ∈ Fn p (ac p ρt) :=
    hFn _ inferInstance (hto.preimage hc)
  obtain ⟨hk1, hk2, hk3⟩ := tw_key p hWT p2 ρ ρt pr hc hequ hG1 T hT ⊤ hto
    (fun H k φ => hOne ⊤ H k φ hto) hFt
  rw [tw_pull_top p pr (fun _ => 1)] at hk2 hk3
  have hhom : ∀ e : F → ℤ_[p], Continuous e → (∀ u v : F, e (u * v) = e u + e v) →
      (fun z : G => padicIntToComplexPadic p (e (pr z))) ∈ Fn p (ac p ρt) ∧
        T (fun z : G => padicIntToComplexPadic p (e (pr z))) = fun z : G => padicIntToComplexPadic p (e (pr z)) := by
    intro e he hadd
    have h1 : isContinuousHomToCp p ⊤ (fun z : (⊤ : Subgroup F) => padicIntToComplexPadic p (e z)) :=
      ⟨hio.comp (he.comp continuous_subtype_val), fun u v => by
        simp only [Subgroup.coe_mul, hadd, padicIntToComplexPadic, map_add]⟩
    have h2 := hFt 3 _ (tw_pull_pol p pr hc ⊤ hto _ (fun _ => 0) (fun _ => 0) h1.1
      (fun u v => by rw [mul_zero, add_zero]; exact h1.2 u v) (fun _ _ => (add_zero _).symm))
    have h3 := hk1 _ h1
    rw [tw_pull_top p pr (fun z => padicIntToComplexPadic p (e z))] at h2 h3
    exact ⟨h2, h3⟩
  have hfF : (fun z : G => padicIntToComplexPadic p (f (pr z))) ∈ Fn p (ac p ρt) := by
    have h2 := hFt 3 _ (tw_pull_pol p pr hc ⊤ hto (fun z : (⊤ : Subgroup F) => padicIntToComplexPadic p (f z))
      (fun u => padicIntToComplexPadic p (l u)) (fun u => padicIntToComplexPadic p (m u)) (hio.comp (hf.comp continuous_subtype_val))
      (fun u v => by simp only [Subgroup.coe_mul, h.2.2, padicIntToComplexPadic, map_add, map_mul])
      (fun u v => by simp only [h.2.1, padicIntToComplexPadic, map_add]))
    rwa [tw_pull_top p pr (fun z => padicIntToComplexPadic p (f z))] at h2
  have hHs : tw_Hs (fun z : G => padicIntToComplexPadic p (l (pr z))) (fun z : G => padicIntToComplexPadic p (m (pr z)))
      (fun z : G => padicIntToComplexPadic p (f (pr z))) :=
    ⟨fun u v => by simp only [map_mul, h.1, padicIntToComplexPadic, map_add],
      fun u v => by simp only [map_mul, h.2.1, padicIntToComplexPadic, map_add],
      fun u v => by simp only [map_mul, h.2.2, padicIntToComplexPadic, map_add]⟩
  have hTc := tw_prod p hE hAL (FiniteFunctionAlgebra.senOperatorEquivariance_holds p) p2 ρt T hT _ _ _ hHs (hhom l hl h.1).1
    (hhom m hm h.2.1).1 hfF hk2 hk3 (hhom l hl h.1).2 (hhom m hm h.2.1).2 x y
  simp only [hfc, padicIntToComplexPadic, map_one, mul_one] at hTc
  obtain ⟨c0, hc0⟩ := hnrm T hT 3
  obtain ⟨k, hk, hkk⟩ := tw_real p c0
  obtain ⟨N, hNn, hNo, hmem, hbd⟩ := hc0 k
  have hadd : ∀ e : G → ℤ_[p], IsHom p ⊤ e → ∀ u v : G, e (u * v) = e u + e v :=
    fun e he u v => he.2 u (Subgroup.mem_top _) v (Subgroup.mem_top _)
  have hkN : pr.ker ≤ N := fun v hv => (hmem v).2 fun e he => by
    have h0 := tw_R_le (l := e) (l' := fun _ => 0) (f := fun _ => 0)
      ⟨hadd e he, fun _ _ => (add_zero _).symm, fun _ _ => by simp⟩
      (continuousOn_univ.1 he.1) continuous_const continuous_const gen (fun i => by simp) v
      ((hker v).1 hv)
    rw [h0.1]; exact dvd_zero _
  have hcm : (N.map pr).comap pr = N := Subgroup.comap_map_eq_self hkN
  have hVo : IsOpen ((N.map pr : Subgroup F) : Set F) := by
    rw [← (Topology.IsQuotientMap.of_surjective_continuous hs hc).isOpen_preimage]
    show IsOpen (((N.map pr).comap pr : Subgroup G) : Set G)
    rw [hcm]; exact hNo
  obtain ⟨hv1, hv2, hv3⟩ := tw_key p hWT p2 ρ ρt pr hc hequ hG1 T hT (N.map pr) hVo
    (fun H j φ => hOne _ H j φ hVo) (by rw [hcm]; exact hFn N hNn hNo)
  have hdv : ∀ e : F → ℤ_[p], Continuous e → (∀ u v : F, e (u * v) = e u + e v) →
      ∀ u ∈ N.map pr, (p : ℤ_[p]) ^ k ∣ e u := by
    rintro e he ha _ ⟨v, hv, rfl⟩
    exact (hmem v).1 hv (fun z => e (pr z))
      ⟨(he.comp hc).continuousOn, fun u _ w _ => by simp only [map_mul, ha]⟩
  have hcN : x * y * x⁻¹ * y⁻¹ ∈ N := (hmem _).2 fun e he => by
    rw [tw_add_comm (hadd e he)]; exact dvd_zero _
  have hfin := one_le_max_mul_pow_neg_of_norm_bound p pr hc (N.map pr) hVo (OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP hSf _ hVo) T l m f hf h k
    (hdv l hl h.1) (hdv m hm h.2.1) hv1
    (by rw [(hAL p2 G (ac p ρt) T hT).2.2 _ hv2 _ hfF, hv3, zero_mul, zero_add])
    _ (Subgroup.mem_map_of_mem pr hcN) hfc hTc _ (by rw [hcm]; exact hbd)
  exact absurd hfin (not_le.2 (max_lt hk hkk))

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
