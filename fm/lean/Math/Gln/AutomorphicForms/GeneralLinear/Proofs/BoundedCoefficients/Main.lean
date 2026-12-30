import Gln.AutomorphicForms.GeneralLinear.BoundedCoefficients.EigenvalueToEigenform
import Gln.AutomorphicForms.GeneralLinear.ExactTransfers.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.Conclusions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BoundedCoefficients_ends
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.TemperedEverywhere_ends

theorem main : AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_char → NumberFieldPlaces.St_q1 → LocalZetaFunction.EigenformClassNonempty → LocalZetaFunction.SatakeParametersUnique → RecurrencesAndSeparation.St_lvl → WhittakerRays.St_sph → TemperedEverywhere.FlatTypesOfWeakProducts → BoundedCoefficients.St_good → BoundedCoefficients.St_ptF → BoundedCoefficients.St_end → BoundedCoefficients.UEigenvalueOnEigenform → ExactTransfers.St_rep → BoundedCoefficients.St_bd := by
  intro adl chr hq clne sU lvl sph typ gd ptF en rU rep k _ _ hw h1
  suffices H : ∀ (f : Form k) δ, Bdd f δ → BdF f δ by
    rintro f δ (h | h)
    · exact H f δ h
    · obtain ⟨⟨n, hn, φ, hφ⟩, rfl, hE, h2, -⟩ := rep k f
      have b := H _ δ (h ⟨f.n, hn, φ, hφ⟩ rfl hE)
      refine fun v => ⟨fun hδ => ?_, fun a ha => (b v).2.1 a (h2 v a ha), fun i c hi hi' hU => ?_⟩
      · obtain ⟨ψ, p1, p2, p3⟩ := (b v).1 hδ
        exact ⟨ψ, p1, p2.mono fun u e a ha => e a (h2 u a ha), p3⟩
      · obtain ⟨g, e, hg, hU'⟩ := rU k f v i c hU
        exact e ▸ (H g δ (h g e hg) v).2.2 i c hi (e ▸ hi') hU'
  intro ⟨n, hn, φ, hφ⟩ δ hb v
  have := adl k
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have q1 : ∀ v : Pl k, 1 < q v := fun v => by have := (hq k).1 v; linarith
  have hE : Eigen ⟨m + 1, hn, φ, hφ⟩ := hb.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
  have h0 : 0 ≤ δ := by
    have := (hq k).2.1
    obtain ⟨u, a, ha, h⟩ := hb.exists
    obtain ⟨η, -, -, h2⟩ := (chr k).1 ⟨m + 1, hn, φ, hφ⟩
    have h3 : (a.map fun z => ‖z‖).prod = 1 := by rw [← (h2 u _ ha).2]; exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).symm
    by_contra hδ
    have h4 := Real.rpow_lt_one_of_one_lt_of_neg (q1 u) (not_le.1 hδ)
    have h5 : (a.map fun z => ‖z‖).prod ≤ (a.map fun _ => q u ^ δ).prod := Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) h
    rw [h3, Multiset.map_const', Multiset.prod_replicate, ha.1] at h5
    exact absurd (pow_lt_one₀ (Real.rpow_nonneg (by linarith [q1 u]) _) h4 m.succ_ne_zero) (not_lt.2 h5)
  have pt := ptF k v m δ φ hφ fun hm φ' w κ μ => gd k v m δ φ hφ φ' w κ μ hm hw h1 (typ k m hw h1) hb
  refine ⟨fun hδ => ?_, fun a ha z hz => ?_, fun i c hi hi' hU => ?_⟩
  · obtain ⟨ψ, hψ⟩ := clne k _ hE
    refine ⟨ψ, hψ.1, hψ.2.1.mono fun u ⟨b, b1, b2⟩ a ha => ?_, (en k v m δ φ hφ ψ h0 pt hψ).1 hδ⟩
    rw [sU k u _ φ a b hφ.ne ha b1]
    exact b2
  · have r := sph k v _ a hE ha z hz
    have := h1 v _ δ z hb r
    rw [ht, div_le_iff₀ (Real.log_pos (q1 v))] at this
    rwa [Real.le_rpow_iff_log_le (norm_pos_iff.2 r.1) (by linarith [q1 v])]
  · obtain ⟨ψ, hψ, -, -, h⟩ := lvl k v _ hE hU.1
    exact (en k v m δ φ hφ ψ h0 pt hψ).2 i c hi (Nat.lt_succ_iff.1 hi') (h i c hU)

theorem boundedCoefficients_of_hypotheses : WhittakerExponentBound.St_cS → ProductsFromTransfers.St_Ev → WhittakerExponentBound.St_t10 → WhittakerExponentBound.St_sol → WhittakerExponentBound.CMFieldGaloisOverTotallyReal → WhittakerExponentBound.St_deg1 → WhittakerExponentBound.ReachPrimeDegreeExtension → SaturatedPlaceSets.St_sat → TemperedEverywhere.ExponentBoundOfHeckeEigenvalueBound → TemperedEverywhere.ExponentBoundOfWeakInduction → BoundedCoefficients.St_bd → BoundedCoefficients.St_Bd := by
  intro cS Ev t10 sol cKG deg1 rch sat t1u t1 bd
  refine ⟨fun k _ _ hw hu => bd k hw (t1u k hu), fun h0 hA K _ _ hK => ?_, fun h0 hE K _ _ => ?_⟩
  · have up : ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L] [IsGalois k L], Reach k → (Module.finrank k L).Prime → WhittakerExponentBound.T1F k → WhittakerExponentBound.T1F L := by
      intro k L _ _ _ _ _ _ hk hp
      refine t1 k L fun f S b hb => ?_
      obtain ⟨N, S₁, S₂, -, h1, -, h2, h3⟩ := sets cS k L ∅ S
      obtain ⟨Y, hY⟩ := hA k L N S₁ S₂ hk hp h2.1 h2.2.1 h3.2.1 h2.2.2 h3.2.2 f b fun v hv => hb v fun e => hv (h1 e)
      exact ⟨Y, S₁.eventually_cofinite_notMem.mono hY⟩
    have tr : ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k], WhittakerExponentBound.T1F k := fun k _ _ _ _ v f δ α => t10 h0 k v f δ α
    have hC : WhittakerExponentBound.SolubleInductionHypothesis₂ K := by
      refine hK (fun k _ _ => WhittakerExponentBound.SolubleInductionHypothesis₂ k) (fun k _ _ hk => ⟨fun _ h1 _ => h1 k hk, fun L _ _ _ hL => ?_⟩)
        (sol (fun k _ _ => WhittakerExponentBound.SolubleInductionHypothesis₂ k) fun k L _ _ _ _ _ _ hd hk => ⟨rch k L hd hk.1, fun L' _ _ _ hL => ?_⟩)
      · rcases hk with hk | hk
        · have : IsTotallyReal L := IsTotallyReal.ofRingEquiv (RingEquiv.ofBijective _ (bij k L hL))
          exact @tr L _ _ _
        · obtain ⟨k0, _, _, _, _, hG, h2⟩ := cKG k
          obtain ⟨_, hGL, hd⟩ := deg1 k0 k L hL
          exact @up k0 L _ _ _ _ _ _ (fun _ h1 _ => h1 k0 (Or.inl inferInstance)) (by rw [hd, h2]; exact Nat.prime_two) (@tr k0 _ _ _)
      · obtain ⟨a, hG, hfr⟩ := deg1 k L L' hL
        rcases hd with h1 | hp
        · exact @hk.2 L' _ _ _ (hfr.trans h1)
        · exact @up k L' _ _ _ _ _ _ hk.1 (hfr ▸ hp) (@hk.2 k _ _ _ (Module.finrank_self k))
    refine bd K (wpr fun S => ?_) (@hC.2 K _ _ _ (Module.finrank_self K))
    obtain ⟨S', h1, h2⟩ := sat K S
    exact ⟨S', h1, (h0 K).2 hK S' h2⟩
  · have tow := Ev h0 (fun _ _ _ => True) ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩ hE
    refine bd K (wpr fun S => ?_) (t1 ℚ K (fun f S b hb => ?_) fun v f δ α => t10 h0 ℚ v f δ α)
    · obtain ⟨N, S₁, _, h1, -, -, h2, -⟩ := sets cS K K S ∅
      exact ⟨S₁, h1, tow.2.1 K trivial N S₁ h2⟩
    · obtain ⟨N, S₁, S₂, -, h1, -, h2, h3⟩ := sets cS ℚ K ∅ S
      obtain ⟨Y, hY⟩ := (hE ℚ K trivial trivial N S₁ S₂ h2 h3).2 f b fun v hv => hb v fun e => hv (h1 e)
      exact ⟨Y, S₁.eventually_cofinite_notMem.mono hY⟩

end GeneralLinearForms.Proofs₂.BoundedCoefficients_ends
