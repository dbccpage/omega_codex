import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ClassPreservation.UniformContinuityConvolution

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ClassPreservationContinuity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels

theorem cb {k : Type} [Field k] [NumberField k] {f : Form k} {w : G k f.n → ℂ} (h : w = 0 ∨ InCuspidalClass f w) : Continuous w ∧ ∃ C, ∀ g, ‖w g‖ ≤ C := by
  rcases h with rfl | ⟨h, -⟩
  · exact ⟨continuous_const, 0, fun g => by simp⟩
  · exact ⟨h.cont, h.bdd⟩

theorem main : ArchimedeanWhittakerIntegrals.St_hg → ElementAtInfinityEqProductOfParts → KernelOperatorPreservesClass → BumpProductPreservesClass := by
  intro hg hpj hcl k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M β hμ hβ v hv hL
  obtain ⟨ν, hH, -, -, hν⟩ := hg 𝕜 μ hμ f.n
  have hbc : ∀ i, Continuous fun x : GL (Fin f.n) 𝕜 => (β i x.val : ℂ) := fun i => (GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.admissibleKernel_of_compactSupport_matrix (μ := μ) (hβ i).1).1
  have key : ∀ l : List ι, ((l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) v = 0 ∨ InCuspidalClass f (l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) v)) ∧
      Lev Set.univ M (l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) v)) ∧
      ∀ i ∈ l, IsUniformlyContinuousAlongPlace A i (l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) v) := by
    intro l
    induction l with
    | nil => exact ⟨⟨Or.inr hv, hL⟩, fun i hi => absurd hi (List.not_mem_nil)⟩
    | cons j l ih =>
      rw [List.foldr_cons]
      generalize l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) v = W at ih ⊢
      obtain ⟨⟨hW, hLW⟩, hU⟩ := ih
      obtain ⟨hc, C, hC⟩ := cb hW
      refine ⟨?_, fun i hi => ?_⟩
      · rcases hW with rfl | hW
        · have e : cJ μ A j (fun x => (β j x.val : ℂ)) (0 : G k f.n → ℂ) = 0 := by
            funext g; rw [cJn hν]; simp
          rw [e]; exact ⟨Or.inl rfl, fun _ _ _ => rfl⟩
        · have := hcl k 𝕜 μ ι A f j _ hμ (GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.admissibleKernel_of_compactSupport_matrix (μ := μ) (hβ j).1) W hW
          exact ⟨this.1, this.2 M hLW⟩
      · by_cases hij : i = j
        · subst hij; exact U1 hν A (hbc i) (cpt_gl (hβ i).1) hc hC i
        · exact U2 hν A (hbc j) (cpt_gl (hβ j).1) hc hC hij (hU i ((List.mem_cons.1 hi).resolve_left hij))
  obtain ⟨⟨hW, hLW⟩, hU⟩ := key (Finset.univ : Finset ι).toList
  change (archKernelOperatorProd μ A β v = 0 ∨ InCuspidalClass f (archKernelOperatorProd μ A β v)) at hW
  change Lev Set.univ M (archKernelOperatorProd μ A β v) at hLW
  change ∀ i ∈ (Finset.univ : Finset ι).toList, IsUniformlyContinuousAlongPlace A i (archKernelOperatorProd μ A β v) at hU
  generalize archKernelOperatorProd μ A β v = W at hW hLW hU ⊢
  obtain ⟨hc, C, hC⟩ := cb hW
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup W hc C hC, rfl, ?_, hLW, ?_⟩
  · rcases hW with rfl | hW
    · exact Or.inl (by ext g; rfl)
    · exact Or.inr hW
  have T := uniform_continuity_list_prod A W (fun i => hU i (Finset.mem_toList.2 (Finset.mem_univ i))) (Finset.univ : Finset ι).toList
  have E : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 (1 : GL (Fin f.n) (RankinSelbergDefinitions.EE k)), ∀ g, ‖W (g * jE x) - W g‖ ≤ ε := by
    intro ε hε
    have t : Tendsto (fun (x : GL (Fin f.n) (RankinSelbergDefinitions.EE k)) (i : ι) => A.gI i x) (𝓝 1) (𝓝 1) := by
      have := (continuous_pi fun i => placeProjection_continuous (n := f.n) A i).tendsto 1
      have e : (fun i : ι => A.gI i (1 : GL (Fin f.n) (RankinSelbergDefinitions.EE k))) = 1 := funext fun i => map_one _
      rwa [e] at this
    filter_upwards [t.eventually (T ε hε)] with x hx g
    rw [hpj k 𝕜 ι A f.n x]; exact hx g
  refine continuous_iff_continuousAt.2 fun x0 => Metric.tendsto_nhds.2 fun ε hε => ?_
  have t2 : Tendsto (fun x => x0⁻¹ * x) (𝓝 x0) (𝓝 1) := by
    have := (continuous_const_mul x0⁻¹).tendsto x0
    rwa [inv_mul_cancel] at this
  filter_upwards [t2.eventually (E (ε / 2) (half_pos hε))] with x hx
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun g => ?_) (half_lt_self hε)
  rw [dist_eq_norm]
  show ‖W (g * jE x) - W (g * jE x0)‖ ≤ _
  have := hx (g * jE x0)
  rwa [mul_assoc, ← map_mul, mul_inv_cancel_left] at this

end GeneralLinearForms.Proofs₂.ClassPreservationContinuity
