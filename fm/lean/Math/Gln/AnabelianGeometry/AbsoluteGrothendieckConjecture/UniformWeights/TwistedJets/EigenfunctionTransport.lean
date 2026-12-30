import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJetStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.ClosedSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Independence

namespace AbsoluteGrothendieck.UniformWeights.TwistedJets
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.UniformWeights.Jet

theorem comp_mem_Pj_of_continuous {V : Type} [Group V] [TopologicalSpace V] (c : V →* V) (hc : Continuous c) (j : ℕ)
    (φ : V → ℂ_[p]) (hφ : φ ∈ ContinuousKilledByDifferences p (V := V) j) : (fun v => φ (c v)) ∈ ContinuousKilledByDifferences p (V := V) j := by
  refine ⟨hφ.1.comp hc, fun l hl y => ?_⟩
  simp only [map_mul]
  rw [dif_comp_monoidHom₂ c l fun z => φ (z * c y)]
  exact hφ.2 _ (by simpa using hl) _

theorem j2_tr {H : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] (ρ ρ2 : H →* MulAut V)
    (f f' g g' : H → V) (c : V ≃* V) (hc : Continuous c) (hc' : Continuous c.symm)
    (h : Near p H fun σ => ∀ v, c (f σ * ρ σ v * (f' σ)⁻¹) = g σ * ρ2 σ (c v) * (g' σ)⁻¹) (j : ℕ)
    (hS : SpT p ρ f f' j) : SpT p ρ2 g g' j := by
  obtain ⟨H1, o1, l1, hsp⟩ := hS
  obtain ⟨H2, o2, -, h2⟩ := h
  refine ⟨H1 ⊓ H2, by rw [Subgroup.coe_inf]; exact o1.inter o2, inf_le_left.trans l1, fun φ hφ => ?_⟩
  have h0 := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] c.symm)
    (hsp _ (comp_mem_Pj_of_continuous p c.toMonoidHom hc j φ hφ))
  rw [Submodule.map_span] at h0
  have e : LinearMap.funLeft ℂ_[p] ℂ_[p] c.symm (fun v => φ (c.toMonoidHom v)) = φ := by
    funext v
    simp [LinearMap.funLeft_apply]
  rw [e] at h0
  refine Submodule.span_mono ?_ h0
  rintro _ ⟨ψ, ⟨hψ, k, hk⟩, rfl⟩
  refine ⟨comp_mem_Pj_of_continuous p c.symm.toMonoidHom hc' j ψ hψ, k, fun σ hσ v => ?_⟩
  obtain ⟨u, rfl⟩ := c.surjective v
  simp only [LinearMap.funLeft_apply]
  rw [← h2 σ hσ.2 u, c.symm_apply_apply, c.symm_apply_apply]
  exact hk σ hσ.1 u

section
variable {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem j2_germ (ρ : H0 →* MulAut F) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hA : isJointlyContinuousAction p H0 F ρ)
    (N : Subgroup F) (hN : IsOpen (N : Set F)) (h : H1 ≤ H0) (hH1 : IsOpen (H1 : Set (padicInertiaSubgroup p)))
    (ρ1 : H1 →* MulAut N) (he : ∀ (σ : H1) (v : N), ((ρ1 σ v : N) : F) = ρ ⟨σ, h σ.2⟩ v)
    (f : H0 → F) (hf : Continuous f) (hm : ∀ σ τ, f (σ * τ) = f σ * ρ σ (f τ)) :
    ∃ fN : H1 → N, Coc p ρ1 fN ∧ Near p H1 fun σ => (fN σ : F) = f ⟨σ, h σ.2⟩ := by
  classical
  let S := AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences.cocycleCongruenceInertia p ρ f hm N ⊓ H1
  have hS : IsOpen (S : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact (AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences.cocycleCongruenceInertia_open p ρ hA hH0 f hf hm N hN).inter hH1
  let fN : H1 → N := fun σ => if hσ : f ⟨σ, h σ.2⟩ ∈ N then ⟨_, hσ⟩ else 1
  have e : ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ S → (fN σ : F) = f ⟨σ, h σ.2⟩ := fun σ hσ => by
    have := (AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences.cocycleCongruenceInertia_mem p ρ f hm N ⟨σ, h σ.2⟩ hσ.1).2
    simp only [fN, dif_pos this]
  refine ⟨fN, ⟨S, hS, inf_le_right, ?_, fun σ τ hσ hτ => Subtype.ext ?_⟩, S, hS, inf_le_right, e⟩
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (hf.comp (continuous_subtype_val.subtype_mk fun σ : H1 => h σ.2)).continuousOn.congr e
  · rw [e (σ * τ) (S.mul_mem hσ hτ), Subgroup.coe_mul N, he, e σ hσ, e τ hτ]
    exact hm ⟨σ, h σ.2⟩ ⟨τ, h τ.2⟩

open scoped Classical in
def j2_E (N : Subgroup F) (d : F) : (N → ℂ_[p]) →ₗ[ℂ_[p]] (F → ℂ_[p]) where
  toFun ψ := fun y => if h : y * d⁻¹ ∈ N then ψ ⟨_, h⟩ else 0
  map_add' ψ ψ' := by funext y; by_cases h : y * d⁻¹ ∈ N <;> simp [h]
  map_smul' c ψ := by funext y; by_cases h : y * d⁻¹ ∈ N <;> simp [h]

theorem j2_E_pos (N : Subgroup F) (d : F) (ψ : N → ℂ_[p]) (y : F) (h : y * d⁻¹ ∈ N) :
    j2_E p N d ψ y = ψ ⟨_, h⟩ := dif_pos h
theorem j2_E_neg (N : Subgroup F) (d : F) (ψ : N → ℂ_[p]) (y : F) (h : y * d⁻¹ ∉ N) :
    j2_E p N d ψ y = 0 := dif_neg h

theorem j2_E_mem (N : Subgroup F) (hN : IsOpen (N : Set F)) (d : F) (j : ℕ) (ψ : N → ℂ_[p])
    (hψ : ψ ∈ ContinuousKilledByDifferences p (V := N) j) : j2_E p N d ψ ∈ funsKilledByDiffs p N j := by
  have hd : Continuous fun y : F => y * d⁻¹ := continuous_id.mul continuous_const
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, fun l h1 h2 y => ?_⟩
  · by_cases h : y * d⁻¹ ∈ N
    · refine ContinuousOn.continuousAt (s := {y : F | y * d⁻¹ ∈ N}) ?_ ((hN.preimage hd).mem_nhds h)
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hψ.1.comp ((hd.comp continuous_subtype_val).subtype_mk fun y => y.2)).congr
        fun y => (j2_E_pos p N d ψ y.1 y.2).symm
    · refine (continuousAt_const (y := (0 : ℂ_[p]))).congr (Filter.mem_of_superset
        (((N.isClosed_of_isOpen hN).isOpen_compl.preimage hd).mem_nhds h) fun y hy => ?_)
      exact (j2_E_neg p N d ψ y hy).symm
  · obtain ⟨l', rfl⟩ := exists_eq_map_subtype_of_forall_mem N l h1
    rw [← dif_comp_monoidHom₂ N.subtype l' fun z => j2_E p N d ψ (z * y)]
    by_cases h : y * d⁻¹ ∈ N
    · rw [← hψ.2 l' (by simpa using h2) ⟨_, h⟩]
      congr 1
      funext z
      have : N.subtype z * y * d⁻¹ ∈ N := by rw [mul_assoc]; exact N.mul_mem z.2 h
      rw [j2_E_pos p N d ψ _ this]
      congr 1
      exact Subtype.ext (mul_assoc _ _ _)
    · rw [← dif_fun_zero₂ (A := ℂ_[p]) l']
      congr 1
      funext z
      refine j2_E_neg p N d ψ _ fun h' => h ?_
      rw [mul_assoc] at h'
      exact (N.mul_mem_cancel_left z.2).1 h'

theorem j2_res_mem (N : Subgroup F) (d : F) (j : ℕ) (φ : F → ℂ_[p]) (hφ : φ ∈ funsKilledByDiffs p N j) :
    (fun z : N => φ (z * d)) ∈ ContinuousKilledByDifferences p (V := N) j := by
  refine ⟨hφ.1.comp (continuous_subtype_val.mul continuous_const), fun l hl y => ?_⟩
  have := dif_comp_monoidHom₂ N.subtype l fun z => φ (z * (y * d))
  rw [hφ.2 (l.map N.subtype) (by simp only [List.mem_map]; rintro _ ⟨v, -, rfl⟩; exact v.2) (by simpa using hl)] at this
  simpa [mul_assoc] using this

end

end
end AbsoluteGrothendieck.UniformWeights.TwistedJets
