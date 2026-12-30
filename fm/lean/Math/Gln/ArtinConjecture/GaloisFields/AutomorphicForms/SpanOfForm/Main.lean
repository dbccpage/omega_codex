import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.Induction
set_option autoImplicit false
open NumberField DworkFamily.St

namespace ArtinGaloisProofs.B3span

theorem isCuspForm_of_mem_spanOfForm {K : Type} [Field K] [NumberField K] {n : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n) (hE : RamanujanSelberg.IsAdelicModelComparison e)
    {φ ψ : RamanujanSelberg.G K n → ℂ} (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (hR : ArtinGalois.AutomorphyLiftingGlobalData.Rel e φ π) (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) (hψ0 : ψ ≠ 0) :
    RamanujanSelberg.IsCuspForm ψ := by
  have hmem : (fun g => ψ (e.symm g)) ∈ π.1 := hR.1 ψ hψ
  have hB := RamanujanSelberg.isoB K n e hE
  have hCb : RamanujanSelberg.Cb (fun g => ψ (e.symm g)) := by
    refine ⟨(continuous_of_mem_spanOfForm hψ).comp e.symm.continuous, fun γ g => ?_, fun z => ?_, ?_, ?_, ?_⟩
    · show ψ (e.symm (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K (Fin n) γ * g)) = ψ (e.symm g)
      rw [← hB.1 γ, map_mul, e.symm_apply_apply]
      exact left_invariant_of_mem_spanOfForm hψ γ _
    · obtain ⟨ω, hω⟩ := AutomorphicRepresentationsGL.Cusp.exists_cc π
      exact ⟨ω.χ z, fun g => hω _ hmem z g⟩
    · obtain ⟨C, hC⟩ := bounded_of_mem_spanOfForm hψ
      exact ⟨C, fun g => hC _⟩
    · obtain ⟨_, μ, D, _, _, hCR⟩ := π.2
      exact (hCR.1.1 (Submodule.mem_map_of_mem hmem)).2.2.2
    · intro h
      apply hψ0
      funext g
      have := congrFun h (e g)
      simpa using this
  have := RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom K n e _ hE hCb
  simpa using this

end ArtinGaloisProofs.B3span

theorem ArtinGalois.GL.f_span_holds : ArtinGalois.GL.F_span := by
  unfold ArtinGalois.GL.F_span ArtinGalois.GL.SmoothEigenvectorAmongTranslates
  intro hTC k _ _ n φ ψ v H χ hn hφc hφs hφo _ hHc hψ hψ0 hψo hψe
  obtain ⟨e, hE⟩ := RamanujanSelberg.exists_adelicModelComparison k n
  obtain ⟨π, _, hR⟩ := (hTC k n e hn hE).1 φ hφc hφs
  have hψc : RamanujanSelberg.IsCuspForm ψ := ArtinGaloisProofs.B3span.isCuspForm_of_mem_spanOfForm e hE π hR hψ hψ0
  obtain ⟨π', _, hL'⟩ := RamanujanSelberg.down k ⟨n, hn, ψ, hψc⟩
  obtain ⟨π₁, _, hL₁⟩ := RamanujanSelberg.down k ⟨n, hn, φ, hφc⟩
  obtain ⟨y'', hy'', hA''⟩ := hL'.1 v hψo
  obtain ⟨y, hy, hA⟩ := hL₁.1 v hφo
  have heig : ∀ h ∈ H, (π'.loc v).π h y'' = χ h • y'' := by
    intro h hh
    have key := hA'' Bool (fun b => if b then 1 else -χ h) (fun b => if b then h else 1) (by
      intro x
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, map_one, mul_one, one_mul]
      show ψ (x * RamanujanSelberg.finitePlaceEmbedding v h) + -χ h * ψ x = 0
      rw [hψe h hh x]; ring)
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, map_one, one_smul, Module.End.one_apply, neg_smul] at key
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact key)
  have hsat : ∀ᶠ u in Filter.cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π₁ u := by
    filter_upwards [hφs, ArtinGaloisProofs.B3span.eventually_satake_of_mem_spanOfForm hψ] with u ⟨a, ha⟩ hu
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n ψ π' u hL').1 a (hu a ha)).2,
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k n φ π₁ u hL₁).1 a ha).2]
  obtain ⟨eI, heI⟩ := (RamanujanSelberg.strongMultiplicityOneSatake_holds k n π' π₁ hn hsat v).1
  have hgood : (π₁.loc v).Good := (RamanujanSelberg.satakeLocalComponentProperties_holds k n π₁ v).1
  refine ArtinGaloisProofs.B3span.lift hφo hgood hy hA H hHc χ (y' := eI y'') ?_ ?_
  · simpa using hy''
  · intro h hh
    rw [← heI, heig h hh, map_smul]
