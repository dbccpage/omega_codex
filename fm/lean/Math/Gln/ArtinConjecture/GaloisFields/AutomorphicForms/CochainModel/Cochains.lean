import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.GaloisStability
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CochainModel.CochainMembership
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison ArtinGaloisProofs.CochainGaloisStability
theorem ArtinGalois.HarmonicFormComparison.cochGOf_holds : ArtinGalois.HarmonicFormComparison.CochGOf := by
  unfold ArtinGalois.HarmonicFormComparison.CochGOf
  intro hSp hRho hInf hPhi B D j wt V _ _ σ ρi hwt hext U Uw S f hn hlev hsph hinv g α Ah J ψ hgd gK a hga i
  have key : ∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) i, GaloisActionOnCochains D i gK (AhA D g a) J ω ∈ Coch D j ρi U (hn ▸ f.φ) i := by
    intro ω hω
    obtain ⟨h1, h2, h3, h4⟩ := (mem_coch D j ρi U _ i ω).mp hω
    refine (mem_coch D j ρi U _ i _).mpr ⟨?_, ?_, ?_, ?_⟩
    · rintro X ⟨m, hm⟩
      have h0 : ω (fun m ι => X m (ι.comp gK)) = 0 := h1 _ ⟨m, fun ι => hm (ι.comp gK)⟩
      funext x
      rw [galoisTransport_apply_comp, h0]
      simp
    · intro X ℓ
      exact hSp D U σ f hn hsph hinv g α Ah J ψ hgd gK a hga _ (h2 (fun m ι => X m (ι.comp gK)) (ℓ.comp J))
    · intro X u hu h x hh
      rw [galoisTransport_apply_comp, galoisTransport_apply_comp, map_mul]
      exact congrArg J (h3 _ (Ah u) ((hgd.2.2.2.1 u).mp hu) _ _ (hga.2.2.2 u h hh))
    · intro k hk h hh X x
      have hk' : InUnitaryCompactSubgroup D (fun ι => k (ι.comp gK)) := fun ι => ⟨(hk (ι.comp gK)).1, (hk (ι.comp gK)).2⟩
      have hi := hInf D j U σ g α Ah J ψ hgd gK a hga k h hh
      rw [galoisTransport_apply_comp, galoisTransport_apply_comp, map_mul]
      have e := h4 _ hk' _ hi (fun m ι => X m (ι.comp gK)) (AhA D g a x)
      rw [← hRho D j U σ ρi hext g α Ah J ψ hgd gK a hga k]
      exact congrArg J e
  refine ⟨key, fun ω hω => ?_⟩
  obtain ⟨hc, hz⟩ := Submodule.mem_inf.mp hω
  refine Submodule.mem_inf.mpr ⟨key ω hc, ?_⟩
  intro X m c hX
  have hP := hPhi D j g gK hgd.1.1 hga.1
  have h0 : ω (fun m ι => X m (ι.comp gK)) = 0 := by
    by_cases hg : g ∈ DworkFamily.St.Gal B.E
    · refine hz _ m c ?_
      funext ι
      have := congrFun hX (ι.comp gK)
      simp only [zV, Pi.smul_apply] at this ⊢
      rw [this]
      have h := hP ι
      by_cases h' : Phi D j ι <;> simp_all
    · refine hz _ m (-c) ?_
      funext ι
      have := congrFun hX (ι.comp gK)
      simp only [zV, Pi.smul_apply] at this ⊢
      rw [this]
      have h := hP ι
      by_cases h' : Phi D j ι <;> simp_all
  funext x
  show GaloisActionOnCochains D i gK (AhA D g a) J ω X x = 0
  rw [galoisTransport_apply_comp, h0]
  simp
