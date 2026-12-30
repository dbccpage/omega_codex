import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberShape.UnramifiedTempered
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberShape.SatakeDeterminant
open NumberField IsDedekindDomain Filter
open scoped Classical

set_option autoImplicit false
noncomputable section

theorem ArtinGalois.PAN.memShapeN_holds : ArtinGalois.PAN.MemShapeN := by
  unfold ArtinGalois.PAN.MemShapeN ArtinGalois.PW.MemShape
  intro hT hM k _ _ Tw n e hB hN t ht w hw
  obtain ⟨f, hf⟩ := ht
  obtain ⟨⟨hfn, -, hsph, hra, hcsd⟩, hwt, hsat, -⟩ := hf
  have tsat : ∀ u : RamanujanSelberg.Pl k, u ∉ Tw.S → RamanujanSelberg.Sat u f.φ (ArtinGalois.PW.satAt Tw t u) := fun u hu => by
    rw [ArtinGalois.PW.satAt, dif_pos hu]
    exact hsat ⟨u, hu⟩
  obtain ⟨π, ⟨hu, _, hc⟩, ⟨hra', -⟩, hs, hi⟩ := AutomorphyLifting.AdequacyTraceCongruence.model f hra hcsd
  have hn : 0 < f.n := by omega
  have hnorm : ∀ z ∈ ArtinGalois.PW.satAt Tw t w, ‖z‖ = 1 := by
    obtain ⟨τ⟩ : Nonempty (InfinitePlace k) := inferInstance
    exact ArtinGaloisProofs.memShape.regular_norm hT hM f hsph τ _ (hwt τ.embedding) (tsat w hw)
  have hcw : ArtinGalois.PW.conjOf w ∉ Tw.S := fun h => hw ((ArtinGaloisProofs.g1true.conjOf_mem_iff Tw w).1 h)
  have hinv : ArtinGalois.PW.satAt Tw t (ArtinGalois.PW.conjOf w) = (ArtinGalois.PW.satAt Tw t w).map (·⁻¹) := by
    obtain ⟨s1, e1⟩ := hs w _ (tsat w hw)
    obtain ⟨s2, e2⟩ := hs _ _ (tsat _ hcw)
    rw [← e1, ← e2]
    rw [ArtinGaloisProofs.g1true.conjOf_eq] at s2 ⊢
    exact ArtinGaloisProofs.memShape.dual_sat k hn π hu hc w s1 s2
  refine ⟨hnorm, hinv, fun hfix => ?_⟩
  rw [hfix] at hinv
  obtain ⟨s1, e1⟩ := hs w _ (tsat w hw)
  have hConj : UnitaryTraceFormula.IsConjugatePlace w w := by
    have h := ArtinGaloisProofs.g1true.isConjugatePlace_cv w
    rwa [← ArtinGaloisProofs.g1true.conjOf_eq, hfix] at h
  have hp : (ArtinGalois.PW.satAt Tw t w).prod = 1 := by
    rw [← e1]
    exact ArtinGaloisProofs.memShape.member_det k π hra' hc Tw.l (fun τ => hi τ _ (hwt τ)) Tw.conj w s1 hConj (hB w)
  have h0 : ∀ z ∈ ArtinGalois.PW.satAt Tw t w, z ≠ 0 := fun z hz h => by
    simpa [h] using hnorm z hz
  have hcard : Multiset.card (ArtinGalois.PW.satAt Tw t w) = 2 * n + 1 := by
    obtain ⟨-, -, hS, hMs⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k f.n π w
    obtain ⟨α, hα⟩ := hS.1 s1
    rw [← e1, show AutomorphicTensorProduct.sat (π.loc w) = RamanujanSelberg.satR π w from rfl, hMs α hα]
    simp [hfn, hN]
  exact ArtinGaloisProofs.memShape.pairs n _ hcard hinv.symm h0 hp
