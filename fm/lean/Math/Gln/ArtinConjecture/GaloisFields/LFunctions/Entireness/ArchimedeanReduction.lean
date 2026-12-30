import Gln.ArtinConjecture.GaloisFields.LFunctions.Entireness.TowerDegree
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.entLocC
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par

theorem main (hCD : ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat)
    (hInf : ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (k k' L K : Fld) [NumberField k] [IsCMField k] [NumberField K] [NumberField L]
      (hS : Setting k k' L K) (Tw : Tower2 k), BaseField' k → ∃ M : ℕ, ∃ e₁ : ℕ, ∀ e ≥ e₁, ∀ t, IsMemberWithWeakBaseChange hS Tw e t →
      ∀ SK : RamanujanSelberg.RealIsobaricSum K, ArtinGalois.EntirenessBoundedConductor.IsBC (hS.le1.trans hS.le2) t SK → ∀ j, ArtinGalois.Aut.Sph (SK.f j).φ →
      ∀ φ, ArtinGalois.Par.OfForm r (SK.f j) φ → ∀ w hw, ∀ c ∈ φ.co w hw, c.2 = 0 ∧ c.1.natAbs ≤ M) :
    ArtinGalois.FamilyConductorBounds.EntLocC := by
  unfold ArtinGalois.FamilyConductorBounds.EntLocC
  intro _ _ _ _ hMS _ _ _ k k' L K _ _ _ _ hS T Tw hB _ a ε r hL Bv hBv hBn _
  obtain ⟨M, e₁, hM⟩ := hInf a ε r hL k k' L K hS Tw hB
  have hK := no_real (hS.le1.trans hS.le2)
  refine ⟨AllowedShiftMultisets (PossibleShifts (fun w => ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter Bv w.embedding)
    (fun w => ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter Bv (ComplexEmbedding.conjugate w.embedding)) M) (Tw.N * (T.d * Module.finrank ℚ k)),
    isAllowedGammaShifts_Gs _ _ _, e₁, ?_⟩
  intro e he t ht SK m c η SKp hc hBC hη _ Φ _ _
  have key : ∀ i, ∀ x ∈ sh (η i), x ∈ PossibleShifts (fun w => ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter Bv w.embedding)
      (fun w => ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter Bv (ComplexEmbedding.conjugate w.embedding)) M ∧ -(1 / 2 : ℝ) < x.re := by
    intro i x hx
    obtain ⟨w, hw, cη, hcη, rfl⟩ := mem_sh _ hx
    obtain ⟨φ, ψ, ψ', hφ, hψ, hD, hT⟩ := (hη i).2
    obtain ⟨-, -, -, hDc⟩ := hD
    rw [hT.2.2 w hw, hDc w hw] at hcη
    obtain ⟨ca, hca, hcd⟩ := Multiset.mem_bind.1 hcη
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hcd
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hd
    obtain ⟨h0, hMa⟩ := hM e he t ht SK hBC (c i) (hη i).1 φ hφ w hw ca hca
    obtain ⟨-, -, hCB⟩ := hCD K Bv hBv
    obtain ⟨hA1, hA2⟩ := hCB a ε r hL ψ hψ w hw
    have hx1 : b.2 + (b.1 : ℂ) / 2 ∈ ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter Bv w.embedding := by
      rw [hA1]; exact Multiset.mem_map_of_mem _ hb
    have hx2 : b.2 - (b.1 : ℂ) / 2 ∈ ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter Bv (ComplexEmbedding.conjugate w.embedding) := by
      rw [hA2]; exact Multiset.mem_map_of_mem _ hb
    obtain ⟨θ, hθ, hE⟩ := hMS a ε r hL K Bv ψ hBv hψ
    have hb2 := hE.2.2 w hw b hb
    have e1 : ca.2 + -b.2 + ((ca.1 + -b.1).natAbs : ℂ) / 2 = -b.2 + (((ca.1 - b.1).natAbs : ℕ) : ℂ) / 2 := by
      rw [h0, show ca.1 + -b.1 = ca.1 - b.1 from (sub_eq_add_neg _ _).symm]; ring
    refine ⟨?_, ?_⟩
    · rw [e1]; exact mem_possibleShifts _ _ M w b hx1 hx2 ca.1 hMa
    · rw [e1]
      have hn : (0 : ℝ) ≤ (((ca.1 - b.1).natAbs : ℕ) : ℝ) / 2 := by positivity
      have hre : (-b.2 + (((ca.1 - b.1).natAbs : ℕ) : ℂ) / 2).re = -b.2.re + (((ca.1 - b.1).natAbs : ℕ) : ℝ) / 2 := by
        simp
      rw [hre]
      have := (abs_le.1 hb2).2
      linarith
  refine ⟨∑ i, sh (η i), mem_allowedShiftMultisets ?_ ?_ ?_, fun u hu => ?_⟩
  · intro x hx
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
    exact (key i x hi).1
  · intro x hx
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
    exact (key i x hi).2
  · have hn : ∀ i, (η i).n = (SK.f (c i)).n * Bv.n := by
      intro i
      obtain ⟨φ, ψ, ψ', hφ, hψ, hD, hT⟩ := (hη i).2
      obtain ⟨-, -, -, hDc⟩ := hD
      obtain ⟨w0⟩ : Nonempty (InfinitePlace K) := inferInstance
      have hw0 : w0.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 (hK w0)
      have e1 := (η i).dimC w0 hw0
      rw [hT.2.2 w0 hw0, hDc w0 hw0, card_tensor_complexParameter, dualComplex, Multiset.card_map, φ.dimC, ψ.dimC] at e1
      obtain ⟨h1, -⟩ := hφ
      obtain ⟨h2, -⟩ := hψ
      rw [← e1, ← h1, ← h2]
    have hr := rank_eq (hS.le1.trans hS.le2) t SK hBC Tw.N (fun v => by
      obtain ⟨f, hf⟩ := ht.1
      rw [(hf.2.2.1 v).1, hf.1.1])
    have hle : ∑ i, (SK.f (c i)).n ≤ Tw.N := (sum_inj c hc (fun j => (SK.f j).n)).trans (le_of_eq hr)
    have h2 := two_card hK
    have h3 := deg_tower (hS.le1.trans hS.le2)
    rw [Multiset.card_sum]
    simp only [card_sh _ hK, hn]
    unfold ArtinGalois.TwistedNonvanishingTowers₂.Twist.d
    calc 2 * ∑ i, Fintype.card (InfinitePlace K) * ((SK.f (c i)).n * Bv.n)
        = (2 * Fintype.card (InfinitePlace K)) * Bv.n * ∑ i, (SK.f (c i)).n := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ (2 * Fintype.card (InfinitePlace K)) * Bv.n * Tw.N := Nat.mul_le_mul_left _ hle
      _ = _ := by rw [h2, ← h3, hBn]; ring
  · rw [show ∏ i, invLFactorInfinite (η i) (1 / 2 + u) = ((∑ i, sh (η i)).map fun m => (Gammaℂ (1 / 2 + u + m))⁻¹).prod from by
      rw [multiset_prod_map_finset_sum]
      exact Finset.prod_congr rfl fun i _ => invLFactorInfinite_eq _ hK _]
    exact gam_cancel _ u hu fun x hx => by
      obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
      exact (key i x hi).2

end ArtinGaloisProofs.entLocC
