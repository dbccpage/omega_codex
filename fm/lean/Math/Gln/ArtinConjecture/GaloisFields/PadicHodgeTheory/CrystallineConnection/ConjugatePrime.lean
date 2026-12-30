import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.ConjugateRepresentation
set_option autoImplicit false
open scoped Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.ConnectionConjugatePrime

theorem main (p n : ℕ) [Fact p.Prime] (k k' : Fld) (P : Ideal Zb) (s : G) (ρ ρ' σ σ' : Rep n (Ol p))
    (X X' : GL (Fin n) (Ol p)) (hA : ArtinGalois.Loc.IsPadicPlace p k P) (fd' : FiniteDimensional ℚ k')
    (hs : ∀ g ∈ loc k' (s • P), s⁻¹ * g * s ∈ loc k P)
    (e : ∀ g ∈ loc k' (s • P), σ g = X * ρ (s⁻¹ * g * s) * X⁻¹)
    (e' : ∀ g ∈ loc k' (s • P), σ' g = X' * ρ' (s⁻¹ * g * s) * X'⁻¹)
    (hC : ArtinGalois.Loc.Connect k P ρ ρ') : ArtinGalois.Loc.Connect k' (s • P) σ σ' := by
  have Kt := BreuilKisin.deformationRing_hypotheses_holds
  obtain ⟨fd, hm, hp⟩ := hA
  have t : LocalLiftingRing.At p k P := ⟨fd, hm, hp⟩
  have t' : LocalLiftingRing.At p k' (s • P) := ⟨fd', smul_max s hm, mem_smul s hp⟩
  obtain ⟨hr, h, E, R, ρu, I, q, S₁, S₂, oq⟩ := hC
  have hG := Kt.good (l := p) fd hm
  have hG' := Kt.good (l := p) fd' (smul_max s hm)
  have u := ArtinGaloisProofs.PotentialDiagonalizability.univ_congr (fun g hg => ((hr g hg).1).symm) q.univ
  have c0 : Conn (loc k P) (PadicHodge.D.S k k P h) ρ ρ' :=
    ((LocalLiftingRing.bridge Kt.a p n E _ ρ ρ' R ρu q.fd hG u).2.2 _ I q.quot).1 oq
  have c1 : Conn (loc k P) (PadicHodge.D.S k k P h) ρ (cj (X⁻¹ * X') ρ') := by
    refine Conn.choice Kt.a hG (X := 1) (fun τ Y r sτ => Kt.L.cj t r (isRep_conjRep₂ r Y) (iso_conjRep₂ Y τ).gen le_rfl fd sτ)
      (by rw [conjRep_one₂]; exact c0) fun g hg => ?_
    rw [LocalLiftingRing.red_conjRep₂]
    simp only [cj]
    rw [(hr g hg).1, (hr g hg).2]
    simp
  obtain ⟨hmc, hmd⟩ := Kt.L.move n p k k' P s t t' hs
  obtain ⟨h', -, hd⟩ := hmd h
  have c2 : Conn (loc k' (s • P)) (PadicHodge.D.S k' k' (s • P) h') σ σ' := by
    refine Kt.move hG hG' c1 X s hs (fun τ τ' r sτ eτ => ?_) e fun g hg => ?_
    · have rμ := isRep_move hs r
      have rτ' : IsRep (loc k' (s • P)) τ' := TensorProductLifting.IsRep.congr (isRep_conjRep₂ rμ X) eτ
      have sμ : PadicHodge.D.S k' k' (s • P) h' (fun g => τ (s⁻¹ * g * s)) := ⟨hd τ r sτ.1, hmc τ r sτ.2⟩
      exact Kt.L.cj t' rμ rτ' (AutomorphyLiftingStatement.Iso.gen ⟨X, eτ⟩) le_rfl fd' sμ
    · rw [e' g hg]
      simp only [cj]
      group
  have r1 : ∀ g ∈ loc k' (s • P), red σ g = 1 := fun g hg => by
    simp only [red, e g hg, map_mul, map_inv]
    rw [show Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol p)) (ρ (s⁻¹ * g * s)) = 1 from (hr _ (hs g hg)).1]
    group
  exact ArtinGaloisProofs.PotentialDiagonalizability.connect k' (s • P) h' σ σ' t' r1 (fun g hg => (c2.red_eq g hg).trans (r1 g hg)) c2

end ArtinGaloisProofs.ConnectionConjugatePrime

theorem ArtinGalois.AutomorphyLiftingGlobalData.connMove_holds : ArtinGalois.AutomorphyLiftingGlobalData.ConnMove := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.ConnMove
  intro p n _ k k' P s ρ ρ' σ σ' X X' hA fd' hs e e' hC
  exact ArtinGaloisProofs.ConnectionConjugatePrime.main p n k k' P s ρ ρ' σ σ' X X' hA fd' hs e e' hC
