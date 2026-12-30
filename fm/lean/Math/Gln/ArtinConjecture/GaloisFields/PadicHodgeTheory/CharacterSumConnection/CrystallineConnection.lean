import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.LocalToGlobal
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.IndependenceOfChoices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline

set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace ArtinGaloisProofs.ConnectingCharacterSums
noncomputable section

theorem crystallineConnection_deRham_hypotheses : LocalLiftingRing.LiftingRingHypotheses PadicHodge.D := LocalLiftingRing.liftingRingHypotheses_of_laws (PadicHodge.laws PadicHodge.local_admissibility_laws) BreuilKisin.kisin_potentially_crystalline_lifting_rings

variable {p : ℕ} [Fact p.Prime]

theorem over_one {n : ℕ} (E : LocalLiftingRing.Cf p) (K : Fld) (P : Ideal Zb) (fK : FiniteDimensional ℚ K) :
    LocalLiftingRing.Over E (loc K P) (fun _ => (1 : GL (Fin n) (kl p))) := by
  refine ⟨fun a _ b _ => by simp, ⟨K, fK, fun _ _ _ => rfl⟩, fun g _ i j => ?_⟩
  rw [Matrix.GeneralLinearGroup.coe_one, Matrix.one_apply]
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

theorem connect_of_similar_of_regular {n : ℕ} {K : Fld} {P : Ideal Zb} {ρ τ : Rep n (Ol p)}
    (t : LocalLiftingRing.At p K P) (s : LocalLiftingRing.simB PadicHodge.D n p K P ρ τ)
    (cρ : PadicHodge.D.cris n p K P ρ)
    (rρ : ∀ g ∈ loc K P, red ρ g = 1) (rτ : ∀ g ∈ loc K P, red τ g = 1)
    (hreg : ∀ w, PadicHodge.D.dR n p K P ρ w → LocalLiftingRing.Regular n P w) : ArtinGalois.Loc.Connect K P ρ τ := by
  have Q := crystallineConnection_deRham_hypotheses
  obtain ⟨k0, le0, f0, H⟩ := Q.sim_all s
  have rep : IsRep (loc K P) ρ := s.2.2.1
  obtain ⟨w, hw⟩ := Q.L.ex n p K P ρ t rep cρ
  have hG := Q.good (l := p) t.1 t.2.1
  obtain ⟨E, fE, lE⟩ := Q.lg p K P t.1
  obtain ⟨R, u, hu⟩ := Q.a.univEx p n E (loc K P) (fun _ => 1) fE hG (over_one E K P t.1)
  have hu' : LocalLiftingRing.IsUniv E (loc K P) (red ρ) R u := hu.congr fun g hg => (rρ g hg).symm
  have f2 : FiniteDimensional ℚ (k0 ⊔ K : Fld) := AutomorphyLiftingStatement.fd_sup f0 t.1
  obtain ⟨I2, q2, -, -⟩ := Q.K n p K P E (fun _ => 1) R u w t.1 t.2.1 t.2.2 fE lE hu (k0 ⊔ K) le_sup_right f2
  have oq := (H 1 E R u (fun g hg => by rw [LocalLiftingRing.conjRep_one₂, rτ g hg, rρ g hg]) fE hu').2 t.2.2 w (k0 ⊔ K) I2 hw
    le_sup_left f2 q2
  rw [LocalLiftingRing.conjRep_one₂] at oq
  have c2 : LocalLiftingRing.Conn (loc K P) (PadicHodge.D.S K (k0 ⊔ K) P w) ρ τ :=
    (((LocalLiftingRing.bridge Q.a) p n E (loc K P) ρ τ R u fE hG hu').2.2 _ I2 q2).1 oq
  obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c2
  have ce := LocalLiftingRing.connEq Q.a Q.gl Q.lg Q.K
  have crisZ : ∀ σ ∈ Z, PadicHodge.D.cris n p K P σ := fun σ hσ =>
    (ce n p K (k0 ⊔ K) P w σ ρ t le_sup_right f2 (LocalLiftingRing.Conn.of z1 z2 z3 hσ z4)).2 (hreg w hw) cρ
  have c3 : LocalLiftingRing.Conn (loc K P) (PadicHodge.D.S K K P w) ρ τ :=
    ⟨Z, z1, fun σ hσ => ⟨(z2 σ hσ).1, crisZ σ hσ⟩, z3, z4, z5⟩
  obtain ⟨IK, qK, -, -⟩ := Q.K n p K P E (fun _ => 1) R u w t.1 t.2.1 t.2.2 fE lE hu K le_rfl t.1
  exact ⟨fun g hg => ⟨rρ g hg, rτ g hg⟩, w, E, R, u, IK, ⟨fE, lE, hu, qK⟩, c3.S₁, c3.S₂,
    (((LocalLiftingRing.bridge Q.a) p n E (loc K P) ρ τ R u fE hG hu').2.2 _ IK qK).2 c3⟩

end
end ArtinGaloisProofs.ConnectingCharacterSums
