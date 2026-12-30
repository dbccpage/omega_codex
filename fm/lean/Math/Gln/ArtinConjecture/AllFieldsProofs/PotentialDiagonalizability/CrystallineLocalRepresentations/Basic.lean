import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.CrystallineOpenSubgroup

theorem exists_hodgeTateType_of_crystalline_family {p : ℕ} [Fact p.Prime] {n : ℕ} (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p)
    (hj : PadicHodge.Ind j P) (fd : FiniteDimensional ℚ k) (H : Subgroup (PadicHodge.Γ p)) (hH : PadicHodge.localGaloisComap j k P = H)
    (X : Type) (r : X → PadicHodge.LRep p n) (σ : X → AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)) (Mw : PadicHodge.Γ p → Multiset ℤ)
    (hC : ∀ x, ∀ s ∈ H, AutomorphyLiftingStatement.gen (σ x) (PadicHodge.res j s) = r x s)
    (hr : ∀ x, PadicHodge.Crys H (r x) ∧ PadicHodge.DeR H (r x) ∧ ∀ γ, PadicHodge.HasHT H (r x) γ (Mw γ)) :
    ∃ h : LocalLiftingRing.HodgeTateWeightFamily p, ∀ x, PadicHodge.D.S k k P h (σ x) := by
  subst hH
  have hL := PadicHodge.local_admissibility_laws p
  have R := fun x => PadicHodge.local_properties_restrict_iso hL (H := PadicHodge.localGaloisComap j k P) (ρ := r x) (ρ' := PadicHodge.localPullbackRep j (σ x)) (X := 1)
    (hr x).1.1.1 le_rfl fun g hg => by simpa [PadicHodge.localPullbackRep] using hC x g hg
  have inj : Function.Injective fun γ : PadicHodge.Γ p => (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j := fun a b e =>
    LarsenPink.res_inj j (AlgEquiv.ext fun z => j.injective (by
      rw [PadicHodge.res_spec, PadicHodge.res_spec]; exact RingHom.congr_fun e z))
  refine ⟨fun j' => Mw (Function.invFun (fun γ : PadicHodge.Γ p => (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) j'), fun x => ?_⟩
  refine ⟨PadicHodge.deRham_of_one_embedding hL hj fd ((R x).2.2.1 (hr x).2.1) fun γ => ?_, PadicHodge.cris_one hL hj fd ((R x).1 (hr x).1)⟩
  show PadicHodge.HasHT _ _ γ (Mw (Function.invFun (fun γ : PadicHodge.Γ p => (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j)
    ((fun γ : PadicHodge.Γ p => (γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) γ)))
  rw [Function.leftInverse_invFun inj γ]
  exact (((R x).2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ (hr x).2.1)).2 _ _).1 ((hr x).2.2 γ)

end ArtinAllFieldsProofs.CrystallineOpenSubgroup
