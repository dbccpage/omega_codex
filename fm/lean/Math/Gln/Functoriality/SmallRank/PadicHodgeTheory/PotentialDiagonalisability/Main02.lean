import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Realisation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TriangularMinors
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.RyserInterchange
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DiagonalPoint
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Units
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.OrdinaryLifts
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PadicHodge
variable (p : ℕ) [Fact p.Prime]
theorem bdRPlusProperties_holds : T.BdRPlusProperties p := bdRPlusProperties_of_max_deRham max drs
theorem bas : Bas p :=
  ⟨coord, max, drs, nat, deRham_component_decomposition, l5 coord max drs fs nat deRham_component_decomposition, real' (bdRPlusProperties_holds p) W.crysMax (local_admissibility_laws p),
    unit_holds_of_period_rings ai (bdRPlusProperties_holds p) deRham_component_decomposition drs, local_admissibility_laws p⟩
theorem coeffAinfFacts_holds : T.CoeffAinfFacts p := tof (bas p).C (bdRPlusProperties_holds p) drs
theorem mov' : T.Mov p := moving_statement_of_periodRing_facts (bas p) fl1 ai (bdRPlusProperties_holds p) fs smithF (coeffAinfFacts_holds p) zlift
theorem localPotDiagonalizable_of_EG (h : EmertonGeeBreuilKisinModules p) : T.LocalPotDiagonalizable p :=
  localPotDiagonalizable_of_bounded (localPotDiagonalizableBounded_of_Pts_Mov_Start_End fl1 drs nat sf1 sf2 sf3 (coeffAinfFacts_holds p) (pts (coeffAinfFacts_holds p) smithF (bas p).C (bdRPlusProperties_holds p)) (mov' p)
    (start (bas p) fl1 ai (bdRPlusProperties_holds p) (core (bdRPlusProperties_holds p)) (coeffAinfFacts_holds p) zlift (trans p) h)
    (endpoint_holds (bas p) fl1 ai fs (coeffAinfFacts_holds p) zlift (mov' p))) (local_admissibility_laws p)
theorem laws' : LocalLiftingRing.Laws D := laws local_admissibility_laws
theorem pd (h : ∀ (p : ℕ) [Fact p.Prime], EmertonGeeBreuilKisinModules p) (K : LocalLiftingRing.CrystallineQuotientRingExists D) (m : ℕ) (W : World m)
    (c : W.cris = cris m) (s : W.simB = LocalLiftingRing.simB D m) : TensorProductLifting.PD W :=
  globalPotDiagonalizable_of_local (fun p _ => localPotDiagonalizable_of_EG p (h p)) local_admissibility_laws (local_connectedness_laws local_admissibility_laws K) m W c s
end PadicHodge
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting

namespace PadicHodge
theorem potentiallyDiagonalisable_of_potentiallyCrystalline₂ (hE : ∀ (p : ℕ) [Fact p.Prime], EmertonGeeBreuilKisinModules p) (K : LocalLiftingRing.CrystallineQuotientRingExists D) (n p : ℕ) [Fact p.Prime]
    (k : Fld) (P : Ideal Zb) (ρ : Rep n (Ol p)) (_ : FiniteDimensional ℚ k) (hm : P.IsMaximal)
    (hp : (p : Zb) ∈ P) (_ : IsRep (loc k P) ρ) (hc : D.IsPotentiallyCrystalline₂ k P ρ) :
    ∃ k', k ≤ k' ∧ FiniteDimensional ℚ k' ∧ LocalLiftingRing.IsDiagonalizableLift D k' P ρ := by
  obtain ⟨k₁, l₁, f₁, c⟩ := hc
  have c : cris n p k₁ P ρ := c
  have S := local_connectedness_laws local_admissibility_laws K
  have hL := local_admissibility_laws p
  obtain ⟨j, h⟩ := (trans p).ex P hm hp
  obtain ⟨χ, -, -, -, rel⟩ := localPotDiagonalizable_of_EG p (hE p) n _ _ (c.2 j h) (integral_pullback₅ _ _)
  have : ∀ b, Rel (localPullbackRep j ρ) b → Reach j k₁ P ρ b := fun b r => by
    induction r with
    | refl =>
      obtain ⟨k₂, l₂, f₂, s⟩ := S.latticesConnectOverExtension₂ n p k₁ P ρ ρ c.1.at c.1.2.2.2 c.1.2.2.2
        (iso_of_eq fun _ _ => rfl) c
      exact ⟨ρ, k₂, l₂, f₂, fun _ _ => rfl,
        cris_res hL f₂ (loc_mono l₂) (iso_of_eq fun _ _ => rfl) c, s⟩
    | tail _ s ih => exact s.elim (ih.conj hL S h) (ih.fam hL S h)
  obtain ⟨τ, k₂, l₂, f₂, e, c₂, s⟩ := this _ rel
  obtain ⟨ψ, hψ⟩ := exists_dg_eq_of_gen_diagonal τ
  have e' : ∀ g ∈ loc k₂ P, dg ψ g = τ g :=
    loc_all h fun γ hγ => hψ _ _ (congrArg Units.val (e γ hγ))
  have c' := cris_res hL f₂ le_rfl (σ' := dg ψ) (iso_of_eq fun g hg => by rw [gen, gen, e' g hg]) c₂
  exact ⟨k₂, l₁.trans l₂, f₂, cris_res hL f₂ (loc_mono l₂) (iso_of_eq fun _ _ => rfl) c, ψ, c'.1.2.2.2, c',
    S.res n p k₂ k₂ P _ _ _ _ f₂ f₂ le_rfl (iso_of_eq fun _ _ => rfl) (iso_of_eq e') s⟩

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {P : Ideal Zb}
theorem res_homeo (h : Ind j P) : Topology.IsClosedEmbedding (res j) ∧ (res j).range = Dec P :=
  ⟨((trans p).inj j).2.1.isClosedEmbedding ((trans p).inj j).1, (trans p).range P j h⟩
theorem every_local_field (h : Ind j P) (K : PadicCoeffField p) (hK : FiniteDimensional ℚ_[p] K) :
    ∃ k : Fld, FiniteDimensional ℚ k ∧ localGaloisComap j k P = K.fixingSubgroup := by
  have f : FiniteDimensional ℚ (⊥ : Fld) := inferInstance
  obtain ⟨k, -, h1, h2⟩ := (trans p).exact P j ⊥ h f K.fixingSubgroup (by
    rw [((trans p).op P j ⊥ h f).2.1]
    intro g _
    simp [Gal]) K.fixingSubgroup_isOpen
  exact ⟨k, h1, h2⟩
theorem exists_place : ∃ (j : Qb →+* Ql p) (P : Ideal Zb), P.IsMaximal ∧ (p : Zb) ∈ P ∧ Ind j P :=
  ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] Ql p).toRingHom, (trans p).ind _⟩
end PadicHodge
end
