import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.ProductOccurrenceStatement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical
open ArithmeticGroupCohomology AutomorphicCohomology
namespace ArtinAllFieldsLemmas.ProductOccurrence

def compAct {S T T' 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [Group 𝒢]
    {L : Level S 𝒢} (b : L.Act T') (f : T →ₐ[S] T') : L.Act T :=
  ⟨fun t => b.op (f t), fun t => b.mem _, fun s t => by rw [map_add]; exact b.add _ _,
    fun s t => by rw [map_mul]; exact b.mul _ _, fun s => by rw [AlgHom.commutes]; exact b.alg s⟩

theorem compAct_kill {S T T' 𝒢 Γ N : Type} [CommRing S] [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T']
    [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N] {L : Level S 𝒢} (b : L.Act T') (f : T →ₐ[S] T')
    (ρ : Representation S Γ N) (ι : Γ →* 𝒢) (n : ℕ) (t : T) (hk : ∀ x : coefficientCohomology b ρ ι n, f t • x = 0) :
    ∀ x : coefficientCohomology (compAct b f) ρ ι n, t • x = 0 := by
  obtain ⟨e, he⟩ := AutomorphicCohomology.resAct_holds S T T' 𝒢 Γ N L (compAct b f) b ρ ι n
  intro x
  apply e.injective
  rw [he t (f t) (by show b.op (f t) - b.op (f t) ∈ _; rw [sub_self]; exact zero_mem _) x, hk, map_zero]

def retr {V α β : Type} (g : β → Option α) :
    MvPolynomial (V × β) ℂ →ₐ[ℂ] MvPolynomial (V × α) ℂ :=
  MvPolynomial.aeval fun w => (g w.2).elim 0 fun i => MvPolynomial.X (w.1, i)

theorem retr_rename {V α β : Type} (g : β → Option α) (i : α → β) (h : ∀ x, g (i x) = some x)
    (s : MvPolynomial (V × α) ℂ) : retr g (MvPolynomial.rename (Prod.map id i) s) = s := by
  rw [retr, MvPolynomial.aeval_rename]
  conv_rhs => rw [← MvPolynomial.aeval_X_left_apply s]
  congr 2
  funext w
  simp [Function.comp, Prod.map, h]

end ArtinAllFieldsLemmas.ProductOccurrence
open ArtinAllFieldsLemmas.ProductOccurrence

theorem ArtinAllFieldsProofs.P3_11.leviProductOccurrence_holds : ArtinAllFieldsProofs.P3_11.LeviProductOccurrence := by
  unfold ArtinAllFieldsProofs.P3_11.LeviProductOccurrence
  intro hK E _ S m a b σ' aA aB B δ₁ δ₂ _ _ _ _ W₁ W₂ W₁₂ θ' n hB1 hB2 hW h
  set cL : MvPolynomial _ ℂ →ₐ[ℂ] MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ :=
    MvPolynomial.rename (Prod.map id Sum.inl) with hcL
  set cR : MvPolynomial _ ℂ →ₐ[ℂ] MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ :=
    MvPolynomial.rename (Prod.map id Sum.inr) with hcR
  let gL : Fin a ⊕ Fin b → Option (Fin a) := Sum.elim some fun _ => none
  let gR : Fin a ⊕ Fin b → Option (Fin b) := Sum.elim (fun _ => none) some
  let aA' := compAct aA (retr (V := {v : AdelicSymplecticBasics.Pl E // v ∉ S}) gL)
  let aB' := compAct aB (retr (V := {v : AdelicSymplecticBasics.Pl E // v ∉ S}) gR)
  have key : ∀ p, ∃ u : MvPolynomial ({v : AdelicSymplecticBasics.Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ, θ' u ≠ 0 ∧ (p ≤ n →
      (∃ t, B.op u - MonoidAlgebra.mapDomain (MonoidHom.inl _ (GLa E b)) (aA'.op t) ∈
          (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal ∧
        ∀ x : coefficientCohomology aA' (matRep W₁) (rationalToAdelicGL₅ E a) p, t • x = 0) ∨
      (∃ t, B.op u - MonoidAlgebra.mapDomain (MonoidHom.inr (GLa E a) _) (aB'.op t) ∈
          (Level.triv ℂ ((principalLevel₂ (E := E) a m).K.prod (principalLevel₂ (E := E) b m).K)).ideal ∧
        ∀ x : coefficientCohomology aB' (matRep (W₂.comp (standardParabolic E b σ').subtype)) ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype) (n - p),
          t • x = 0)) := by
    intro p
    by_cases hp : p ≤ n
    · rcases h p hp with ⟨s, hs, hk⟩ | ⟨s, hs, hk⟩
      · refine ⟨cL s, fun h0 => hs (RingHom.mem_ker.2 h0), fun _ => Or.inl ⟨cL s, ?_, ?_⟩⟩
        · show B.op (cL s) - MonoidAlgebra.mapDomain _ (aA.op (retr gL (cL s))) ∈ _
          rw [hcL, retr_rename gL Sum.inl fun _ => rfl]
          exact hB1 s
        · apply compAct_kill
          rw [hcL, retr_rename gL Sum.inl fun _ => rfl]
          exact hk
      · refine ⟨cR s, fun h0 => hs (RingHom.mem_ker.2 h0), fun _ => Or.inr ⟨cR s, ?_, ?_⟩⟩
        · show B.op (cR s) - MonoidAlgebra.mapDomain _ (aB.op (retr gR (cR s))) ∈ _
          rw [hcR, retr_rename gR Sum.inr fun _ => rfl]
          exact hB2 s
        · apply compAct_kill
          rw [hcR, retr_rename gR Sum.inr fun _ => rfl]
          exact hk
    · exact ⟨1, by simp, fun h => absurd h hp⟩
  choose f hf0 hf using key
  refine ⟨∏ p ∈ Finset.range (n + 1), f p, fun h0 => ?_, fun x => ?_⟩
  · have h1 := RingHom.mem_ker.1 h0
    rw [map_prod] at h1
    obtain ⟨p, -, hp⟩ := Finset.prod_eq_zero_iff.1 h1
    exact hf0 p hp
  · exact hK _ _ _ _ _ _ _ _ _ _ (rationalToAdelicGL₅ E a) ((rationalToAdelicGL₅ E b).comp (standardParabolic E b σ').subtype) W₁
      (W₂.comp (standardParabolic E b σ').subtype) (W₁₂.comp ((MonoidHom.id _).prodMap (standardParabolic E b σ').subtype)) B aA' aB' n f
      (fun g => hW _) hf x
