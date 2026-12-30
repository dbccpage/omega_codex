import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.RestrictionOfLifts
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.ConnectConjugation
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
noncomputable section
namespace ArtinGaloisProofs.B3pre2

def ExistsTowerUnramifiedOffP : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (E : LocalLiftingRing.Cf p) (r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)), d9.Claims → Lifts d9 E r₀ r₁ →
  ∃ (m : ℕ) (t : ℕ → Fld), Tower p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9.F) d9.F m t ∧
    UnrOff (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (t m) (fun P => (p : Zb) ∈ P) r₁ ∧
    ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → LieOverSamePlace d2.E P d3.P →
      Connect (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (t m)) P (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₀) (LocalLiftingRing.push (ArtinGalois.Lift.toPadicIntegralClosure E) r₁)

def AuxiliaryPlacesStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), d6.Claims → d9.Claims →
  ∃ V : Finset (Ideal Zb), Places p (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d9.F V ∧ ∀ P ∈ V, LieOverSamePlace d2.E P d3.P

def LiftUnramifiedOffP : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
  (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (E : LocalLiftingRing.Cf p) (r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE E)), d8.Claims → Lifts d9 E r₀ r₁ →
  UnrOff (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F (fun P => (p : Zb) ∈ P) r₀

theorem unrOff_push {n : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {δ : Qb} {F : Fld}
    {S : Ideal Zb → Prop} {r : AbsGaloisRat → GL (Fin n) A} (h : UnrOff δ F S r) : UnrOff δ F S (LocalLiftingRing.push f r) := by
  intro P hP hS g hg
  obtain ⟨h1, h2⟩ := h P hP hS g hg
  refine ⟨?_, h2⟩
  simp only [LocalLiftingRing.push, h1, map_one]

theorem finiteDimensional_quadraticExtension {δ : Qb} {F : Fld} (h : FiniteDimensional ℚ F) : FiniteDimensional ℚ (kF δ F) := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) δ)
  exact IntermediateField.finiteDimensional_sup F _

theorem reduce (hCl : Claims) (hPF : ProjFacts) (hP1 : LargeFieldPreliminary) (hA : ExistsTowerUnramifiedOffP) (hB : AuxiliaryPlacesStatement) (hC : LiftUnramifiedOffP) :
    LargeFieldChoice := by
  unfold LargeFieldChoice AllData
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8
  have hD := hCl.2.2.2.2
  unfold AllData at hD
  obtain ⟨-, h6c, -, h8c, hLE, h9⟩ := hD p d1 d2 d3 d4 d5 d6 d7 d8
  obtain ⟨m, t, htw, hlg⟩ := hLE
  let d90 : I9 d8 := ⟨m, t, htw, hlg⟩
  have hc0 := (h9 d90).1
  have hP1' := hP1
  unfold LargeFieldPreliminary AllData at hP1'
  obtain ⟨E, r₀, r₁, hL⟩ := hP1' p d1 d2 d3 d4 d5 d6 d7 d8 d90
  obtain ⟨m', t', ht', hU1, hCon⟩ := hA p d1 d2 d3 d4 d5 d6 d7 d8 d90 E r₀ r₁ hc0 hL
  set d9 : I9 d8 := up d90 hc0 m' t' ht' with hd9
  have hF : d9.F = t' m' := up_F d90 hc0 m' t' ht'
  have hc9 := (h9 d9).1
  have hok := admissible_largeField_of_involution d9 h6c hc9
  have hL9 : Lifts d9 E r₀ r₁ := lifts_up hPF d90 hc0 m' t' ht' hok hL
  obtain ⟨V, hV, hVE⟩ := hB p d1 d2 d3 d4 d5 d6 d7 d8 d9 h6c hc9
  have hfd : FiniteDimensional ℚ (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F) := finiteDimensional_quadraticExtension (ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9).2
  obtain ⟨E', hEE', fd', hLg⟩ := large_ex _ hfd E hL.fd
  refine ⟨d9, E', LocalLiftingRing.push (incl hEE') r₀, LocalLiftingRing.push (incl hEE') r₁, V, lifts_incl hEE' fd' hL9, hok, hV, hVE,
    unrOff_push _ (hC p d1 d2 d3 d4 d5 d6 d7 d8 d9 E r₀ r₁ h8c hL9), unrOff_push _ (by rw [hF]; exact hU1),
    fun P hP => ⟨hLg P, ?_⟩⟩
  rw [push_push, push_push, toOl_comp_incl, hF]
  exact hCon P (hV.max P hP).1 (hV.max P hP).2 (hVE P hP)

end ArtinGaloisProofs.B3pre2
