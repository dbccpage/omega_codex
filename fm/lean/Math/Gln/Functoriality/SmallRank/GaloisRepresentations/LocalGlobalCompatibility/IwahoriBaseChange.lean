import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.MonodromyLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.LiftingTheoremA
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X AutomorphyLifting.Y
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace TotallyRealIwahoriBaseChange
open PolarisedDeformation.mh1 AutomorphyLifting.LiftingFieldLattice AutomorphyLifting.E.CMTypeTargetWeight

def BaseChangePreservesJordanType : Prop := ∀ (n : ℕ) (K K' : Fld) [NumberField K] [NumberField K'] (π : Cusp K (Fin n))
  (π' : Cusp K' (Fin n)), 0 < n → Fd K → FieldTower₃ K K' → π.Unitary → π'.Unitary → IsWeakBaseChangeOf π π' →
  ∀ (P : Ideal Zb) (hP : P.IsMaximal), parameterJordanType (recT π' P hP) = parameterJordanType (recT π P hP)

theorem prime_of {P : Ideal Zb} (hP : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have := hP
  have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  refine ⟨p, hp, ?_⟩
  have : (p : ℤ) ∈ P.under ℤ := e ▸ Ideal.mem_span_singleton_self _
  simpa [Ideal.mem_comap] using this

theorem iwahoriBaseChange_of_potentiallyIwahoriLevel (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hFl : PolarisedDeformation.K.Fl) (hIm : PolarisedDeformation.H.ImUp) (hAt : AutomorphyLifting.E.At) (hUp : PolarisedDeformation.K.Up)
    (hRec : BaseChangePreservesJordanType) : BcJ := by
  intro n
  refine ⟨0, fun C' _ l _ K _ ι π r h P hP hl => ?_⟩
  have n0 : 0 < n := by have := h.one; omega
  have uπ : π.Unitary := h.conjSelfDual₂.1
  obtain ⟨N, fN, hN⟩ := hIw n K π n0 h.fd uπ
  obtain ⟨p, pp, pP⟩ := prime_of hP
  obtain ⟨K₁, t, f1, kp1, -, hZ⟩ := AutomorphyLifting.X.MonodromyLiftingTowers.tow (l := l) (n := n) hFl hIm h.fd h.attachedMonodromyRep.1 ⟨h.adequate₂, h.cyc⟩ fN
    (S := ∅) (Z := {Q | Q.IsMaximal ∧ (p : Zb) ∈ Q}) (B := {p})
    (fun _ h => h.elim) (fun Q hQ => ⟨hQ.1, fun o => o p (by simp) pp hQ.2⟩) (fun _ h => h.elim)
    (fun Q hQ g _ => ⟨max_smul hQ.1 g, by
      have e := Ideal.smul_mem_pointwise_smul g (p : Zb) Q hQ.2
      rwa [show g • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb g) p] at e⟩)
    (fun _ _ h => h)
  have : NumberField K₁ := { to_charZero := inferInstance, to_finiteDimensional := f1.1.fd }
  have irr : Irr (Gal K₁) (gen r) := TensorProductLifting.irr_gen (kp1.1.1.mono inf_le_left)
  have A := (hAt l n K ι π (hf n) r).2 n0 uπ h.attachedMonodromyRep
  obtain ⟨π', u', bc⟩ := A.2.2.2.2.2.2 K₁ t irr
  have att' : IsAttachedHalfExponent π' ι (hf n) r := (A.1 K₁ π' (le_of_fieldTower₃ t)).1 bc
  have up := hUp n K K₁ π π' h.fd t uπ u' bc
  refine ⟨K₁, inferInstance, π', le_of_fieldTower₃ t, ⟨h.big, h.one, f1, kp1.2, up.2.1 h.conjSelfDual₂,
    regularAlgebraic_baseChange_of_tower hUp h.fd t uπ u' bc h.ra, att', kp1.1, fun Q hQ hlQ => (up.2.2.2.2.2.2 Q).2.1 (h.sph Q hQ hlQ)⟩,
    hN K₁ π' t u' bc P hP (hZ P ⟨hP, pP⟩).2, hRec n K K₁ π π' n0 h.fd t uπ u' bc P hP⟩

end TotallyRealIwahoriBaseChange
end AutomorphyLifting.MonodromyCompatibility
