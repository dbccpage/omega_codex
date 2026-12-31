import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.SupportAndPoints
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace ArtinGaloisProofs.PointRingEvaluation

variable {p : ℕ} [Fact p.Prime]

def toE (E : Cf p) : OE E →+* E where
  toFun o := ⟨o, o.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem toE_injective₂ (E : Cf p) : Function.Injective (toE E) := by
  intro a b h
  apply Subtype.ext
  exact congrArg (fun x : E => (x : Ql p)) h

theorem map_inj (E : Cf p) (e : ℕ) :
    Function.Injective (MvPowerSeries.map (σ := Fin e) (toE E)) := by
  intro f g h
  ext n
  have := congrArg (MvPowerSeries.coeff n) h
  simp only [MvPowerSeries.coeff_map] at this
  rw [toE_injective₂ E this]

theorem map_rng (E : Cf p) (e : ℕ) (f : MvPowerSeries (Fin e) E) :
    f ∈ (MvPowerSeries.map (σ := Fin e) (toE E)).range ↔
      ∀ a : Fin e →₀ ℕ, ‖((MvPowerSeries.coeff a f : E) : Ql p)‖ ≤ 1 := by
  constructor
  · rintro ⟨g, rfl⟩ a
    rw [MvPowerSeries.coeff_map]
    exact LocalLiftingRing.nle _
  · intro h
    refine ⟨(show MvPowerSeries (Fin e) (OE E) from
      fun a => ⟨((MvPowerSeries.coeff a f : E) : Ql p), LocalLiftingRing.mem_coefficientRing_iff.2 ⟨(MvPowerSeries.coeff a f).2, h a⟩⟩), ?_⟩
    ext a
    rfl

theorem isPt_ps (E : Cf p) (fd : FiniteDimensional ℚ_[p] E) (e : ℕ) :
    ArtinGalois.DeformationLinkStatements.IsPt E e 0 (LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin e)) (MvPowerSeries.map (toE E)) where
  inj := map_inj E e
  lin := by
    intro o
    show MvPowerSeries.map (toE E) (MvPowerSeries.C o) = _
    rw [MvPowerSeries.map_C]
    rfl
  rng := by
    intro f
    simp only [Nat.div_zero, Finset.sum_const_zero, pow_zero, mul_one]
    exact map_rng E e f

theorem cohen : ArtinGalois.DeformationLinkStatements.CohenNN := by
  intro p _ E D fd hD hp
  obtain ⟨e, φ, hinj, hfin, -, -⟩ := PolarisedDeformation.C.norm p E D ⊥ fd Ideal.isPrime_bot (by simpa using hp)
  refine ⟨e, LocalLiftingRing.A.mvPowerSeriesCompleteLocal fd (Fin e), MvPowerSeries.map (toE E), isPt_ps E fd e,
    (AlgEquiv.quotientBot (OE E) D.R).toAlgHom.comp φ, ?_, ?_⟩
  · exact (AlgEquiv.quotientBot (OE E) D.R).injective.comp hinj
  · have h1 : ((AlgEquiv.quotientBot (OE E) D.R).toAlgHom : D.R ⧸ (⊥ : Ideal D.R) →+* D.R).Finite :=
      RingHom.Finite.of_surjective _ (AlgEquiv.quotientBot (OE E) D.R).surjective
    exact h1.comp hfin

end ArtinGaloisProofs.PointRingEvaluation
