import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalFactorsStrongLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.SolubleStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.UnitaryReduction
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory SymmetricPowerDeduction.Loc Lc CharactersWithLocalConditions AutomorphyLiftingStatement
namespace Lt
theorem hecke_sat (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) {x : Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) {α}
    (h : HeckeM ρ α) : Unr (rec' x _ ρ) ∧ sat (rec' x _ ρ) = ms α := by
  obtain ⟨s, z, q, e⟩ := h
  have u := (P.cas x _ ρ g).1 s
  refine ⟨u, ?_⟩
  rw [← sup_unr u, supp W P _ _ _ ρ (fun _ => good_triv) g q]
  simp only [rec_nu W P (card_borel _)]
  rw [sup_unr (AutomorphicComparison.unr_sum.2 fun i a ha => Multiset.mem_singleton.1 ha ▸ unramified_unramifiedPoint _)]
  refine (sat_sum z).trans (Multiset.map_congr rfl fun a _ => ?_)
  have : (SymplecticTransfer.qv x.v : ℂ) = x.q := by exact_mod_cast q_eq x
  rw [e, this]
theorem UIso_iff_eq_of_mult_one (M : LocalHarmonicAnalysis.MultiplicityOne₃) {K : Type} [Field K] [NumberField K] {n : ℕ} {π π' : Cusp K (Fin n)} :
    LocalHarmonicAnalysis.CuspIsometricEquivalent π π' ↔ π' = π := ⟨fun h => (M _ _ _ _ h).symm, fun h => h ▸ unitaryIso_refl _⟩
theorem weakLiftH_iff_weakLift (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (F : FlathTheorem) (B : T.LocalComponentsAdmissible) (S : T.SatRes) {k k' : Fld} [NumberField k]
    [NumberField k'] (le : k ≤ k') {n m r : ℕ} {π : Cusp k (Fin n)} {Pi : Fin r → Cusp k' (Fin m)} :
    WLiftH π Pi ↔ IsWeakLifting π Pi := by
  have l := fun j Q hQ => (B k' m (Pi j) (ptk k' Q hQ).v).1
  have l0 := fun Q hQ => (B k n π (ptk k Q hQ).v).1
  have key : ∀ Q hQ t (t' : Fin r → _), HeckeM (π.loc (ptk k Q hQ).v) t →
      (∀ j, HeckeM ((Pi j).loc (ptk k' Q hQ).v) (t' j)) → ((ms t).map (· ^ relativeResidueDegree₂ k k' Q) = ∑ j, ms (t' j) ↔
      resP (ptk k Q hQ) (ptk k' Q hQ) 1 (π.par (ptk k Q hQ)) = ∑ j, (Pi j).par (ptk k' Q hQ)) := by
    intro Q hQ t t' h h'
    have a := hecke_sat W P (x := ptk k Q hQ) (l0 Q hQ).1 h
    have b := fun j => hecke_sat W P (x := ptk k' Q hQ) (l j Q hQ).1 (h' j)
    have c := S.1 (ptk k Q hQ) (ptk k' Q hQ) _ ⟨le, rfl⟩ a.1
    have d : sat (∑ j, (Pi j).par (ptk k' Q hQ)) = ∑ j, ms (t' j) :=
      (map_sum (Multiset.mapAddMonoidHom _) _ _).trans (Finset.sum_congr rfl fun j _ => (b j).2)
    rw [← a.2, ← d]
    exact ⟨fun e => S.2.2 _ _ _ c.1 (AutomorphicComparison.unr_sum.2 fun j => (b j).1) (c.2.trans e),
      fun e => c.2.symm.trans (congrArg sat e)⟩
  refine ⟨fun ⟨B0, w⟩ => ⟨B0, fun Q hQ o => let ⟨t, t', a, b, c⟩ := w Q hQ o; (key Q hQ t t' a b).1 c⟩,
    fun ⟨B0, w⟩ => ?_⟩
  obtain ⟨B1, h1⟩ := GaloisRepresentationBasics.cof_ae (k := k) inferInstance (F _ _ π).unr
  obtain ⟨B2, h2⟩ := GaloisRepresentationBasics.cof_ae (k := k') inferInstance (eventually_all.2 fun j => (F _ _ (Pi j)).unr)
  refine ⟨B0 ∪ B1 ∪ B2, fun Q hQ o => ?_⟩
  obtain ⟨z, z1, -⟩ := hecke_ex W P (x := ptk k Q hQ) (l0 Q hQ).1
    (h1 Q hQ (fun p hp => o p (by simp [hp])) hQ _ (l0 Q hQ))
  choose y y1 _ using fun j => hecke_ex W P (x := ptk k' Q hQ) (l j Q hQ).1
    (h2 Q hQ (fun p hp => o p (by simp [hp])) hQ j _ (l j Q hQ))
  exact ⟨_, _, z1, y1, (key Q hQ _ _ z1 y1).2 (w Q hQ fun p hp => o p (by simp [hp]))⟩
end Lt
open Lt
variable (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (F : FlathTheorem) (B : T.LocalComponentsAdmissible) (M : LocalHarmonicAnalysis.MultiplicityOne₃)
include W P F B M
theorem weakCyclicBaseChange_of_existence (S : T.SatRes) (A : CyclicBaseChangeExistenceDescent) : CyclicBaseChangeWeak := fun k k' _ _ d s σ η C hd => by
  have := A k k' d s σ η C hd
  simp only [UIso_iff_eq_of_mult_one M, weakLiftH_iff_weakLift W P F B S C.le] at this
  exact ⟨this.1, fun n π' a b c => ⟨(this.2.1 n π' a b c).1, fun π₁ π₂ u u' e e' =>
    ((this.2.1 n π' a b c).2 π₁ π₂ u u' e e').imp fun _ => Eq.symm⟩, this.2.2⟩
theorem cyclicBaseChangeSelfTwist (S : T.SatRes) (A : CyclicBaseChangeSelfTwistExistence) : CyclicBaseChangeOfSelfTwist := fun k k' _ _ d s σ η C hd => by
  have := A k k' d s σ η C hd
  simp only [UIso_iff_eq_of_mult_one M, weakLiftH_iff_weakLift W P F B S C.le] at this
  exact this
theorem strongMultiplicityOne_of_isobaric₂ (J : JacquetShalikaIsobaricClassification) : StrongMultiplicityOne₃ := LocalHarmonicAnalysis.strongMultiplicityOne_of_isobaric F P.ht (isobaricStrongMultiplicityOne_of_flath W P F B M J)
end AutomorphicRepresentationsGL
