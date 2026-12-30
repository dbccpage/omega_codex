import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.ExistenceOfForms
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.PadicWeight
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Existence
section

open scoped Matrix Classical NumberField Topology UnitaryBaseChange SimpleTraceFormula LocalHarmonicAnalysis
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces Kw)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG)
open UnitaryTraceFormula.SmallMatrixCongruences (exists_local_eigenvector pG_jG_eq_one_of_ne jG_mem_U1)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1 mem_U1)
open UnitaryBaseChange (IsIrreducibleSubrepresentation)
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.U
open _root_.TameTaylorWilesSystems hiding Aut
namespace UnitaryFieldDictionary
variable {K : Fld} [NumberField K] [IsCMField K] {n l : ℕ} [Fact l.Prime]

theorem hp_eq {π : Cusp K (Fin (n + 1))} (ho : Odd (n + 1)) {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (h : Ov w P) (hP : P.IsMaximal) :
    PolarisedDeformation.hp π (PolarisedDeformation.hf (n + 1)) P hP = UnitaryTraceFormula.NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (π.loc w)) := by
  have e := S1.place_eq_of_over h hP
  have q := S1.residueCard_eq_absNorm₁₀ h
  simp only [PolarisedDeformation.hp, UnitaryTraceFormula.NormalizedHeckePolynomial]
  rw [e, q]
  have e2 : SymplecticTransfer.qv w = Ideal.absNorm w.asIdeal := rfl
  rw [e2, Complex.ofReal_natCast, S1.half_cpow ho]

theorem over_placeUnder (hB : PolarisedDeformation.Fd K) (P : Ideal Zb) (hP : P.IsMaximal) : Ov (PolarisedDeformation.pt K P hP).v P :=
  ((UnitaryDatumConstruction₂.dict K hB).2.1 _ P).2 ⟨hP, rfl⟩

theorem isConjSelfDualSphericalInert_of_cohomological {a : (K →+* ℂ) → Fin (n + 1) → ℤ} {π : Cusp K (Fin (n + 1))} (hB : PolarisedDeformation.Fd K) (hc : UnitaryTraceFormula.Coh a π) (hs : UnitaryTraceFormula.SphIn π) : AutomorphyLifting.IsConjSelfDualSphericalInert a π := by
  refine ⟨⟨hc.1, ‹_›, hc.2.1⟩, hc.2.2, fun P hP ns => ⟨hP, hs _ ?_⟩⟩
  obtain ⟨-, -, -, -, sp, -⟩ := UnitaryDatumConstruction₂.dict K hB
  by_contra h
  exact ns ((sp _ P (over_placeUnder hB P hP)).2 h)

theorem coh_of {a : (K →+* ℂ) → Fin (n + 1) → ℤ} {π : Cusp K (Fin (n + 1))} (hc : AutomorphyLifting.IsConjSelfDualSphericalInert a π) : UnitaryTraceFormula.Coh a π :=
  ⟨hc.conjSelfDual₂.1, hc.conjSelfDual₂.2.choose_spec, hc.wt⟩

theorem sphIn_of {a : (K →+* ℂ) → Fin (n + 1) → ℤ} {π : Cusp K (Fin (n + 1))} (hB : PolarisedDeformation.Fd K) (hc : AutomorphyLifting.IsConjSelfDualSphericalInert a π) : UnitaryTraceFormula.SphIn π := by
  intro w hw
  obtain ⟨-, -, ex, -, sp, -⟩ := UnitaryDatumConstruction₂.dict K hB
  obtain ⟨P, hP⟩ := ex w
  obtain ⟨m, s⟩ := hc.inert P hP.1 fun e => (sp w P hP).1 e hw
  rwa [S1.place_eq_of_over hP m] at s

variable {ι : Ql l ≃+* ℂ} {lw : AlgebraicWeight₂ (A0 K n)} (D : DefiniteUnitaryForms₂ lw)

theorem exists_galoisRepresentation_of_baseChange (g0 : AutomorphyLifting.GaloisRepresentationExistsOddRank) (ho : Odd (n + 1)) (hB : AutomorphyLifting.IsDefiniteUnitaryBaseField l (n + 1) K) {Y : Submodule ℂ D.M.Y} {π : Cusp K (Fin (n + 1))}
    (hb : D.IsUnitaryBaseChange₃ Y π) : AutomorphyLifting.IsConjSelfDualSphericalInert lw.a π ∧ ∃ r, IsGaloisRepresentationOfConstituent ι D Y r (fun w => π.loc w) ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf (n + 1)) r := by
  obtain ⟨hc, hs, hl⟩ := hb
  have i0 := isConjSelfDualSphericalInert_of_cohomological hB.fd hc hs
  obtain ⟨⟨r, at', ss⟩, cm⟩ := g0 l (n + 1) K ι π ho hB.fd i0.conjSelfDual₂ ⟨_, hc.2.2⟩
  obtain ⟨pol, lg⟩ := cm r at' ss
  refine ⟨i0, r, ⟨at'.1, ss, pol, fun P hP ns => ?_, hl, fun w P _ ov lP sp => ?_⟩, at'⟩
  · have nl : (l : Zb) ∉ P := fun m => ns (hB.ell P hP m).1
    exact ((lg P hP nl).1 (i0.inert P hP ns)).1
  · rw [← hp_eq ho ov ov.1]
    exact (lg P ov.1 lP).1 ⟨ov.1, by rwa [S1.place_eq_of_over ov ov.1]⟩

omit [Fact l.Prime] in
theorem ae_fix (y : D.M.Y) : ∃ T : Finset (TameTaylorWilesSystems.Pl K), ∀ w (hw : cP w ≠ w), w ∉ T → cP w ∉ T → ∀ k ∈ Kw w (n + 1),
    D.M.π (jG D.q hw k) y = y := by
  obtain ⟨V, hV, sub⟩ := (mem_nhds_subtype _ _ _).1 (LocalHarmonicAnalysis.smooth_iff.1 D.tr.1.1 y)
  obtain ⟨T, V', h1, h2⟩ := SimpleTraceFormula.Soft.exists_product_nhds_one_subset (D.q.e.symm ⁻¹' V) (D.q.e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hV))
  refine ⟨T, fun w hw a b k hk => sub ?_⟩
  have := h2 (D.q.e (jG D.q hw k).1) (fun v hv => by
      rw [← UnitaryTraceFormula.SplitPlaceFrame.pG_eq_cp, pG_jG_eq_one_of_ne D.q hw (fun e => a (e ▸ hv)) (fun e => b (e ▸ hv)) k]
      exact mem_of_mem_nhds (h1 v))
    fun v _ => (mem_U1 D.q).1 (jG_mem_U1 D.q hw hk) v
  simpa using this

omit [Fact l.Prime] in
theorem ex_sig (hL : T.Loc) {Y : Submodule ℂ D.M.Y} (hY : IsIrreducibleSubrepresentation D.M Y) (sY : IsSphericalAtInertPlaces D.q D.M Y) :
    ∃ (T : Finset (TameTaylorWilesSystems.Pl K)) (σ : ∀ w : TameTaylorWilesSystems.Pl K, Rp (GLv (Fin (n + 1)) w)), ∀ w, cP w ≠ w →
      IsSplitLocalComponent D.q D.M Y w (σ w) ∧ (w ∉ T → (σ w).Sph) := by
  obtain ⟨y, yY, y0, -⟩ := sY
  obtain ⟨T, hT⟩ := ae_fix D y
  have ex : ∀ w : TameTaylorWilesSystems.Pl K, ∃ ρ : Rp (GLv (Fin (n + 1)) w), cP w ≠ w →
      IsSplitLocalComponent D.q D.M Y w ρ ∧ (w ∉ T ∪ T.image cP → ρ.Sph) := fun w => by
    by_cases hc : cP w ≠ w
    · by_cases hw : w ∉ T ∪ T.image cP
      · have a : w ∉ T := fun m => hw (Finset.mem_union_left _ m)
        have b : cP w ∉ T := fun m => hw (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, m, AutomorphyLiftingStatement.cPl_cPl w⟩))
        obtain ⟨ρ, lo, v, v0, h⟩ := exists_local_eigenvector D.q hc D.tr.1 hY yY y0 (Kw w (n + 1)) (fun _ => 1) fun k hk => by
          rw [hT w hc a b k hk, one_smul]
        exact ⟨ρ, fun _ => ⟨lo, fun _ => ⟨v, v0, by simpa using h⟩⟩⟩
      · obtain ⟨ρ, lo⟩ := (hL K n lw D Y w hY hc).1
        exact ⟨ρ, fun _ => ⟨lo, fun m => (hw m).elim⟩⟩
    · exact ⟨⟨ℂ, Representation.trivial ℂ _ ℂ⟩, fun h => (hc h).elim⟩
  choose σ hσ using ex
  exact ⟨_, σ, fun w hc => hσ w hc⟩

theorem exists_reducible_galoisRepresentation_of_no_baseChange (hG : UnitaryTraceFormula.GaloisDefiniteAllForms) (hI : UnitaryTraceFormula.UpIrr) (hL : T.Loc) (hB : AutomorphyLifting.IsDefiniteUnitaryBaseField l (n + 1) K) {Y : Submodule ℂ D.M.Y}
    (hY : IsIrreducibleSubrepresentation D.M Y) (sY : IsSphericalAtInertPlaces D.q D.M Y) (hn : ¬ ∃ π, D.IsUnitaryBaseChange₃ Y π) :
    ∃ r σ, IsGaloisRepresentationOfConstituent ι D Y r σ ∧ ¬ Irr (CharactersWithLocalConditions.Gal K) (gen r) := by
  obtain ⟨b1, b2, sp⟩ := baseField_conditions_and_split_over_ell hB
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := hG K l ι n lw D Y b1 sp hY sY
  obtain ⟨T, σ, hσ⟩ := ex_sig D hL hY sY
  obtain ⟨-, -, -, -, spl, pm, -⟩ := UnitaryDatumConstruction₂.dict K hB.fd
  refine ⟨r, σ, ⟨h1, h2, PolarisedDeformation.kc.pol_of hB.fd.1 h1 h3, fun P hP ns => ?_, fun w hc => (hσ w hc).1, fun w P hc ov lP s => ?_⟩, fun hi => hn ?_⟩
  · have o := over_placeUnder hB.fd P hP
    refine h5 _ ⟨P, hP, o.2.symm⟩ ?_
    by_contra h
    exact ns ((spl _ P o).2 h)
  · exact h4 w ⟨P, ov.1, ov.2.symm⟩ (σ w) (fun m => lP ((pm l w P ov).2 m)) hc (hσ w hc).1 s
  obtain ⟨⟨E₀, iq, le, two⟩, rq⟩ := hB.fd.2
  have fS : (UnitaryTraceFormula.ovP K l ∪ (T : Set (TameTaylorWilesSystems.Pl K))).Finite := UnitaryTraceFormula.AttachedGaloisRepresentation.finite_placesOver₄.union T.finite_toSet
  refine hI K l ι E₀ n lw D Y _ (fun w => AutomorphicTensorProduct.sat (σ w)) r ⟨⟨iq, le, rq, two⟩, b2, sp⟩ hY sY fS
    (fun w hw hc => ⟨σ w, (hσ w hc).1, (hσ w hc).2 fun m => hw (.inr m), rfl⟩)
    ⟨h1, h2, fun w v hw hs => ?_⟩ hi
  have hc := UnitaryTraceFormula.AttachedGaloisRepresentation.split_ne hs
  exact h4 w v (σ w) (fun m => hw (.inl m)) hc (hσ w hc).1 ((hσ w hc).2 fun m => hw (.inr m))
end UnitaryFieldDictionary
end AutomorphyLifting.U
end
end
section

open scoped Matrix Classical NumberField Topology UnitaryBaseChange SimpleTraceFormula LocalHarmonicAnalysis
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces Kw)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG)
open UnitaryTraceFormula.SmallMatrixCongruences (exists_local_eigenvector pG_jG_eq_one_of_ne jG_mem_U1)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1 mem_U1)
open UnitaryBaseChange (IsIrreducibleSubrepresentation)
set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.U
open _root_.TameTaylorWilesSystems hiding Aut
open UnitaryFieldDictionary

theorem ne (hW : T.WeightsAndFormSpacesExist) (hS : UnitaryTraceFormula.Seed) (hU : UnitaryTraceFormula.Up) : ∀ (l a : ℕ) (K : Fld) [NumberField K], l.Prime → 0 < a →
    AutomorphyLifting.IsDefiniteUnitaryBaseField l a K → Nonempty (AutomorphicRepresentationsGL.Cusp K (Fin a)) := by
  intro l a K _ hl ha hB
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨cm⟩ := UnitaryDatumConstruction₂.placesAndPrimesCM_holds K hB.fd
  obtain ⟨b, -, sp⟩ := baseField_conditions_and_split_over_ell hB
  obtain ⟨q, -, hq⟩ := hW K n
  obtain ⟨lw, D, -, -⟩ := hq 0 (fun φ => ⟨fun _ _ _ => le_rfl, fun i => by simp⟩)
  obtain ⟨w, hw⟩ := UnitaryTraceFormula.GaloisLimitDegreeOne.exists_place_above_prime₂ K l
  obtain ⟨Y, ρ, i, s, lo, sc⟩ := hS K n b lw D w (sp w hw)
  obtain ⟨Pi, -⟩ := (hU K n b lw D Y i s).2 ⟨w, ρ, sp w hw, lo, sc⟩
  exact ⟨Pi⟩

theorem gal (g0 : AutomorphyLifting.GaloisRepresentationExistsOddRank) (hD : UnitaryTraceFormula.Down) (hG : UnitaryTraceFormula.GaloisDefiniteAllForms) (hI : UnitaryTraceFormula.UpIrr) (hL : T.Loc) (lr : UnitaryTraceFormula.LocalTraceProperties) (h0 : UnitaryTraceFormula.LocalInputs₃)
    (hl : UnitaryTraceFormula.HeckePreservesSpherical) : T.Gal := by
  intro l _ K _ _ n ι lw D ho hB
  refine ⟨fun π h => hD K n (baseField_conditions_and_split_over_ell hB).1 lw D π (coh_of h) (sphIn_of hB.fd h), fun Y hY sY => ⟨fun π hb => exists_galoisRepresentation_of_baseChange D g0 ho hB hb,
    exists_reducible_galoisRepresentation_of_no_baseChange D hG hI hL hB hY sY⟩⟩
end AutomorphyLifting.U
end
end
