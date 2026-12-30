import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.DegreeOnePlaces
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.CoefficientFields
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly)
open TotallyRealModularity (hp2 pl SphericalWithParameterAt)
noncomputable section
namespace ModularityOverCMFields
namespace ModularityLiftingAssembly
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]

def gd (k : Fld) [NumberField k] (T : Finset ℕ) (v : TotallyRealModularity.Pl k) : Prop := ∀ P hP, pl k P hP = v → Off T P

theorem off_of_place_eq {T : Finset ℕ} {P P' : Ideal Zb} {hP : P.IsMaximal} {hP' : P'.IsMaximal} (e : pl k P hP = pl k P' hP')
    (o : Off T P) : Off T P' := fun p hp pp h => by
  have h1 : (p : 𝓞 k) ∈ (pl k P' hP').asIdeal := (nat_mem_under k P' p).2 h
  rw [← e] at h1
  exact o p hp pp ((nat_mem_under k P p).1 h1)

theorem eventually_cofinite_good_place (T : Finset ℕ) : ∀ᶠ v in cofinite, gd k T v := by
  rw [eventually_cofinite]
  refine Set.Finite.subset (T.finite_toSet.biUnion (t := fun p => {v : TotallyRealModularity.Pl k | p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal})
    fun p _ => ?_) fun v hv => ?_
  · by_cases hp : p.Prime
    · refine (Ideal.finite_factors (I := Ideal.span {(p : 𝓞 k)}) ?_).subset fun v hv => ?_
      · simpa using hp.ne_zero
      · exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv.2)
    · simp [hp]
  · have h : ∃ P hP, pl k P hP = v ∧ ¬ Off T P := by
      by_contra c
      push_neg at c
      exact hv fun P hP e => c P hP e
    obtain ⟨P, hP, rfl, h⟩ := h
    unfold Off at h
    push_neg at h
    obtain ⟨p, hp, pp, m⟩ := h
    exact Set.mem_iUnion₂.2 ⟨p, hp, pp, (nat_mem_under k P p).2 m⟩

theorem card_sR (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (v : TotallyRealModularity.Pl k) : Multiset.card (TotallyRealModularity.TwoFieldGluing.sR ι k R v) = 2 := by
  rw [TotallyRealModularity.TwoFieldGluing.sR, Multiset.card_map, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map,
    Matrix.charpoly_natDegree_eq_dim]
  simp

theorem prod_sR {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} {T : Finset ℕ} (hl : l ∈ T)
    (det : ∀ g ∈ Gal k, eps l g * (gen R g).val.det = 1)
    (fr : ∀ P hP, Off T P → UnramifiedWithFrobeniusCharpoly ι k P R (TotallyRealModularity.hs (GaloisComparison.qq k P) (TotallyRealModularity.TwoFieldGluing.sR ι k R (pl k P hP))))
    {v : TotallyRealModularity.Pl k} (g : gd k T v) : (TotallyRealModularity.TwoFieldGluing.sR ι k R v).prod = 1 := by
  have hQ := (WeilDeligneTheory.ptV k v).max
  have e : pl k (WeilDeligneTheory.ptV k v).P hQ = v := IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV k v).ov
  have o := g _ hQ e
  have f0 := Classical.epsilon_spec (WeilDeligneTheory.ex_frob k (WeilDeligneTheory.ptV k v).P)
  have h := (fr _ hQ o).2 _ f0
  rw [e] at h
  exact TotallyRealModularity.TwoFieldGluing.prod_one' det hQ (o l hl Fact.out) f0 (card_sR ι R v) h
end ModularityLiftingAssembly

namespace L
theorem modularityLiftingCMFieldImplication_holds : ModularityLiftingCMFieldImplication := by
  rintro ⟨C, hC⟩ gq pm eg ii -
  refine ⟨max C 5, ?_⟩
  intro l _ k _ _ ι R q π' hl hq hR₀ hF
  obtain ⟨B₁, hB₁⟩ := hR₀.unr
  obtain ⟨B₂, hB₂⟩ := hF.2.2
  obtain ⟨N, fN, kN⟩ := GaloisComparison.loc_ker hR₀.rep
  obtain ⟨q', hq', gq'⟩ := gq l k (red R) q (insert l (B₁ ∪ B₂)) inferInstance hR₀.rep.1.red
    ⟨N, fN, fun g hg => kN g hg.1 hg.2⟩ hR₀.gq
  have hR : LiftingRepHypotheses k ι R q' := ⟨hR₀.rep, hR₀.unr, hR₀.det, hR₀.box, hR₀.img, gq', hR₀.pure⟩
  have off : ∀ {P : Ideal Zb}, Off (insert l (B₁ ∪ B₂)) P → Off B₁ P ∧ Off B₂ P := fun o =>
    TotallyRealModularity.ModularityQuadraticParameters.off_union (TotallyRealModularity.ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o).2
  have fr : ∀ P hP, Off (insert l (B₁ ∪ B₂)) P →
      UnramifiedWithFrobeniusCharpoly ι k P R (TotallyRealModularity.hs (GaloisComparison.qq k P) (TotallyRealModularity.TwoFieldGluing.sR ι k R (pl k P hP))) := fun P hP o =>
    TotallyRealModularity.TwoFieldGluing.fr_sR hR.rep.1 hP (hB₁ P hP (off o).1)
  have pmd := hC l k ι R q' π' _ (TotallyRealModularity.TwoFieldGluing.sR ι k R) (lt_of_le_of_lt (le_max_left _ _) hl) hq hR hF
    (Finset.mem_insert_self l (B₁ ∪ B₂)) hq' fun P hP o =>
      ⟨(fr P hP o).1, (hB₂ P hP (off o).2).1, fr P hP o, (hB₂ P hP (off o).2).2⟩
  have irr : Irr (Gal k) (red R) := TotallyRealModularity.ModularityQuadraticParameters.irr_mono inf_le_left
    (ii l k (red R) (lt_of_le_of_lt (le_max_right _ _) hl) hR.rep.1.red
      (fun g hg => LiftingChainCMField.det_one hg.2 (hR.det g hg.1)) (Or.inl hR.img))
  have ev := ModularityLiftingAssembly.eventually_cofinite_good_place (k := k) (insert l (B₁ ∪ B₂))
  have h1 := pm k (ModularityLiftingAssembly.gd k _) (TotallyRealModularity.TwoFieldGluing.sR ι k R) ev l ι R ⟨hR.rep, irr, _, fr⟩ pmd
  obtain ⟨π, w, hM⟩ := eg k (ModularityLiftingAssembly.gd k _) (TotallyRealModularity.TwoFieldGluing.sR ι k R) ev
    (ev.mono fun v g => ModularityLiftingAssembly.prod_sR (Finset.mem_insert_self l _) hR.det fr g) h1
  refine ⟨π, w, insert l (B₁ ∪ B₂), fun P hP o => ?_⟩
  obtain ⟨hS, e⟩ := hM P hP fun P' hP' e => ModularityLiftingAssembly.off_of_place_eq e.symm o
  refine ⟨hS, ?_⟩
  have h2 : hp2 π P hP = TotallyRealModularity.hs (GaloisComparison.qq k P) (TotallyRealModularity.TwoFieldGluing.sR ι k R (pl k P hP)) := by rw [← e]; rfl
  rw [h2]
  exact fr P hP o
end L
end ModularityOverCMFields
