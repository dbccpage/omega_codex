import Gln.ArtinConjecture.SolubleLayers.Main.Layers.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalParameters.FamilyOfForm
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ParameterFamilies.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SmallExponents.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConverse.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.BoundednessCriterion
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SplitPlaces.LiftedForm
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
open NumberField
namespace ArtinSoluble.Main.Wide

def TemperedAtSplitPrimes (F : Type) [Field F] [NumberField F] : Prop := ∃ (N : Type) (_ : Field N) (_ : NumberField N), ∀ p : RamanujanSelberg.Pl ℚ,
  (∀ w : RamanujanSelberg.Pl N, w.under (𝓞 ℚ) = p → w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 ℚ) = 1) → TemperedOfBoundedAbovePrime F p

namespace Quad
open ArtinGalois.Par
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]

theorem tpA (I : In) [IsTotallyComplex k] {p} (T : TemperedOfBoundedAbovePrime k p) {n} (hn : 0 < n) {ρ : AutomorphicRepresentationsGL.Cusp k (Fin n)} (u : ρ.Unitary)
    (sc : ∀ w : RamanujanSelberg.Pl k, w.under (𝓞 ℚ) = p → AutomorphicRepresentationsGL.SC (ρ.loc w)) : TotallyRealFunctoriality.TpA ρ := by
  obtain ⟨a, ε, r, hL⟩ := I.main.llc.2.2.1
  obtain ⟨π, lk⟩ := (I.lent2.liftC a ε r hL k k (.refl k) n).2 hn ρ
  have uπ := lk.uni.2 u
  obtain ⟨⟨-, link, one, -⟩, ⟨-, -, satLink, -⟩, -⟩ := I.lent.ck
  obtain ⟨form, sph, f, hf, f0, sat⟩ := (link k).1 n π lk.cusp uπ
  have rep : RepOf ⟨n, hn, f, form f hf f0⟩ π := ⟨lk.cusp, uπ, sph.mono fun v ⟨a, h⟩ => ⟨a, sat v a h, h⟩⟩
  obtain ⟨θ, o⟩ := ArtinGaloisProofs.e_comp.ex_theta (I.lent.fn.1.2.2 a ε r hL).1 link satLink hL ArtinGaloisProofs.ParameterFamilyRepresentations.parameter_family_exists_rep rep
  replace T := T a ε r hL _ θ o
  obtain ⟨e, π', ψ, rep', rc, X⟩ := o
  obtain rfl := ArtinGaloisProofs.e_comp.rep_unique link one rep rep'
  dsimp only at e ψ
  subst e
  have par := (lk.rc ψ).1 rc
  replace T := T fun w hw => by
    have good := (I.lent2.inn.glob _ _ ρ w hn).1
    obtain ⟨τ, e⟩ := (I.lent2.auxiliaryHypotheses₃.gm.2.2 (LocalCorrespondence.lf w) θ.n).1 (ρ.loc w) good
    have pτ := I.lent2.auxiliaryHypotheses₃.df.rc a ε r hL k k (.refl k) _ ρ ρ w τ (AutomorphicRepresentationsGL.isConj_refl ρ) (by rw [e]; exact AutomorphicRepresentationsGL.Lc.RIso.refl)
    have iso := (((I.lent2.auxiliaryHypotheses₃.df.ex k k (.refl k) w θ.n).2 _).2 _ (par.1 w)).2.2
    have bd := fun V h => ((I.lent2.auxiliaryHypotheses₃.df.lc k k (.refl k) w).2.2.2 θ.n V (ρ.par (WeilDeligneDictionary.ptOf (.refl k) w)) h).2.2
    have irr := (hL.2.2.sc _ _ τ hn).1 ((LocalCorrespondence.LocalGenericityComparison.sc τ).2 (show AutomorphicRepresentationsGL.SC τ.rp from e ▸ sc w hw).2.2)
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1 := (I.main.llc.2.1.1 _).2.2
    exact (bd _ ((iso _).2 (ArtinGaloisProofs.ParameterFamilyRepresentations.iso_symm (X.1 w)))).2 ((bd _ (par.1 w)).1 ((ArtinGaloisProofs.WeilDeligneUnramifiedTwist.part6 Φ hΦ _
      ((ArtinGaloisProofs.e_small.formSmall I.lent2 (ArtinGaloisProofs.e_small.complexExponentSymmetry_of_correspondence I.lent2.pq I.lent2.auxiliaryHypotheses₃.sch) hL π ψ lk.cusp uπ rc).1 w)).1 (ArtinGaloisProofs.LocalConverseTensorDual.iso_irr ((iso _).1 pτ) irr)))
  refine ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2).elim, fun w φ h c m => ?_⟩
  obtain ⟨b, l, s, wt, e⟩ := X.2.2 w.1.embedding (IsTotallyComplex.isComplex _)
  rw [if_pos (by simp), ArtinGaloisProofs.SplitPlaceBaseChange.sum_single,
    ← ((I.lent2.auxiliaryHypotheses₃.di.ex k k _ w.1.embedding _ _ InfinitePlace.isReal_mk_iff.symm).2 _ (par.2 w.1.embedding)).2.2 b l s wt] at e
  rw [(LocalHarmonicAnalysis.parC_jC_iff_eq ρ w φ).1 h, ← TotallyRealFunctoriality.param_embedding_eq_complexParam] at m
  exact T.2 _ _ c (Multiset.mem_of_le e.ge m)

open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)

theorem und_eq_iff_under_eq (w : RamanujanSelberg.Pl k) (p : RamanujanSelberg.Pl Q0) : AutomorphicTensorProduct.und (rationals_le k) w = p ↔ w.under (𝓞 ℚ) = p.under (𝓞 ℚ) := by
  have eq {A : Type} [CommRing A] (f g : 𝓞 ℚ →+* A) : f = g :=
    RingHom.ext (Rat.ringOfIntegersEquiv.symm.surjective.forall.2 fun n => by simp only [eq_intCast, map_intCast])
  let e : 𝓞 ℚ ≃+* 𝓞 Q0 := RingOfIntegers.mapRingEquiv (IntermediateField.botEquiv ℚ CharactersWithLocalConditions.Qb).symm.toRingEquiv
  rw [AutomorphicTensorProduct.und, AutomorphicTensorProduct.below_eq_iff, IsDedekindDomain.HeightOneSpectrum.ext_iff, ← (Ideal.comap_injective_of_surjective e.toRingHom e.surjective).eq_iff,
    Ideal.comap_comap, eq (RingHom.comp _ e.toRingHom) (algebraMap _ _), eq e.toRingHom (algebraMap _ _)]
  rfl

theorem of_ncard {N K : Type} [Field N] [NumberField N] [Field K] [NumberField K] (f : N →+* K) {p : RamanujanSelberg.Pl ℚ}
    (h : {w : RamanujanSelberg.Pl K | w.under (𝓞 ℚ) = p}.ncard = Module.finrank ℚ K) (w : RamanujanSelberg.Pl N) (hw : w.under (𝓞 ℚ) = p) :
    w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  let := f.toAlgebra
  obtain ⟨W, _, _⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) w.asIdeal
  have : w.asIdeal.LiesOver p.asIdeal := ⟨hw ▸ rfl⟩
  have le := Set.ncard_le_ncard_of_injOn (s := {w : RamanujanSelberg.Pl K | w.under (𝓞 ℚ) = p}) (t := p.asIdeal.primesOver (𝓞 K)) (·.asIdeal)
    (fun w m => ⟨w.isPrime, ⟨congr($(m.symm).asIdeal)⟩⟩) fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext
  rw [h, IsFractionRing.finrank_eq (𝓞 ℚ) ℚ (𝓞 K) K, ← Ideal.sum_ramification_inertia_eq_finrank p.asIdeal, ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones] at le
  have pos (q : p.asIdeal.primesOver (𝓞 K)) (_ : q ∈ Finset.univ) : 1 ≤ q.1.ramificationIdx (𝓞 ℚ) * q.1.inertiaDeg (𝓞 ℚ) :=
    Nat.mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)
  have e := ((Finset.sum_eq_sum_iff_of_le pos).1 ((Finset.sum_le_sum pos).antisymm le) ⟨W, inferInstance, .trans W w.asIdeal _⟩ (Finset.mem_univ _)).symm
  simp only [Ideal.ramificationIdx_tower (R := 𝓞 ℚ) w.asIdeal W, Ideal.inertiaDeg_tower (R := 𝓞 ℚ) w.asIdeal W, mul_eq_one] at e
  exact ⟨e.1.1, e.2.1⟩

theorem tmp (I : In) [IsTotallyComplex k] : TemperedAtSplitPrimes k → UnitaryConverseTheorem.SolubleBaseChangeInduction.TemperedAtInfinityOfSupercuspidal k := by
  rintro ⟨N, _, _, T⟩
  obtain ⟨l, _, ⟨e⟩⟩ := I.lent2.models.1 N
  obtain ⟨K, _, hk, hl⟩ : ∃ K : CharactersWithLocalConditions.Fld, NumberField K ∧ k ≤ K ∧ l ≤ K :=
    ⟨k ⊔ l, { to_finiteDimensional := @IntermediateField.finiteDimensional_sup _ _ _ _ _ k l NumberField.to_finiteDimensional NumberField.to_finiteDimensional }, le_sup_left, le_sup_right⟩
  refine ⟨K, ‹_›, hk, fun p _ _ sp _ n ρ t c hn _ tw => ?_⟩
  have pos : 0 < n := by omega
  refine tpA I (T (p.under _) (of_ncard ((IntermediateField.inclusion hl).toRingHom.comp e.symm.toRingHom) ?_)) pos tw.1 fun w hw =>
    TotallyRealFunctoriality.supercuspidal_of_simpleType pos (t w) (I.lent2.inn.glob _ _ ρ w pos).1 (tw.2 w (by simp [UnitaryConverseTheorem.SolubleBaseChangeInduction.ov2, BaseChangeAndInduction.mem_placesOver₆, (und_eq_iff_under_eq w p).2 hw]))
  simp only [← und_eq_iff_under_eq]
  exact Eq.trans sp (IntermediateField.relfinrank_bot_left K)

end Quad

open AutomorphicRepresentationsGL AutomorphicTensorProduct BaseChangeAndInduction in
theorem quad (I : In) : CyclicBaseChange.C.ForallCyclicOverClass (fun _ => True) fun _ k' _ _ d _ _ _ C => d = 2 → IsTotallyComplex k' → TemperedAtSplitPrimes k' →
    UnitaryConverseTheorem.SolubleBaseChangeInduction.AllAutomorphicInduction C.le ∧ UnitaryConverseTheorem.SolubleBaseChangeInduction.AllUnitaryCuspFormsHaveBaseChange C.le ∧ Formal C := by
  intro k k' _ _ d s σ η C hd _ e t T
  have AI := CyclicBaseChange.C.allAutomorphicInduction_of_cyclic (fun k _ _ => CyclicBaseChange.I.tz k) k k' d s σ η C hd (.inr ⟨e, t⟩)
  have BC := SolubleTowers.M.bco k k' d s σ η C hd (.inr ⟨e, t⟩) (Quad.tmp I T) AI
  exact ⟨AI, BC, BaseChangeAndInduction.Main.f33 k k' d s σ η C hd AI BC⟩

end ArtinSoluble.Main.Wide
