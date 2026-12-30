import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.GoodFields
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Main

open NumberField Filter RamanujanSelberg
open scoped ComplexConjugate

namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open LocalLanglandsTheory (Qb GQ SU2)
open WeilDeligneTheory (Pt Par IrrF)
open AutomorphicRepresentationsGL (rec' IsIsomorphicRep)
open GeneralLinearForms.Local (CompletionLanglandsSubgroup PlaceOf Family IsRec)
open GeneralLinearForms.LocalBijection

theorem eq_of_dualOf (good : St_good) (weil : St_weil) (term : St_term) {x : Pt} {r : AutomorphicRepresentationsGL.RecFun x} {p : Nat.Primes} {i : Qb →+* PadicAlgCl p} {par : Map x.v (emb x i)}
    (R : AutomorphicRepresentationsGL.IsRec x r) (hi : Induces x i) (B : IsBijection par) (all : ∀ n (π : Irr x.v n), DualOf i (par π) (r _ (underlyingRep π))) {n} (π : Irr x.v n) {φ} (h : DualOf i (par π) φ) :
    φ = r _ (underlyingRep π) := by
  obtain ⟨-, e, he, -⟩ := weil x p i hi
  have g := ((good x n).2 π π).1
  have o : Over i (1 : CompletionLanglandsSubgroup (emb x i)).1.1 1 := fun a => (one_smul (QuaternionForms.WeilGroup p) _).symm
  have d := (h 1 1 o).symm.trans (all n π 1 1 o)
  rw [show GaussianFoundations.Lie.S3.equivSU2 (1 : CompletionLanglandsSubgroup (emb x i)).1.2 = 1 from map_one _, (term weil x).1, (term weil x).1, R.dim _ _ g, Nat.cast_inj] at d
  obtain ⟨ρ, gρ, rfl⟩ := R.surj _ φ d
  obtain ⟨π', rfl⟩ := (good x n).1 π.pos ρ gρ
  refine (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.rc_of LocalCoefficients.wlf R).reciprocity_eq_of_iso gρ (((good x n).2 π' π).2.1 ((B.injective π' π).1 (funext fun y => ?_)))
  have o := (he (toWeil y⁻¹) _).2 rfl
  simpa only [inv_inv] using (all n π' y⁻¹ _ o).trans (h y⁻¹ _ o).symm

theorem result_of [Footing] (good : St_good) (prime : St_prime) (weil : St_weil) (term : St_term) (family : St_family) (canon : St_canon) (component : St_component) (global : St_global)
    (single : St_single) (embeds : St_embeds) (split : St_split) (loc : St_local) (artin : St_artin) (G : Given) : Result := fun x => by
  refine ⟨fun n hn ρ => ⟨(good x n).1 hn ρ, fun ⟨π, e⟩ => e ▸ ((good x n).2 π π).1⟩, prime x, fun p i hi => ?_⟩
  obtain ⟨pl, e, he, -⟩ := weil x p i hi
  obtain ⟨R, hR, hK⟩ := family G.transfers
  have all (a) (ε : Deligne.Constants) (par : Map x.v (emb x i)) (ha : Deligne.IsArtinMap (emb x i) x.v a) (hε : Deligne.IsDeligneLanglands ε) (c : IsCorrespondence a ε par) :
      ∀ n (π : Irr x.v n), DualOf i (par π) (rec' x _ (underlyingRep π)) := by
    have gl := canon _ p _ _ a ε par R (hK _).1 ha hε c (hK _).2
    refine loc good weil embeds split x _ p i par (G.recs.1 x) hi c.toIsBijection fun n π d => ?_
    obtain ⟨γ, hγ⟩ := gl.discrete π d
    obtain ⟨t, v⟩ := global weil component G (Langlands.tied G.transfers) R hR x p i hi n π γ hγ
    exact single weil term x p i hi _ _ ((c.discrete π).1 d) t fun g σ o => by rw [gl.compatible π γ hγ]; exact v g σ o
  obtain ⟨ε, hε, -⟩ := Deligne.endConstantsOf
  have ex (a) (ha : Deligne.IsArtinMap (emb x i) x.v a) : ∃ par : Map x.v (emb x i), IsCorrespondence a ε par :=
    have ⟨par, c, _⟩ := s_correspondence _ p _ _ a ε (hK _).1 ha hε; ⟨par, c⟩
  refine ⟨pl, ⟨fun w => ⟨e w, (he w _).2 rfl, fun σ o => Subtype.ext ((he w σ).1 o)⟩,
    fun σ => ⟨e.symm σ, (he _ _).2 (by simp), fun w o => e.eq_symm_apply.2 (Subtype.ext ((he w σ).1 o)).symm⟩⟩, ?_, fun a ha => ?_,
    fun a ε par ha hε c n π φ => ⟨eq_of_dualOf good weil term (G.recs.1 x) hi c.toIsBijection (all a ε par ha hε c) π, fun h => h ▸ all a ε par ha hε c n π⟩⟩
  · obtain ⟨a, ha, -⟩ := ((Deligne.endClassOf.2 x.k).1 p _ _ pl).1
    obtain ⟨par, c⟩ := ex a ha
    exact ⟨a, ε, par, ha, hε, c⟩
  · obtain ⟨par, c⟩ := ex a ha
    exact artin good weil x _ p i a par (G.recs.1 x) hi c.toIsBijection c.determinants (all a ε par ha hε c 1)

end GeneralLinearForms.LocalLanglandsComparisonSteps
