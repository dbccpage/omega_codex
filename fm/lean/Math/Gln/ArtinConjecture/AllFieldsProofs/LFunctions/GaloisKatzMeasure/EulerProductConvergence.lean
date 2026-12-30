import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzNormRelation.PartialIdeles
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.HeckeSeries.Euler
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsLemmas.PartialEulerProduct
open ArtinSoluble ArtinSoluble.Z
open AutomorphicRepresentationsGL (Hecke)

variable {p : ℕ} [Fact p.Prime]

theorem field_eq {π π' : Form} (h : π'.G = π.G) : π'.K = π.K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup π'.K, ← InfiniteGalois.fixedField_fixingSubgroup π.K]
  exact congrArg IntermediateField.fixedField h

theorem rank_eq {ι : ℂ →+* ℂ_[p]} {π π' : Form} {χ : GQ → ℂ_[p]} (t : π.IsTwist ι χ π') : π'.N = π.N := by
  obtain ⟨α, aG, av⟩ := t.alg
  obtain ⟨η, k, -, av⟩ := av.exists_hecke
  have eK := field_eq t.field
  have aK := field_eq aG
  obtain ⟨K', φ, x, o, sph, wts, inf⟩ := π'
  obtain ⟨L, φa, xa, oa, spha, wtsa, infa⟩ := α
  dsimp only at eK aK η av
  subst eK aK
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨Q, hQ⟩ := Form.exists_isCusp ⟨π.K, φ, x, o, sph, wts, inf⟩
  exact (Form.IsTwist.cusp hP av t hQ).1.symm

theorem isPadicAvatar_twist_of_trivial {ι : ℂ →+* ℂ_[p]} {π π' : Form} {S : Set QPlace} {χ : GQ → ℂ_[p]} (tr : ArtinAllFieldsProofs.Z.G.IsTriv π)
    (c : IsChar π.G S χ) (t : π.IsTwist ι χ π') : π'.IsPadicAvatar ι χ := by
  refine ⟨(rank_eq t).trans tr.1, ⟨t.field ▸ c.cont, c.one, t.field ▸ c.mul, fun v hv => (hv trivial).elim⟩, ?_⟩
  refine t.frob.mono fun v f φ hφ => ?_
  rw [f φ (t.field ▸ hφ), Form.H, tr.2 v]
  simp [Polynomial.map_sub]

theorem pull_eq {K : IntermediateField ℚ Qb} [NumberField K] {S : Set QPlace} {χ : GQ → ℂ_[p]}
    (c : IsChar K.fixingSubgroup S χ)
    {rec : ArtinAllFieldsProofs.Z.Gal K (ArtinAllFieldsProofs.Z.G.levelOf K S) ≃* (K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S))}
    {g : ArtinAllFieldsProofs.Z.Gal K (ArtinAllFieldsProofs.Z.G.levelOf K S)} {x : K.fixingSubgroup} (e : rec g = QuotientGroup.mk x) :
    ArtinAllFieldsProofs.Z.G.pull rec χ g = χ x := by
  let f : K.fixingSubgroup →* ℂ_[p] :=
    { toFun := fun y => χ y
      map_one' := c.one
      map_mul' := fun a b => c.mul a a.2 b b.2 }
  have cl : IsClosed (f.ker : Set K.fixingSubgroup) :=
    isClosed_eq (continuousOn_iff_continuous_restrict.1 c.cont) continuous_const
  have le : ArtinAllFieldsProofs.Z.G.galKer K (ArtinAllFieldsProofs.Z.G.levelOf K S) ≤ f.ker := by
    refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ (Subgroup.normalClosure_le_normal ?_)) cl
    · rw [← MonoidHom.ker_toHomUnits f]
      exact Abelianization.commutator_subset_ker _
    · rintro y ⟨v, hv, I⟩
      exact c.unr v (fun m => hv ⟨v.ideal.under (𝓞 K), inferInstance,
        Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField _)⟩ ⟨v, m, rfl⟩ rfl) y y.2 I
  have m := le (QuotientGroup.eq.1 (((rec g).out_eq').trans e))
  change f ((rec g).out⁻¹ * x) = 1 at m
  change f (rec g).out = f x
  calc f (rec g).out = f (rec g).out * f ((rec g).out⁻¹ * x) := by rw [m, mul_one]
    _ = f x := by rw [← map_mul, mul_inv_cancel_left]

theorem char_ne {B : Base p} {G : Subgroup GQ} {S : Set QPlace} (h : B.IsModulus false G S (B.P false))
    {v : QPlace} (hv : v ∉ S) : v.char ≠ p := fun e => by
  obtain ⟨g, hg⟩ := B.exists_inducedPlace e
  by_cases hE : g ∈ B.E
  · refine hv (h.sub ?_)
    rw [Base.P, Base.placesOf_eq]
    exact ⟨g, by simp [Base.type, hE], hg⟩
  · refine hv (h.ConjugatePlaces_subset ?_).1
    rw [Base.P, Base.placesOf_eq]
    exact ⟨g, by simp [Base.type, hE], hg⟩

theorem inv_ι (ι : ℂ →+* ℂ_[p]) (z : ℂ) : ArtinAllFieldsProofs.Z.inv ι (ι z) = z :=
  ι.injective (Classical.epsilon_spec (p := fun x : ℂ => ι x = ι z) ⟨z, rfl⟩)

theorem image_pl_eq_levelOf (π : Form) (S : Set QPlace) : π.pl '' S = ArtinAllFieldsProofs.Z.G.levelOf π.K S :=
  Set.ext fun w => ⟨fun ⟨v, m, e⟩ => ⟨v, m, e ▸ rfl⟩, fun ⟨v, m, e⟩ => ⟨v, m, HeightOneSpectrum.ext e⟩⟩

theorem norm_loc {π : Form} {η : Hecke π.K} {k : (π.K →+* ℂ) → ℤ} (h : π.IsHecke η k) {w : RamanujanSelberg.Pl π.K}
    {ϖ : (LocalCorrespondence.lf w).Kˣ} (hϖ : ‖ϖ.val‖ = ((LocalCorrespondence.lf w).q : ℝ)⁻¹) :
    ‖(η.loc w ϖ : ℂ)‖ = (((LocalCorrespondence.lf w).q : ℝ)⁻¹) ^ π.x := by
  rw [← hϖ, Hecke.loc_apply, h.norm, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion]

theorem multipliable {K : Type} [Field K] [NumberField K] (S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) (c : {w // w ∉ S} → ℂ) {x : ℝ}
    (hc : ∀ w, ‖c w‖ ≤ ((ArtinAllFieldsProofs.Z.nrm K w.1 : ℝ)⁻¹) ^ x) {s : ℂ} (hs : 1 < s.re + x) :
    Multipliable fun w : {w // w ∉ S} => (1 - c w * (ArtinAllFieldsProofs.Z.nrm K w.1 : ℂ) ^ (-s))⁻¹ := by
  have sum := (ArtinSoluble.C.Zeta.HeckeSeries₂.summable_ideal K hs).comp_injective
    (i := fun w : {w // w ∉ S} => w.1.asIdeal) fun a b e => Subtype.ext (HeightOneSpectrum.ext e)
  have bd : ∀ w, ‖c w * (ArtinAllFieldsProofs.Z.nrm K w.1 : ℂ) ^ (-s)‖ ≤ ((ArtinAllFieldsProofs.Z.nrm K w.1 : ℝ) ^ (s.re + x))⁻¹ := fun w => by
    have n0 : 0 < ArtinAllFieldsProofs.Z.nrm K w.1 := zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w.1)
    have n0' : (0 : ℝ) < (ArtinAllFieldsProofs.Z.nrm K w.1 : ℝ) := Nat.cast_pos.2 n0
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos n0, Complex.neg_re, Real.rpow_neg n0'.le, Real.rpow_add n0',
      mul_inv, mul_comm ((ArtinAllFieldsProofs.Z.nrm K w.1 : ℝ) ^ s.re)⁻¹, ← Real.inv_rpow n0'.le x]
    exact mul_le_mul_of_nonneg_right (hc w) (by positivity)
  have small : ∀ᶠ w in cofinite, ‖c w * (ArtinAllFieldsProofs.Z.nrm K w.1 : ℂ) ^ (-s)‖ ≤ 1 / 2 :=
    (sum.tendsto_cofinite_zero.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).mono fun w h =>
      (bd w).trans h
  refine (multipliable_one_add_of_summable (f := fun w : {w // w ∉ S} =>
    (1 - c w * (ArtinAllFieldsProofs.Z.nrm K w.1 : ℂ) ^ (-s))⁻¹ - 1) ?_).congr fun w => by ring
  refine (sum.mul_left 2).of_norm_bounded_eventually (small.mono fun w h => ?_)
  set u := c w * (ArtinAllFieldsProofs.Z.nrm K w.1 : ℂ) ^ (-s) with hu
  have n : 1 / 2 ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le 1 u
    rw [norm_one] at this; linarith
  have ne : 1 - u ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [norm_norm, show (1 - u)⁻¹ - 1 = u / (1 - u) by field_simp; ring, norm_div, div_le_iff₀ (by linarith)]
  calc ‖u‖ ≤ ((ArtinAllFieldsProofs.Z.nrm K w.1 : ℝ) ^ (s.re + x))⁻¹ := bd w
    _ ≤ _ := by
      have : (0 : ℝ) ≤ ((ArtinAllFieldsProofs.Z.nrm K w.1 : ℝ) ^ (s.re + x))⁻¹ := by positivity
      show _ ≤ 2 * ((ArtinAllFieldsProofs.Z.nrm K w.1 : ℝ) ^ (s.re + x))⁻¹ * ‖1 - u‖
      nlinarith

end ArtinAllFieldsLemmas.PartialEulerProduct
