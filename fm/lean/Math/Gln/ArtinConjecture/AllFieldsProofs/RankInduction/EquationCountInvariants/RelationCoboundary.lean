import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Cohomology
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LocalInvariant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CandidateLiftErased
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime}

theorem lc_toZMod {D : Type} [TopologicalSpace D] [Monoid D] (l : D →ₜ* Multiplicative ℤ_[p]) :
    IsLocallyConstant fun g => PadicInt.toZMod (l g).toAdd := by
  have h : IsLocallyConstant ((Pres.red p 1).comp l) :=
    (IsLocallyConstant.iff_continuous _).2 ((Pres.red p 1).comp l).continuous
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    ((IsLocallyConstant.iff_eventually_eq _).1 h g).mono fun g' e => ?_
  have e' : PadicInt.toZModPow 1 (l g').toAdd = PadicInt.toZModPow 1 (l g).toAdd := congrArg Multiplicative.toAdd e
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one] at e'
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  exact e'

theorem exists_add_hom (L : LocBasis v) {X : Type} [AddCommGroup X] [Module (ZMod p) X] (m0 : X)
    (m : Fin (v.place.locDeg F.G + 1) → X) :
    ∃ χ : Dec v → X, IsLocallyConstant χ ∧ (∀ g h, χ (g * h) = χ g + χ h) ∧ χ L.s = m0 ∧ ∀ i, χ (L.g i) = m i := by
  classical
  obtain ⟨c, cs, cg⟩ := L.s_class
  refine ⟨fun g => (c g).toAdd • m0 + ∑ i, PadicInt.toZMod (L.l i g).toAdd • m i, ?_, fun g h => ?_, ?_, fun j => ?_⟩
  · have h1 : IsLocallyConstant c := (IsLocallyConstant.iff_continuous _).2 c.continuous
    have h2 : IsLocallyConstant fun g i => PadicInt.toZMod (L.l i g).toAdd :=
      (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun i => (lc_toZMod (L.l i)).continuous)
    exact h1.comp₂ h2 fun a b => a.toAdd • m0 + ∑ i, b i • m i
  · simp only [map_mul, toAdd_mul, map_add, add_smul, Finset.sum_add_distrib]
    abel
  · simp [cs, (L.tors L.s).1 L.s_mem]
  · simp [cg, L.dual, apply_ite PadicInt.toZMod, ite_smul]

theorem exists_line (L : LocBasis v) {X : Type} [AddCommGroup X] [Module (ZMod p) X] (c : Dec v → Dec v → X)
    (lc : IsLocallyConstant (Function.uncurry c))
    (rel : ∀ g h l, c (g * h) l + c g h = c h l + c g (h * l)) :
    ∃ o : X, ∀ U : AddSubgroup X, o ∈ U → ∀ (m0 : X) (m : Fin (v.place.locDeg F.G + 1) → X),
      ∃ w : Dec v → X, IsLocallyConstant w ∧ w L.s = m0 ∧ (∀ i, w (L.g i) = m i) ∧
        ∀ g h, c g h + w g + w h - w (g * h) ∈ U := by
  classical
  have : IsCNL (ZMod p) := {}
  have hp : (p : ZMod p) ∈ nonunits (ZMod p) := by simp
  have e1 {g : 𝔾 p} (h : g ∈ F.G) : LocalPair.epsA (ZMod p) g = 1 := (LocalPair.epsA_eq_map_eps hp _ g).trans (Pres.toZMod_eps h)
  let i : LocalPair.LG F.K v.place → Dec v := fun a => ⟨⟨a, a.2.2⟩, a.2.1⟩
  have ci : Continuous i := by fun_prop
  have two : LocalPair.IsTwo (ZMod p) fun a b => c (i a) (i b) :=
    ⟨hp, .of_isLocallyConstant (lc.comp_continuous (f := fun x : _ × _ => (i x.1, i x.2)) (by fun_prop)),
      fun a b d => by rw [e1 a.2.2, one_smul]; exact rel (i a) (i b) (i d)⟩
  refine ⟨LocalPair.inv (ZMod p) fun a b => c (i a) (i b), fun U hU m0 m => ?_⟩
  let q := (U.toZModSubmodule p).mkQ
  have hq (x : X) : x ∈ U ↔ q x = 0 := by simp [q]
  have k : LocalPair.Killed (ZMod p) (X ⧸ U.toZModSubmodule p) := ⟨1, fun r h x => by
    rw [pow_one, IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at h
    rw [h, zero_smul]⟩
  have t := two.map q
  have z := (hq _).1 hU
  rw [← two.inv_map, t.inv_disc k] at z
  obtain ⟨u, su, hu⟩ := (Dual.inv_eq_zero_iff (Dual.isTwist_twist _ _) (t.mem_Z2 k)).1 z
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (Submodule.mkQ_surjective _))
  have hs (x) : q (s x) = x := LinearMap.congr_fun hs x
  let w₀ : Dec v → X := fun g => s (-u g.1)
  have lw : IsLocallyConstant w₀ :=
    (Pres.lc_of_smoothOn su (Subtype.val : Dec v → _) continuous_subtype_val (·.2)).comp fun x => s (-x)
  obtain ⟨χ, lχ, aχ, χs, χg⟩ := exists_add_hom L (m0 - w₀ L.s) fun j => m j - w₀ (L.g j)
  refine ⟨fun g => w₀ g + χ g, lw.add lχ, by simp [χs], fun j => by simp [χg], fun g h => ?_⟩
  have inc (a : Dec v) : i (LocalPair.toLoc v.place a.1) = a := by
    obtain ⟨x, e⟩ := LocalPair.exists_incl (w := v.place) (g := a.1) a.2
    rw [← e, LocalPair.toLoc_incl]
    exact Subtype.ext e
  have ee := hu g.1 h.1 g.2 h.2
  simp only [inc] at ee
  rw [k.twist hp, e1 g.1.2, one_smul] at ee
  rw [hq]
  simp only [map_add, map_sub, aχ, ee, w₀, hs, Subgroup.coe_mul]
  abel

end ArtinAllFieldsProofs.CandidateLiftErased
