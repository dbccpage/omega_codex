import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicSteps.LocalClasses
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicStepsUnramified
open ArtinSoluble ArtinAllFields ArtinAllFields.Gal DiscreteCohomology
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {w : Place p}

theorem pTors_zmodp : IsTorsionKilledByPow p (ZMod p) := ⟨1, fun a => by rw [nsmul_eq_mul, pow_one, ZMod.natCast_self, zero_mul]⟩

abbrev trivialModPRep (F : Fld E) : Representation ℤ F.K.toSubgroup (ZMod p) := Representation.trivial ℤ _ _

theorem pmul_eps (g : F.G) (a : ZMod p) : pmul (eps p g : ℤ_[p]) a = a := by
  obtain ⟨k, hk, hq⟩ := F.q_spec
  let f : ZMod (p ^ 1) →+ ZMod p := (ZMod.castHom (dvd_of_eq (pow_one p).symm) _).toAddMonoidHom
  obtain ⟨x, rfl⟩ : ∃ x, f x = a := (ZMod.castHom_surjective (dvd_of_eq (pow_one p).symm)) a
  have e : PadicInt.toZModPow 1 (eps p g : ℤ_[p]) = 1 := by
    rw [show (eps p g : ℤ_[p]) = _ from F.ε_eq g, map_add, map_one, map_mul, map_natCast,
      (ZMod.natCast_eq_zero_iff _ _).2 (hq ▸ pow_dvd_pow p hk), zero_mul, add_zero]
  rw [← map_pmul (IsTorsionKilledByPow.zmod 1) pTors_zmodp f, pmul_zmod, e, one_mul]

theorem pairing1 : ArtinSoluble.Dual.IsPairing (trivialModPRep F) (trivialModPRep F) AddMonoidHom.mul :=
  ⟨pTors_zmodp, fun g x y => (pmul_eps g _).symm⟩

theorem isFin1 : IsFin p (trivialModPRep F) := ⟨inferInstance, fun _ => ⟨default, fun _ _ => rfl⟩, pTors_zmodp⟩

theorem isDual_trivialModPRep : ArtinSoluble.Dual.IsDual (trivialModPRep F) (trivialModPRep F) AddMonoidHom.mul :=
  ⟨pairing1, isFin1, isFin1, inferInstance, fun x h => by simpa using h 1, fun x h => by simpa using h 1⟩

theorem b1_iff {H : Subgroup (𝔾 p)} {h : F.K.toSubgroup → ZMod p} :
    h ∈ B1 (trivialModPRep F) H ↔ ∀ g : F.G, ↑g ∈ H → h g = 0 :=
  ⟨fun ⟨m, hm⟩ g hg => by simpa using hm g hg, fun h' => ⟨0, fun g hg => by simpa using h' g hg⟩⟩

theorem mem_homs_iff_mem_Z1S {S : F.Lev} {h : F.G → ZMod p} : h ∈ S.homs (ZMod p) ↔ h ∈ ArtinSoluble.Dual.Z1S (trivialModPRep F) S.set := by
  rw [ArtinAllFields.Fld.Lev.mem_homs_zmod]
  constructor
  · rintro ⟨a, c, i⟩
    refine ⟨⟨?_, fun x y _ _ => by simpa using a x y⟩, i⟩
    have h0 : h 1 = 0 := by simpa using a 1 1
    obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 ((isOpen_discrete ({0} : Set (ZMod p))).preimage c)
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO
      (show (1 : 𝔾 p) ∈ O from (Set.ext_iff.1 e 1).2 h0)
    exact ⟨U, fun x u _ _ hu => by rw [a, (show h u = 0 from (Set.ext_iff.1 e u).1 (hU hu)), add_zero]⟩
  · rintro ⟨⟨⟨U, hU⟩, a⟩, i⟩
    refine ⟨fun x y => by simpa using a x y trivial trivial, IsLocallyConstant.continuous ?_, i⟩
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    refine ⟨(fun y : F.G => x⁻¹ * y) ⁻¹' (Subtype.val ⁻¹' (U : Set (𝔾 p))),
      (U.isOpen'.preimage continuous_subtype_val).preimage (continuous_const_mul _), by simp, fun y hy => ?_⟩
    have := hU x (x⁻¹ * y) trivial trivial hy
    rwa [mul_inv_cancel_left] at this

end ArtinAllFieldsProofs.CyclicStepsUnramified
