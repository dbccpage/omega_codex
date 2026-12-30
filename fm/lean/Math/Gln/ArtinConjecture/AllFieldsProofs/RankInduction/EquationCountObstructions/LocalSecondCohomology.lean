import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Cohomology
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalCocycleObstruction
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA ArtinSoluble.LocalPair

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {X : Type} [AddCommGroup X] [Module (ZMod p) X]

theorem exists_hom (L : LocBasis v) (m : Dec v → X) : ∃ u : Dec v → X, IsLocallyConstant u ∧ (∀ g h, u (g * h) = u g + u h) ∧
    u L.s = m L.s ∧ ∀ i, u (L.g i) = m (L.g i) := by
  obtain ⟨c, cs, cg⟩ := L.s_class
  let ρ : ℤ_[p] →+* ZMod p := (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)).comp (PadicInt.toZModPow 1)
  let r (i) (g : Dec v) : ZMod p := ρ (L.l i g).toAdd
  have rc (i) : IsLocallyConstant (r i) := by
    have h1 : IsLocallyConstant fun g => ((Pres.red p 1).comp (L.l i) g).toAdd :=
      (IsLocallyConstant.iff_continuous _).2 ((Pres.red p 1).comp (L.l i)).continuous
    exact h1.comp (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p))
  have cc : IsLocallyConstant fun g => (c g).toAdd := (IsLocallyConstant.iff_continuous _).2 c.continuous
  have ls (i) : L.l i L.s = 1 := (L.tors _).1 L.s_mem i
  refine ⟨fun g => (c g).toAdd • m L.s + ∑ i, r i g • m (L.g i), ?_, fun g h => ?_, ?_, fun j => ?_⟩
  · refine (cc.comp (· • m L.s)).add ?_
    exact ((IsLocallyConstant.iff_continuous _).2 (continuous_pi fun i => (rc i).continuous)).comp
      fun x : Fin _ → ZMod p => ∑ i, x i • m (L.g i)
  · simp only [r, map_mul, toAdd_mul, map_add, add_smul, Finset.sum_add_distrib]; abel
  · simp [r, cs, ls]
  · simp [r, cg, L.dual, apply_ite]

theorem exists_cochain_coboundary_mem_subgroup (L : LocBasis v) {c : Dec v → Dec v → X} (lc : IsLocallyConstant (Function.uncurry c))
    (rel : ∀ g h l, c g h + c (g * h) l = c h l + c g (h * l)) :
    ∃ o : X, ∀ U : AddSubgroup X, o ∈ U → ∀ m : Dec v → X, ∃ u : Dec v → X, IsLocallyConstant u ∧
      u L.s = m L.s ∧ (∀ i, u (L.g i) = m (L.g i)) ∧ ∀ g h, c g h + u g + u h - u (g * h) ∈ U := by
  classical
  have : IsCNL (ZMod p) := {}
  have hp : (p : ZMod p) ∈ nonunits (ZMod p) := by simp
  have e1 {g : 𝔾 p} (h : g ∈ F.G) : epsA (ZMod p) g = 1 := (epsA_eq_map_eps hp _ g).trans (Pres.toZMod_eps h)
  let i : LG F.K v.place → Dec v := fun a => ⟨⟨a, a.2.2⟩, a.2.1⟩
  have ci : Continuous i := by fun_prop
  have two : IsTwo (ZMod p) fun a b : LG F.K v.place => c (i a) (i b) :=
    ⟨hp, .of_isLocallyConstant (lc.comp_continuous (ci.prodMap ci)),
      fun a b d => by rw [e1 a.2.2, one_smul]; exact (add_comm _ _).trans (rel (i a) (i b) (i d))⟩
  refine ⟨LocalPair.inv (ZMod p) fun a b : LG F.K v.place => c (i a) (i b), fun U h m => ?_⟩
  obtain ⟨Z, _, _, q, su, hq⟩ : ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module (ZMod p) Z) (q : X →ₗ[ZMod p] Z),
      Function.Surjective q ∧ ∀ x, x ∈ U ↔ q x = 0 :=
    ⟨_, _, _, (U.toZModSubmodule p).mkQ, Submodule.mkQ_surjective _, by simp⟩
  have k : Killed (ZMod p) Z := ⟨1, fun r h x => by
    rw [pow_one, IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at h; rw [h, zero_smul]⟩
  have t := two.map q
  have z := (hq _).1 h
  rw [← two.inv_map, t.inv_disc k] at z
  obtain ⟨w, sw, hw⟩ := (Dual.inv_eq_zero_iff (Dual.isTwist_twist _ _) (t.mem_Z2 k)).1 z
  have lw : IsLocallyConstant fun g : Dec v => w g := Pres.lc_of_smoothOn sw (Subtype.val : Dec v → _) continuous_subtype_val (·.2)
  have he (a b : Dec v) : q (c a b) = w b - w (a * b : Dec v) + w a := by
    have j (a : Dec v) : i (toLoc v.place a.1) = a := by
      obtain ⟨x, e⟩ := exists_incl (w := v.place) (g := a.1) a.2
      rw [← e, toLoc_incl]; exact Subtype.ext e
    have := hw a b a.2 b.2
    simp only [j] at this
    rw [k.twist hp, e1 a.1.2, one_smul] at this
    simpa only [Subgroup.coe_mul] using this
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 su)
  have hs (z) : q (s z) = z := LinearMap.congr_fun hs z
  obtain ⟨u, lu, mu, us, ug⟩ := exists_hom L fun g => m g + s (w g)
  refine ⟨fun g => u g - s (w g), lu.sub (lw.comp s), by simp [us], fun j => by simp [ug], fun g h => ?_⟩
  simp only [hq, map_add, map_sub, hs, he, mu]; abel

end ArtinAllFieldsProofs.LocalCocycleObstruction
