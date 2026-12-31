import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Filter Topology IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂)
open ProPGrothendieck.AbsoluteGenusZero.N (GaloisGroupOverLine)
open AbsoluteGrothendieck.L0 (Qb)
open Multiplicative
theorem localGroupNonscalarOnTripod_of (k0 : K0) : LocalGroupNonscalarOnTripod := by
  intro p hp g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 g2 ι Y χ l un cl hl φ hφ f0 f1
  obtain ⟨F, _, _, _, u, r, fd⟩ := k0 p g n K Ω P E X p2 g2 ι Y
  obtain ⟨⟨C, mc⟩, -, ⟨k, f, fk, fc, hf⟩, f4⟩ := id fd
  obtain ⟨π, hπ⟩ := AbsoluteGenusZero.N.v0_pi (k := k) (u := u)
  have L : k1L r f π := ⟨fk, fc, fun γ => ⟨fun y => (hf γ).1.elim fun t a => (a.2 y).trans ((algebraMap (Qb p) F).injective ((a.1 _).symm.trans (hπ γ _))), hπ γ, (hf γ).2⟩⟩
  have ly := AbsoluteGenusZero.layersGenusZero_holds
  obtain ⟨v, w, ζ, fm⟩ : ∃ (v : _ → AbsoluteGenusZero.Cusp₂ Y.T → _) (w : _) (ζ : _), AbsoluteGenusZero.IsLayerCoordinateSystem r v w ζ := AbsoluteGenusZero.at_of ly AbsoluteGenusZero.metabelianQuotients_holds₄ AbsoluteGenusZero.g0_holds (AbsoluteGenusZero.a1_of ly AbsoluteGenusZero.a0_holds) (AbsoluteGenusZero.a2_of ly AbsoluteGenusZero.a0_holds) p 0 _ Y.T F _ C r p2 mc
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using fm.1.prim 1
  obtain ⟨σ, s1, s2, m, y, s3, s4⟩ := exists_aut_moving_root_of_one_sub_zeta p2 k fk z1
  choose κ k1 k2 k3 using fun γ : GaloisGroupOverLine k u => f4 γ.toRingEquiv (π γ).toRingEquiv (k1_u γ) (hπ γ)
  have cj : ∀ γ d, ActionSendsTo X (f γ) (Y.i d) (Y.i ((κ γ).1.1 d)) := fun γ => mc.2.2.1.forall.2 fun s => ((hf γ).2 s).elim fun t o => (k1 γ).2 s t o.1 ▸ o.2
  have km : ∀ γ γ' d, (κ (γ * γ')).1.1 d = (κ γ).1.1 ((κ γ').1.1 d) := fun γ γ' d => Y.inj (X.inj (by rw [show X.j _ = _ from cj _ _, show X.j _ = _ from cj γ _, show X.j _ = _ from cj γ' _, map_mul]; group))
  have kn : ∀ γ (N : ℕ), (κ (γ ^ N)).1.1 = (κ γ).1.1 ^ N := fun γ N => N.rec (MulEquiv.ext fun d => Y.inj (X.inj ((cj _ d).trans (by simp)))) fun N q => MulEquiv.ext fun d => by rw [pow_succ, pow_succ, km, q]; rfl
  have c1 : cyclotomicCharacter _ p σ.toRingEquiv = 1 := Units.ext (PadicInt.ext_of_toZModPow.1 fun m => by
    have := (cyclotomicCharacter.spec p σ.toRingEquiv _ (fm.1.prim m).pow_eq_one).symm.trans ((s2 m _ (fm.1.prim m).pow_eq_one).trans (pow_one _).symm)
    rw [AbsoluteGenusZero.primitiveRoot_pow_eq_pow_iff_zmod_eq (fm.1.prim m) (NeZero.ne _), ZMod.natCast_zmod_val] at this
    exact this.trans (by simp))
  have sn : ∀ N : ℕ, (σ ^ N).toRingEquiv = (σ.toRingEquiv : RingAut _) ^ N := map_pow (MulSemiringAction.toRingAut _ _) σ
  have x1 : ∀ γ (N : ℕ), π γ = σ → (κ (γ ^ N)).1.2.1 = 1 := fun γ N e => by rw [k3, map_pow, e, sn, map_pow, c1, one_pow]
  have cu : ∀ γ (N : ℕ) i q, π γ = σ → ((κ (γ ^ N)).1.2.2 (nmA Y.T i) = q • nmA Y.T i ↔ ∀ t, ((κ γ).1.1 ^ N) (Y.T.c i (ofAdd t)) = q * Y.T.c i (ofAdd t) * q⁻¹) := fun γ N i q e =>
    Subtype.ext_iff.trans (funext_iff.trans (forall_congr' fun t => Eq.congr_left (by have := ((κ (γ ^ N)).2.2.2 (nmA Y.T i) t).symm; rwa [x1 γ N e, kn, Units.val_one, one_mul] at this)))
  obtain ⟨γ, e, c0⟩ : ∃ γ, π γ = σ ∧ ∀ t, (κ γ).1.1 (Y.T.c 0 t) = Y.T.c 0 t := by
    obtain ⟨γ, e⟩ := exists_lift_of_fixes_base_field fd L s1
    obtain ⟨q, -, o⟩ := (k2 (γ ^ 1)).2 (nmA Y.T 0)
    obtain ⟨s, hs⟩ := mc.2.2.1 q⁻¹
    obtain ⟨t, ht⟩ := k1_mk (k := k) (u := u) s.1.toRingEquiv (s.1.commutes ⟨u, mem_adjoin_simple_self _ u⟩) fun c _ => k1_gc s c
    obtain ⟨t1, t2⟩ := k1_ge fd p2 L (DFunLike.congr_fun ht)
    exact ⟨t * γ, by rw [map_mul, t1, one_mul, e], fun x => Y.inj (X.inj (by rw [km, show X.j _ = _ from cj t _, t2, hs, show (κ γ).1.1 (Y.T.c 0 x) = _ from (cu γ 1 0 q e).1 o x.toAdd]; simp [mul_assoc]))⟩
  have cN : ∀ (N : ℕ) t, ((κ γ).1.1 ^ N) (Y.T.c 0 t) = Y.T.c 0 t := fun N t => MulAction.mem_stabilizer_iff.1 (pow_mem (show (κ γ).1.1 ∈ MulAction.stabilizer _ _ from c0 t) N)
  choose q _ hq using fun N : ℕ => (k2 (γ ^ N)).2 (nmA Y.T 1)
  have eq := fun N => (cu γ N 1 _ e).1 (hq N) 1
  have nF := crossedHom_aut_pow_c_one_eq_pow Y.T cl hφ f0 f1 (κ γ).1.1 (κ γ).2.1 (c0 _) (isConj_iff.2 ⟨q 1, (eq 1).symm⟩)
  refine frequently_iff.2 fun {U} hU => ?_
  have : Pf (padicAbsGaloisGroup p) := {}
  obtain ⟨N, N0, hN⟩ := exists_pow_mem_nhds_one_of_profinite hU (f γ, π γ)
  rw [Prod.pow_mk, ← map_pow, ← map_pow] at hN
  refine ⟨_, hN, (L.2.2 _).1, by simpa only [kn, LocalTripod.c, cN] using cj (γ ^ N) (Y.c 0), _, isConj_iff.2 ⟨q N, (eq N).symm⟩, kn γ N ▸ cj (γ ^ N) (Y.c 1), fun a a0 x o => s4 ?_⟩
  obtain ⟨Φ, h⟩ := exists_shiftedCocycle Y.T
  obtain ⟨m1, m2⟩ := mem_cover_and_crossed_map_point_mass_key Y.T un cl hl hφ f0 f1 h (q := q (N * a * p ^ 1)) (y := x) (by rw [← eq, nF, map_pow, ← o, nF, pow_mul, pow_mul])
  refine fixes_roots_of_pow_fixes_roots σ.toRingEquiv s2 (mul_ne_zero (mul_ne_zero N0 a0) (NeZero.ne (p ^ 1))) (sub_ne_zero.2 (z1.ne_one hp.1.one_lt).symm) ((map_sub ..).trans (by rw [map_one]; exact congrArg _ (s2 1 _ (fm.1.prim 1).pow_eq_one))) (fun j => ?_) m y s3
  rw [← sn, ← e, ← map_pow]
  exact exists_fixed_root_one_sub_root_of_unity h (x1 γ _ e) (k2 _) (((cu γ _ 0 1 e).2 fun t => by simp [cN]).trans (one_smul _ _)) (hq _) m1 m2 fm.1 (AbsoluteGenusZero.xa_of ly AbsoluteGenusZero.metabelianQuotients_holds₄ p 0 _ Y.T F _ C r p2 mc v w ζ (γ ^ (N * a * p ^ 1)).toRingEquiv (π (γ ^ (N * a * p ^ 1))).toRingEquiv fm (hπ _) _ (k1 _)).1 j
end ProPGrothendieck.MotivicMarkedExtensions.G
