import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.OrbitUpperBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace B
open ProPGrothendieck.SurfaceGroupOuterActions.C (exists_generators_le_card_of_injective_zmod differenceDegreeBelow differenceDegreeBelow_iteratedDifference_singleton iteratedDifference_addMonoidHom_comp₂ differenceDegreeBelow_mono differenceDegreeBelow_of_factorsThrough iteratedDifference_comp_monoidHom exists_iteratedDifference_eq_zero_of_isPGroup)
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem eq_zero_of_iteratedDifference_generators_one {A : Type} [AddCommGroup A] : ∀ (c : ℕ) (f : X.Q → A), IsLocallyConstant f → differenceDegreeBelow c f → (∀ l : List X.I, l.length < c → IteratedDifference₂ (l.map X.z) f 1 = 0) → f = 0
  | 0, _, _, d, _ => d [] rfl
  | c + 1, f, k, d, h => by
    let D : Subgroup X.Q := ⟨⟨⟨{x | ∀ y, f (x * y) = f y}, fun u v y => by rw [mul_assoc, u, v]⟩, fun y => by rw [one_mul]⟩, fun u y => by rw [← u, mul_inv_cancel_left]⟩
    funext y
    have := mem_closed_subgroup_of_frame_generators D (by
      convert isClosed_iInter fun y => ((k.comp_continuous (continuous_mul_const y)).isClosed_fiber (f y))
      ext x
      simp [D]) (fun i y => sub_eq_zero.1 (congrFun (eq_zero_of_iteratedDifference_generators_one c (IteratedDifference₂ [X.z i] f) ((k.comp_continuous (continuous_const_mul _)).sub k) (differenceDegreeBelow_iteratedDifference_singleton d _)
        fun l e => by simpa [dl_append] using h (l ++ [i]) (by simpa using e)) y)) y 1
    rw [mul_one] at this
    exact this.trans (h [] (by simp))
variable (X) in
def locallyConstantDegreeBelow (c m : ℕ) : AddSubgroup (X.Q → ZMod (p ^ m)) where
  carrier := {f | IsLocallyConstant f ∧ differenceDegreeBelow c f}
  add_mem' u v := ⟨u.1.add v.1, fun l e => by rw [iteratedDifference_add₄, u.2 l e, v.2 l e, add_zero]⟩
  zero_mem' := ⟨.const _, fun l _ => iteratedDifference_zero₅ l⟩
  neg_mem' u := ⟨u.1.neg, fun l e => by rw [← zero_sub, iteratedDifference_sub₅, u.2 l e, iteratedDifference_zero₅, sub_zero]⟩
theorem exists_locallyConstant_separating_cosets (c : ℕ) : ∃ d, ∀ m, ∃ n ≤ d, ∃ φ : X.Q → Fin n → ZMod (p ^ m), IsLocallyConstant φ ∧ differenceDegreeBelow c φ ∧ ∀ y y', y⁻¹ * y' ∈ PolynomialFunctionStabiliser X c m ↔ φ y = φ y' := by
  have := (List.finite_length_lt X.I c).fintype
  refine ⟨Fintype.card {l : List X.I | l.length < c}, fun m => ?_⟩
  obtain ⟨n, hn, s, hs⟩ := exists_generators_le_card_of_injective_zmod (M := locallyConstantDegreeBelow X c m) (L := {l : List X.I | l.length < c}) (p ^ m)
    (.mk' (fun f l => IteratedDifference₂ (l.1.map X.z) f.1 1) fun f g => funext fun l => congrFun (iteratedDifference_add₄ _ f.1 g.1) 1)
    ((injective_iff_map_eq_zero _).2 fun f h => Subtype.ext (eq_zero_of_iteratedDifference_generators_one c _ f.2.1 f.2.2 fun l e => congrFun h ⟨l, e⟩))
  refine ⟨n, hn, fun y i => (s i).1 y, (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, fun l e => funext fun y => funext fun i => ?_, fun y y' => ⟨fun h => funext fun i => ?_, fun h f k d x => ?_⟩⟩
  · exact (eventually_all.2 fun i => (s i).2.1.eventually_eq y).mono fun _ => funext
  · exact (congrFun (iteratedDifference_addMonoidHom_comp₂ (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod (p ^ m)) i) l fun y i => (s i).1 y) y).symm.trans (congrFun ((s i).2.2 l e) y)
  · simpa using (h _ (s i).2.1 (s i).2.2 y).symm
  · have := hs (((Pi.evalAddMonoidHom _ y).comp (locallyConstantDegreeBelow X c m).subtype).eqLocus ((Pi.evalAddMonoidHom _ y').comp (locallyConstantDegreeBelow X c m).subtype)) (congrFun h)
      ⟨fun v => f (x * y⁻¹ * v), k.comp_continuous (continuous_const_mul _), fun l e => by rw [iteratedDifference_mul_left₂, d _ (by simpa using e)]; rfl⟩
    have : f (x * y⁻¹ * y) = f (x * y⁻¹ * y') := this
    rw [← mul_assoc, ← this, inv_mul_cancel_right]
theorem eventually_differencesVanishAtLength (c : ℕ) : ∀ᶠ c' in atTop, ∀ m ≥ 1, ∃ N : OpenNormalSubgroup X.Q, N = PolynomialFunctionStabiliser X c m ∧ DifferencesVanishAtLength N.toSubgroup (c' * p ^ m) := by
  obtain ⟨d, h⟩ := exists_locallyConstant_separating_cosets (X := X) c
  filter_upwards [eventually_ge_atTop ((c + 1) * (d + 1))] with c' hc m _
  obtain ⟨n, hn, φ, k, e, w⟩ := h m
  refine ⟨⟨⟨⟨⟨⟨PolynomialFunctionStabiliser X c m, fun u v f k d y => by rw [← mul_assoc, v f k d, u f k d]⟩, fun _ _ _ _ => by rw [mul_one]⟩, fun u f k d y => by rw [← u f k d, inv_mul_cancel_right]⟩, ?_⟩,
    ⟨fun q u g f k d y => ?_⟩⟩, rfl, fun f u => differenceDegreeBelow_mono (differenceDegreeBelow_of_factorsThrough p m n c φ e f fun y y' v => ?_) ?_⟩
  · convert k.isOpen_fiber (φ 1)
    ext q
    simpa [eq_comm] using w 1 q
  · simpa [mul_assoc] using u (fun v => f (v * g⁻¹)) (k.comp_continuous (continuous_mul_const _)) (fun l e => by rw [iteratedDifference_mul_right₃, d l e]; rfl) (y * g)
  · simpa using (u y _ ((w y y').2 v)).symm
  · have : 1 ≤ p ^ m := pow_pos (Fact.out : p.Prime).pos m
    refine .trans ?_ (Nat.mul_le_mul_right _ hc)
    rw [mul_assoc, add_one_mul d]
    gcongr
theorem eventually_level_subset_openNormalSubgroup (nil : ∀ (F : Type) [Group F] [Finite F], IsPGroup p F → ∃ n, ∀ (f : F → ZMod p) (l : List F), l.length = n → IteratedDifference₂ l f = 0) (O : OpenNormalSubgroup X.Q) :
    ∀ᶠ c in atTop, ∀ m ≥ 1, PolynomialFunctionStabiliser X c m ⊆ O := by
  classical
  obtain ⟨r, hr⟩ := X.pro O.toSubgroup O.isOpen O.isNormal'
  obtain ⟨n, h⟩ := nil (X.Q ⧸ O.toSubgroup) (.of_card hr)
  filter_upwards [eventually_ge_atTop n] with c hc m hm q u
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let H : ZMod p →+ ZMod (p ^ (m + 1)) := ZMod.lift p ⟨zmultiplesHom _ ((p ^ m : ℕ) : ZMod (p ^ (m + 1))), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]⟩
  have := u (H ∘ (Pi.single 1 1 : X.Q ⧸ O.toSubgroup → ZMod p) ∘ QuotientGroup.mk' O.toSubgroup)
    (((IsLocallyConstant.of_discrete _).comp_continuous QuotientGroup.continuous_mk).comp H)
    (differenceDegreeBelow_mono (fun l e => by rw [iteratedDifference_addMonoidHom_comp₂, iteratedDifference_comp_monoidHom, h _ _ (by simpa using e)]; funext y; simp) hc) 1
  by_contra v
  simp only [Function.comp_apply, one_mul, map_one, Pi.single_eq_same] at this
  rw [QuotientGroup.mk'_apply, Pi.single_eq_of_ne (fun w => v ((QuotientGroup.eq_one_iff q).1 w)), map_zero, ← Int.cast_one, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul, eq_comm, ZMod.natCast_eq_zero_iff,
    Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt] at this
  omega
theorem unipotentOrbits_O1_holds : O1 := fun p _ _ => ⟨eventually_level_subset_openNormalSubgroup (exists_iteratedDifference_eq_zero_of_isPGroup p), eventually_differencesVanishAtLength⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
