import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Automorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteSetOrbit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.LevelDegree

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime]
theorem toAdd_map_eq_toZModPow_mul {m : ℕ} (φ : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ m))) (a : ℤ_[p]) :
    (φ (.ofAdd a)).toAdd = PadicInt.toZModPow m a * (φ (.ofAdd 1)).toAdd := by
  obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m a)
  have e' : a = a.appr m • (1 : ℤ_[p]) + p ^ m • b := by simpa [sub_eq_iff_eq_add'] using e
  have z : ((p ^ m : ℕ) : ZMod (p ^ m)) = 0 := ZMod.natCast_self _
  generalize a.appr m = n at e'
  rw [e', ofAdd_add, ofAdd_nsmul, ofAdd_nsmul, map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow, map_add, map_nsmul, map_nsmul]
  simp only [nsmul_eq_mul, z, zero_mul, add_zero, map_one, mul_one]
theorem mark_exponents_eq (M : MarkedGroupWithDouble p) (k : MulAut M.Q) (v : _ → ℤ_[p]) (t : _ → M.Q) (h : ∀ c, k (M.x c) = t c * M.u c (.ofAdd (v c)) * (t c)⁻¹) (c c') : v c = v c' := by
  classical
  refine PadicInt.ext_of_toZModPow.1 fun m => ?_
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let d : Fin (M.n + 1) → ZMod (p ^ m) := Pi.single c 1 - Pi.single c' 1
  have R : ∀ (a b : Fin M.g → Multiplicative (ZMod (p ^ m))) (y : Fin (M.n + 1) → _), CuspedSurfaceGroupWeights.rel a b y = ∏ j, y j := fun a b y => by
    simp [CuspedSurfaceGroupWeights.rel, List.prod_ofFn, -List.ofFn_succ]
  obtain ⟨T, ⟨-, -, -, hT⟩, -⟩ := M.mk'.2.2.2 (Multiplicative (ZMod (p ^ m))) (IsPGroup.of_card (n := m) (Nat.card_zmod _)) 1 1 (fun j => .ofAdd (d j))
    (by rw [R, ← ofAdd_sum]; simp [d])
  have r := congrArg (T.comp k.toMonoidHom) M.mk'.2.2.1
  have r' : CuspedSurfaceGroupWeights.rel (fun i => T (k (M.a i))) (fun i => T (k (M.b i))) (fun j => T (k (M.x j))) = 1 := by
    simpa [CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def, -List.ofFn_succ] using r
  have s : ∀ j, (T (k (M.x j))).toAdd = PadicInt.toZModPow m (v j) * d j := fun j => by
    have := toAdd_map_eq_toZModPow_mul (T.comp (M.u j)) (v j)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, (M.lop j).2, hT] at this
    rw [h, T.map_mul, T.map_mul, T.map_inv, mul_inv_cancel_comm, this, toAdd_ofAdd]
  have := congrArg Multiplicative.toAdd r'
  rw [R, toAdd_prod] at this
  simpa [s, d, mul_sub, Pi.single_apply, sub_eq_zero] using this
theorem mark_ne_one (M : MarkedGroupWithDouble p) (c) : M.x c ≠ 1 := (grp_cusp_max p M.Y.odd M.pro M.mk' c).1
theorem exists_actsOnSecondHomologyBy_of_preserves_marks (M : MarkedGroupWithDouble p) (k : MulAut M.Q) (hk : Continuous k) (h : ∀ c, ∃ d, ∀ z, z ∈ Cyc (M.x c) ↔ d⁻¹ * k z * d ∈ Cyc (M.x c)) : ∃ v t, M.RaisesMarksToPower k v t := by
  have U : ∀ c z, z ∈ Cyc (M.x c) → ∃ a, M.u c (.ofAdd a) = z := fun c z m => by
    obtain ⟨e, e1, e2, e3⟩ := exists_padicInt_hom_range_cyc p M.pro (M.x c)
    obtain ⟨a, rfl⟩ := (e3 z).1 m
    exact ⟨a.toAdd, padicInt_hom_ext_one p _ _ (M.lop c).1 e1 ((M.lop c).2.trans e2.symm) a⟩
  choose t ht using h
  choose v hv using fun c => U c _ ((ht c _).1 (grp_self _))
  have e : ∀ c, k (M.x c) = t c * M.u c (.ofAdd (v c)) * (t c)⁻¹ := fun c => by rw [hv]; group
  have P : ∀ (f : M.Q →* M.Q) w, Continuous f → f (M.x 0) = M.u 0 (.ofAdd w) → ∀ a, f (M.u 0 (.ofAdd a)) = M.u 0 (.ofAdd (w * a)) := fun f w c e a =>
    padicInt_hom_ext_one p (f.comp (M.u 0)) ((M.u 0).comp (padicMulHom p w)) (c.comp (M.lop 0).1) ((M.lop 0).1.comp (padicMulHom_cont p w))
      (by show f (M.u 0 _) = M.u 0 (.ofAdd (w * 1)); rw [(M.lop 0).2, mul_one, e]) (.ofAdd a)
  obtain ⟨a, ha⟩ := U 0 _ ((ht 0 (k.symm (t 0 * M.x 0 * (t 0)⁻¹))).2 (by simpa [mul_assoc] using grp_self _))
  have q := P ((MulAut.conj (t 0)⁻¹).toMonoidHom.comp k.toMonoidHom) (v 0) ((continuous_const.mul hk).mul continuous_const) (by simp [hv]) a
  have q' : M.u 0 (.ofAdd (1 - v 0 * a)) = 1 := by
    rw [ofAdd_sub, map_div, ← q, ha, (M.lop 0).2]
    simp [mul_assoc]
  have un : IsUnit (v 0) := isUnit_of_mul_isUnit_left (y := a) ((IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_right fun ⟨w, hw⟩ => mark_ne_one M 0 (by
    simpa [(M.lop 0).2] using (P 1 w continuous_const (by rw [hw, q']; rfl) w⁻¹.1).symm))
  exact ⟨un.unit, t, hk, fun c => by rw [e, mark_exponents_eq M k v t e c 0]; rfl⟩
def placeImage₃ {k L : Type} [Field k] [Field L] [Algebra k L] (s : k → k) (θ : RingAut L) (h : ∀ a, θ (algebraMap k L a) = algebraMap k L (s a)) (O : Place k L) : Place k L :=
  ⟨O.1.comap θ.toRingHom, fun a => by show θ _ ∈ O.1; rw [h]; exact O.2.1 _, fun e => O.2.2 (eq_top_iff.2 fun z _ => by
    obtain ⟨y, rfl⟩ := θ.surjective z
    exact e.ge (ValuationSubring.mem_top y))⟩
theorem modelWithMarks_holds : ModelWithMarks := by
  classical
  intro p _ M k _ _ _ T B hS kx
  obtain ⟨A, a, b⟩ := OpenSubgroupCriterionFirstCase.exists_finite_invariants_detecting_orbit T.af (finiteOrbitsTranscendenceOne_holds k _ T.KK T.af T.lin).1 B
  obtain ⟨n, G⟩ := T.curveCondition
  obtain ⟨S, hr⟩ := T.ram
  obtain ⟨-, o2, o3⟩ := ProfiniteSurfaceGroupLocal.place_orbits_holds k _ M.Q T.KK T.af (fx k T.af ⊤).val T.lin (by
    intro z; simpa using (tower_mem_fixedField_top_iff T z).symm)
  choose P hP using o2
  have ⟨_, _, _, _⟩ := G
  choose f _ _ hf using fun V : Place k (fx k T.af ⊤) => SurfaceActionLimitTower.C.exists_single_pole_of_order V _ (Nat.lt_succ_self _)
  obtain ⟨C, h⟩ := OpenSubgroupCriterionThirdCase.exists_finset_ringAut_extension_fixing G (A.subtype (· ∈ fx k T.af ⊤) ∪ S.image (f ∘ P))
  refine ⟨C, fun s c => ?_⟩
  obtain ⟨θ, t1, t2⟩ := h s c
  have K : ∀ (O : Place k T.KK) d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → ∀ z, (θ z).1 ∈ O.1 ↔ z.1 ∈ O.1 := fun O d n m z => by
    obtain ⟨O0, m0, e⟩ := hr O d n m
    have e' := (hP O0).symm.trans ((o3 O0 O).2 e)
    have := (hf (P O0) (placeImage₃ s θ t1 (P O0))).1 (by
      show θ _ ∉ (P O0).1
      rw [t2 (f (P O0)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m0))]
      exact (hf _ _).2 rfl)
    have w : θ z ∈ (P O0).1 ↔ z ∈ (P O0).1 := SetLike.ext_iff.1 (congrArg Subtype.val this) z
    rwa [e'] at w
  obtain ⟨τ, κ, o, e⟩ := kx s θ t1 K
  obtain ⟨d, hd⟩ := b τ fun z m => (e ⟨z, (tower_mem_fixedField_top_iff T z).2 (a z m)⟩).trans
    (congrArg Subtype.val (t2 ⟨z, _⟩ (Finset.mem_union_left _ (Finset.mem_subtype.2 m))))
  have mu : ∀ x y z, T.af x (T.af y z) = T.af (x * y) z := fun x y z => by
    rw [map_mul]
    rfl
  obtain ⟨v, t, hb⟩ := exists_actsOnSecondHomologyBy_of_preserves_marks M κ ((towerGaloisCorrespondence_holds k _ T).2.2.1 _ _ _ _ o) fun c => by
    obtain ⟨O, hO⟩ : (Cyc (M.x c) : Set M.Q) ∈ TowerLevels₃.PlaceStabilizers k T.af := hS ▸ .inr ⟨c, 1, by simp⟩
    replace hO : ∀ z, z ∈ Cyc (M.x c) ↔ ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af z O O := Set.ext_iff.1 hO
    obtain ⟨g, hg⟩ := (o3 O (placeImage₃ s τ o.1 O)).1 (SetLike.ext fun z => by
      show z.1 ∈ O.1 ↔ τ z.1 ∈ O.1
      rw [e, K O _ (mark_ne_one M c) ((hO _).1 (grp_self _))])
    replace hg : ∀ z, z ∈ O.1 ↔ T.af (κ g) (τ z) ∈ O.1 := fun z => (hg z).trans (by rw [← o.2.1]; rfl)
    refine ⟨(κ g)⁻¹, fun z => ?_⟩
    rw [hO, hO, inv_inv]
    refine Iff.symm (((T.af (κ g)).surjective.comp τ.surjective).forall.trans (forall_congr' fun y => ?_))
    rw [hg (T.af z y), o.2.1, hg y, Function.comp_apply, mu, mu, inv_mul_cancel_right]
  refine ⟨T.af d⁻¹ * τ, MulAut.conj d⁻¹ * κ, _, _, ⟨fun x => ?_, fun q z => ?_, fun z m => ?_⟩, actsOnSecondHomologyBy_mul (canonical_iff_exists_doubleEquations.1 (double_automorphism_conj d⁻¹)).2.choose_spec.1 hb⟩
  · show T.af d⁻¹ (τ _) = _
    rw [o.1, T.lin.1]
  · show T.af d⁻¹ (τ _) = T.af (d⁻¹ * κ q * d⁻¹⁻¹) (T.af d⁻¹ (τ z))
    rw [o.2.1, mu, mu, inv_mul_cancel_right]
  · show T.af d⁻¹ (τ _) = _
    rw [hd z m, mu, inv_mul_cancel, map_one]
    rfl
end ProPGrothendieck.MarkedSurfaceGroups
