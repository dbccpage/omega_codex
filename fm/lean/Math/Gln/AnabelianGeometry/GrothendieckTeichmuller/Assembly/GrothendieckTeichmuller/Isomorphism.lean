import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Statement
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open K FreeProfiniteGroupLemmas

namespace TowerIsomorphism
theorem mix {a a' : RatFuncAbsoluteGaloisGroup} {σ : Qb ≃ₐ[ℚ] Qb} (ha : ∀ c : Qb, a c = σ c) (ha' : ∀ c : Qb, a' c = σ c) {g : RatFuncAbsoluteGaloisGroup}
    (hg : g ∈ GeometricGaloisGroup₂) : a' * g * a⁻¹ ∈ GeometricGaloisGroup₂ := by
  intro c
  have h := ha (σ.symm c)
  rw [AlgEquiv.apply_symm_apply] at h
  have h' : a⁻¹ (c : RatFuncClosure₂) = (σ.symm c : Qb) := (AlgEquiv.symm_apply_eq a).2 h.symm
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h', hg, ha', AlgEquiv.apply_symm_apply]

theorem lift {π : GeometricGaloisGroup₂ →ₜ* F2} {σ e} (h : Ind π σ e) {a' : RatFuncAbsoluteGaloisGroup} (ha' : ∀ c : Qb, a' c = σ c) :
    ∃ c, ∀ g g' : GeometricGaloisGroup₂, g'.1 = a' * g.1 * a'⁻¹ → π g' = c * e (π g) * c⁻¹ := by
  obtain ⟨a, ha, hb⟩ := h
  refine ⟨π ⟨a' * 1 * a⁻¹, mix ha ha' GeometricGaloisGroup₂.one_mem⟩, fun g g' t => ?_⟩
  rw [← hb g ⟨_, mix ha ha g.2⟩ rfl, ← map_inv π, ← map_mul π, ← map_mul π]
  refine congrArg π (Subtype.ext ?_)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, t]
  group

theorem lp_eq {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (g : P) (m : ProfiniteInt₃) : lp g m = zp g (m * m * o) := by
  rw [profinitePow_mul, profinitePow_mul, zp_o_eq_self, lp]

theorem rigid (h : P1.All) (p : FreeProfiniteGroupLemmas.All) {m f} (hg : IsGrothendieckTeichmullerPair m f) {l : ProfiniteInt₃} {c g : F2}
    (hd : g ∈ (commutator F2).topologicalClosure) (ex : zp fx l = c * lp fx m * c⁻¹)
    (ey : g⁻¹ * zp fy l * g = c * (f⁻¹ * lp fy m * f) * c⁻¹) : l = m * m * o ∧ c = 1 ∧ g = f := by
  have hm := RankTwoCentralizer.un h m f hg
  have mm : l = m * m * o := by
    have t := congrArg (ev o 1 : F2 →ₜ* ProfiniteInt₃) ex
    rwa [map_mul, map_mul, map_inv, (profiniteInt_commute (ev _ _ c) _).eq, mul_inv_cancel_right, lp_eq, map_profinitePow, map_profinitePow,
      RankTwoCentralizer.ev_x, generator_profinitePow, generator_profinitePow] at t
  rw [mm, ← lp_eq] at ex ey
  obtain ⟨n, hn⟩ := RankTwoCentralizer.cen h p.freenessUniversalProperty p.cx 0 c (RankTwoCentralizer.conj_eq h m hm c fx ex.symm)
  obtain ⟨k, hk⟩ := RankTwoCentralizer.cen h p.freenessUniversalProperty p.cx 1 (g * c * f⁻¹) (RankTwoCentralizer.conj_eq h m hm _ fy (by
    calc _ = g * (c * (f⁻¹ * lp fy m * f) * c⁻¹) * g⁻¹ := by group
      _ = _ := by rw [← ey]; group))
  change zp fx n = c at hn
  change zp fy k = _ at hk
  subst hn
  have t1 := congrArg (ev o 1 : F2 →ₜ* ProfiniteInt₃) hk
  have t2 := congrArg (ev 1 o : F2 →ₜ* ProfiniteInt₃) hk
  rw [map_mul, map_mul, map_inv, map_profinitePow, map_profinitePow, RankTwoCentralizer.ev_x, RankTwoCentralizer.ev_y, RankTwoCentralizer.der h _ f hg.der,
    RankTwoCentralizer.der h _ g hd, one_profinitePow, generator_profinitePow, one_mul, inv_one, mul_one] at t1 t2
  rw [← t1, t2, profinitePow_one, profinitePow_one, mul_one] at hk
  exact ⟨mm, by rw [← t1, profinitePow_one], mul_inv_eq_one.1 hk.symm⟩

theorem loc {k L : Type} [Field k] [Field L] [Algebra k L] [Algebra.IsIntegral k L] (c : L) :
    IsLocallyConstant fun a : L ≃ₐ[k] L => a c := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  have := ((stabilizer_isOpen_of_isIntegral (K := k) c).preimage (continuous_const_mul a⁻¹)).mem_nhds
    (x := a) (by simp)
  filter_upwards [this] with b hb
  have : a⁻¹ (b c) = c := hb
  exact (AlgEquiv.symm_apply_eq a).1 this
end TowerIsomorphism

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
open TowerIsomorphism in
theorem iso_of (h : P1.All) (p : FreeProfiniteGroupLemmas.All) (H : MarkingUniqueness.Main') : Iso := by
  refine fun j => ⟨(H j).1, fun π hm => ?_⟩
  obtain ⟨h1, h2⟩ := (H j).2 π hm
  choose s hs uq using h1
  have alg : Algebra.IsAlgebraic ℚ Qb := algebraicClosure.isAlgebraic ℚ RatFuncClosure₂
  have cG : IsClosed (GeometricGaloisGroup₂ : Set RatFuncAbsoluteGaloisGroup) := by
    change IsClosed {a : RatFuncAbsoluteGaloisGroup | ∀ c : Qb, a c = (c : RatFuncClosure₂)}
    rw [Set.ofPred_forall]; exact isClosed_iInter fun c => (loc (c : RatFuncClosure₂)).isClosed_fiber _
  have : CompactSpace GeometricGaloisGroup₂ := isCompact_iff_compactSpace.1 cG.isCompact
  obtain ⟨x, hx⟩ := hm.onto fx
  obtain ⟨y, hy⟩ := hm.onto fy
  refine ⟨s, ⟨fun σ _ => (hs σ).1, fun σ _ τ _ e => (h2 _ _ (hs σ).1).unique (hs σ).2 (e ▸ (hs τ).2), fun q hq => ?_⟩,
    fun σ => (hs σ).2, ?_, fun σ τ => ?_, ?_⟩
  · obtain ⟨σ, t, -⟩ := h2 _ _ hq
    exact ⟨σ, trivial, (uq σ q ⟨hq, t⟩).symm⟩
  · suffices g : IsClosed {t : (Qb ≃ₐ[ℚ] Qb) × ProfiniteInt₃ × F2 | s t.1 = t.2} by
      refine continuous_iff_isClosed.2 fun C hC => ?_
      convert isClosedMap_fst_of_compactSpace _ (g.inter (hC.preimage continuous_snd)) using 1
      ext σ
      exact ⟨fun t => ⟨(σ, s σ), ⟨rfl, t⟩, rfl⟩, by
        rintro ⟨q, ⟨e, t⟩, rfl⟩; exact Set.mem_preimage.2 ((show s q.1 = q.2 from e) ▸ t)⟩
    have cl : ∀ g : F2, Continuous (lp g) := fun g => ((continuous_profinitePow g).mul (continuous_profinitePow g)).mul continuous_const
    have := isClosedMap_fst_of_compactSpace {t : ((Qb ≃ₐ[ℚ] Qb) × ProfiniteInt₃ × F2) × RatFuncAbsoluteGaloisGroup × GeometricGaloisGroup₂ × GeometricGaloisGroup₂ |
      (∀ c : Qb, t.2.1 c = t.1.1 c) ∧ t.2.2.1.1 = t.2.1 * x.1 * t.2.1⁻¹ ∧ t.2.2.2.1 = t.2.1 * y.1 * t.2.1⁻¹ ∧
      π t.2.2.1 = lp fx t.1.2.1 ∧ π t.2.2.2 = t.1.2.2⁻¹ * lp fy t.1.2.1 * t.1.2.2 ∧
      t.1.2.2 ∈ (commutator F2).topologicalClosure} (by
        refine .inter ?_ (.inter (isClosed_eq (by fun_prop) (by fun_prop)) (.inter (isClosed_eq (by fun_prop)
          (by fun_prop)) (.inter (isClosed_eq (by fun_prop) (by fun_prop)) (.inter (isClosed_eq (by fun_prop)
          (by fun_prop)) ((Subgroup.isClosed_topologicalClosure _).preimage (by fun_prop))))))
        change IsClosed {t : ((Qb ≃ₐ[ℚ] Qb) × ProfiniteInt₃ × F2) × RatFuncAbsoluteGaloisGroup × GeometricGaloisGroup₂ × GeometricGaloisGroup₂ | ∀ c : Qb, t.2.1 c = t.1.1 c}
        rw [Set.ofPred_forall]
        refine isClosed_iInter fun c => ?_
        have := (((loc (k := RatFunc ℚ) (c : RatFuncClosure₂)).comp_continuous
          (f := fun t : ((Qb ≃ₐ[ℚ] Qb) × ProfiniteInt₃ × F2) × RatFuncAbsoluteGaloisGroup × GeometricGaloisGroup₂ × GeometricGaloisGroup₂ => t.2.1) (by fun_prop)).comp₂
          ((loc (k := ℚ) c).comp_continuous (f := fun t => t.1.1) (by fun_prop))
          fun u v => u = (v : RatFuncClosure₂)).isClosed_fiber True
        simpa using this)
    convert this using 1
    ext ⟨σ, m, f⟩
    constructor
    · intro e
      obtain ⟨g, a, ha, hb⟩ := (show s σ = (m, f) from e) ▸ hs σ
      exact ⟨(_, a, ⟨_, mix ha ha x.2⟩, ⟨_, mix ha ha y.2⟩), ⟨ha, rfl, rfl,
        (hb x _ rfl).trans (by rw [hx]; exact RankTwoCentralizer.ev_x _ _), (hb y _ rfl).trans (by rw [hy]; exact RankTwoCentralizer.ev_y _ _),
        g.der⟩, rfl⟩
    · rintro ⟨⟨_, a, x', y'⟩, ⟨ha, e1, e2, e3, e4, e5⟩, rfl⟩
      obtain ⟨c, hc⟩ := lift (hs σ).2 ha
      have u := hc x x' e1
      have v := hc y y' e2
      rw [hx, act, RankTwoCentralizer.ev_x, e3, lp_eq] at u
      rw [hy, act, RankTwoCentralizer.ev_y, e4, lp_eq] at v
      obtain ⟨r, -, r'⟩ := rigid h p (hs σ).1 e5 u v
      refine Prod.ext (mul_inv_eq_one.1 (h.zh.2.2.2.2.1 _ 2 two_pos ?_)) r'.symm
      rw [Commute.mul_pow (profiniteInt_commute _ _), inv_pow, pow_two, pow_two, ← mul_right_cancel r, mul_inv_cancel]
  · obtain ⟨a, ha, hb⟩ := (hs σ).2
    obtain ⟨a', ha', hb'⟩ := (hs τ).2
    have h3 : ∀ c : Qb, (a * a') c = (σ * τ) c := fun c => by rw [AlgEquiv.mul_apply, ha', ha]; rfl
    obtain ⟨c, hc⟩ := lift (hs (σ * τ)).2 h3
    have e : ∀ w, act (s σ).1 (s σ).2 (act (s τ).1 (s τ).2 w) = c * act (s (σ * τ)).1 (s (σ * τ)).2 w * c⁻¹ := fun w => by
      obtain ⟨g, rfl⟩ := hm.onto w
      rw [← hc g ⟨_, mix h3 h3 g.2⟩ rfl, ← hb' g ⟨_, mix ha' ha' g.2⟩ rfl]
      exact (hb _ _ (by simp only []; group)).symm
    have ax : ∀ m f, act m f fx = lp fx m := fun _ _ => RankTwoCentralizer.ev_x _ _
    have ay : ∀ m f, act m f fy = f⁻¹ * lp fy m * f := fun _ _ => RankTwoCentralizer.ev_y _ _
    have u := e fx
    have v := e fy
    rw [ax, ax, lp_map, ax, lp_eq, lp_eq, zp_zp_assoc] at u
    have d : act (s σ).1 (s σ).2 (s τ).2 ∈ (commutator F2).topologicalClosure :=
      map_mem_closure (map_continuous (act (s σ).1 (s σ).2)) (hs τ).1.der fun w hw => by
        have := Subgroup.mem_map_of_mem (act (s σ).1 (s σ).2).toMonoidHom hw
        rw [commutator, Subgroup.map_commutator] at this
        exact Subgroup.commutator_mono le_top le_top this
    obtain ⟨-, rfl, -⟩ := rigid h p (hs (σ * τ)).1 (mul_mem (hs σ).1.der d) u (by
      have := lp_conj (s σ).2⁻¹ (lp fy (s σ).1) (s τ).1
      rw [inv_inv] at this
      rw [← ay, ← v, ay, map_mul, map_mul, map_inv, lp_map, ay, this, ← zp_zp_assoc, ← lp_eq, ← lp_eq]; group)
    exact ContinuousMonoidHom.ext fun w => by simpa using (e w).symm
  rintro σ N k z hN hz ⟨w, hw⟩
  have : IsAlgClosed Qb := (algebraicClosure.isAlgClosure ℚ RatFuncClosure₂).isAlgClosed
  have pr := Complex.isPrimitiveRoot_exp N hN.ne'
  obtain ⟨ζ, hζ⟩ : ∃ ζ, j ζ = Complex.exp (2 * Real.pi * Complex.I / N) := by
    have := (Polynomial.mem_nthRoots hN).2 pr.pow_eq_one
    rw [Polynomial.nthRoots, show (Polynomial.X ^ N - Polynomial.C 1 : Polynomial ℂ) =
      (Polynomial.X ^ N - Polynomial.C 1 : Polynomial Qb).map j by simp, (IsAlgClosed.splits _).roots_map] at this
    obtain ⟨ζ, -, e⟩ := Multiset.mem_map.1 this
    exact ⟨ζ, e⟩
  have : NeZero N := ⟨hN.ne'⟩
  have pz := (hζ ▸ pr).of_map_of_injective j.injective
  obtain ⟨i, -, rfl⟩ := pz.eq_pow_of_pow_eq_one hz
  rw [map_pow, ← pow_mul, mul_comm i, pow_mul]
  congr 1
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq tt hN
  have r0 : r ≠ 0 := fun e => (map_ne_zero_iff _ (algebraMap (RatFunc ℚ) RatFuncClosure₂).injective).2 RatFunc.X_ne_zero
    (hr.symm.trans (by rw [e, zero_pow hN.ne']))
  have k1 := hm.zero.2 x hx N r ζ hN hr hζ
  have pw : ∀ n : ℕ, (x ^ n).1 r = (ζ : RatFuncClosure₂) ^ n * r := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Subgroup.coe_mul, AlgEquiv.mul_apply, k1, map_mul, (x ^ n).2 ζ, ih]; ring
  let S : Subgroup GeometricGaloisGroup₂ := (MulAction.stabilizer RatFuncAbsoluteGaloisGroup r).comap GeometricGaloisGroup₂.subtype
  have xS : x ^ N ∈ S := (pw N).trans (by rw [← SubmonoidClass.coe_pow, pz.pow_eq_one]; simp)
  have wS : ∀ v : ProfiniteInt₃, zp x (v ^ N) ∈ S := hat_ind (S := {v | zp x (v ^ N) ∈ S})
    ((((loc r).isClosed_fiber r).preimage continuous_subtype_val).preimage ((continuous_profinitePow x).comp (continuous_pow N)))
    fun n => by
      change zp x _ ∈ S
      rw [← map_pow, profinitePow_of, toAdd_pow, nsmul_eq_mul, zpow_mul, zpow_natCast]; exact zpow_mem xS _
  obtain ⟨a, ha, hb⟩ := (hs σ).2
  have e1 := hb x ⟨_, mix ha ha x.2⟩ rfl
  have e2 : lp x (s σ).1 = x ^ (2 * k + 1) * zp x ((w * w) ^ N) := by
    have c := (commute_profinitePow_right (Commute.refl x) (w ^ N)).pow_left
    rw [lp, hw, (profiniteInt_commute w w).mul_pow, profinitePow_mul, profinitePow_mul, profinitePow_of, toAdd_ofAdd, zpow_natCast, ← mul_assoc, ← mul_assoc,
      mul_assoc _ _ x, ← (commute_profinitePow_right (Commute.refl x) _).eq, ← mul_assoc, mul_assoc (x ^ k * _), ← pow_succ,
      mul_assoc (x ^ k), ← (c _).eq, ← mul_assoc, ← pow_add, two_mul, add_assoc]
  rw [hx, act, RankTwoCentralizer.ev_x, ← hx, ← lp_map, e2] at e1
  have k2 := hm.zero.2 (x * ((x ^ (2 * k + 1) * zp x ((w * w) ^ N))⁻¹ * ⟨_, mix ha ha x.2⟩))
    (by rw [map_mul, map_mul, map_inv, e1, inv_mul_cancel, mul_one, hx]) N r ζ hN hr hζ
  rw [← k1] at k2
  have k3 : a (x.1 (a⁻¹ r)) = (x ^ (2 * k + 1)).1 ((zp x ((w * w) ^ N)).1 r) :=
    (AlgEquiv.symm_apply_eq (x ^ (2 * k + 1) * zp x ((w * w) ^ N)).1).1 (x.1.injective k2)
  rw [show (zp x ((w * w) ^ N)).1 r = r from wS _, pw, hm.zero.2 x hx N _ ζ hN
    (by rw [← map_pow, hr]; exact AlgEquiv.commutes _ _) hζ, map_mul, ha,
    show a (a⁻¹ r) = r from a.apply_symm_apply r] at k3
  exact Subtype.ext (mul_right_cancel₀ r0 k3)

end PadicSections.GrothendieckTeichmullerTheory
