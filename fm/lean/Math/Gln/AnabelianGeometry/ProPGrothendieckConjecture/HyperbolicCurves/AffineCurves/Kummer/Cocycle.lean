import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Kummer.UnramifiedClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.KummerRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.ChartConditions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem exists_kummer_cocycle {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {u : X.Ω} (u0 : u ≠ 0) : ∃ (r : ℕ → X.Ω) (κ : X.Au → ℤ_[p]), (∀ m, r m ^ p ^ m = u) ∧
    (∀ s : X.Au, s u = u → ∀ m, s (r m) = X.c (rootOfUnityPadicPow X m (κ s)) * r m) ∧ (∀ s t : X.Au, s u = u → t u = u → κ (s * t) = κ s + X.χ s * κ t) ∧
    (∀ s : X.Au, (∀ m, s (r m) = r m) → κ s = 0) ∧ Tendsto (fun s => zC p (κ s)) (automorphismGermFilter X) (𝓝 0) := by
  obtain ⟨r, rfl, h⟩ := exists_rootTower u
  choose! κ a b using fun (s : X.Au) (hs : s (r 0) = r 0) => existsUnique_km_of_fixed h u0 hs
  simp only [km_iff_apply_eq_rootOfUnityPadicPow_mul] at a b
  refine ⟨r, κ, rootTower_pow_pow_eq_initial h, a, fun s t x y => (b _ (by rw [AlgEquiv.mul_apply, y, x]) _ fun m => ?_).symm, fun s x => (b s (x 0) 0 fun m => by simp [x, rootOfUnityPadicPow_zero]).symm,
    Metric.tendsto_nhds.2 fun ε e => ?_⟩
  · rw [AlgEquiv.mul_apply, a t y, map_mul, a s x, ← c_res_eq_apply_c, ← mul_assoc, ← map_mul, ← rootOfUnityPadicPow_add_cyclotomicChar_mul]; rfl
  · obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p e
    refine ⟨{r 0, r m}, Set.toFinite _, fun s hs => ?_⟩
    have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
    have k := a s (mem_Fx_iff_forall_apply_eq.1 hs _ (.inl (.inl rfl))) m
    rw [mem_Fx_iff_forall_apply_eq.1 hs _ (.inl (.inr rfl)), eq_comm, mul_eq_right₀ (rootTower_ne_zero h u0 m), map_eq_one_iff _ X.c.injective, rootOfUnityPadicPow, ← pow_zero (X.ζ m),
      primitiveRoot_pow_eq_pow_iff_zmod₃ (X.ep m).1 (prime_pow_ne_zero₂ m), ZMod.natCast_zmod_val, Nat.cast_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at k
    show dist _ _ < ε
    rw [dist_zero_right, norm_zC₂]
    exact k.trans_lt hm
theorem affine_kummer_cocycle_of_lemmas (hP : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.FX ∧ ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.F1 ∧ ProPGrothendieck.HyperbolicCurves.F3 ∧ ProPGrothendieck.HyperbolicCurves.FZ ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers) :
    ProPGrothendieck.HyperbolicCurves.KU' := by
  intro p _ X hp Q _ _ _ _ _ _ A O u tg ⟨tr, fx, un⟩
  obtain ⟨su, uq, ga, -⟩ := hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p X hp Q A tg
  obtain ⟨⟨S₁, f₁, g1⟩, -, g2⟩ := ga O.toOpenSubgroup
  obtain ⟨r, κ, rt, km, co, k0, te⟩ := exists_kummer_cocycle (u := u) fun e => tr (e ▸ isAlgebraic_zero)
  have geo : ∀ g ∈ A.J, ∀ a, g (X.c a) = X.c a := fun g m a => mem_Fx_iff_forall_apply_eq.1 (A.mp.rc.2.2.1 m) _ ⟨a, rfl⟩
  have x1 : ∀ g ∈ A.J, X.χ g = 1 := fun g m => (congrArg padicCyclotomicChar (res_eq_one_iff_fixes_Cs.2 (A.mp.rc.2.2.1 m))).trans (map_one _)
  have c1 : ∀ g ∈ A.LayerAutomorphismSet O.toSubgroup, ∀ t : X.Au, t u = u → κ (g * t) = κ g + κ t := fun g m t h => by simpa [x1 g m.1] using co g t (fx g m) h
  obtain ⟨l, z, hl⟩ := exists_zc_descend_of_kills_inertia A tg O.toOpenSubgroup (T := fun s => zC p (κ s)) (fun a x b y => by rw [c1 a x b (fx b y), map_add]) te fun V v n s m e => by
    rw [k0 s fun j => inertia_fixes_root_of_unit₃ ev_holds₂ hp v (geo s m.1) e (prime_pow_ne_zero₂ j) (by rw [rt]; exact (un V v).resolve_left n) (by rw [rt]; exact fx s m), map_zero]
  refine ⟨l, ⟨z, insert u S₁, f₁.insert u, fun s hs n gn q hq => ?_⟩, ?_⟩
  · obtain ⟨n', a, b⟩ := g1 s (Fx_le_Fx_of_subset (Set.subset_insert _ _) hs)
    obtain rfl := uq s n n' gn a
    obtain ⟨g, m, rfl⟩ := su q
    have su := mem_Fx_iff_forall_apply_eq.1 hs u (.inl rfl)
    have m' : s * g * s⁻¹ ∈ A.LayerAutomorphismSet O.toSubgroup := ⟨(gn.2 g m).1, by
      rw [(gn.2 g m).2.2, ← mul_inv_cancel_left (A.π g) (n _)]; exact mul_mem hq (b _)⟩
    have e := c1 _ m' s su
    rw [inv_mul_cancel_right, co s g su (fx g ⟨m, hq⟩), add_comm, add_left_inj] at e
    rw [← (gn.2 g m).2.2, hl _ m', hl g ⟨m, hq⟩, galois_smul_zC, ← e, map_mul, pow_one]
  rintro V _ ⟨q, hq, rfl⟩ ⟨S₂, f₂, qd⟩
  obtain ⟨g₀, m₀, rfl⟩ := su q
  rw [hl g₀ ⟨m₀, hq⟩] at qd
  choose S f hS using fun i => g2 (V i)
  have v := fun i => (V i).2.1
  have vu : ∀ i m, r m ∈ (V i).1 ∧ X.ev (V i) (r m) ≠ 0 := fun i m => (valuation_eq_one_iff_mem_and_ev_ne_zero (v i)).1 (by
    have := (un _ (v i)).resolve_left fun ⟨_, s, a, b, c⟩ => c (A.mp.ur _ (V i).2 s a b)
    rwa [← rt m, map_pow, pow_eq_one_iff_of_nonneg zero_le (prime_pow_ne_zero₂ m)] at this)
  have eu : ∀ i m, X.ev (V i) (r m) ^ p ^ m = X.ev (V i) u := fun i m => by rw [← place_ev_pow (v i) (vu i m).1, rt]
  have n0 : ∀ i, X.ev (V i) u ≠ 0 := fun i => eu i 0 ▸ pow_ne_zero _ (vu i 0).2
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 _ (v 0)).2.2.2 (insert u (S₂ ∪ ⋃ i, S i)) ((f₂.union (Set.finite_iUnion f)).insert u)
  refine (isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_forall_fixed_root U (b := X.ev (V 0) u * X.ev (V 3) u / (X.ev (V 1) u * X.ev (V 2) u)) (by simp [n0]) fun m =>
    ⟨rootOfUnityPadicPow X m (κ g₀) * (X.ev (V 0) (r m) * X.ev (V 3) (r m) / (X.ev (V 1) (r m) * X.ev (V 2) (r m))), fun σ hσ => ?_, ?_⟩)).imp
      fun k hk => ⟨hk.1.ne', by rw [div_pow, div_eq_one_iff_eq (by simp [n0])] at hk; exact hk.2⟩
  · obtain ⟨s, hs, -, rfl⟩ := hU σ hσ
    have su := mem_Fx_iff_forall_apply_eq.1 hs u (.inl rfl)
    choose g m₁ e using fun i => hS i s (Fx_le_Fx_of_subset (fun x a => .inr (.inr (Set.mem_iUnion.2 ⟨i, a⟩))) hs)
    have q := qd s (Fx_le_Fx_of_subset (fun x a => .inr (.inl a)) hs) g fun i => ⟨m₁ i, e i⟩
    simp only [hl _ (m₁ _), galois_smul_zC, ← map_sub, ← map_add, ← map_mul] at q
    replace q := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective q
    have mv : ∀ i, X.res s (X.ev (V i) (r m)) * rootOfUnityPadicPow X m (κ (g i)) = rootOfUnityPadicPow X m (κ s) * X.ev (V i) (r m) := fun i => by
      have w := Pl_smul_valuationSubring (v i) (g i)
      have a := (apply_mem_smul_valuationSubring_iff (s := g i)).2 (vu i m).1
      have b : X.c (rootOfUnityPadicPow X m (κ (g i))) * s (r m) = X.c (rootOfUnityPadicPow X m (κ s)) * g i (r m) := by rw [km s su, km _ (fx _ (m₁ i))]; ring
      rw [← ev_smul_apply_eq_res_ev (v i) s (vu i m).1, e, mul_comm, ← place_ev_c_mul w _ (e i ▸ apply_mem_smul_valuationSubring_iff.2 (vu i m).1), b, place_ev_c_mul w _ a, ev_smul_apply_of_fixes_c (v i) (geo _ (m₁ i).1) (vu i m).1]
    have ee : X.res s (rootOfUnityPadicPow X m (κ g₀)) * (rootOfUnityPadicPow X m (κ (g 1)) * rootOfUnityPadicPow X m (κ (g 2))) = rootOfUnityPadicPow X m (κ g₀) * (rootOfUnityPadicPow X m (κ (g 0)) * rootOfUnityPadicPow X m (κ (g 3))) := by
      rw [← rootOfUnityPadicPow_add, ← rootOfUnityPadicPow_add_cyclotomicChar_mul, ← rootOfUnityPadicPow_add, ← rootOfUnityPadicPow_add]
      congr 1
      exact (by linear_combination -q : κ (g 1) + κ (g 2) + X.χ s * κ g₀ = κ g₀ + (κ (g 0) + κ (g 3)))
    have ne := rootOfUnityPadicPow_ne (X := X) m
    have nv := fun i => (vu i m).2
    simp only [map_mul, map_div₀, fun i => eq_div_of_mul_eq (ne _) (mv i), eq_div_of_mul_eq (mul_ne_zero (ne _) (ne _)) ee]
    field_simp [ne, nv]
  · rw [mul_pow, div_pow, mul_pow, mul_pow, eu, eu, eu, eu, rootOfUnityPadicPow, pow_right_comm, (X.ep m).1.pow_eq_one, one_pow, one_mul]
end ProPGrothendieck.HyperbolicCurves
