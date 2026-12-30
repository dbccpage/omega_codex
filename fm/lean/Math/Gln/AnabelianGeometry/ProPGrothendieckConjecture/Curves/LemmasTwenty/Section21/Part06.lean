import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section21.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.U
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.CurveTowers.A ProPGrothendieck.CurveTowers.A.P Multiplicative
open scoped Classical
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {h : ProPGrothendieck.Ge M →* Q} {C : Set (ValuationSubring M)}
def tR (M : IntermediateField (Qb p) X.Ω) : ProPGrothendieck.Ge M →* X.Ω ≃ₐ[Qb p] X.Ω := .mk' (·.1.restrictScalars _) fun _ _ => rfl
theorem tR_in {u v : ProPGrothendieck.Ge M} (e : tR M u = tR M v) : u = v := geometric_group_ext fun z => (AlgEquiv.congr_fun e z :)
theorem fixed_of_preserves_place_of_trivial_mod_cusps (fo : A.GroupTupleLemma) (sf : SurfaceWordLemma) (fx : FX) (hp : p ≠ 2) {r} {x : Fin (r + 2) → Q} (fe : A.IsFreeProPOn₂ p x) {𝓘} (mc : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) (g1 : G1 M) {K : Subgroup Q} (hK : (Subgroup.closure (⋃₀ 𝓘)).topologicalClosure = K)
    (U : OpenSubgroup Q) (kU : K ≤ U.toSubgroup) (θ : X.Ω ≃ₐ[Qb p] X.Ω) {V} (v : IsPlaceTrivialOnConstants (Qb p) V) (kv : ∀ z, θ z ∈ V ↔ z ∈ V) (r1 : ∀ a, h a ∈ U → ∃ b, tR M a * θ = θ * tR M b ∧ (h a)⁻¹ * h b ∈ K)
    (r2 : ∀ b, h b ∈ U → ∃ a, tR M a * θ = θ * tR M b ∧ h a ∈ U) : ∀ z ∈ M, θ z = z := by
  obtain ⟨G, na⟩ := q2_gh mc
  obtain ⟨_, -, k3, k4, k5⟩ := t_K sf hp fe mc g1 hK
  have := G.1.2.2.2.1
  have cl : IsClosed (K : Set Q) := hK ▸ Subgroup.isClosed_topologicalClosure _
  have iv : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → AbsoluteGenusZero.InertiaImage h V ⊆ K := fun V v y m => hK.le (t_in ⟨_, mc.2.2.2.2.2.ge ⟨V, v, rfl⟩, m⟩)
  have pw : ∀ U : OpenSubgroup Q, ∃ s, h s ∈ U ∧ h s ∉ K := fun U => by
    obtain ⟨s, o⟩ := G.2.2.1.exists.1 (not_forall.1 (mt (Subgroup.eq_top_iff' K).2 k4))
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    obtain ⟨n, n0, -, u⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := U.toSubgroup) Subgroup.index_ne_zero_of_finite (h s)
    exact ⟨s ^ n, map_pow h s n ▸ ⟨u, mt (k5 n n0.ne' _) o⟩⟩
  obtain ⟨s, s1, s2⟩ := pw U
  obtain ⟨W, w1, w2, w3⟩ := (show ∀ n : ℕ, ∃ W ≤ U, K ≤ W.toSubgroup ∧ ∀ i < n, h s ^ (i + 1) ∉ W from fun n => n.rec ⟨U, le_rfl, kU, nofun⟩ fun n ⟨W, a, b, c⟩ => (t_sep K cl (mt (k5 _ n.succ_ne_zero _) s2)).elim fun W' o =>
    ⟨W ⊓ W'.toOpenSubgroup, inf_le_left.trans a, le_inf b o.1, fun i l m => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (c i · m.1) fun e => o.2 (e ▸ m.2)⟩) 4
  have wn : W.toSubgroup.Normal := ⟨fun y m g => by simpa [commutatorElement_def] using mul_mem (w2 (k3 (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top y)))) m⟩
  have : CompactSpace W.toSubgroup := isCompact_iff_compactSpace.1 W.isClosed.isCompact
  have : MeasureValuedCocycles.Pf W.toSubgroup := {}
  obtain ⟨L, D, k, j, G', mL, j1, j2⟩ := t_gh G (proP_openSubgroup fe.1 W) W (.id _) continuous_id Function.surjective_id fun H _ _ _ y m => (show y = 1 from m) ▸ H.one_mem
  have kj : ∀ v, (k v).1 = h (j v) := fun v => (j2 v).2.elim fun _ e => congrArg Subtype.val e
  obtain ⟨d, d1, d2⟩ := pw W
  obtain ⟨n, y, fy⟩ := fo p Q r x hp fe W
  have := G'.1.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨a, b, ne⟩ : ∃ a b : W.toSubgroup, a * b ≠ b * a := by
    by_contra! o
    obtain ⟨e, m, u⟩ := t_z hp G na (tR M d) W fun u m => ⟨d⁻¹ * u * d, fun z => (d.1.apply_symm_apply _).symm, by
      rw [map_mul, map_mul, mul_assoc, show h u * h d = h d * h u from congrArg Subtype.val (o ⟨_, m⟩ ⟨_, d1⟩)]; simp⟩
    exact d2 (geometric_group_ext u ▸ (show h e = 1 from m) ▸ K.one_mem)
  obtain ⟨gn, -⟩ := sf p _ W.toSubgroup L D n y k _ hp fy (t_mc G' ne) ⟨fun o => (j1 d d1).elim fun e u => d2 (u ▸ kj e ▸ Nu_le_comap_of_Iv_subset (proP_openSubgroup fe.1 W) G'.2.1 G'.2.2.1 (K.subgroupOf _) (cl.preimage continuous_subtype_val) (by
      rintro V v - _ ⟨s, m, rfl⟩
      exact iv V v ⟨j s, fun z o => ((j2 s).1 z).symm ▸ m z o, (kj s).symm⟩) (o.ge trivial)), fun c m => by
    obtain ⟨c', u, e⟩ := t_le (H := (MaxProPUnramifiedKernel L ∅ p).map (W.toSubgroup.subtype.comp k)) ((t_nu ∅).2.isCompact.image (continuous_subtype_val.comp G'.2.1)).isClosed (by
      rintro _ ⟨_, i, m⟩
      obtain ⟨V, v, rfl⟩ := mc.2.2.2.2.2.le i
      obtain ⟨s, u, rfl⟩ := id m
      obtain ⟨s, rfl⟩ := j1 s (w2 (iv V v m))
      exact ⟨s, Subgroup.mem_sInf.2 fun U o => o.2.2.2 V v id s fun z o => (j2 s).1 z ▸ u z o, kj s⟩) (hK.ge (k3 (l0_cm (W.toSubgroup.subtype.comp k) m)))
    exact (mul_mem_cancel_left (inv_mem u)).1 (ker_le_maxProPUnramifiedKernel G' (show k (c'⁻¹ * c) = 1 by simp [show k c' = k c from Subtype.ext e]))⟩
  have mp : L.map θ = L := le_antisymm (by
    rintro _ ⟨z, m, rfl⟩
    exact (mL _).2 fun a o => (r1 a (w1 o)).elim fun b u => (AlgEquiv.congr_fun u.1 z).trans (congrArg θ ((mL z).1 m b ((mul_mem_cancel_left (inv_mem o)).1 (w2 u.2))))) fun z m => ⟨θ.symm z, (mL _).2 fun b o => by
      obtain ⟨a, u, i⟩ := r2 b (w1 o)
      obtain ⟨b', u', i'⟩ := r1 a i
      obtain rfl := tR_in (mul_left_cancel (u.symm.trans u'))
      exact θ.eq_symm_apply.2 ((AlgEquiv.congr_fun u _).symm.trans ((congrArg a.1 (θ.apply_symm_apply z)).trans ((mL z).1 m a (inv_mem_iff.1 ((mul_mem_cancel_right o).1 (w2 i')))))), θ.apply_symm_apply z⟩
  have ob := fun i : ℕ => (place_comap_and_exists_conj (W.toSubgroup.comap h) (W.isClosed.preimage G.2.1) L.val fun z => (mL z).symm.trans ⟨fun m => ⟨⟨z, m⟩, rfl⟩, fun ⟨w, e⟩ => e ▸ w.2⟩).2 _ (pl_comap_algEquiv M v (s ^ i).1)
  have := fx p L ((intermediateFieldMap θ L).trans (equivOfEq mp)) _ gn (Function.Injective.of_lt_imp_ne fun (i l : Fin 5) lt e => by
    obtain ⟨t, m, o⟩ := (ob i).2 _ (pl_comap_algEquiv M v (s ^ l.1).1) (SetLike.ext_iff.1 e)
    obtain ⟨c, u⟩ := Nat.exists_eq_add_of_lt (show i.1 < l.1 from lt)
    have := w2 (iv V v ((mem_Iv_iff_exists_stabilizer G.1 v _).2 ⟨s ^ l.1 * t * (s ^ i.1)⁻¹, fun z => (o _).trans (iff_of_eq (congrArg (· ∈ V) ((s ^ i.1).1.apply_symm_apply z))), rfl⟩))
    rw [u, add_assoc, add_comm i.1, pow_add, mul_assoc, mul_assoc, map_mul, ← mul_assoc, map_pow] at this
    exact w3 c (by omega) ((W.toSubgroup.mul_mem_cancel_right ((wn.comap h).conj_mem t m (s ^ i.1))).1 this)) fun i => ⟨(ob i).1, fun z => by
      obtain ⟨b, u, o⟩ := r1 (s ^ i.1) (map_pow h s i ▸ pow_mem s1 _)
      exact (iff_of_eq (congrArg (· ∈ V) (AlgEquiv.congr_fun u z))).trans ((kv _).trans (iff_of_eq (congrArg (· ∈ V) ((s ^ i.1).1.symm_apply_eq.1 ((mL _).1 z.2 ((s ^ i.1)⁻¹ * b) (by rw [map_mul, map_inv]; exact w2 o))))))⟩
  exact fun z m => congrArg Subtype.val (AlgEquiv.congr_fun this ⟨z, (mL z).2 fun u _ => u.1.commutes ⟨z, m⟩⟩)
end
theorem levelMapMemInertiaGroup_of (ma : FixesAtMostOnePlace) (fo : A.GroupTupleLemma) (sf : SurfaceWordLemma) (fx : FX) : LevelMapMemInertiaGroup := by
  rintro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc g1 l H₀ n U α β θ m₀ lU ⟨𝓕, 𝓜, m1, m2, m3, -, -, m6, hN⟩ ka kb ab md h1 h2
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have := mc.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let X : ClosedCurveField p := { Ω := Ω, dim := klT.symm.trans mc.1.2.1, ζ := ζ, ep := hζ }
  obtain ⟨G, -⟩ := q2_gh mc
  generalize hK : (Subgroup.closure (⋃₀ 𝓘)).topologicalClosure = K at md
  obtain ⟨kn, k2, -⟩ := t_K (X := X) sf hp fe mc g1 hK
  have kU : K ≤ U.toSubgroup := hK ▸ t_le U.isClosed m1
  obtain ⟨N, eN⟩ : ∃ N, l.q.ker.map l.O.toSubgroup.subtype = N := ⟨_, rfl⟩
  rw [eN] at m6 hN ⊢
  have nO : N ≤ l.O.toSubgroup := eN ▸ Subgroup.map_subtype_le _
  have nq : ∀ y z : l.O.toSubgroup, l.q y = l.q z ↔ y.1 * z.1⁻¹ ∈ N := fun y z => by rw [← eN, ← mul_inv_eq_one, ← map_inv, ← map_mul]; exact (Subgroup.mem_map_iff_mem (K := l.q.ker) (x := y * z⁻¹) l.O.toSubgroup.subtype_injective).symm
  have nK : N ≤ K := hN ▸ hK ▸ t_le (Subgroup.isClosed_topologicalClosure _) (by
    rintro _ (⟨H, a, b⟩ | ⟨y, ⟨H, a, b⟩, rfl⟩)
    exacts [t_in ⟨H, m2 (.inl a), b⟩, pow_mem (t_in (J := ⋃₀ 𝓘) ⟨H, m2 (.inr a), b⟩) n])
  have nn : ∀ u ∈ U, ∀ y ∈ N, u * y * u⁻¹ ∈ N := fun u i => hN.trans_le <| t_le (H := N.comap (MulAut.conj u).toMonoidHom) ((hN ▸ Subgroup.isClosed_topologicalClosure _ : IsClosed (N : Set Q)).preimage (keepsCusps_conj (X := X) mc u).1) (by
    rw [hN]
    rintro _ (⟨H, a, b⟩ | ⟨y, ⟨H, a, b⟩, rfl⟩)
    exacts [t_in (.inl ⟨_, (m3 u i H).1 a, _, b, rfl⟩), t_in (.inr ⟨_, ⟨_, (m3 u i H).2 a, _, b, rfl⟩, (map_pow (MulAut.conj u) y n).symm⟩)])
  obtain ⟨L, D, k, j, G', -, j1, j2⟩ := t_mv (X := X) mc fe.1 l kb
  obtain ⟨A, hA⟩ : ∃ A : ProPGrothendieck.Ge M →* Q, ∀ u, α⁻¹ (h u) = A u := ⟨α⁻¹.toMonoidHom.comp h, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ProPGrothendieck.Ge M →* Q, ∀ u, β⁻¹ (h u) = B u := ⟨β⁻¹.toMonoidHom.comp h, fun _ => rfl⟩
  have eA : ∀ u, h u = α (A u) := fun u => α.symm_apply_eq.1 (hA u)
  have eB : ∀ u, h u = β (B u) := fun u => β.symm_apply_eq.1 (hB u)
  have sA : ∀ y, ∃ u, A u = y := fun y => (G.2.2.1 (α y)).imp fun u o => α.injective ((eA u).symm.trans o)
  have sB : ∀ y, ∃ u, B u = y := fun y => (G.2.2.1 (β y)).imp fun u o => β.injective ((eB u).symm.trans o)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ProPGrothendieck.Ge M →* Ω ≃ₐ[Qb p] Ω, tR (X := X) M = ρ := ⟨_, rfl⟩
  have ρa : ∀ u z, ρ u z = u.1 z := hρ ▸ fun _ _ => rfl
  have ρi : ∀ {u v}, ρ u = ρ v → u = v := hρ ▸ tR_in
  replace h1 : ∀ u, A u ∈ l.O → ∃ v, ρ u * θ = θ * ρ v ∧ B v * (A u)⁻¹ ∈ N := fun u m => (h1 u ⟨_, m⟩ (eA u)).imp fun v ⟨y, a, b, c⟩ =>
    ⟨AlgEquiv.ext fun z => (ρa _ _).trans ((a z).trans (congrArg θ (ρa _ _).symm)), β.injective ((eB v).symm.trans b) ▸ (nq _ _).1 c⟩
  replace h2 : ∀ v, B v ∈ l.O → ∃ u, ρ u * θ = θ * ρ v ∧ A u ∈ l.O := fun v m => (h2 v (hB v ▸ m)).imp fun u a => ⟨AlgEquiv.ext fun z => (ρa _ _).trans ((a.1 z).trans (congrArg θ (ρa _ _).symm)), hA u ▸ a.2⟩
  simp only [hB] at j1 j2
  choose j2 j3 j4 using j2
  have kk : ∀ v w, k v = k w ↔ B (j v) * (B (j w))⁻¹ ∈ N := fun v w => by rw [j4, j4, nq]
  have k1 : ∀ v, v ∈ k.ker ↔ B (j v) ∈ N := fun v => by simpa using kk v 1
  obtain ⟨_, _, mP⟩ := l.fe.2.1
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have r1 : ∀ a, A a ∈ U → ∃ b, ρ a * θ = θ * ρ b ∧ B b * (A a)⁻¹ ∈ N := fun a m => by
    obtain ⟨b, e⟩ := sB (A a)
    obtain ⟨d, d1, d2⟩ := t_z (X := X) hp G' (q2_gh mP).2 (θ⁻¹ * ρ a * θ * (ρ b)⁻¹) ⟨((l.O.toSubgroup.comap (MulAut.conj (A a)⁻¹).toMonoidHom).subgroupOf _).map l.q,
      l.q.isOpenMap_of_sigmaCompact (level_quotient_surjective (X := X) G fe.1 l).1 (LayerWithFilledCusps.on (X := X) G l).1 _ (l.O.isOpen.preimage ((keepsCusps_conj (X := X) mc _).1.comp continuous_subtype_val))⟩ fun v ⟨y, y1, y2⟩ => by
      obtain ⟨u, u1, u2⟩ := h2 _ (j3 v)
      obtain ⟨_, u3, u4⟩ := h1 u u2
      obtain rfl := ρi (mul_left_cancel (u1.symm.trans u3))
      obtain ⟨w, w1, w2⟩ := h1 (a⁻¹ * u * a) (by simpa [mul_assoc] using mul_mem (inv_mem (nO (nn _ (inv_mem m) _ (mul_mem ((nq _ _).1 (y2.trans (j4 v))) u4)))) (show (A a)⁻¹ * y * (A a)⁻¹⁻¹ ∈ l.O from y1))
      replace w2 : B (b * w * b⁻¹) * (B (j v))⁻¹ ∈ N := by simpa [e, mul_assoc] using mul_mem (nn _ m _ w2) (inv_mem u4)
      obtain ⟨w', o⟩ := j1 _ ((mul_mem_cancel_right (inv_mem (j3 v))).1 (nO w2))
      refine ⟨w', fun z => (j2 v _).symm.trans ((ρa _ _).symm.trans ((AlgEquiv.congr_fun (show ρ (j v) * (θ⁻¹ * ρ a * θ * (ρ b)⁻¹) = θ⁻¹ * ρ a * θ * (ρ b)⁻¹ * ρ (j w') from ?_) z).trans (congrArg (θ⁻¹ * ρ a * θ * (ρ b)⁻¹) ((ρa _ _).trans (j2 w' z))))), (kk _ _).2 (o ▸ w2)⟩
      rw [o, eq_inv_mul_of_mul_eq u1.symm, map_mul, map_mul, eq_inv_mul_of_mul_eq w1.symm]
      simp only [map_mul, map_inv]
      group
    exact ⟨j d * b, by rw [map_mul, show ρ (j d) = _ from AlgEquiv.ext fun z => (ρa _ z).trans ((j2 d z).trans (d2 z))]; group, by simpa [e] using (k1 d).1 d1⟩
  have au : ∀ b, B b ∈ U ↔ A b ∈ U := fun b => by
    have := kU (k2 _ ka.inv _ (md (B b)))
    rw [← eB, map_mul, hA, map_inv, MulAut.inv_apply_self] at this
    exact ⟨fun o => (mul_mem_cancel_left (inv_mem o)).1 this, fun o => inv_mem_iff.1 ((mul_mem_cancel_right o).1 this)⟩
  obtain ⟨y, rfl⟩ := (marks_conj_stable_and_finite mc).1 _ m₀.1
  obtain ⟨i, hi⟩ := fe.1 ⟨l.O.toSubgroup.normalCore, have := l.O.toSubgroup.quotient_finite_of_isOpen l.O.isOpen; have := l.O.toSubgroup.finiteIndex_of_finite_quotient
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (l.O.toSubgroup.normalCore_isClosed l.O.isClosed)⟩
  have : MeasureValuedCocycles.Pf Q := {}
  have y0 : y ^ p ^ i ≠ 1 := fun o => m₀.2 (by simp [free_eq_one_of_pow_prime_pow_eq_one fe o])
  have y1 : y ^ p ^ i ∈ l.O := l.O.toSubgroup.normalCore_le (hi ▸ Subgroup.pow_index_mem _ y)
  have y2 : y ^ p ^ i ∈ closure (Subgroup.zpowers y : Set Q) := subset_closure (Subgroup.npow_mem_zpowers _ _)
  generalize y ^ p ^ i = y' at y0 y1 y2
  obtain ⟨_, iV, u⟩ := (ka.2 _).2 ⟨_, m₀.1, y2⟩
  obtain ⟨V, v, rfl⟩ := mc.2.2.2.2.2.le iV
  replace ab : β '' _ = AbsoluteGenusZero.InertiaImage h V := ab.symm.trans (image_cusp_group_eq_of_keepsCusps (X := X) mc ka m₀.1 iV y2 u y0)
  obtain ⟨a, a1, a2⟩ := (mem_Iv_iff_exists_stabilizer G.1 v _).1 u
  obtain ⟨b₀, b1, b2⟩ := (mem_Iv_iff_exists_stabilizer G.1 v _).1 (ab.le ⟨_, y2, rfl⟩)
  obtain rfl := α.injective ((eA a).symm.trans a2)
  replace b2 := β.injective ((eB _).symm.trans b2)
  obtain ⟨b, b3, b4⟩ := h1 a y1
  obtain ⟨b₀, rfl⟩ := j1 b₀ (b2 ▸ y1)
  obtain ⟨b, rfl⟩ := j1 b ((mul_mem_cancel_right (inv_mem y1)).1 (nO b4))
  have v' : IsPlaceTrivialOnConstants (Qb p) (V.comap (θ : Ω →+* Ω)) := place_of_algebraMap_mem_of_ne_top (fun c => show θ _ ∈ V from (θ.commutes c).symm ▸ v.2 _ (isAlgebraic_algebraMap c)) fun o => v.1 (top_unique (θ.surjective.forall.2 fun z _ => o.ge trivial))
  obtain ⟨_, _, ne⟩ := (q2_gh mP).2
  obtain ⟨u, u1, u2⟩ := ma p Ω _ L D _ _ k _ hp l.fe.1 (t_mc (X := X) G' ne) V _ v v' (k b₀) ⟨(mem_Iv_iff_exists_stabilizer G'.1 v _).2 ⟨_, fun z => j2 b₀ z ▸ b1 z, rfl⟩, (mem_Iv_iff_exists_stabilizer G'.1 v' _).2 ⟨b, fun z => show θ _ ∈ V ↔ θ z ∈ V by
    rw [← j2, ← ρa, ← AlgEquiv.mul_apply, ← b3, AlgEquiv.mul_apply, ρa, a1], (kk _ _).2 (b2 ▸ b4)⟩⟩ fun o => y0 (m6 ⟨y2, b2 ▸ (k1 _).1 o⟩)
  replace u1 := (k1 u).1 u1
  replace u2 : ∀ z, (θ * ρ (j u)) z ∈ V ↔ z ∈ V := fun z => by rw [AlgEquiv.mul_apply, ρa, j2]; exact u2 z
  generalize j u = u at u1 u2
  have r3 : ∀ a, A a ∈ U → ∃ b, ρ a * (θ * ρ u) = θ * ρ u * ρ b ∧ B b * (A a)⁻¹ ∈ N := fun a m => (r1 a m).elim fun b o => ⟨u⁻¹ * b * u, by rw [← mul_assoc, o.1]; simp [mul_assoc],
    by simpa [mul_assoc] using mul_mem (inv_mem u1) (mul_mem o.2 (nn _ m _ u1))⟩
  obtain ⟨t, ht⟩ := exists_geometric_element_eq_ringEquiv (X' := X) (M := M) (θ * ρ u).toRingEquiv (fixed_of_preserves_place_of_trivial_mod_cusps (X := X) fo sf fx hp fe mc g1 hK (U.comap α⁻¹.toMonoidHom ka.inv.1) (fun y m => kU (k2 _ ka.inv y m)) _ v u2
    (fun a m => (r3 a (hA a ▸ m)).imp fun b o => ⟨by rw [hρ]; exact o.1, by rw [eA a, eB b]; simpa only [mul_assoc, map_mul, map_inv, mul_inv_cancel_left] using mul_mem (md (A a)) (k2 _ kb _ (kn.mem_comm (nK o.2)))⟩) fun b m => by
      rw [hρ]
      obtain ⟨a, e⟩ := sA (B b)
      have i : A a ∈ U := e ▸ (au b).2 (hA b ▸ m)
      obtain ⟨b', o, w⟩ := r3 a i
      obtain ⟨a', c, w'⟩ := h2 (u * (b * b'⁻¹) * u⁻¹) (nO (by simpa [← e, mul_assoc] using mul_mem u1 (mul_mem (inv_mem w) (inv_mem u1))))
      refine ⟨a' * a, ?_, show α⁻¹ _ ∈ U by rw [hA, map_mul]; exact mul_mem (lU w') i⟩
      rw [map_mul, mul_assoc, o, ← mul_assoc, ← mul_assoc, c]
      simp [mul_assoc])
  replace ht : θ * ρ u = ρ t := AlgEquiv.ext fun z => ((ρa t z).trans (ht z)).symm
  obtain ⟨c, c1, c2⟩ := ab.ge ((mem_Iv_iff_exists_stabilizer G.1 v _).2 ⟨t, fun z => by rw [← ρa, ← ht, u2], rfl⟩)
  obtain rfl := β.injective (c2.trans (eB t))
  refine ⟨_, (Subgroup.zpowers y).topologicalClosure.inv_mem c1, fun z m => ?_⟩
  obtain ⟨a, rfl⟩ := sB z
  obtain ⟨b, o, w⟩ := r3 a ((au a).1 m)
  rw [ht, ← map_mul, ← map_mul] at o
  rw [eq_inv_mul_of_mul_eq (ρi o).symm] at w
  rw [MulAut.mul_apply, ← eB, hA]
  simpa [mul_assoc] using nn _ (inv_mem ((au a).1 m)) _ w
end ProPGrothendieck.CurveTowers.T.U
