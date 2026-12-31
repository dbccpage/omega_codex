import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.OpenSubgroupRestriction.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.WeightZeroKernel.FieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.UnramifiedKernel.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.LimitPoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem is_cnt {G Y I : Type} [Group G] [MulAction G Y] [Fintype I] {H N : Subgroup G} (le : N ≤ H) (fi : N.relIndex H ≠ 0) (V : I → Y) (P : Y → Prop)
    (inj : ∀ i j, ∀ g ∈ H, g • V i = V j → i = j) (h : ∀ W, P W → ∃ j, ∃ g ∈ H, g • V j = W) : ∃ (n d : ℕ) (κ : Fin n → I) (g : Fin n → G), d ≠ 0 ∧ (∀ i, g i ∈ H) ∧
      (∀ W, P W → ∃! i, ∃ a ∈ N, a • g i • V (κ i) = W) ∧ ∀ {C : Type} [Field C] (T : I → C),
        ∑ i, ((N ⊓ MulAction.stabilizer G (g i • V (κ i))).relIndex (H ⊓ MulAction.stabilizer G (g i • V (κ i))) : C) * T (κ i) = d * ∑ j, T j := by
  classical
  have : (N.subgroupOf H).FiniteIndex := ⟨fi⟩
  let _ := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  obtain ⟨r, hr⟩ : ∃ r : H ⧸ N.subgroupOf H → G, IsCosetRepresentativeSystem₂ H N r := ⟨_, isCosetRepresentativeSystem_out H N⟩
  let s : Setoid (I × H ⧸ N.subgroupOf H) := (MulAction.orbitRel N Y).comap fun x => (r x.2)⁻¹ • V x.1
  let _ := Fintype.ofFinite (Quotient s)
  let e := Fintype.equivFin (Quotient s)
  have hs : ∀ x (c : Quotient s), Quotient.mk s x = c ↔ ∃ a ∈ N, a • (r c.out.2)⁻¹ • V c.out.1 = (r x.2)⁻¹ • V x.1 := fun x c => by
    rw [Quotient.mk_eq_iff_out]
    exact ⟨fun ⟨a, h⟩ => ⟨a, a.2, h⟩, fun ⟨a, m, h⟩ => ⟨⟨a, m⟩, h⟩⟩
  have fs : ∀ x (c : Quotient s), Quotient.mk s x = c → c.out.1 = x.1 := fun x c k => by
    obtain ⟨a, m, k⟩ := (hs x c).1 k
    exact inj _ _ _ (mul_mem (hr.1 x.2) (mul_mem (le m) (inv_mem (hr.1 _)))) (by rw [mul_smul, mul_smul, k, smul_inv_smul])
  refine ⟨_, Fintype.card (H ⧸ N.subgroupOf H), fun i => (e.symm i).out.1, fun i => (r (e.symm i).out.2)⁻¹, Fintype.card_ne_zero, fun i => inv_mem (hr.1 _), fun W w => ?_, fun T => ?_⟩
  · obtain ⟨j, g, m, rfl⟩ := h W w
    obtain ⟨q, hq, -⟩ := hr.2 _ (inv_mem m)
    have k : ∀ i, (∃ a ∈ N, a • (r (e.symm i).out.2)⁻¹ • V (e.symm i).out.1 = g • V j) ↔ i = e (Quotient.mk s (j, q)) := fun i => by
      rw [← Equiv.symm_apply_eq, eq_comm (a := e.symm i), hs]
      exact ⟨fun ⟨a, b, c⟩ => ⟨_, mul_mem hq b, by rw [mul_smul, c, mul_smul, inv_smul_smul]⟩,
        fun ⟨a, b, c⟩ => ⟨_, mul_mem (inv_mem hq) b, by rw [mul_smul, c, mul_inv_rev, inv_inv, inv_inv, mul_smul, smul_inv_smul]⟩⟩
    simp only [k, existsUnique_eq]
  rw [Equiv.sum_comp e.symm fun c => ((N ⊓ MulAction.stabilizer G ((r c.out.2)⁻¹ • V c.out.1)).relIndex (H ⊓ MulAction.stabilizer G ((r c.out.2)⁻¹ • V c.out.1)) : _) * T c.out.1]
  have : ∑ x : I × H ⧸ N.subgroupOf H, T x.1 = Fintype.card (H ⧸ N.subgroupOf H) * ∑ j, T j := by
    simp [Fintype.sum_prod_type, Finset.mul_sum]
  rw [← this, ← Fintype.sum_fiberwise (Quotient.mk s)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl fun (x : {x // Quotient.mk s x = c}) _ => congrArg T (fs _ _ x.2).symm, Finset.sum_const, nsmul_eq_mul, ← card_reps_orbit_eq_relIndex_stabilizer (hr.left (inv_mem (hr.1 c.out.2))) le,
    Finset.card_univ, Fintype.card_eq_nat_card]
  congr 2
  refine Nat.card_eq_of_bijective (fun q => ⟨(c.out.1, q.1), (hs _ _).2 (by simpa [mul_smul] using q.2)⟩) ⟨fun a b k => Subtype.ext (congrArg (·.1.2) k), fun x => ?_⟩
  refine ⟨⟨x.1.2, ?_⟩, Subtype.ext (Prod.ext (fs _ _ x.2) rfl)⟩
  have := (hs _ _).1 x.2
  rw [← fs _ _ x.2] at this
  simpa [mul_smul] using this
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem canonicalGenerator_conj {M : IntermediateField (Qb p) X.Ω} {V : X.ValuationRings} {s d : X.Au} (hd : d ∈ X.PointwiseFixingSubgroup M) (h : IsCanonicalInertiaGenerator X M V s) : IsCanonicalInertiaGenerator X M (d • V) (d * s * d⁻¹) :=
  cg_smul_conj hd h fun u hu => ⟨hu.1, valuation_smul_apply_lt_one_iff.1 (by rw [mem_Fx_iff_forall_apply_eq.1 hd u hu.1]; exact hu.2.1), fun w m l => (SurfaceActionWeightCriterion.smul_valuation_apply_le_iff (s := d)).1 (by
    rw [mem_Fx_iff_forall_apply_eq.1 hd u hu.1, mem_Fx_iff_forall_apply_eq.1 hd w m]
    exact hu.2.2 w m (by rw [← mem_Fx_iff_forall_apply_eq.1 hd w m]; exact valuation_smul_apply_lt_one_iff.2 l))⟩
theorem canonicalGenerator_pow_on_covering (hp : p ≠ 2) {M L : IntermediateField (Qb p) X.Ω} {t : X.Ω} {V : X.ValuationRings} (ht : t ∈ M) (tr : Transcendental (Qb p) t) (hM : M.FG) (hL : L.FG) (l : M ≤ L)
    (v : IsPlaceTrivialOnConstants ℚ_[p] V) {s : X.Au} (h : IsCanonicalInertiaGenerator X M V s) : IsCanonicalInertiaGenerator X L V (s ^ (X.PointwiseFixingSubgroup L ⊓ MulAction.stabilizer _ V).relIndex (X.PointwiseFixingSubgroup M ⊓ MulAction.stabilizer _ V)) := by
  have cg := lp_cg padicSimpson_w0
  obtain ⟨⟨u, hu⟩, -, hc⟩ := cg p X hp M t ht tr (gm_mem_fx_of_fg hM) V v
  obtain ⟨u0, -, hc⟩ := hc u hu
  obtain ⟨w, e, hw, k, ke, a4⟩ := ramificationIndex_eq_index_inertia cg hp ht tr hM hL l v hu
  rw [ke]
  have w0 := ((cg p X hp L t (l ht) tr (gm_mem_fx_of_fg hL) V v).2.2 w hw).1
  have e0 : e ≠ 0 := by
    rintro rfl
    exact hu.2.1.ne (by rw [k, pow_zero])
  have cs : ∀ a, s (X.c a) = X.c a := fun a => mem_Fx_iff_forall_apply_eq.1 h.1 _ (M.algebraMap_mem a)
  have sM := pow_mem h.1 e
  have cs' : ∀ a, (s ^ e) (X.c a) = X.c a := fun a => mem_Fx_iff_forall_apply_eq.1 sM _ (M.algebraMap_mem a)
  have st : s ^ e • V = V := pow_mem (MulAction.mem_stabilizer_iff.2 h.2.1) e
  have mL : s ^ e ∈ X.PointwiseFixingSubgroup L := by
    obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero e0)
    refine a4 q hq _ sM st ?_
    have q0 : q ≠ 0 := by
      rintro rfl
      exact u0 (by rw [← hq, zero_pow e0])
    have one : (s q / q) ^ e = 1 := by rw [div_pow, ← map_pow, hq, mem_Fx_iff_forall_apply_eq.1 h.1 u hu.1, div_self u0]
    obtain ⟨b, hb⟩ := (isAlgebraic_Qb_iff_mem_Cs (X := X) (x := s q / q)).1 (IsAlgebraic.of_pow (Nat.pos_of_ne_zero e0) (one ▸ isAlgebraic_one))
    have sq : s q = X.c b * q := by rw [hb, div_mul_cancel₀ _ q0]
    have : ∀ j : ℕ, (s ^ j) q = X.c b ^ j * q := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, cs, sq]; ring
    rw [this, hb, one, one_mul]
  obtain ⟨r, rfl, hr⟩ := exists_rootTower u
  obtain ⟨r', rfl, hr'⟩ := exists_rootTower w
  have k2 := km_pow_nat_mul cs ((hc _ hu.1 1 (pow_one _).symm).1 s r h rfl hr) e
  have f' := mem_Fx_iff_forall_apply_eq.1 mL _ hw.1
  have f := mem_Fx_iff_forall_apply_eq.1 sM _ hu.1
  obtain ⟨x, hx, -⟩ := existsUnique_km_of_fixed hr' w0 f'
  have k3 := ((kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.1 r' w0 hr' _ (mem_Fx_insert_Cs_iff.2 ⟨f', cs'⟩)).2.2.2 r V e x hr f v st (by rw [zpow_natCast]; exact k) hx
  have := (existsUnique_km_of_fixed hr u0 f).unique k2 k3
  rw [Int.cast_natCast, Nat.cast_one, mul_right_inj' (Nat.cast_ne_zero.2 e0)] at this
  subst this
  refine ⟨mL, st, fun u m q hu e => ?_⟩
  simpa using apply_eq_pow_mul_of_valuation_pow_eq ev_holds₂ hp v cs' st (y := q) (prime_pow_ne_zero₂ m) (k := 1) (rootTower_ne_zero hr' w0 m) (by
    rw [e, rootTower_pow_pow_eq_initial hr', zpow_one]; exact (hw.2.2 u hu.1 hu.2.1).antisymm (hu.2.2 _ hw.1 hw.2.1)) (by rw [e]; exact mem_Fx_iff_forall_apply_eq.1 mL u hu.1) (by rwa [rootTower_pow_pow_eq_initial hr'])
    (rootOfUnityPadicPow_one (X := X) m ▸ km_iff_apply_eq_rootOfUnityPadicPow_mul.1 hx m)
end
end ProPGrothendieck.HyperbolicCurves
