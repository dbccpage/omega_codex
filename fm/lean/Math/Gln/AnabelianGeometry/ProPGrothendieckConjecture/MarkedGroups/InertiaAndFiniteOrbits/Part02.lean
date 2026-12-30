import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.OpenSubgroupPresentation

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open ProPGrothendieck.SenTheoryCharts (Qb)
variable {p : ℕ} [Fact p.Prime] {Q F1 : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] {U : Subgroup Q} {q : U →* F1}
  {n n1 : ℕ} {x : Fin n → Q} {y : Fin n1 → F1} {cb : Fin n1 → Fin n} {tb : Fin n1 → Q}
theorem exists_level_cusp_conj_cyclotomic_power [(QuotientKernel q).Normal] (hP : ProP p F1) (hU : IsOpen (U : Set Q)) (hq : Continuous q) (hL : ListsCuspDoubleCosets x U cb tb) (hI : Img x q cb tb y) (ψ : MulAut Q) (σ : padicAbsGaloisGroup p) (κ : MulAut F1)
    (hκ : ∀ u u' : U, (u' : Q) = ψ u → q u' = κ (q u)) (hUe : ∀ u ∈ U, ψ u ∈ U) (b : Fin n1) (f : Q)
    (hf : ∀ N : Subgroup Q, N.Normal → IsOpen (N : Set Q) → ∀ a : ℕ, (∀ ζ : Qb p, ζ ^ N.index = 1 → σ ζ = ζ ^ a) → f * ψ (x (cb b)) * f⁻¹ * (x (cb b) ^ a)⁻¹ ∈ N)
    (hb : ∀ (b' : Fin n1) (t : F1), κ (y b) ∈ Cyc (t * y b' * t⁻¹) → b' = b) (uu : Multiplicative ℤ_[p] →* F1) (hc : Continuous uu) (h1 : uu (.ofAdd 1) = y b) :
    ∃ t : F1, κ (y b) = t * uu (.ofAdd ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ := by
  have key : ∀ N : Subgroup Q, N.Normal → IsOpen (N : Set Q) → ∃ a : ℕ,
      (∀ ζ : Qb p, ζ ^ N.index = 1 → σ ζ = ζ ^ a) := fun N hN hO => by
    have : Finite (Q ⧸ N) := N.quotient_finite_of_isOpen hO
    have h0 : N.index ≠ 0 := N.index_ne_zero_of_finite
    have : NeZero N.index := ⟨h0⟩
    have : NeZero ((N.index : ℕ) : Qb p) := ⟨Nat.cast_ne_zero.2 h0⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) N.index
    have h1 : IsPrimitiveRoot (σ ζ) N.index := hζ.map_of_injective σ.injective
    obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one h1.pow_eq_one
    refine ⟨a, fun ξ hξ => ?_⟩
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
    rw [map_pow, ← ha, ← pow_mul, ← pow_mul, mul_comm]
  set w : Q := f * ψ (x (cb b)) * f⁻¹ with hw
  have hwc : w ∈ Cyc (x (cb b)) := mem_procyclic_of_forall_open_normal fun N hN hO => (key N hN hO).imp fun a h => hf N hN hO a h
  obtain ⟨b', ⟨e0, u, hu, z, hz, e1⟩, -⟩ := hL (cb b) (ψ (tb b) * f⁻¹)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, cu U (tb b) (x (cb b)) = (tb b * x (cb b) * (tb b)⁻¹) ^ m := ⟨_, rfl⟩
  have hv0 := cu_mem_of_isOpen hU (tb b) (x (cb b))
  have hy : q ⟨_, hv0⟩ = y b := hI b _ rfl
  have hzw : z * w ^ m = w ^ m * z := mul_comm_of_mem_cyc₃ (x (cb b)) hz (pow_mem hwc m)
  have e2 : ψ (cu U (tb b) (x (cb b))) = (ψ (tb b) * f⁻¹) * w ^ m * (ψ (tb b) * f⁻¹)⁻¹ := by
    rw [hm, map_pow, ← conj_pow, hw, map_mul, map_mul, map_inv]
    congr 1
    group
  have hk : q ⟨_, hUe _ hv0⟩ = κ (y b) := by rw [← hy]; exact hκ _ _ rfl
  have hbb : b' = b := by
    refine hb b' (q ⟨u, hu⟩) ?_
    rw [← e0] at hz
    rw [← hk, map_mem_procyclic_conj_image_iff hU hq hI b' ⟨u, hu⟩ hz]
    refine Subgroup.mem_sup_left ?_
    change ψ _ ∈ Cyc (u * tb b' * z * x (cb b') * (u * tb b' * z)⁻¹)
    rw [← e1, e2, mem_cyc_conj_iff_conj_mem_cyc, e0]
    simpa [mul_assoc] using pow_mem hwc m
  subst hbb
  have e3 : ψ (cu U (tb b') (x (cb b'))) = u * (tb b' * w ^ m * (tb b')⁻¹) * u⁻¹ := by
    rw [e2, e1]
    calc u * tb b' * z * w ^ m * (u * tb b' * z)⁻¹ = u * tb b' * (z * w ^ m) * (u * tb b' * z)⁻¹ := by group
      _ = _ := by rw [hzw]; group
  have hv1 : tb b' * w ^ m * (tb b')⁻¹ ∈ U := by
    have := U.mul_mem (U.mul_mem (U.inv_mem hu) (hUe _ hv0)) hu
    rw [e3] at this
    simpa [mul_assoc] using this
  refine ⟨q ⟨u, hu⟩, ?_⟩
  rw [← hk, show (⟨_, hUe _ hv0⟩ : U) = ⟨u, hu⟩ * ⟨_, hv1⟩ * ⟨u, hu⟩⁻¹ from Subtype.ext e3, map_mul, map_mul, map_inv]
  congr 2
  refine eq_of_forall_open_normal_mul_inv_mem fun N1 hN1 hO1 => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hO1.preimage hq)) ⟨1, by simp, rfl⟩
  have hNn := N.isNormal'
  have hN' : ∀ v : U, (v : Q) ∈ N.toSubgroup → ((q v : F1) : F1 ⧸ N1) = 1 := fun v hv => by
    obtain ⟨v', h', h''⟩ := hN hv
    rw [← show v' = v from Subtype.ext h'']
    exact (QuotientGroup.eq_one_iff _).2 h'
  obtain ⟨a, ha⟩ := key N.toSubgroup hNn N.isOpen
  have k1 := (QuotientGroup.eq_one_iff _).2 (hf N.toSubgroup hNn N.isOpen a ha)
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at k1
  have k2 : ((q ⟨_, hv1⟩ : F1) : F1 ⧸ N1) = ((y b' : F1) : F1 ⧸ N1) ^ a := by
    have h := hN' (⟨_, hv1⟩ * (⟨_, hv0⟩ ^ a)⁻¹) ((QuotientGroup.eq_one_iff _).1 (by
      change ((tb b' * w ^ m * (tb b')⁻¹ * (cu U (tb b') (x (cb b')) ^ a)⁻¹ : Q) : Q ⧸ N.toSubgroup) = 1
      clear_value w
      rw [hm, ← pow_mul, conj_pow]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow] at k1 ⊢
      rw [k1, ← pow_mul, mul_comm a m, mul_inv_cancel]))
    rw [map_mul, map_inv, map_pow, hy, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at h
    exact h
  have k3 : ((y b' : F1) : F1 ⧸ N1) ^ N.toSubgroup.index = 1 := by
    have h := hN' (⟨_, hv0⟩ ^ N.toSubgroup.index) (N.toSubgroup.pow_index_mem _)
    rwa [map_pow, hy] at h
  obtain ⟨k, hk1⟩ := hP N1 hO1 hN1
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1
    (hk1 ▸ orderOf_dvd_natCard ((y b' : F1) : F1 ⧸ N1) : orderOf ((y b' : F1) : F1 ⧸ N1) ∣ p ^ k)
  have k4 : p ^ i ∣ N.toSubgroup.index := hi ▸ orderOf_dvd_of_pow_eq_one k3
  have : NeZero (p ^ i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : NeZero ((p ^ i : ℕ) : Qb p) := ⟨Nat.cast_ne_zero.2 (NeZero.ne _)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ i)
  have k5 := (ha ζ ((hζ.pow_eq_one_iff_dvd _).2 k4)).symm.trans (padicCyclotomicChar_bar i ζ hζ.pow_eq_one σ)
  have k6 : a ≡ (PadicInt.toZModPow i ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p])).val [MOD p ^ i] := by
    have h := (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.1 k5
    rwa [← hζ.eq_orderOf] at h
  have k7 := mk_padicInt_hom_eq_pow_of_modEq p uu hc N1 hO1 i a _ (by rw [h1, ← hi, pow_orderOf_eq_one]) k6
  refine (QuotientGroup.eq_one_iff _).1 ?_
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, k2, k7, h1, mul_inv_cancel]
theorem level_cusp_eq_image_preimage [(QuotientKernel q).Normal] (hU : IsOpen (U : Set Q)) (hq : Up p U q) (hL : ListsCuspDoubleCosets x U cb tb) (hI : Img x q cb tb y) : CuspedSurfaceGroupWeights.Cusp y = q '' (U.subtype ⁻¹' CuspedSurfaceGroupWeights.Cusp x) := by
  ext d
  refine ⟨fun ⟨b, t, h⟩ => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := hq.2.1 d
    obtain ⟨u, rfl⟩ := hq.2.1 t
    obtain ⟨c, hc, _, ⟨k, hk, rfl⟩, e⟩ := (Subgroup.mul_normal _ _).le ((map_mem_procyclic_conj_image_iff hU hq.1 hI b u (one_mem _) v).1 h)
    exact ⟨v * k⁻¹, ⟨_, _, (eq_mul_inv_of_mul_eq e : c = _) ▸ hc⟩, by rw [map_mul, map_inv, show q k = 1 from hk, inv_one, mul_one]⟩
  · rintro ⟨v, ⟨c, f, h⟩, rfl⟩
    obtain ⟨b, ⟨rfl, u, hu, z, hz, rfl⟩, -⟩ := hL c f
    exact ⟨b, _, (map_mem_procyclic_conj_image_iff hU hq.1 hI b ⟨u, hu⟩ hz v).2 (Subgroup.mem_sup_left h)⟩
theorem exists_finite_quotient_separating_cusps (hp : p ≠ 2) (hU : IsOpen (U : Set Q)) (hq : Continuous q) {g : ℕ} {a b : Fin g → F1} (h : IsHyperbolicProPPresentation p a b y) :
    ∃ O : OpenNormalSubgroup Q, O.toSubgroup ≤ U ∧ ∀ u : U, u.1 ∈ O → ∀ c c' t, q u * y c ∈ Cyc (t * y c' * t⁻¹) → c' = c := by
  have cl : ∀ c, IsClosed {d | ∃ t, d ∈ Cyc (t * y c * t⁻¹)} := fun c => by
    convert ((isCompact_univ.prod (Subgroup.isClosed_topologicalClosure (.zpowers (y c))).isCompact).image (f := fun a : F1 × F1 => a.1 * a.2 * a.1⁻¹) (by fun_prop)).isClosed using 1
    exact Set.ext fun d => ⟨fun ⟨t, ht⟩ => ⟨(t, _), ⟨trivial, (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 ht⟩, by simp [mul_assoc]⟩, by
      rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨t, (mem_cyc_conj_iff_conj_mem_cyc _ _ _).2 ((show w = t⁻¹ * (t * w * t⁻¹) * t by group) ▸ hw)⟩⟩
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hU.isOpenMap_subtype_val _ (isOpen_iInter_of_finite fun c : {c : Fin n1 × Fin n1 // c.2 ≠ c.1} =>
    ((cl c.1.2).preimage (hq.mul_const (y c.1.1))).isOpen_compl)) ⟨(1 : U), Set.mem_iInter.2 fun ⟨⟨c, c'⟩, ne⟩ ⟨t, ht⟩ => by
      have M := h.2.resolve_left fun z => c.pos.ne' z.1
      exact ne (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp h.1 M c' c t 1 (y c) (CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp h.1 M c).1 (by simpa using ht) (by simpa using self_mem_procyclic _)).1, rfl⟩
  refine ⟨O, fun u hu => let ⟨v, _, e⟩ := hO hu; e ▸ v.2, fun u hu c c' t ht => by_contra fun ne => ?_⟩
  obtain ⟨v, hv, e⟩ := hO hu
  obtain rfl : v = u := Subtype.ext e
  exact Set.mem_iInter.1 hv ⟨(c, c'), ne⟩ ⟨t, ht⟩
end ProPGrothendieck.MarkedSurfaceGroups
