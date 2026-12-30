import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.C (c4_lr c4_int c4_op c4_ad c4_res exists_localFieldPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
theorem c4_grp {p : ℕ} [hp : Fact p.Prime] (Y : Su p) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (i : Y.Q →* G) (c : Continuous i) (j : Function.Injective i)
    (n : i.range.Normal) : ∃ U ∈ 𝓝 (1 : G), ∀ γ ∈ U, ∀ H : Subgroup G, IsClosed (H : Set G) → γ ∈ H → ∀ V ∈ 𝓝 (1 : G), ∃ k, ∃ δ ∈ H, δ ∈ Subgroup.centralizer (i.range : Set G) ∧ δ⁻¹ * γ ^ p ^ k ∈ V := by
  have em := (c.isClosedEmbedding j).isEmbedding
  have f : (RestrictedRamification.ContinuousCharactersModN p Y.Q).Finite := by
    have l : ∀ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, IsLocallyConstant φ := fun φ h => (IsLocallyConstant.iff_exists_open _).2 fun x =>
      ⟨_, IsOpen.preimage (continuous_const_mul x⁻¹) h, by simp, fun y m => (φ.eq_iff.2 m :)⟩
    obtain ⟨s, hs⟩ := Y.sf.2.2
    refine Set.Finite.of_finite_image (f := fun φ (a : s) => φ a) (Set.toFinite _) fun φ a ψ b e => ?_
    let _ : TopologicalSpace (Multiplicative (ZMod p)) := ⊥
    have : DiscreteTopology (Multiplicative (ZMod p)) := ⟨rfl⟩
    exact DFunLike.coe_injective (Continuous.ext_on hs (l _ a).continuous (l _ b).continuous (φ.eqOn_closure fun y m => congrFun e ⟨y, m⟩))
  obtain ⟨O, o, e⟩ := em.isOpen_iff.1 (show IsOpen (⋂ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, (φ.ker : Set Y.Q)) from f.isOpen_biInter fun φ h => h)
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o (map_one i ▸ e.ge (Set.mem_iInter₂.2 fun φ _ => one_mem _))
  choose a ha using fun (γ : G) q => n.conj_mem _ ⟨q, rfl⟩ γ
  have ac : ∀ γ, Continuous (a γ) := fun γ => em.continuous_iff.2 (by
    rw [show i ∘ a γ = _ from funext (ha γ)]; exact (continuous_const.mul c).mul continuous_const)
  refine ⟨U, U.isOpen.mem_nhds (one_mem U), fun γ m H h1 h2 V v => ?_⟩
  let z : Y.Q ≃ₜ* Y.Q := ⟨⟨⟨a γ, a γ⁻¹, fun q => j (by simp [ha, mul_assoc]), fun q => j (by simp [ha, mul_assoc])⟩, fun q r => j (by simp [ha, mul_assoc])⟩, ac γ, ac γ⁻¹⟩
  have zi : ∀ k q, i (z^[k] q) = γ ^ k * i q * (γ ^ k)⁻¹ := fun k q => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', show i (z _) = _ from ha γ _, ih, pow_succ']; group
  have zc : ∀ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, ∀ q, φ (z q) = φ q := fun φ h q => φ.eq_iff.2 (Set.mem_iInter₂.1 (e.le (show i _ ∈ O from u (by
    have := mul_mem (U.isNormal'.conj_mem' γ m (i q)) (inv_mem m)
    rw [map_mul, map_inv, show i (z q) = _ from ha γ q]
    simp only [mul_assoc] at this ⊢
    exact this))) φ h)
  obtain ⟨δ, d⟩ := exists_clusterPt_of_compactSpace (map (fun k : ℕ => γ ^ p ^ k) atTop)
  obtain ⟨k, b⟩ := (MapClusterPt.frequently d (p := fun g => δ⁻¹ * g ∈ V) ((continuous_const_mul δ⁻¹).continuousAt.preimage_mem_nhds (by simpa using v))).exists
  refine ⟨k, δ, h1.mem_of_mapClusterPt d (.of_forall fun _ => pow_mem h2 _), ?_, b⟩
  rintro _ ⟨q, rfl⟩
  by_contra t
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (i q)⁻¹ * (δ * i q * δ⁻¹))) fun s =>
    t (by rw [← mul_inv_eq_iff_eq_mul.1 (inv_mul_eq_one.1 (Eq.symm s)).symm])
  obtain ⟨l, s⟩ := Y.pro (W.toOpenSubgroup.comap i c)
  have r := FreeQuotientUniqueCurveFinGen.A.map_iterate_prime_pow_eq_of_pGroup z zc l (Y.Q ⧸ W.toSubgroup.comap i) s (QuotientGroup.mk' (W.toSubgroup.comap i)) (by rw [QuotientGroup.ker_mk']; exact W.isOpen.preimage c)
  refine w ((W.toOpenSubgroup.isClosed.preimage (f := fun g => (i q)⁻¹ * (g * i q * g⁻¹)) (by fun_prop)).mem_of_mapClusterPt d ((eventually_ge_atTop l).mono fun k b => ?_)) rfl
  obtain ⟨b, s⟩ := pow_dvd_pow p b
  have : ∀ b q, QuotientGroup.mk' (W.toSubgroup.comap i) (z^[p ^ l * b] q) = QuotientGroup.mk' _ q := fun b q => by
    induction b with
    | zero => rfl
    | succ b ih => rw [mul_add_one, add_comm, Function.iterate_add_apply, r, ih]
  have := QuotientGroup.eq.1 (this b q).symm
  rwa [Subgroup.mem_comap, map_mul, map_inv, zi, ← s] at this
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (x : T.KK)
def c4P (σ : RingAut T.KK) (g : padicAbsGaloisGroup p) : Prop := (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) ∧ σ x = x ∧ (∀ q a, σ (T.af q a) = T.af q (σ a)) ∧ ∀ a, v a ≤ 1 → v (σ a - a) < 1
variable {T v x} {W : ValuationSubring T.KK} (w : IsSpecialFibrePoint₂ p v W) {σ : RingAut T.KK} {g : padicAbsGaloisGroup p}
include w
theorem c4_rw (h : c4P T v x σ g) : (∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, σ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W) ∧ (∀ a ∈ OrdinaryDiscRegularFunctions T x W, σ a ∈ OrdinaryDiscRegularFunctions T x W) ∧ ∀ a, W.valuation a < 1 → W.valuation (σ a) < 1 := by
  have l := c4_lr (L := fx (Qb p) T.af ⊤) w σ.toRingHom g h.1 h.2.1 (fun a m => (tower_mem_fixedField_top_iff T _).2 fun q => (h.2.2.1 q a).symm.trans (congrArg σ ((tower_mem_fixedField_top_iff T _).1 m q))) h.2.2.2
  refine ⟨l, fun a ⟨c, c0, m⟩ => ⟨g c, by simpa using c0, ?_⟩, fun a m => ?_⟩
  · rw [Algebra.smul_def, ← h.1, ← map_mul, ← Algebra.smul_def]
    exact c4_int σ.toRingHom l m
  · simpa using W.valuation.map_add_lt (valuation_lt_one_of_abv_lt_one w (h.2.2.2 a (w.1 a ((W.valuation_le_one_iff a).1 m.le)))) m
theorem keepsOrdinaryDiscAndPoints_of_inv (h : c4P T v x σ g) (h' : c4P T v x σ⁻¹ g⁻¹) : KeepsOrdinaryDiscAndPoints T v x W σ := by
  obtain ⟨l1, l2, l3⟩ := c4_rw w h'
  refine ⟨Set.ext fun a => ⟨?_, fun m => ⟨_, l2 a m, σ.apply_symm_apply a⟩⟩, fun z ⟨⟨z1, z2, z3⟩, z4⟩ => ⟨fun a => g • z (σ⁻¹ a), ⟨⟨fun c => ?_, fun a m b n => ?_, fun a m n => ?_⟩, fun a m f n => ?_⟩,
    g, h.1, fun a _ => congrArg (g • z ·) (σ.symm_apply_apply a)⟩⟩
  · rintro ⟨a, m, rfl⟩
    exact (c4_rw w h).2.1 a m
  · simp only [h'.1, z1, padicAbsGalois_smul_coe]
    exact congrArg _ (g.apply_symm_apply c)
  · simp only [map_add, map_mul, z2 _ (l2 a m) _ (l2 b n)]
    exact ⟨map_add (galoisExtendCompletion g) _ _, map_mul (galoisExtendCompletion g) _ _⟩
  · exact (norm_padicAbsGalois_smul _ _).trans_lt (z3 _ (l1 a m) (l3 a n))
  · exact (norm_padicAbsGalois_smul _ _).trans_lt (z4 _ (l2 a m) (fun d k => (h'.2.2.1 d a).symm.trans (congrArg _ (f d k))) (l3 a n))
end
theorem c4_in {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} (na : IsNonarchimedean v) (qv : ∀ d a, v (T.af d a) = v a)
    (p0 : (p : T.KK) ≠ 0) (p1 : v p < 1)
    (zf : ∀ (σ : RingAut T.KK) f, (∀ q, Commute σ (T.af q)) → (∀ a, v (σ a) = v a) → (∀ a, v a ≤ 1 → v (σ a - T.af f a) < 1) → f ∈ DistinguishedElements T v) {N : Subfield T.KK} [IsGalois N T.KK] (NL : ∀ a ∈ N, a ∈ fx (Qb p) T.af ⊤) (δ : T.KK ≃ₐ[N] T.KK)
    (cm : ∀ q a, δ (T.af q a) = T.af q (δ a)) (h : ∀ a ∈ fx (Qb p) T.af ⊤, v a ≤ 1 → v (δ a - a) < 1) (a : T.KK) (o : v a ≤ 1) : v (δ a - a) < 1 := by
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift (abvValuationSubring v na) ((fx (Qb p) T.af ⊤).toSubfield.toIntermediateField fun a : N => NL a a.2) δ fun a o k => (abvValuationSubring_valuation_lt_one_iff na _).2 (h a o k)
  obtain ⟨c, -, d⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 ⊤ isOpen_univ).2.2 (τ⁻¹ * δ).toRingEquiv fun a o => τ.symm_apply_eq.2 (t2 a o).symm
  have k : ∀ a, v a ≤ 1 → v (δ a - T.af c a) < 1 := fun a o => by
    have := (abvValuationSubring_valuation_lt_one_iff na _).1 (t1 (T.af c a) ((qv c a).trans_le o))
    rwa [show τ (T.af c a) = δ a by rw [← d]; exact τ.apply_symm_apply _] at this
  have k' : ∀ a, v (δ a) ≤ max (v (δ a - T.af c a)) (v a) := fun a => by
    simpa [qv] using na (δ a - T.af c a) (T.af c a)
  have := zf δ.toRingEquiv c (fun q => RingEquiv.ext (cm q)) (a5_iso δ.toRingEquiv.toRingHom p0 p1 (map_natCast _ p) fun a =>
    ⟨fun o => ?_, fun o => (k' a).trans_lt (max_lt (k a o.le) o)⟩) k
  swap
  · by_contra t
    rw [not_lt] at t
    have u : v a⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ t
    have := (k' _).trans (max_le (k _ u).le u)
    rw [map_inv₀, map_inv₀, inv_le_one_iff₀] at this
    rcases this with h0 | h0
    · have : a = 0 := by simpa using le_antisymm h0 (v.nonneg _)
      simp [this] at t
      exact absurd t (by norm_num)
    · exact h0.not_gt o
  have := c4_ad na (k a o) ((v.map_sub _ _).trans_lt (this a o))
  rwa [sub_sub_sub_cancel_right] at this
theorem c4_main : ProPGrothendieck.CurveTowers.A.P.C4 := by
  intro p hp Y T v D x fu na vc xm dx ζ O gd qv _ N B S K₀ ⟨⟨B₀, hN⟩, hL, nm⟩ oy pt fd
  classical
  have H : dsC v D (fx (Qb p) T.af ⊤) x := ((ProPGrothendieck.CurveTowers.A.P.both_charts_of_level_good_reduction F.s0_holds p Y T v D x fu na vc xm dx ⊤ gd).2 x (.inl rfl)).1
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have : IsGalois N T.KK := {}
  have NL : ∀ a ∈ N, a ∈ fx (Qb p) T.af ⊤ := fun a m => hL ▸ subset_adjoin _ _ m
  obtain ⟨i, hi⟩ : ∃ i : Y.Q →* (T.KK ≃ₐ[N] T.KK), ∀ q a, i q a = T.af q a :=
    ⟨.mk' (fun q => .ofRingEquiv (f := T.af q) fun a => (tower_mem_fixedField_top_iff T _).1 (NL a a.2) q) fun q r => AlgEquiv.ext fun a => (DFunLike.congr_fun (map_mul T.af q r) a :), fun _ _ => rfl⟩
  obtain ⟨b, bc, hb⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := N) (algebraMap (Qb p) T.KK) fun c => ⟨⟨_, hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))⟩, rfl⟩
  have rk : ∀ σ : T.KK ≃ₐ[N] T.KK, (∀ a ∈ fx (Qb p) T.af ⊤, σ a = a) → σ ∈ i.range := fun σ h => by
    obtain ⟨c, -, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 ⊤ isOpen_univ).2.2 σ.toRingEquiv h
    exact ⟨c, AlgEquiv.ext fun a => (hi c a).trans (DFunLike.congr_fun e a).symm⟩
  have : i.range.Normal := by
    rw [show i.range = b.ker from le_antisymm ?_ fun σ h => rk σ fun a m => ?_]
    · infer_instance
    · rintro _ ⟨q, rfl⟩
      exact AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((hb _ c).trans ((hi _ _).trans (T.lin.1 q c)))
    rw [← hL] at m
    induction m using adjoin_induction with
    | mem a m => exact σ.commutes ⟨a, m⟩
    | algebraMap c => rw [← hb, show b σ = 1 from h]; rfl
    | add _ _ _ _ s t => rw [map_add, s, t]
    | inv _ _ s => rw [map_inv₀, s]
    | mul _ _ _ _ s t => rw [map_mul, s, t]
  obtain ⟨U, u1, u2⟩ := c4_grp Y i (RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ i fun t z => by simpa only [hi] using (isLocallyConstant_orbit_map₂ T.lin.2 z).eventually_eq t)
    (fun q r e => T.inj (RingEquiv.ext fun a => by rw [← hi, e, hi])) this
  obtain ⟨S₂, u1⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 u1
  obtain ⟨S₁, f1, s1⟩ := c4_res H
  obtain ⟨A, fA, a1, a2, a3, a4⟩ : ∃ A : Set T.KK, A.Finite ∧ x ∈ A ∧ ↑B ⊆ A ∧ S₁ ⊆ A ∧ ↑S₂ ⊆ A := ⟨insert x (B ∪ (S₁ ∪ S₂)), (B.finite_toSet.union (f1.union S₂.finite_toSet)).insert x,
    .inl rfl, fun _ m => .inr (.inl m), fun _ m => .inr (.inr (.inl m)), fun _ m => .inr (.inr (.inr m))⟩
  have fA' : ∀ σ ∈ (adjoin N A).fixingSubgroup, ∀ a ∈ A, σ a = a := fun σ m a k => m ⟨a, subset_adjoin _ _ k⟩
  have cA := InfiniteGalois.fixingSubgroup_isClosed (adjoin N A)
  obtain ⟨K', _, k1⟩ := c4_op hN fA b bc hb
  obtain ⟨K₁, l, e, ro⟩ := exists_localFieldPairCondition Y.odd (K₀ ⊔ K')
  refine ⟨K₁, le_sup_left.trans l, e, fun n => ?_⟩
  obtain ⟨K, ϖ, ro⟩ := ro n
  obtain ⟨H₁, h1⟩ : ∃ H₁, H₁ = (adjoin N A).fixingSubgroup ⊓ K.fixingSubgroup.comap b := ⟨_, rfl⟩
  have lf : ∀ g, ∃ γ ∈ H₁, b γ = MeasureValuedCocycles.rs K g := fun g => by
    have m := (K.fixingSubgroupEquiv.symm g).2
    obtain ⟨γ, c, d⟩ := k1 (fixingSubgroup_le (le_sup_right.trans (l.trans ro.1)) m)
    exact ⟨γ, h1 ▸ ⟨c, show b γ ∈ _ from d ▸ m⟩, d⟩
  have dn : ∀ γ ∈ H₁, ∃ g, b γ = MeasureValuedCocycles.rs K g := fun γ m => ⟨K.fixingSubgroupEquiv ⟨_, (h1.le m).2⟩, rfl⟩
  let Z := (H₁ ⊓ Subgroup.centralizer (i.range : Set _)).map (MulSemiringAction.toRingAut (T.KK ≃ₐ[N] T.KK) T.KK)
  choose r hr using fun σ : Z => show ∃ g : Qb p ≃ₐ[K] Qb p, ∀ c, σ.1 (algebraMap _ _ c) = algebraMap _ _ (g c) by
    obtain ⟨_, δ, m, rfl⟩ := σ
    obtain ⟨g, d⟩ := dn δ m.1
    exact ⟨g, fun c => (hb δ c).symm.trans (by rw [d]; rfl)⟩
  have ij := (algebraMap (Qb p) T.KK).injective
  let ρ : Z →* (Qb p ≃ₐ[K] Qb p) := .mk' r fun s t => AlgEquiv.ext fun c => ij (by rw [← hr, AlgEquiv.mul_apply, ← hr, ← hr]; rfl)
  have mr : ∀ g, g ∈ ρ.range ↔ ∃ δ ∈ H₁ ⊓ Subgroup.centralizer (i.range : Set _), b δ = MeasureValuedCocycles.rs K g := fun g => ⟨by
    rintro ⟨⟨_, δ, m, rfl⟩, rfl⟩
    exact ⟨δ, m, AlgEquiv.ext fun c => ij ((hb δ c).trans (hr ⟨_, δ, m, rfl⟩ c))⟩, fun ⟨δ, m, d⟩ => ⟨⟨_, δ, m, rfl⟩, AlgEquiv.ext fun c => ij ((hr _ c).symm.trans ((hb δ c).symm.trans (by rw [d]; rfl)))⟩⟩
  have nr : ρ.range.Normal := ⟨fun s m g => by
    obtain ⟨δ, m, d⟩ := (mr s).1 m
    obtain ⟨γ, c, k⟩ := lf g
    exact (mr _).2 ⟨γ * δ * γ⁻¹, ⟨H₁.mul_mem (H₁.mul_mem c m.1) (H₁.inv_mem c), Subgroup.Normal.conj_mem inferInstance _ m.2 γ⟩, by simp only [map_mul, map_inv, d, k]⟩⟩
  have ie : ∀ δ ∈ H₁, ∀ c : Qb p, ‖c‖ ≤ 1 → v (δ (algebraMap _ _ c) - algebraMap _ _ c) < 1 := fun δ m c o => by
    obtain ⟨g, d⟩ := dn δ m
    rw [← hb, ← map_sub, vc, d]
    exact c2_res ro.2.1.2.2.1 g o
  have P : ∀ δ ∈ H₁ ⊓ Subgroup.centralizer (i.range : Set _), c4P T v x δ.toRingEquiv (b δ) := fun δ m => by
    have cm : ∀ q a, δ (T.af q a) = T.af q (δ a) := fun q a => by
      rw [← hi, ← hi]; exact (DFunLike.congr_fun (m.2 _ ⟨q, rfl⟩) a).symm
    have fx' := fA' δ (h1.le m.1).1
    exact ⟨fun c => (hb δ c).symm, fx' x a1, cm, c4_in na qv (Nat.cast_ne_zero.2 hp.out.ne_zero) H.p1 oy.2.2.2.2.2 NL δ cm (s1 δ.toRingEquiv.toRingHom (fun a k => fx' a (a3 k)) (ie δ m.1))⟩
  refine ⟨K, ϖ, Z, ρ, ro, ⟨nr, fun V => ?_⟩, ?_⟩
  · have := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono (le_sup_right (a := ρ.range)) V.isOpen)
    refine IsPGroup.iff_card.1 fun g => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨γ, c, d⟩ := lf g
    obtain ⟨O', o1, o2⟩ := ((RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ (MeasureValuedCocycles.rs K) fun t y => RestrictedRamification.eventually_algEquiv_apply_eq₃ t y).isClosedEmbedding fun a b t => AlgEquiv.ext fun y => (DFunLike.congr_fun t y :)).isEmbedding.isOpen_iff.1 V.isOpen
    obtain ⟨k, δ, d1, d2, d3⟩ := u2 γ (u1 γ fun a m => fA' γ (h1.le c).1 a (a4 m)) H₁ (h1 ▸ cA.inter ((InfiniteGalois.fixingSubgroup_isClosed K).preimage bc)) c _
      ((o1.preimage bc).mem_nhds (show b 1 ∈ O' by rw [map_one, ← map_one (MeasureValuedCocycles.rs K)]; exact o2.ge (one_mem V)))
    obtain ⟨s, t⟩ := dn δ d1
    refine ⟨k, (QuotientGroup.eq_one_iff (g ^ p ^ k)).2 ?_⟩
    rw [← mul_inv_cancel_left s (g ^ p ^ k)]
    refine Subgroup.mul_mem_sup ((mr s).2 ⟨δ, ⟨d1, d2⟩, t⟩) (o2.le (show MeasureValuedCocycles.rs K _ ∈ O' from ?_))
    simpa only [Set.mem_preimage, map_mul, map_inv, map_pow, d, t] using d3
  rintro ⟨_, δ, m, rfl⟩
  have q1 := P δ m
  have q2 := P _ (inv_mem m)
  rw [map_inv] at q2
  have lt : ∀ {σ g a}, c4P T v x σ g → v a < 1 → v (σ a) < 1 := fun {σ g a} h o => (congrArg v (by ring : σ a = σ a - a - -a)).trans_lt (c4_ad na (h.2.2.2 a o.le) ((v.map_neg a).trans_lt o))
  refine ⟨⟨fun a o => δ.commutes ⟨a, o⟩, fun q => RingEquiv.ext (q1.2.2.1 q), a5_iso δ.toRingEquiv.toRingHom (c := p) (Nat.cast_ne_zero.2 hp.out.ne_zero) H.p1 (map_natCast _ p) fun a => ⟨fun o => ?_, lt q1⟩⟩,
    ie δ m.1, fun a o => fA' δ (h1.le m.1).1 a (a2 o), fun W o => keepsOrdinaryDiscAndPoints_of_inv (pt W o).choose_spec.1 q1 q2, hr ⟨_, δ, m, rfl⟩⟩
  exact (congrArg v (δ.symm_apply_apply a).symm).trans_lt (lt q2 o)
theorem c4_of : ProPGrothendieck.CurveTowers.A.P.LayersAreSmooth → ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerFormExists → ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscs → ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscPointsLemma → ProPGrothendieck.CurveTowers.A.P.SheetsOfOneRadius → ProPGrothendieck.CurveTowers.A.P.RemovalOfPoles → ProPGrothendieck.CurveTowers.A.P.OrdinaryKummerRootsExist → ProPGrothendieck.CurveTowers.A.P.OrdinaryDiscEquivariance → ProPGrothendieck.CurveTowers.A.P.C4 := fun _ _ _ _ _ _ _ _ => c4_main
end ProPGrothendieck.CurveTowers.A.P
