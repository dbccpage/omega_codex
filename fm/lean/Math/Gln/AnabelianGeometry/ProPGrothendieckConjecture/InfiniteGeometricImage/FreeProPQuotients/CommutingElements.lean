import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.FreeBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Detection

noncomputable section
namespace ProPGrothendieck.SO.V
open Subgroup Topology Multiplicative PadicInt AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] {s : Finset G} {U W : Subgroup G}
theorem isLocallyConstant_toZMod₄ : IsLocallyConstant (toZMod (p := p)) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => Filter.mem_of_superset (Metric.ball_mem_nhds x one_pos) fun y m => by
  rw [Set.mem_ofPred_eq, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits, ← dist_eq_norm]; exact m
omit hp in
theorem exists_pow_mem_of_isOpen₂ (o : IsOpen (U : Set G)) : ∃ N ≠ 0, ∀ g, g ^ N ∈ U :=
  let ⟨O, a, _, l⟩ := exists_open_normal_subset₂ o U.one_mem; ⟨_, (finiteIndex_of_isOpen_subgroup a).1, fun g => l (O.pow_index_mem g)⟩
omit hp in
theorem exists_open_extension_of_isLocallyConstant {A : Type} [Group A] {C : Subgroup G} (χ : C →* A) (l : IsLocallyConstant χ) : ∃ (U : Subgroup G) (h : C ≤ U) (ψ : U →* A), IsOpen (U : Set G) ∧ IsLocallyConstant ψ ∧ ∀ y, ψ (inclusion h y) = χ y := by
  obtain ⟨V, o, e⟩ := isOpen_induced_iff.1 (l {1})
  obtain ⟨O, a, _, k⟩ := exists_open_normal_subset₂ o (show ((1 : C) : G) ∈ V from (e.symm ▸ χ.map_one : (1 : C) ∈ Subtype.val ⁻¹' V))
  have := QuotientGroup.discreteTopology a
  let π := ((QuotientGroup.mk' O).comp C.subtype)
  let f := π.rangeRestrict.liftOfSurjective π.rangeRestrict_surjective ⟨χ, fun y m => (e.le (k ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val m))) : y ∈ χ ⁻¹' {1})⟩
  exact ⟨π.range.comap (QuotientGroup.mk' O), fun y m => ⟨⟨y, m⟩, rfl⟩, f.comp ((QuotientGroup.mk' O).subgroupComap _), (isOpen_discrete (π.range : Set (G ⧸ O))).preimage QuotientGroup.continuous_mk,
    (IsLocallyConstant.of_discrete f).comp_continuous ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _), fun y => MonoidHom.liftOfRightInverse_comp_apply π.rangeRestrict _ (Function.rightInverse_surjInv π.rangeRestrict_surjective) _ y⟩
variable (fz : FZ) (pr : ProP p G) (d : Dense (Subgroup.closure (s : Set G) : Set G)) (f : IsFreeProPQuotient p (⊥ : Subgroup G))
include fz pr d f
theorem exists_padic_lift_character (o : IsOpen (U : Set G)) (χ : U →* Multiplicative (ZMod p)) (l : IsLocallyConstant χ) : ∃ t : U →* Multiplicative ℤ_[p], Continuous t ∧ ∀ y, toZMod (t y).toAdd = (χ y).toAdd := by
  have := profinite_of_isClosed₃ (isClosed_of_isOpen U o)
  obtain ⟨_, _, -, -, h, -⟩ := fz p G s pr d f
  obtain ⟨n, x, a, -, -, b, -⟩ := property_of_open_subgroup fz pr d o (h U o)
  obtain ⟨t, c, e⟩ := b fun i => ofAdd ((χ (x i)).toAdd.val : ℤ_[p])
  refine ⟨t, c, fun y => congrArg toAdd (DFunLike.congr_fun (hom_ext_of_dense_closure a (t := (toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp t) (isLocallyConstant_toZMod₄.comp_continuous c) l ?_) y)⟩
  rintro _ ⟨i, rfl⟩
  simp [show t (x i) = _ from congrFun e i]
theorem toAdd_mul_comm_of_commute (o : IsOpen (U : Set G)) (o' : IsOpen (W : Set G)) {t : U →* Multiplicative ℤ_[p]} {t' : W →* Multiplicative ℤ_[p]} (c : Continuous t) (c' : Continuous t') {a b : G} (a1 : a ∈ U) (a2 : a ∈ W) (b1 : b ∈ U) (b2 : b ∈ W)
    (e : a * b = b * a) : (t ⟨a, a1⟩).toAdd * (t' ⟨b, b2⟩).toAdd = (t ⟨b, b1⟩).toAdd * (t' ⟨a, a2⟩).toAdd := by
  obtain ⟨_, _, -, -, h, -⟩ := fz p G s pr d f
  obtain ⟨n, x, -, -, -, -, q⟩ := property_of_open_subgroup fz pr d (U := U ⊓ W) (o.inter o') (h _ (o.inter o'))
  refine ext_of_toZModPow.1 fun k => ?_
  let i : ↥(U ⊓ W) →* U := inclusion inf_le_left
  let j : ↥(U ⊓ W) →* W := inclusion inf_le_right
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  obtain ⟨u, -, hu⟩ := (q (ZMod (p ^ k)) 1 (sh_one fun m => ⟨k, by simp⟩)).2 (fun g h => toZModPow k (t (i g)).toAdd * toZModPow k (t' (j h)).toAdd) ⟨(((isLocallyConstant_toZModPow₇ k).comp_continuous
    (c.comp (ci.comp continuous_fst))).mul ((isLocallyConstant_toZModPow₇ k).comp_continuous (c'.comp (cj.comp continuous_snd))) :), fun g h l => by
      simp only [map_mul, toAdd_mul, map_add, MonoidHom.one_apply, Module.End.one_apply]; ring⟩
  have h1 := hu ⟨a, a1, a2⟩ trivial ⟨b, b1, b2⟩ trivial
  have h2 := hu ⟨b, b1, b2⟩ trivial ⟨a, a1, a2⟩ trivial
  rw [show (⟨a, a1, a2⟩ * ⟨b, b1, b2⟩ : ↥(U ⊓ W)) = ⟨b, b1, b2⟩ * ⟨a, a1, a2⟩ from Subtype.ext e] at h1
  rw [map_mul, map_mul]
  exact h1.trans ((congrArg (· - _) (add_comm _ _)).trans h2.symm)
theorem exists_padic_hom_ne_zero {y : G} (n : y ≠ 1) : ∃ (U : Subgroup G) (m : y ∈ U) (t : U →* Multiplicative ℤ_[p]), IsOpen (U : Set G) ∧ Continuous t ∧ (t ⟨y, m⟩).toAdd ≠ 0 := by
  have := profinite_t2Space (B := G)
  obtain ⟨O, a, _, k⟩ := exists_open_normal_subset₂ (isOpen_compl_singleton (x := y)) n.symm
  have o : IsOpen (↑(zpowers y ⊔ O) : Set G) := isOpen_mono le_sup_right a
  have := profinite_of_isClosed₃ (isClosed_of_isOpen _ o)
  have m : y ∈ zpowers y ⊔ O := mem_sup_left (mem_zpowers y)
  obtain ⟨χ, c, u, l⟩ := exists_character_of_not_dense (pro_sub pr (zpowers y ⊔ O)) (H := O.subgroupOf _) fun e => k (((isClosed_of_isOpen O a).preimage continuous_subtype_val).closure_subset (e ⟨y, m⟩)) rfl
  obtain ⟨t, ct, e⟩ := exists_padic_lift_character fz pr d f o χ ((IsLocallyConstant.iff_continuous _).2 c)
  refine ⟨_, m, t, o, ct, fun z => ?_⟩
  have h : zpowers y ⊔ O ≤ χ.ker.map (Subgroup.subtype _) := sup_le (zpowers_le.2 ⟨⟨y, m⟩, toAdd.injective (by rw [← e, z, map_zero]; rfl), rfl⟩) fun w i => ⟨⟨w, mem_sup_right i⟩, l i, rfl⟩
  obtain ⟨w, i⟩ := u (ofAdd 1)
  obtain ⟨v, v1, v2⟩ := h w.2
  rw [← Subtype.ext v2, show χ v = 1 from v1] at i
  exact zero_ne_one (α := ZMod p) i
theorem pow_prime_ne_one_of_ne_one {z : G} (n : z ≠ 1) : z ^ p ≠ 1 := fun e => by
  obtain ⟨U, m, t, -, -, h⟩ := exists_padic_hom_ne_zero fz pr d f n
  have : t (⟨z, m⟩ ^ p) = 1 := by rw [show (⟨z, m⟩ ^ p : U) = 1 from Subtype.ext e, map_one]
  simpa [h, hp.out.ne_zero, -SubmonoidClass.mk_pow] using congrArg toAdd this
theorem pc_centralizer_singleton {z : G} (n : z ≠ 1) : IsProcyclic (centralizer {z}) := by
  have cl := v1_cc z
  have := profinite_of_isClosed₃ cl
  have zz : z ∈ centralizer {z} := mem_centralizer_singleton_iff.2 rfl
  suffices h : ∃ w : centralizer {z}, Dense (zpowers w : Set (centralizer {z})) by
    obtain ⟨w, h⟩ := h
    refine ⟨w, Set.Subset.antisymm ?_ (cl.closure_subset_iff.2 (zpowers_le.2 w.2))⟩
    rw [show zpowers w.1 = (zpowers w).map (Subgroup.subtype _) from (MonoidHom.map_zpowers (Subgroup.subtype _) w).symm]
    exact Subtype.dense_iff.1 h
  by_contra! h
  obtain ⟨α, cα, sα, -⟩ := exists_character_of_not_dense (pro_sub pr _) (h 1)
  obtain ⟨a, a1⟩ := sα (ofAdd 1)
  obtain ⟨β, cβ, sβ, lβ⟩ := exists_character_of_not_dense (pro_sub pr _) (h a)
  obtain ⟨b, b1⟩ := sβ (ofAdd 1)
  obtain ⟨U, l, ψ, o, c, e⟩ := exists_open_extension_of_isLocallyConstant (α.prod β) ((IsLocallyConstant.iff_continuous _).2 (cα.prodMk cβ))
  obtain ⟨r, cr, er⟩ := exists_padic_lift_character fz pr d f o ((MonoidHom.fst _ _).comp ψ) (c.comp Prod.fst)
  obtain ⟨r', cr', er'⟩ := exists_padic_lift_character fz pr d f o ((MonoidHom.snd _ _).comp ψ) (c.comp Prod.snd)
  obtain ⟨W, m, t, o', ct, t0⟩ := exists_padic_hom_ne_zero fz pr d f n
  obtain ⟨N, N0, hN⟩ := exists_pow_mem_of_isOpen₂ o'
  have k : ∀ {r : U →* Multiplicative ℤ_[p]}, Continuous r → ∀ a : centralizer {z}, N * (r (inclusion l a)).toAdd * (t ⟨z, m⟩).toAdd = (r ⟨z, l zz⟩).toAdd * (t ⟨_, hN a⟩).toAdd := fun {r} c a => by
    rw [← toAdd_mul_comm_of_commute fz pr d f o o' c ct (l (pow_mem a.2 N)) (hN a) (l zz) m (mem_centralizer_singleton_iff.1 (pow_mem a.2 N)), ← nsmul_eq_mul, ← toAdd_pow, ← map_pow]; rfl
  have : (r (inclusion l a)).toAdd * (r' (inclusion l b)).toAdd = (r (inclusion l b)).toAdd * (r' (inclusion l a)).toAdd := mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (Nat.cast_ne_zero.2 N0) t0)) (by
    linear_combination (N * (r' (inclusion l b)).toAdd * (t ⟨z, m⟩).toAdd) * k cr a + ((r ⟨z, l zz⟩).toAdd * (t ⟨_, hN a⟩).toAdd) * k cr' b - (N * (r' (inclusion l a)).toAdd * (t ⟨z, m⟩).toAdd) * k cr b
      - ((r ⟨z, l zz⟩).toAdd * (t ⟨_, hN b⟩).toAdd) * k cr' a)
  have := congrArg toZMod this
  simp [er, er', e, a1, b1, show β a = 1 from lβ (mem_zpowers a)] at this
theorem isOpen_centralizer_of_normal {z : G} (n : z ≠ 1) (h : (centralizer {z}).Normal) : IsOpen (centralizer {z} : Set G) := by
  obtain ⟨W, m, t, o, c, t0⟩ := exists_padic_hom_ne_zero fz pr d f n
  have zz : z ∈ centralizer {z} := mem_centralizer_singleton_iff.2 rfl
  refine isOpen_mono (fun g i => mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 (by_contra fun y => ?_)))) o
  obtain ⟨V, m', r, o', c', r0⟩ := exists_padic_hom_ne_zero fz pr d f y
  obtain ⟨N, N0, hN⟩ := exists_pow_mem_of_isOpen₂ o'
  have := toAdd_mul_comm_of_commute fz pr d f o o' c c' (pow_mem m N) (hN z) (mul_mem (mul_mem (mul_mem i m) (inv_mem i)) (inv_mem m)) m'
    (Commute.pow_left (mem_centralizer_singleton_iff.1 (mul_mem (h.conj_mem z zz g) (inv_mem zz))).symm N)
  rw [show t ⟨g * z * g⁻¹ * z⁻¹, _⟩ = t (⟨g, i⟩ * ⟨z, m⟩ * ⟨g, i⟩⁻¹ * ⟨z, m⟩⁻¹) from rfl, show t ⟨z ^ N, _⟩ = t (⟨z, m⟩ ^ N) from rfl] at this
  simp [N0, t0, r0, -MulMemClass.mk_mul_mk, -SubmonoidClass.mk_pow] at this
omit pr d f
theorem freeProPCentralizers_holds : FreeProPCentralizers := by
  intro p hp G _ _ _ s pr d f z n
  have tf := pow_prime_ne_one_of_ne_one fz pr d f n
  refine ⟨tf, pc_centralizer_singleton fz pr d f n, le_antisymm (fun y m => mem_centralizer_singleton_iff.2 (v1_cm (pc_centralizer_singleton fz pr d f tf) m (mem_centralizer_singleton_iff.2 ((Commute.refl z).pow_right p))))
    fun y m => mem_centralizer_singleton_iff.2 (Commute.pow_right (mem_centralizer_singleton_iff.1 m) p), fun h => by_contra fun l => ?_⟩
  obtain ⟨k, x, -, e, -, b, -⟩ := fz p G s pr d f
  obtain ⟨N, N0, hN⟩ := exists_pow_mem_of_isOpen₂ (isOpen_centralizer_of_normal fz pr d f n h)
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  obtain ⟨t, c, u⟩ := b fun a => ofAdd (if a = i then 1 else 0)
  obtain ⟨r, c', u'⟩ := b fun a => ofAdd (if a = j then 1 else 0)
  have := toAdd_mul_comm_of_commute fz pr d f (U := ⊤) (W := ⊤) isOpen_univ isOpen_univ (t := t.comp (Subgroup.subtype _)) (t' := r.comp (Subgroup.subtype _)) (c.comp continuous_subtype_val) (c'.comp continuous_subtype_val)
    trivial trivial trivial trivial (v1_cm (pc_centralizer_singleton fz pr d f n) (hN (x i)) (hN (x j)))
  simp [show ∀ a, t (x a) = _ from congrFun u, show ∀ a, r (x a) = _ from congrFun u', i, j, N0] at this
end ProPGrothendieck.SO.V
