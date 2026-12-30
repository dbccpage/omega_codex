import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.LevelProPQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LargestProPQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.ReductionToCurves

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck Subgroup
theorem exists_lift_of_locallyConstant {P : Set ℕ} {O A G : Type} [Group O] [TopologicalSpace O] [CommGroup A] [Finite A] [Group G] [Finite G] (h : IsSurfaceOrFreeProSigma P O)
    (hA : ∀ q, q.Prime → q ∣ Nat.card A → q ∈ P) (hG : ∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) (ρ : A →* G) (m : O →* G) (c : IsLocallyConstant m)
    (k : ∀ y, ∃ u, ρ u = m y) : ∃ t : O →* A, ρ.comp t = m := by
  choose s k using k
  obtain ⟨g, a, b, -, r, h⟩ | ⟨r, a, -, h⟩ := h
  · obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := h A hA (s ∘ a) (s ∘ b) (by simp [rel])
    exact ⟨t, (h G hG (m ∘ a) (m ∘ b) (by rw [← ProSigmaSurfaceGroups.map_surfaceRel, r, map_one])).unique ⟨t1.comp ρ, funext fun i => (congrArg ρ (congrFun t2 i)).trans (k _),
      funext fun i => (congrArg ρ (congrFun t3 i)).trans (k _)⟩ ⟨c, rfl, rfl⟩⟩
  · obtain ⟨t, ⟨t1, t2⟩, -⟩ := h A hA (s ∘ a)
    exact ⟨t, (h G hG (m ∘ a)).unique ⟨t1.comp ρ, funext fun i => (congrArg ρ (congrFun t2 i)).trans (k _)⟩ ⟨c, rfl⟩⟩

theorem surfaceOrFreeGroupProperties_of_schreier (sc : SchreierForClosedSurfaces) (sf : ProSigmaFreeSchreier) : SurfaceOrFreeGroupProperties := by
  classical
  intro p _ P Q _ _ _ _ _ _ hQ h
  have ⟨h2, hp, hP⟩ := hQ
  have sm : ∀ (V : OpenSubgroup Q) (d : Q), d ≠ 1 → ∃ W : OpenNormalSubgroup Q, (W : Set Q) ⊆ V ∩ {d}ᶜ := fun V d n =>
    ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (V.isOpen.inter isOpen_compl_singleton) ⟨one_mem V, n.symm⟩
  refine ⟨?_, fun d f => by_contra fun n => ?_, fun V d c => by_contra fun n => ?_, ?_⟩
  · obtain ⟨g, a, b, h⟩ | ⟨r, a, h⟩ := h
    · exact ⟨Finset.univ.image a ∪ Finset.univ.image b, (eq_top_iff.2 fun y _ => ProSigmaSurfaceGroups.mem_of_isClosed_of_surface_generators_mem h hP _ (isClosed_topologicalClosure _)
        (fun i => le_topologicalClosure _ (subset_closure (by simp))) (fun i => le_topologicalClosure _ (subset_closure (by simp))) y).symm⟩
    · exact ⟨Finset.univ.image a, (eq_top_iff.2 fun y _ => ProSigmaFreeGroups.mem_of_isClosed_of_free_generators_mem h.2 hP _ (isClosed_topologicalClosure _)
        (fun i => le_topologicalClosure _ (subset_closure (by simp))) y).symm⟩
  · obtain ⟨l, hl, k⟩ := Nat.exists_prime_and_dvd (orderOf_eq_one_iff.not.2 n)
    have := Fact.mk hl
    obtain ⟨x, hx⟩ : ∃ x : Q, orderOf x = l := ⟨_, orderOf_pow_orderOf_div f.orderOf_pos.ne' k⟩
    obtain ⟨W, w⟩ := sm ⊤ x (fun e => hl.ne_one (by rw [← hx, e, orderOf_one]))
    let μ := QuotientGroup.mk' W.toSubgroup
    have := quotient_finite_of_isOpen _ W.isOpen
    have x0 : x ^ l = 1 := hx ▸ pow_orderOf_eq_one x
    have x1 : μ x ≠ 1 := fun e => (w ((QuotientGroup.eq_one_iff _).1 e)).2 rfl
    have x2 : μ x ^ l = 1 := by rw [← map_pow, x0, map_one]
    let O := ((zpowers (μ x)).comap μ).comap (.id Q)
    have o : IsOpen (O : Set Q) := isOpen_mono (H₁ := W.toSubgroup) (fun y e => ⟨0, (zpow_zero _).trans ((QuotientGroup.eq_one_iff _).2 e).symm⟩) W.isOpen
    have c : IsSurfaceOrFreeProSigma P O := h.imp (fun ⟨g, a, b, h⟩ => (sc p P ℚ ℚ Q Q (.id Q) 1 ⟨hQ, continuous_id, fun _ _ => id, by ext; simp⟩ g a b _ h o).imp
      fun _ => Exists.imp fun _ => Exists.imp fun _ => And.left) fun ⟨r, a, h⟩ => ⟨_, (sf p P Q hQ O o).2 r a h⟩
    have : Fact (1 < l * l) := ⟨Nat.one_lt_mul_iff.2 ⟨hl.pos, hl.pos, .inl hl.one_lt⟩⟩
    let ρ : Multiplicative (ZMod (l * l)) →* _ := .mk' (fun u => μ x ^ u.toAdd.val) fun u v => by
      rw [toAdd_mul, ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ (by rw [pow_mul, x2, one_pow])]
    obtain ⟨t, e⟩ := exists_lift_of_locallyConstant c (fun q hq hd => hP W q hq (((hq.dvd_mul.1 (Nat.card_zmod (l * l) ▸ hd)).elim id id).trans
      (orderOf_eq_prime x2 x1 ▸ orderOf_dvd_natCard _))) (hP W) ρ (μ.comp O.subtype)
      ((ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ _ W.isOpen).comp_continuous continuous_subtype_val) fun y => (zpowers_le (H := ρ.range)).2 ⟨.ofAdd 1, by simp [ρ, ZMod.val_one]⟩ y.2
    let y : O := ⟨x, mem_zpowers _⟩
    have k : ((l * (t y).toAdd.val : ℕ) : ZMod (l * l)) = 0 := by
      simpa using congrArg (fun z => (t z).toAdd) (Subtype.ext x0 : y ^ l = 1)
    obtain ⟨i, k⟩ := Nat.dvd_of_mul_dvd_mul_left hl.pos ((ZMod.natCast_eq_zero_iff ..).1 k)
    exact x1 ((DFunLike.congr_fun e y).symm.trans (show μ x ^ _ = 1 by rw [k, pow_mul, x2, one_pow]))
  · obtain ⟨W, w⟩ := sm V d n
    obtain ⟨F, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q _ W.isOpen).1
    have k : ∀ u u' : W.toSubgroup, (u' : Q) = d * u * d⁻¹ → q u' = q u := fun u u' e => congrArg q (Subtype.ext (by rw [e, c u (w u.2).1, mul_inv_cancel_right]))
    exact (w (h.elim (fun ⟨g, a, b, h⟩ => (ProSigmaSurfaceGroups.level_proP_quotients_property p P Q F a b ⟨h2, hp, h, hP⟩ _ q W.isOpen W.isNormal' hq).1 d k)
      (fun ⟨r, h⟩ => (ProSigmaFreeGroups.aLV_holds_proSigmaFree p P Q F r ⟨h2, hp, h, hP⟩ _ q W.isOpen W.isNormal' hq).2 d k))).2 rfl
  · obtain ⟨G, _, _, c, x, y, n⟩ := HigherDimensionalSources.exists_noncommutative_pGroup p
    obtain ⟨e, c⟩ := IsPGroup.iff_card.1 c
    have hG : ∀ q, q.Prime → q ∣ Nat.card G → q ∈ P := fun q hq hd => (Nat.prime_dvd_prime_iff_eq hq Fact.out).1 (hq.dvd_of_dvd_pow (c ▸ hd)) ▸ hp
    obtain ⟨r, a, t, hr, t1, t2⟩ : ∃ (r : ℕ) (a : Fin r → Q) (t : Q →* G), 2 ≤ r ∧ IsLocallyConstant t ∧ t ∘ a = fun i : Fin r => if (i : ℕ) = 0 then x else y :=
      h.elim (fun ⟨g, a, b, h⟩ => ⟨g, a, (h.2.2 G hG _ 1 (by simp [rel])).exists.imp fun _ k => ⟨h.1, k.1, k.2.1⟩⟩)
        fun ⟨r, a, h⟩ => ⟨r, a, (h.2 G hG _).exists.imp fun _ k => ⟨h.1, k⟩⟩
    refine ⟨a ⟨0, by omega⟩, a ⟨1, by omega⟩, fun m => n ?_⟩
    simpa [show ∀ i, t (a i) = _ from congrFun t2, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] using ProSigmaSurfaceGroups.primeSetResidualKernel_le_ker_of_card_eq_pow c t (t1.isOpen_fiber 1) m
end ProPGrothendieck.OpenImageReduction
