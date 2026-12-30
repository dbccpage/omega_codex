import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ClosureOfConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open Subgroup (centralizer)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group E] [TopologicalSpace E] [Pf E] {j : Q →* E} {κ : E →* MulAut Q} {r : E →* padicAbsGaloisGroup p} {𝓙 : Set (Set Q)}
omit [Pf Q] [Fact p.Prime] in
theorem exists_pow_prime_pow_mem_openNormal_of_proP (pro : ProP p Q) (O : OpenNormalSubgroup Q) : ∃ m, ∀ x : Q, x ^ p ^ m ∈ O := by
  obtain ⟨m, h⟩ := pro O.toSubgroup O.isOpen inferInstance
  exact ⟨m, fun x => h ▸ O.toSubgroup.pow_index_mem x⟩
omit [Pf Q] in
theorem kills_level_kernel_of_kills_marks (pro : ProP p Q) {J : Set Q} (l : TowerLevels₃.ProPLevel p J) {ψ : Q → ℂ_[p]} (h : IsZeroExtendedHom ⊤ ψ) (k : ∀ y ∈ J, ψ y = 0) (u : l.O.toSubgroup) (o : l.q u = 1) : ψ u = 0 := by
  by_contra c
  have m : ∀ x y, ψ (x * y) = ψ x + ψ y := fun x y => h.2.2 x trivial y trivial
  have h1 : ψ 1 = 0 := by simpa using m 1 1
  have hi : ∀ x, ψ x⁻¹ = -ψ x := fun x => eq_neg_of_add_eq_zero_left (by rw [← m, inv_mul_cancel, h1])
  let U : Subgroup Q :=
    { carrier := {v | ‖ψ v‖ < ‖ψ u‖}
      one_mem' := show ‖ψ 1‖ < _ by rw [h1, norm_zero]; exact norm_pos_iff.2 c
      mul_mem' := fun {a b} ha hb => show ‖ψ (a * b)‖ < _ by rw [m]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      inv_mem' := fun {a} ha => show ‖ψ a⁻¹‖ < _ by rw [hi, norm_neg]; exact ha }
  have n : U.Normal := ⟨fun a ha g => show ‖ψ (g * a * g⁻¹)‖ < _ by rw [m, m, hi, add_comm (ψ g), add_neg_cancel_right]; exact ha⟩
  have op : IsOpen (U : Set Q) := isOpen_lt h.1.norm continuous_const
  obtain ⟨e, he⟩ := pro U op n
  have hu : u ∈ primeSetResidualKernel {p} (Subtype.val ⁻¹' J) := l.ker ▸ o
  have := Subgroup.mem_sInf.1 hu (U.subgroupOf l.O.toSubgroup) ⟨inferInstance, op.preimage continuous_subtype_val, fun q a b =>
    (Nat.prime_dvd_prime_iff_eq a Fact.out).1 (a.dvd_of_dvd_pow (he ▸ b.trans (Subgroup.relIndex_dvd_index_of_normal U _))), fun y a => show ‖ψ y‖ < _ by rw [k _ a, norm_zero]; exact norm_pos_iff.2 c⟩
  exact lt_irrefl ‖ψ u‖ this
omit [Pf E] in
theorem mem_sUnion_of_mem_procyclic (fn : Fn κ r 𝓙) : ∀ y ∈ ⋃₀ 𝓙, ∀ w ∈ Cyc y, w ∈ ⋃₀ 𝓙 := by
  obtain ⟨-, U, k, -, Ω, _, _, _, M, C, θ, h, mc, -⟩ := fn
  rintro y ⟨H, m, hy⟩ w hw
  rw [mc.2.2.2.2.2] at m
  obtain ⟨V, hV, rfl⟩ := m
  obtain ⟨s, hs, rfl⟩ := hy
  have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
  have : CharZero (algebraicClosure k Ω) := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact MarkedSurfaceGroups.mem_sUnion_of_mem_cyc_conj_stabilizer mc hV (((geometricGroup_comparison p k Ω M C mc.1).2.2.2.1 V hV s).2 hs) 1 (by simpa using hw)
theorem special_group_centralizes_order_p_element (ax : IsFiniteIndexLocalAction j κ r) (cy : ∀ y ∈ ⋃₀ 𝓙, ∀ w ∈ Cyc y, w ∈ ⋃₀ 𝓙) {d : Q} (h0 : d ≠ 1) {S} (sp : SetFamilySubgroupCondition j κ r 𝓙 S) : ∃ c : Q, c ≠ 1 ∧ ∀ (O : OpenNormalSubgroup Q) (E' : Type) [Group E'] (π : E →* E') (r' : E' →* padicAbsGaloisGroup p),
    c ∉ O → (∀ e, r' (π e) = r e) → (∀ x, π (j x) = 1 → x ∈ O) → (∀ x ∈ O, x ∈ ⋃₀ 𝓙 → π (j x) = 1) → ∃ t, (r' t = 1 ∧ orderOf t = p) ∧ ∀ᶠ e in 𝓝 1, e ∈ S → π e ∈ centralizer {t} := by
  obtain ⟨-, pro, cj, inj, -, -, rj, hk, -, -⟩ := ax
  obtain ⟨t, ⟨⟨t1, t2⟩, t3⟩, hs⟩ | ⟨y, m, y1, hs⟩ := sp
  · refine ⟨κ t d * d⁻¹, fun o => h0 (t3 d (mul_inv_eq_one.1 o)), fun O E' _ π r' c a b _ => ⟨π t, ⟨(a t).trans t1, orderOf_eq_prime ?_ fun o => c (b _ ?_)⟩, .of_forall fun e he => ?_⟩⟩
    · rw [← map_pow, ← t2, pow_orderOf_eq_one, map_one]
    · simp [hk, o]
    · rw [Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 (hs he)]
  · refine ⟨y, y1, fun O E' _ π r' c a b f => ?_⟩
    classical
    have ex : ∃ n, y ^ p ^ n ∈ O := (exists_pow_prime_pow_mem_openNormal_of_proP pro O).imp fun _ h => h y
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun o => c (by simpa [o] using Nat.find_spec ex)
    have w0 : y ^ p ^ n ∉ O := Nat.find_min ex (by omega)
    have w1 : (y ^ p ^ n) ^ p ∈ O := by simpa [hn, pow_succ, pow_mul] using Nat.find_spec ex
    have w2 : y ^ p ^ n ∈ Cyc y := Subgroup.le_topologicalClosure _ (pow_mem (Subgroup.mem_zpowers y) _)
    generalize y ^ p ^ n = w at w0 w1 w2
    have ck : Continuous fun e => κ e w := (cj.isClosedEmbedding inj).isEmbedding.continuous_iff.2 (by
      have : (j ∘ fun e => κ e w) = fun e => e * j w * e⁻¹ := funext fun e => hk e w
      rw [this]; fun_prop)
    refine ⟨π (j w), ⟨(a _).trans (DFunLike.congr_fun rj w), orderOf_eq_prime ?_ fun o => w0 (b _ o)⟩, ?_⟩
    · rw [← map_pow, ← map_pow]
      exact f _ w1 (cy y m _ (pow_mem w2 _))
    · filter_upwards [(O.isOpen.preimage (ck.mul (continuous_const (y := w⁻¹)))).mem_nhds (x := 1) (by simp)] with e h1 he
      obtain ⟨v, v1, v2⟩ := (Subgroup.mem_normalizer_iff.1 (hs he) (j w)).1 ⟨w, w2, rfl⟩
      obtain rfl := inj (v2.trans (hk e w).symm)
      have := f (κ e w * w⁻¹) h1 (cy y m _ (mul_mem v1 (inv_mem w2)))
      rw [map_mul, hk, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
      exact Subgroup.mem_centralizer_singleton_iff.2 this
theorem exists_action_on_level (ax : IsFiniteIndexLocalAction j κ r) {J : Set Q} (l : TowerLevels₃.ProPLevel p J) (T : BranchedGaloisCover (PadicAlgCl p) l.Y.Q) (Φ : E →* RingAut T.KK) (kp : TowerLevels₃.IsStableUnderAction κ l.O) (sl : TowerLevels₃.IsSmoothSemilinearAction₂ r Φ) (ac : l.ActsOnLevelTower T (Φ.comp j)) :
    ∃ (E' : Type) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (j' : l.Y.Q →* E') (κ' : _) (r' : E' →* padicAbsGaloisGroup p) (π : E →* E') (Φ' : E' →* RingAut T.KK), IsFiniteIndexLocalAction j' κ' r' ∧ TowerLevels₃.IsSmoothSemilinearAction₂ r' Φ' ∧ Φ'.comp j' = T.af ∧ Injective Φ' ∧
      Continuous π ∧ (∀ R : E' → Prop, (∀ᶠ e in 𝓝 1, R (π e)) → ∀ᶠ e in 𝓝 1, R e) ∧ (∀ e, r' (π e) = r e) ∧ ∀ u : l.O.toSubgroup, j' (l.q u) = π (j u) := by
  obtain ⟨p2, pro, cj, inj, cr, operatorDatum, rj, hk, n1, pw⟩ := ax
  have cl : IsClosed (Φ.ker : Set E) := by
    have : (Φ.ker : Set E) = ⋂ z, ((MulAction.stabilizer (RingAut T.KK) z).comap Φ : Set E) := Set.ext fun e => by
      rw [Set.mem_iInter]
      exact ⟨fun o z => DFunLike.congr_fun (show Φ e = 1 from o) z, fun o => show Φ e = 1 from RingEquiv.ext o⟩
    rw [this]
    exact isClosed_iInter fun z => Subgroup.isClosed_of_isOpen _ (sl.2 z)
  have pf : Pf (E ⧸ Φ.ker) := SO.V.profinite_quo _ cl
  have kr : Φ.ker ≤ r.ker := fun e o => AlgEquiv.ext fun c => (algebraMap _ T.KK).injective ((sl.1 e c).symm.trans (DFunLike.congr_fun (show Φ e = 1 from o) _))
  let π := QuotientGroup.mk' Φ.ker
  have qm : IsQuotientMap π := QuotientGroup.isQuotientMap_mk _
  let r' : E ⧸ Φ.ker →* padicAbsGaloisGroup p := QuotientGroup.lift _ r kr
  let Φ' := QuotientGroup.kerLift Φ
  obtain ⟨j', hj⟩ : ∃ j' : l.Y.Q →* E ⧸ Φ.ker, ∀ u : l.O.toSubgroup, j' (l.q u) = π (j u) :=
    ⟨l.q.liftOfRightInverse _ (rightInverse_surjInv l.sur) ⟨π.comp (j.comp l.O.toSubgroup.subtype), fun u o => (QuotientGroup.eq_one_iff _).2 ((ac.2.2 u).trans (by rw [show l.q u = 1 from o, map_one]))⟩,
      fun u => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u⟩
  have fj : Φ'.comp j' = T.af := MonoidHom.ext fun y => by
    obtain ⟨u, rfl⟩ := l.sur y
    rw [MonoidHom.comp_apply, hj]
    exact ac.2.2 u
  have ij : Injective j' := fun a b o => T.inj (by rw [← fj, MonoidHom.comp_apply, MonoidHom.comp_apply, o])
  have nm : j'.range.Normal := ⟨by
    rintro _ ⟨y, rfl⟩ e
    obtain ⟨u, rfl⟩ := l.sur y
    obtain ⟨e, rfl⟩ := qm.surjective e
    exact ⟨l.q ⟨κ e u, kp e u u.2⟩, by rw [hj, hj, hk, map_mul, map_mul, map_inv]⟩⟩
  have ev : ∀ R : E ⧸ Φ.ker → Prop, (∀ᶠ e in 𝓝 1, R (π e)) → ∀ᶠ e in 𝓝 1, R e := fun R o =>
    mem_of_superset (QuotientGroup.isOpenMap_coe.image_mem_nhds o) (by rintro _ ⟨e, a, rfl⟩; exact a)
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 (l.O.toSubgroup.isClosed_of_isOpen l.O.isOpen).isCompact
  refine ⟨E ⧸ Φ.ker, inferInstance, inferInstance, pf, j', (MulAut.congr (MonoidHom.ofInjective ij).symm).toMonoidHom.comp (MulAut.conjNormal (H := j'.range)), r', π, Φ',
    ⟨p2, SurfaceActionWeightCriterion.proP_su_group _, ?_, ij, qm.continuous_iff.2 cr, ?_, ?_, fun e q => MonoidHom.apply_ofInjective_symm ij _, ev _ ?_, fun e => ?_⟩,
    ⟨fun e => ?_, fun z => qm.isOpen_preimage.1 (sl.2 z)⟩, fj, QuotientGroup.kerLift_injective Φ, qm.continuous, ev, fun _ => rfl, hj⟩
  · refine (l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 ?_
    rw [show j' ∘ l.q = fun u => π (j u.1) from funext hj]
    exact qm.continuous.comp (cj.comp continuous_subtype_val)
  · have : r'.range = r.range := le_antisymm (by rintro _ ⟨e, rfl⟩; obtain ⟨e, rfl⟩ := qm.surjective e; exact ⟨e, rfl⟩) (by rintro _ ⟨e, rfl⟩; exact ⟨π e, rfl⟩)
    rwa [this]
  · refine MonoidHom.ext fun y => ?_
    obtain ⟨u, rfl⟩ := l.sur y
    rw [MonoidHom.comp_apply, hj]
    exact DFunLike.congr_fun rj u.1
  · obtain ⟨W, w1, w2⟩ := (cj.isClosedEmbedding inj).isInducing.isOpen_iff.1 l.O.isOpen
    have o1 : (1 : E) ∈ W := by
      have : (1 : Q) ∈ j ⁻¹' W := w2 ▸ one_mem l.O.toSubgroup
      simpa using this
    filter_upwards [n1, w1.mem_nhds o1] with e a b c
    obtain ⟨x, rfl⟩ := a c
    exact ⟨l.q ⟨x, w2.le b⟩, hj _⟩
  · obtain ⟨e, rfl⟩ := qm.surjective e
    intro c
    obtain ⟨k, x, hx⟩ := pw e c
    obtain ⟨m, hm⟩ := exists_pow_prime_pow_mem_openNormal_of_proP pro l.O
    exact ⟨k + m, l.q ⟨_, hm x⟩, by rw [hj, map_pow, hx, ← pow_mul, ← pow_add, map_pow]⟩
  · obtain ⟨e, rfl⟩ := qm.surjective e
    exact sl.1 e
end
theorem valuedTower_of (tt : TT) (km : WeightZeroKillsMarks) (ou : TowerQuotientOffBranchPoints) (o2 : O2) : SingleCurveClaim := by
  intro p _ Q E _ _ _ _ _ _ j κ r ax 𝓙 ψ S S' fn wm sp sp'
  have m : ∀ x y, ψ (x * y) = ψ x + ψ y := fun x y => wm.1.2.2 x trivial y trivial
  by_cases h0 : ∃ d : Q, d ≠ 1
  swap
  · refine ⟨0, .of_forall fun z _ _ => ?_⟩
    have h1 : ψ 1 = 0 := by simpa using m 1 1
    have h2 : r z.1 • (0 : ℂ_[p]) = 0 := (smul_eq_zero_iff_eq _).2 rfl
    rw [not_not.1 (not_exists.1 h0 z.2), h1, h2, sub_zero]
  obtain ⟨d, h0⟩ := h0
  obtain ⟨c, c1, hc⟩ := special_group_centralizes_order_p_element ax (mem_sUnion_of_mem_procyclic fn) h0 sp
  obtain ⟨c', c1', hc'⟩ := special_group_centralizes_order_p_element ax (mem_sUnion_of_mem_procyclic fn) h0 sp'
  obtain ⟨l, T, Φ, hN, kp, fa, sl, ac⟩ := tt p Q E j κ r ax 𝓙 fn _ (inter_mem (compl_singleton_mem_nhds c1.symm) (compl_singleton_mem_nhds c1'.symm))
  obtain ⟨E', _, _, _, j', κ', r', π, Φ', ax', sl', fj, iΦ, cπ, ev, hr, hj⟩ := exists_action_on_level ax l T Φ kp sl ac
  have ij := ax'.2.2.2.1
  have f1 : ∀ x, π (j x) = 1 → x ∈ l.O := fun x o => by
    obtain ⟨u, rfl, -⟩ := fa x fun u v e => ij (by rw [id, hj, hj, e]; simp [o])
    exact u.2
  have f2 : ∀ x ∈ l.O, x ∈ ⋃₀ 𝓙 → π (j x) = 1 := fun x a b => by
    have : (⟨x, a⟩ : l.O.toSubgroup) ∈ l.q.ker := l.ker ▸ Subgroup.mem_sInf.2 fun U u => u.2.2.2 b
    rw [← hj ⟨x, a⟩, show l.q ⟨x, a⟩ = 1 from this, map_one]
  obtain ⟨t, t1, t2⟩ := hc l.O E' π r' (fun o => (hN o).1 rfl) hr f1 f2
  obtain ⟨t', t1', t2'⟩ := hc' l.O E' π r' (fun o => (hN o).2 rfl) hr f1 f2
  obtain ⟨g, n, P, E₀, _, _, _, _, _, _, S₀, j₀, κ₀, r₀, f, a₀, ob, wg⟩ := ou p l.Y E' j' κ' r' ax' T Φ' ac.1 sl' fj fun e _ o => iΦ (o.trans (map_one _).symm)
  have gl := o2 p P E₀ j₀ κ₀ r₀ a₀ g n S₀ l.Y E' j' κ' r' f ax' ob wg
  obtain ⟨ψ', hψ⟩ : ∃ ψ' : l.Y.Q → ℂ_[p], ∀ u : l.O.toSubgroup, ψ' (l.q u) = ψ u := ⟨fun y => ψ (surjInv l.sur y).1, fun u => by
    have := kills_level_kernel_of_kills_marks ax.2.1 l wm.1 (km p Q E j κ r ax 𝓙 ψ fn wm) (surjInv l.sur (l.q u) * u⁻¹) (by rw [map_mul, surjInv_eq l.sur, map_inv, mul_inv_cancel])
    have e := m (surjInv l.sur (l.q u) * u⁻¹ : l.O.toSubgroup) u
    rw [this, zero_add] at e
    simpa using e⟩
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 (l.O.toSubgroup.isClosed_of_isOpen l.O.isOpen).isCompact
  have wm' : SubgroupFunctionCondition κ' r' ⊤ 0 ψ' := by
    refine ⟨⟨(l.con.isClosedMap.isQuotientMap l.con l.sur).continuous_iff.2 ?_, fun x o => absurd trivial o, fun x _ y _ => ?_⟩, ev _ (wm.2.mono fun e a y => ?_)⟩
    · rw [show ψ' ∘ l.q = fun u => ψ u.1 from funext hψ]
      exact wm.1.1.comp continuous_subtype_val
    · obtain ⟨x, rfl⟩ := l.sur x
      obtain ⟨y, rfl⟩ := l.sur y
      rw [← map_mul, hψ, hψ, hψ]
      exact m _ _
    · obtain ⟨u, rfl⟩ := l.sur y
      have : κ' (π e) (l.q u) = l.q ⟨κ e u, kp e u u.2⟩ := ij (by rw [ax'.2.2.2.2.2.2.2.1, hj, hj, ax.2.2.2.2.2.2.2.1, map_mul, map_mul, map_inv])
      rw [this, hψ, hψ, hr]
      exact a u
  obtain ⟨b, hb⟩ := gl ψ' t t' wm' t1 t1'
  have k1 : Tendsto (fun z : E × l.O.toSubgroup => (π z.1, l.q z.2)) (𝓝 1) (𝓝 1) := (cπ.prodMap l.con).tendsto' 1 1 (Prod.ext (map_one π) (map_one l.q))
  have k2 : Tendsto (fun z : E × l.O.toSubgroup => z.1) (𝓝 1) (𝓝 1) := continuous_fst.tendsto' 1 1 rfl
  have k3 : Tendsto (fun z : E × l.O.toSubgroup => j z.2 * z.1) (𝓝 1) (𝓝 1) := ((ax.2.2.1.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_fst).tendsto' 1 1 (by simp)
  have k : ∀ᶠ z : E × l.O.toSubgroup in 𝓝 1, z.1 ∈ S → j z.2 * z.1 ∈ S' → ψ z.2 = r z.1 • b - b := by
    filter_upwards [k1.eventually hb, k2.eventually t2, k3.eventually t2'] with z a1 a2 a3 s s'
    rw [← hψ, ← hr]
    exact a1 (a2 s) (by rw [hj, ← map_mul]; exact a3 s')
  exact ⟨b, mem_of_superset ((IsOpenMap.id.prodMap (IsOpen.isOpenMap_subtype_val (s := (l.O.toSubgroup : Set Q)) l.O.isOpen)).image_mem_nhds k) (by rintro _ ⟨z, a, rfl⟩; exact a)⟩
end ProPGrothendieck.MotivicMarkedExtensions.W
