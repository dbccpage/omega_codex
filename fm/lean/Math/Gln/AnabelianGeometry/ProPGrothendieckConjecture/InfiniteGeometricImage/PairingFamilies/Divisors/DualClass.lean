import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U O F : Subgroup Y.Q}
theorem g2_w {G A : Type} [Group G] [AddCommGroup A] (F V : Subgroup G) (l : G → A) (a : ∀ u ∈ V, ∀ v ∈ V, l (u * v) = l u + l v) (z : ∀ g, (∀ f ∈ F, f * g ∉ V) → ∀ f ∈ F, l (g⁻¹ * f * g) = 0) :
    ∃ w : G → A, (∀ g, ∀ v ∈ V, w (g * v) = w g + l v) ∧ ∀ g, (∀ f ∈ F, f * g ∉ V) → ∀ f ∈ F, w (f * g) = w g := by
  classical
  have k : ∀ H : Subgroup G, ∃ (σ : G → G) (s : G → G), ∀ g, (∃ f ∈ H, g = f * σ g * s g) ∧ s g ∈ V ∧ ∀ f ∈ H, ∀ v ∈ V, σ (f * g * v) = σ g := fun H => by
    choose f s a b c using fun g => (CompatibilityTheory.DoubleCoset.eq H V _ g).1 (CompatibilityTheory.DoubleCoset.out_eq' H V (DoubleCoset.mk H V g))
    exact ⟨_, a, fun g => ⟨⟨_, s g, c g⟩, b g, fun f u v w => congrArg Quotient.out ((CompatibilityTheory.DoubleCoset.eq H V _ _).2 ⟨f, u, v, w, rfl⟩).symm⟩⟩
  obtain ⟨σ, s, h⟩ := k F
  obtain ⟨σ', s', h'⟩ := k ⊥
  have e : ∀ g, (∀ f ∈ F, f * g ∉ V) → ∀ f ∈ F, ∀ v ∈ V, l (s (f * g * v)) = l (s g) + l v := fun g n f u v w => by
    obtain ⟨⟨f₁, u₁, e₁⟩, m₁, t⟩ := h g
    obtain ⟨⟨f₂, u₂, e₂⟩, m₂, -⟩ := h (f * g * v)
    rw [t f u v w] at e₂
    have : s (f * g * v) * (s g * v)⁻¹ = (σ g)⁻¹ * (f₂⁻¹ * f * f₁) * σ g := by rw [eq_inv_mul_of_mul_eq e₂.symm]; nth_rw 2 [e₁]; group
    rw [← a _ m₁ _ w, ← inv_mul_cancel_right (s _) (s g * v), a _ (mul_mem m₂ (inv_mem (mul_mem m₁ w))) _ (mul_mem m₁ w), this, z _ (fun f u o => n _ (mul_mem u (inv_mem u₁)) (by
      rw [e₁]; simpa [mul_assoc] using mul_mem o m₁)) _ (mul_mem (mul_mem (inv_mem u₂) u) u₁), zero_add]
  refine ⟨fun g => if ∀ f ∈ F, f * g ∉ V then l (s g) else l (s' g), fun g v w => ?_, fun g n f u => ?_⟩
  · simp only [← mul_assoc, mul_mem_cancel_right w]
    split_ifs with n
    · simpa using e g n 1 F.one_mem v w
    obtain ⟨⟨_, rfl, e₁⟩, m₁, t⟩ := h' g
    obtain ⟨⟨_, rfl, e₂⟩, -⟩ := h' (1 * g * v)
    rw [t 1 rfl v w, one_mul] at e₂
    rw [← a _ m₁ _ w, mul_left_cancel (e₂.symm.trans ((congrArg (· * v) e₁).trans (mul_assoc _ _ _)))]
  · simp only [if_pos n, if_pos fun f' u' => mul_assoc f' f g ▸ n _ (mul_mem u' u)]
    simpa [show l 1 = 0 by simpa using a 1 V.one_mem 1 V.one_mem] using e g n f u 1 V.one_mem
theorem g2_fin (o : IsOpen (O : Set Y.Q)) (A : Type) [Group A] [Finite A] [TopologicalSpace A] [DiscreteTopology A] : ∀ᶠ g in 𝓝 (1 : O), ∀ t : O →* A, Continuous t → t g = 1 := by
  obtain ⟨g, x, -, s, -⟩ := exists_surface_generators_dual_basis Y o
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have : Finite {t : O →* A // Continuous t} := .of_injective (fun t => t.1 ∘ x) fun a b e => Subtype.ext (SurfaceGroupOuterActions.A.monoidHom_ext_surface_generators (proP_of_isOpen_subgroup₅ (proP_surfaceGroup Y) o) s _ _ a.2 b.2 (by rintro (i | i) <;> exact congrFun e _))
  exact (eventually_all.2 fun t : {t : O →* A // Continuous t} => ((isOpen_discrete {1}).preimage t.2).mem_nhds t.1.map_one).mono fun g a t c => a ⟨t, c⟩
open scoped Classical in
theorem g2_df (h : IsIntersectionPairingFamily I) (o : IsOpen (U : Set Y.Q)) (y : U) (z : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ g, (∀ f ∈ F, f * g ∉ V) → ∀ f ∈ F, I V y (g⁻¹ * f * g) = 0)
    (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R] [IsLinearTopology R R] (ι : ℤ_[p] →+* R) (cι : Continuous ι) :
    ∃ D : U → (U → R) →ₗ[R] R, (∀ W ≤ U, IsOpen (W : Set Y.Q) → y.1 ∈ W → ∀ g : U, g.1 ∈ W → D g (fun s => if s.1 ∈ W then 1 else 0) = ι (I W y g)) ∧
      (∀ g r, (∀ J : Ideal R, IsClosed (J : Set R) → (∀ s, r s ∈ J) → D g r ∈ J) ∧ ∀ d : R →+ R, Continuous d → (∀ a b, d (ι a * b) = ι a * d b) → d (D g r) = D g (d ∘ r)) ∧
      (∀ r : U → U → R, Continuous r.uncurry → (∀ g s, r g (s * y) = r g s) → Continuous fun g => D g (r g)) ∧ ∀ r, Continuous r → (∀ s, r (s * y) = r s) →
      ∀ g, (∀ g', D (g * g') r = D g r + D g' (r ∘ (g * ·))) ∧ (g.1 ∈ F → (∀ f : U, f.1 ∈ F → r f = 0) → D g r = 0) := by
  obtain ⟨L, l0, l1, l2⟩ := v1_sq o
  have an : Antitone L := antitone_nat_of_succ_le fun n => (l1 n).2
  have nm := fun n => normal_of_Cr (l1 n).1
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  let V := fun n => .zpowers y.1 ⊔ L n
  have oV : ∀ n, IsOpen (V n : Set Y.Q) := fun n => Subgroup.isOpen_mono le_sup_right (l1 n).1.1
  have yV : ∀ n, y.1 ∈ V n := fun n => Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have lV : ∀ n, V n ≤ U := fun n => sup_le (Subgroup.zpowers_le.2 y.2) ((an n.zero_le).trans l0)
  choose w w1 w2 using fun n => g2_w F (V n) _ (u_ho h (oV n) (yV n)).2.2 (z _ (oV n))
  have cw : ∀ n, Continuous (w n) := fun n => continuous_iff_continuousAt.2 fun g => ((continuous_const.add ((u_ho h (oV n) (yV n)).1.comp (continuous_const_mul g⁻¹))).continuousAt.congr
    (mem_of_superset (((oV n).preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp)) fun s m => (w1 n g _ m).symm.trans (by simp)))
  have ft := fun n => @Fintype.ofFinite _ (((V n).subgroupOf U).quotient_finite_of_isOpen ((oV n).preimage continuous_subtype_val))
  let E := fun n (g : U) (r : U → R) => ∑ q : U ⧸ (V n).subgroupOf U, ι (w n (g * q.out) - w n q.out) * r (g * q.out)
  choose D hD using fun g r => show ∃ d, Tendsto (E · g r) (hyperfilter ℕ) (𝓝 d) from ⟨_, ((hyperfilter ℕ).map _).le_nhds_lim⟩
  have bs := IsLinearTopology.hasBasis_open_ideal (R := R)
  have lm : ∀ (J : Ideal R) {a : ℕ → R} {d}, IsOpen (J : Set R) → Tendsto a (hyperfilter ℕ) (𝓝 d) → (∀ᶠ n in atTop, a n ∈ J) → d ∈ J := fun J _ _ u v s =>
    (J.toAddSubgroup.isClosed_of_isOpen u).mem_of_tendsto v (Nat.hyperfilter_le_atTop s)
  have z0 : ∀ d : R, (∀ J : Ideal R, IsOpen (J : Set R) → d ∈ J) → d = 0 := fun d u => by_contra fun n => let ⟨J, a, b⟩ := bs.mem_iff.1 (isOpen_compl_singleton.mem_nhds (Ne.symm n)); b (u J a) rfl
  have os : ∀ (J : Ideal R) (r : U → R), IsOpen (J : Set R) → Continuous r → (∀ s, r (s * y) = r s) → ∀ᶠ n in atTop, ∀ s v : U, v.1 ∈ V n → r (s * v) - r s ∈ J := fun J r u c i => by
    obtain ⟨W, a, b, d⟩ := mem_nhds_iff.1 (o.isOpenMap_subtype_val.image_mem_nhds (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : U)) (P := fun v s => r (s * v) - r s ∈ J) fun s _ =>
      (u.preimage ((c.comp (continuous_snd.mul continuous_fst)).sub (c.comp continuous_snd))).mem_nhds (by simp)))
    obtain ⟨N, e⟩ := l2 W b d
    refine (eventually_ge_atTop N).mono fun n le s v m => ?_
    obtain ⟨_, ⟨k, rfl⟩, q, m, t⟩ := (Subgroup.mul_normal _ _).le m
    obtain ⟨q, m', rfl⟩ := a (e (an le m))
    rw [show v = y ^ k * q from Subtype.ext t.symm, ← mul_assoc, ← show r (s * y ^ k) = r s from zpow_induction_right (P := fun t => r (s * t) = r s) (by simp) (fun t a => by rw [← mul_assoc, i, a]) (fun t a => by rw [← i, mul_assoc, inv_mul_cancel_right, a]) k]
    exact m' _ trivial
  have cy : ∀ (J : Ideal R) n (r : U → R), (∀ s v : U, v.1 ∈ V n → r (s * v) - r s ∈ J) → ∀ g g', E n (g * g') r - (E n g r + E n g' (r ∘ (g * ·))) ∈ J := fun J n r i g g' => by
    simp only [E]
    rw [← Equiv.sum_comp (MulAction.toPerm g') fun q : U ⧸ (V n).subgroupOf U => ι (w n (g * q.out) - w n q.out) * r (g * q.out), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine sum_mem fun q _ => ?_
    obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul ((V n).subgroupOf U) (g' * q.out)
    rw [show MulAction.toPerm g' q = ↑(g' * q.out) from (MulAction.Quotient.mk_smul_out _ g' q).symm, e]
    convert J.mul_mem_left (ι (w n (g' * q.out) - w n (g * g' * q.out))) (i (g * g' * q.out) v v.2) using 1
    simp only [Subgroup.coe_mul, ← mul_assoc, w1 n _ v.1.1 v.2, Function.comp_apply, map_sub, map_add]
    ring
  have co : ∀ r, Continuous r → (∀ s, r (s * y) = r s) → ∀ g g', D (g * g') r = D g r + D g' (r ∘ (g * ·)) := fun r c i g g' => sub_eq_zero.1 (z0 _ fun J u =>
    lm J u ((hD _ _).sub ((hD _ _).add (hD _ _))) ((os J r u c i).mono fun n a => cy J n r a g g'))
  have sb : ∀ (J : Ideal R) n g (r r' : U → R), (∀ s, r s - r' s ∈ J) → E n g r - E n g r' ∈ J := fun J n g r r' a => by
    rw [← Finset.sum_sub_distrib]; exact sum_mem fun q _ => mul_sub (ι _) _ _ ▸ J.mul_mem_left _ (a _)
  refine ⟨fun g => ⟨⟨D g, fun r s => tendsto_nhds_unique (hD _ _) (by simpa [E, mul_add, Finset.sum_add_distrib] using (hD g r).add (hD g s))⟩, fun a r => tendsto_nhds_unique (hD _ _) (by
    simpa [E, Finset.mul_sum, mul_left_comm] using (hD g r).const_mul a)⟩, fun W lW oW yW g gW => (l2 W oW W.one_mem).elim fun N hN => tendsto_nhds_unique (hD _ _) (tendsto_const_nhds.congr' (Nat.hyperfilter_le_atTop ((eventually_ge_atTop N).mono fun n nN => ?_))),
    fun g r => ⟨fun J c m => c.mem_of_tendsto (hD _ _) (.of_forall fun n => sum_mem fun q _ => J.mul_mem_left _ (m _)), fun d c m => tendsto_nhds_unique ((c.tendsto _).comp (hD g r)) ((hD g (d ∘ r)).congr fun n => by simp only [E, Function.comp_apply, map_sum, m])⟩,
    fun r c i => continuous_iff_continuousAt.2 fun g₀ => ?_,
    fun r c i g => ⟨co r c i g, fun m k => z0 _ fun J u => lm J u (hD _ _) ((os J r u c i).mono fun n a => sum_mem fun q _ => ?_)⟩⟩
  · obtain ⟨i0, i1⟩ := index_ne_zero_and_pow_index_mem (l1 n).1
    have vW : V n ≤ W := sup_le (Subgroup.zpowers_le.2 yW) ((an nN).trans hN)
    let t := fun g : U => ∑ q : U ⧸ (V n).subgroupOf U, if q.out.1 ∈ W then w n (g * q.out) - w n q.out else 0
    have ad : ∀ k : ℕ, t (g ^ k) = k * t g := fun k => by
      induction k with
      | zero => simp [t]
      | succ k s =>
        rw [Nat.cast_succ, add_one_mul, ← s]
        simp only [t]
        rw [← Equiv.sum_comp (MulAction.toPerm g) fun q : U ⧸ (V n).subgroupOf U => if q.out.1 ∈ W then w n (↑(g ^ k) * q.out) - w n q.out else 0, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul ((V n).subgroupOf U) (g * q.out)
        rw [show MulAction.toPerm g q = ↑(g * q.out) from (MulAction.Quotient.mk_smul_out _ g q).symm, e]
        simp only [pow_succ, Subgroup.coe_mul, ← mul_assoc, w1 n _ v.1.1 v.2, mul_mem_cancel_right (show v.1.1 ∈ W from vW v.2), mul_mem_cancel_left gW]
        split_ifs <;> ring
    have m := fun q => Subgroup.mem_sup_right (S := .zpowers y.1) ((nm n).conj_mem' _ (i1 g) q)
    have := (V n).quotient_finite_of_isOpen (oV n)
    have := (V n).finiteIndex_of_finite_quotient
    have := Fintype.ofFinite (W ⧸ (V n).subgroupOf W)
    have := ((h W oW).2.2.2.1 _ vW (oV n) _ (yV n)).2.2 _ fun q _ => m q
    rw [AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype, u_n (u_ho h oW yW) gW, nsmul_eq_mul] at this
    have k := fun q : W ⧸ (V n).subgroupOf W => QuotientGroup.mk_out_eq_mul ((V n).subgroupOf U) (Subgroup.inclusion lW q.out)
    show ι _ = _
    rw [mul_left_cancel₀ (Nat.cast_ne_zero.2 i0) (this.trans (.trans ((Finset.sum_bij (fun q _ => ↑(Subgroup.inclusion lW q.out)) (fun q _ => let ⟨v, e⟩ := k q; Finset.mem_filter.2 ⟨Finset.mem_univ _, e ▸ mul_mem q.out.2 (vW v.2)⟩)
      (fun q _ r _ e => q.out_eq'.symm.trans (.trans (QuotientGroup.eq.2 (by exact (QuotientGroup.eq (s := (V n).subgroupOf U)).1 e)) r.out_eq')) (fun q a => ⟨↑(⟨_, (Finset.mem_filter.1 a).2⟩ : W), Finset.mem_univ _,
        .trans (QuotientGroup.eq.2 (by exact (QuotientGroup.eq (s := (V n).subgroupOf W)).1 (Quotient.out_eq' _))) q.out_eq'⟩) fun q _ => ?_).trans (Finset.sum_filter _ _)) (ad _)))]
    · simp [E, t, apply_ite ι, mul_mem_cancel_left gW]
    obtain ⟨v, e⟩ := k q
    rw [e, Subgroup.coe_mul, ← mul_assoc, w1 n _ v.1.1 v.2, w1 n _ v.1.1 v.2, add_sub_add_right_eq_sub]
    exact eq_sub_of_add_eq' ((w1 n _ _ (m _)).symm.trans (by simp [mul_assoc]))
  · refine tendsto_sub_nhds_zero_iff.1 (bs.tendsto_right_iff.2 fun J u => ?_)
    have c0 := c.uncurry_left g₀
    have c1 := c0.comp (continuous_const_mul g₀)
    have e1 := os J _ u c1 fun s => (congrArg _ (mul_assoc _ _ _).symm).trans (i _ _)
    obtain ⟨N, e2⟩ := e1.exists
    have := J.toAddSubgroup.quotient_finite_of_isOpen u
    have := QuotientAddGroup.discreteTopology (N := J.toAddSubgroup) u
    have le := le_sup_right.trans (lV N)
    filter_upwards [(show Tendsto (fun g : U => (g₀⁻¹ * g).1) (𝓝 g₀) (𝓝 (1 : L N).1) from Continuous.tendsto' (by fun_prop) _ _ (by simp)) ((l1 N).1.1.isOpenMap_subtype_val.image_mem_nhds (g2_fin (l1 N).1.1 (Multiplicative (R ⧸ J.toAddSubgroup)))),
      isCompact_univ.eventually_forall_of_forall_eventually (x₀ := g₀) (P := fun g s => r g s - r g₀ s ∈ J) fun s _ => (u.preimage (c.sub (c0.comp continuous_snd))).mem_nhds (by simp)] with g ⟨q, a, b⟩ d
    obtain rfl : g = g₀ * Subgroup.inclusion le q := inv_mul_eq_iff_eq_mul.1 (Subtype.ext b.symm)
    have t1 := lm J u ((hD (g₀ * Subgroup.inclusion le q) _).sub (hD _ _)) (.of_forall fun n => sb J n _ _ _ fun s => d s trivial)
    have t2 := lm J u (hD (Subgroup.inclusion le q) (r g₀ ∘ (g₀ * ·))) (e1.mono fun n e3 => (QuotientAddGroup.eq_zero_iff _).1 (a (.mk' (fun q => .ofAdd (E n (Subgroup.inclusion le q) (r g₀ ∘ (g₀ * ·)))) fun s t =>
      QuotientAddGroup.eq_iff_sub_mem.2 (show _ ∈ J by
        convert add_mem (cy J n _ e3 (Subgroup.inclusion le s) (Subgroup.inclusion le t)) (sb J n (Subgroup.inclusion le t) ((r g₀ ∘ (g₀ * ·)) ∘ (Subgroup.inclusion le s * ·)) (r g₀ ∘ (g₀ * ·)) fun v => by
          simpa [mul_assoc] using e2 v (v⁻¹ * Subgroup.inclusion le s * v) (Subgroup.mem_sup_right ((nm N).conj_mem' _ s.2 v))) using 1
        rw [map_mul]; ring)) (QuotientAddGroup.continuous_mk.comp (continuous_finsetSum _ fun v _ => (cι.comp (((cw n).comp (continuous_subtype_val.mul continuous_const)).sub continuous_const)).mul
          (c1.comp ((show Continuous (Subgroup.inclusion le) from continuous_inclusion le).mul continuous_const))))))
    rw [co _ c0 (i _)] at t1
    exact Set.mem_of_eq_of_mem (show D _ _ - D _ _ = _ by ring) (add_mem t1 t2)
  by_cases n0 : ∀ f ∈ F, f * q.out ∉ V n
  · simp [w2 n _ n0 _ m]
  push Not at n0
  obtain ⟨f, b, d⟩ := n0
  have fU := (mul_mem_cancel_right q.out.2).1 (lV n d)
  exact J.mul_mem_left _ (by simpa [k (g * ⟨f, fU⟩⁻¹) (mul_mem m (inv_mem b)), ← mul_assoc] using a (g * ⟨f, fU⟩⁻¹) (⟨f, fU⟩ * q.out) d)
end ProPGrothendieck.SO.U
