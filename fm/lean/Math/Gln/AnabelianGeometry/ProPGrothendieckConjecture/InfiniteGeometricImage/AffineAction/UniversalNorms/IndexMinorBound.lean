import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.TransferStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.InertiaCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.Normalizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.FreeQuotientDegreeTwo

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U V W M : Subgroup Y.Q}
theorem exists_level_characteristic (c : IsOpenCharacteristicSubgroup W) (n : ℕ) : ∃ V, IsLevelBelow W V n ∧ IsOpenCharacteristicSubgroup V := by
  obtain ⟨g, x, L, -, B⟩ := exists_surface_generators_dual_basis Y c.1
  refine ⟨⟨⟨⟨{y | y ∈ W ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom W l → (p : ℤ_[p]) ^ n ∣ l y}, fun a b => ⟨mul_mem a.1 b.1, fun l h => h.2.2 _ a.1 _ b.1 ▸ dvd_add (a.2 l h) (b.2 l h)⟩⟩, one_mem _, fun l h => form_map_one_eq_zero h ▸ dvd_zero _⟩,
    fun {y} a => ⟨inv_mem a.1, fun l h => (dvd_add_right (a.2 l h)).1 (by rw [← h.2.2 _ a.1 _ (inv_mem a.1), mul_inv_cancel, form_map_one_eq_zero h]; exact dvd_zero _)⟩⟩, fun _ => .rfl, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_,
    fun k d u a => ⟨c.2 k d u a.1, fun l h => a.2 _ (isForm_comp_of_isOpenInvariant h d (Ke_of_Cr c d))⟩⟩
  filter_upwards [c.1.mem_nhds W.one_mem, eventually_all.2 fun i => ((B.1 i).1.1.norm.tendsto' 1 0 (by simp [form_map_one_eq_zero (B.1 i).1])).eventually_le_const (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-n))] with y a b
  exact ⟨a, fun l h => B.z h y ▸ Finset.dvd_sum fun i _ => (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (b i))).mul_right _⟩
theorem lm_id {A : Type} [AddGroup A] [TopologicalSpace A] {χ : Y.Q → A} (o : IsOpen (M : Set Y.Q)) (c : ContinuousOn χ M) (a : ∀ y ∈ M, ∀ z ∈ M, χ (y * z) = χ y + χ z) : IsZeroExtendedHom M (Set.indicator M χ) :=
  ⟨continuous_indicator (by simp [IsClopen.frontier_eq ⟨M.isClosed_of_isOpen o, o⟩]) (by rwa [(M.isClosed_of_isOpen o).closure_eq]), fun z m => Set.indicator_of_notMem m _, fun z m w n => by simp [m, n, mul_mem m n, a z m w n]⟩
theorem form_indicator_of_le {A : Type} [AddGroup A] [TopologicalSpace A] {l : Y.Q → A} (h : IsZeroExtendedHom W l) (o : IsOpen (M : Set Y.Q)) (le : M ≤ W) : IsZeroExtendedHom M (Set.indicator M l) := lm_id o h.1.continuousOn fun y a z b => h.2.2 y (le a) z (le b)
theorem mem_layer_of_mem_kernel_set {D : Set (MulAut Y.Q)} {y} (m : y ∈ LogarithmCommonKernel D U) : y ∈ U := (Subgroup.closure_le _).2 (fun _ => And.left) m
theorem pow_le_relIndex_of_det_dvd {j n a : ℕ} (N : Subgroup Y.Q) (i0 : V.relIndex N ≠ 0) {l : Fin j → Y.Q → ℤ_[p]} (h : ∀ i, IsZeroExtendedHom W (l i)) (v : ∀ i, ∀ y ∈ V, y ∈ W → (p : ℤ_[p]) ^ (n + a) ∣ l i y) {x : Fin j → Y.Q} (m : ∀ i, x i ∈ N ⊓ W)
    (d : (Matrix.of fun s t => l s (x t)).det ∣ (p : ℤ_[p]) ^ a) : p ^ (n * j) ≤ V.relIndex N := by
  have := Nat.finite_of_card_ne_zero i0
  choose f e using fun i => exists_monoidHom_eq_form (h i)
  let g (c : Fin j → Fin (p ^ n)) : ↥(N ⊓ W) := (List.ofFn fun i => (⟨x i, m i⟩ : ↥(N ⊓ W)) ^ (c i).1).prod
  have k (c i) : l i (g c) = ∑ t, l i (x t) * (c t).1 := (e i ⟨_, (g c).2.2⟩).trans (by
    change (((f i).comp (Subgroup.inclusion inf_le_right)) (g c)).toAdd = _
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod]
    exact Finset.sum_congr rfl fun t _ => by rw [Function.comp_apply, map_pow, toAdd_pow, nsmul_eq_mul, mul_comm, e i ⟨_, (m t).2⟩]; rfl)
  have := Nat.card_le_card_of_injective (fun c => ((⟨g c, (g c).2.1⟩ : N) : N ⧸ V.subgroupOf N)) fun c c' q => funext fun t => Fin.ext (by
    have w (i) : (p : ℤ_[p]) ^ (n + a) ∣ ((Matrix.of fun s t => l s (x t)).mulVec fun t => ((c' t).1 : ℤ_[p]) - (c t).1) i := by
      convert v i _ (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 q)) ((g c)⁻¹ * g c').2.2 using 1
      refine .trans ?_ (eq_sub_of_add_eq' (((h i).2.2 _ (g c).2.2 _ ((g c)⁻¹ * g c').2.2).symm.trans (congrArg (l i) (mul_inv_cancel_left _ _)))).symm
      rw [k, k]
      simp [Matrix.mulVec, dotProduct, mul_sub]
    generalize Matrix.of (fun s t => l s (x t)) = A at d w
    have u : (p : ℤ_[p]) ^ (n + a) ∣ A.adjugate.mulVec (A.mulVec fun t => ((c' t).1 : ℤ_[p]) - (c t).1) t := Finset.dvd_sum (s := Finset.univ) fun i _ => (w i).mul_left (A.adjugate t i)
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at u
    have := u.trans (mul_dvd_mul_right d _)
    rw [pow_add, mul_comm, mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero))] at this
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 (by exact_mod_cast (PadicInt.pow_p_dvd_int_iff n (((c' t).1 : ℤ) - (c t).1)).1 (by exact_mod_cast this))) (c t).2 (c' t).2)
  exact le_of_eq_of_le (by simp [← pow_mul]) this
theorem lm_dn (c : IsOpenCharacteristicSubgroup V) (le : V ≤ M) {u : MulAut Y.Q} (cu : Continuous u) (ke : IsOpenInvariant u M) {y} (s : ∀ m ∈ M, ∃ e, Commute e y ∧ e⁻¹ * m ∈ V) (my : y ∈ M) (f : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom M l → l (u y) = l y) {a : ℕ} (o : y ^ a ∈ V)
    (l : Y.Q → ℂ_[p]) (h : IsZeroExtendedHom V l) : l (u (y ^ a)) = l (y ^ a) := by
  obtain ⟨χ, c1, c2⟩ := u2_t (normal_of_Cr c) c.1 le (m := l) ⟨h.1.continuousOn, h.2.2⟩
  have H := lm_id ke.1 c1.1 c1.2
  have := AbsoluteGrothendieck.SurfaceGroupFreeCover.finite_quotient_subgroupOf_of_isOpen M V c.1
  have k (w) (m : w ∈ V) (s : ∀ m ∈ M, ∃ e, Commute e w ∧ e⁻¹ * m ∈ V) : Set.indicator M χ w = Nat.card (M ⧸ V.subgroupOf M) • l w := by
    rw [Set.indicator_of_mem (le m), c2 w m]
    have := Fintype.ofFinite (M ⧸ V.subgroupOf M)
    refine (finsum_congr (g := fun _ => l w) fun q => ?_).trans (by simp [finsum_eq_sum_of_fintype])
    obtain ⟨e, e1, e2⟩ := s _ q.out.2
    rw [← congrFun (form_comp_conj h (inv_mem e2)) w]
    simp [mul_assoc, e1.left_comm]
  have kv := Ke_of_Cr c cu
  refine nsmul_right_injective (Nat.card_pos (α := M ⧸ V.subgroupOf M)).ne' ?_
  simp only
  rw [← k _ o fun m q => (s m q).imp fun e t => ⟨t.1.pow_right a, t.2⟩, ← k _ ((kv.2 _).2 o) fun m q => let ⟨e, t⟩ := s _ ((ke.inv.2 m).2 q); ⟨u e, (t.1.pow_right a).map u, by simpa using (kv.2 _).2 t.2⟩,
    map_pow, u_n H ((ke.2 y).2 my), u_n H my, f _ H]
theorem lm_of (rk : BoundedRankOnLayersAbelian) : LayerIndexLimits := by
  intro p hp Y D hD vu U j cU H
  let J := {W : Subgroup Y.Q // W ≤ U ∧ IsOpenCharacteristicSubgroup W}
  have inf {A B : Subgroup Y.Q} (a : IsOpenCharacteristicSubgroup A) (b : IsOpenCharacteristicSubgroup B) : IsOpenCharacteristicSubgroup (A ⊓ B) := ⟨a.1.inter b.1, fun k c u hu => ⟨a.2 k c u hu.1, b.2 k c u hu.2⟩⟩
  have : IsCodirectedOrder J := ⟨fun A B => ⟨⟨A.1 ⊓ B.1, inf_le_left.trans A.2.1, inf A.2.2 B.2.2⟩, inf_le_left (b := B.1), inf_le_right (a := A.1)⟩⟩
  have : Nonempty J := ⟨⟨U, le_rfl, cU⟩⟩
  choose c hc using fun W : J => H W.1 W.2.1 W.2.2
  choose V lv cV using fun i : J × ℕ => exists_level_characteristic i.1.2.2 (j * i.2 + c i.1 + 1 + i.2)
  choose N n1 n2 n3 y y1 f₀ y2 using fun i => hc i.1 _ _ (lv i)
  replace y2 i : ∃ f : Y.Q → ZMod p, IsZeroExtendedHom U f ∧ f (y i) ≠ 0 := ⟨_, y2 i⟩
  let 𝒰 := Ultrafilter.of (atBot ×ˢ atTop : Filter (J × ℕ))
  let E : Subgroup Y.Q := ⨅ O : {O // IsOpenCharacteristicSubgroup O}, ⨅ M : {M // ∀ᶠ i in 𝒰, N i ⊔ O.1 = M}, M.1
  have ex (O) (o : IsOpenCharacteristicSubgroup O) : ∃ M, ∀ᶠ i in 𝒰, N i ⊔ O = M := by
    have := O.quotient_finite_of_isOpen o.1
    have := normal_of_Cr o
    obtain ⟨M, h⟩ := (𝒰.map fun i => (N i).map (QuotientGroup.mk' O)).eq_pure_of_finite
    exact ⟨M.comap (QuotientGroup.mk' O), Eventually.mono (show {M} ∈ 𝒰.map fun i => (N i).map (QuotientGroup.mk' O) from h ▸ rfl) fun i q => by rw [← show _ = M from q, Subgroup.comap_map_eq, QuotientGroup.ker_mk']⟩
  have oM {O M} (o : IsOpenCharacteristicSubgroup O) (h : ∀ᶠ i in 𝒰, N i ⊔ O = M) : IsClosed (M : Set Y.Q) := Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (h.exists.elim fun i q => q ▸ le_sup_right) o.1)
  have lz (z : J × ℕ → Y.Q) (m : ∀ᶠ i in 𝒰, z i ∈ N i) : ∃ x ∈ E, Tendsto z 𝒰 (𝓝 x) := ⟨_, Subgroup.mem_iInf.2 fun O => Subgroup.mem_iInf.2 fun M =>
    (oM O.2 M.2).mem_of_tendsto (𝒰.map z).le_nhds_lim ((M.2.and m).mono fun i q => q.1 ▸ Subgroup.mem_sup_left q.2), (𝒰.map z).le_nhds_lim⟩
  have ap {O : Subgroup Y.Q} (o : IsOpenCharacteristicSubgroup O) {i x} (m : x ∈ N i ⊔ O) : ∃ z ∈ N i, z⁻¹ * x ∈ O := have := normal_of_Cr o; let ⟨z, a, w, b, q⟩ := Subgroup.mem_sup_of_normal_right.1 m; ⟨z, a, by simpa [← q]⟩
  have cm (a) (u : a ∈ E) (b) (v : b ∈ E) : Commute a b := (rk p Y E (j + 1) (by simp only [E, Subgroup.coe_iInf]; exact isClosed_iInter fun O => isClosed_iInter fun M => oM O.2 M.2) a u b v).resolve_right fun ⟨W, cW, l, x, h, d⟩ => by
    obtain ⟨O, lo, cO⟩ := exists_level_characteristic cW ((Matrix.of fun s t => l s (x t)).det.valuation + 1)
    obtain ⟨M, hM⟩ := ex O cO
    obtain ⟨i, q, i1, i2⟩ := (hM.and (Ultrafilter.of_le _ ((eventually_le_atBot (⟨W ⊓ U, inf_le_right, inf cW cU⟩ : J)).prod_mk (eventually_ge_atTop ((Matrix.of fun s t => l s (x t)).det.valuation + 1))))).exists
    choose z z1 z2 using fun t => ap cO (i := i) (x := x t) (q ▸ Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 (h t).2.1 ⟨O, cO⟩) ⟨M, hM⟩)
    have z3 (t) : z t ∈ W := by simpa using W.mul_mem (h t).2.2 (W.inv_mem ((lo _).1 (z2 t)).1)
    have lW : i.1.1 ≤ W := fun _ o => (i1 o).1
    have := (V i).quotient_finite_of_isOpen (cV i).1
    have := (V i).finiteIndex_of_finite_quotient
    have dv : (Matrix.of fun s t => l s (z t)).det ∣ (p : ℤ_[p]) ^ i.2 := by
      have w : (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ ((Matrix.of fun s t => l s (x t)).det.valuation + 1)})) (Matrix.of fun s t => l s (x t)).det = Ideal.Quotient.mk _ (Matrix.of fun s t => l s (z t)).det := by
        rw [RingHom.map_det, RingHom.map_det]
        refine congrArg _ (Matrix.ext fun s t => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_))
        convert ((lo _).1 (z2 t)).2 _ (h s).1 using 1
        exact sub_eq_of_eq_add' ((congrArg (l s) (mul_inv_cancel_left _ _).symm).trans ((h s).1.2.2 _ (z3 t) _ ((lo _).1 (z2 t)).1))
      refine ((ValuationRing.dvd_total _ _).resolve_right fun o => ?_ : _ ∣ (p : ℤ_[p]) ^ ((Matrix.of fun s t => l s (x t)).det.valuation + 1)).trans (pow_dvd_pow _ i2)
      have := (PadicInt.mem_span_pow_iff_le_valuation _ d _).1 (Ideal.Quotient.eq_zero_iff_mem.1 (w.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 o))))
      omega
    have := (pow_le_relIndex_of_det_dvd (n := j * i.2 + c i.1 + 1) (a := i.2) (N i) Subgroup.FiniteIndex.index_ne_zero (fun s => (h s).1) (fun s w o _ => ?_) (fun t => ⟨z1 t, z3 t⟩) dv).trans (n2 i)
    · rw [Nat.pow_le_pow_iff_right hp.1.one_lt] at this
      nlinarith
    have u := ((lv i w).1 o).2 _ (form_indicator_of_le (h s).1 i.1.2.2.1 lW)
    rwa [Set.indicator_of_mem (show w ∈ (i.1.1 : Set Y.Q) from ((lv i w).1 o).1)] at u
  obtain ⟨x, x1, x2⟩ := lz y (.of_forall fun i => mem_layer_of_mem_kernel_set (y1 i))
  refine ⟨x, fun t m => ⟨fun o => ?_, fun O a cO o => ?_⟩⟩
  · obtain ⟨i, q⟩ := (x2.eventually ((isOpen_frattini_of_isOpen (p := p) cU.1).mem_nhds fun f h => o ▸ form_map_one_eq_zero h)).exists
    exact (y2 i).elim fun f h => h.2 (q f h.1)
  obtain ⟨M, hM⟩ := ex O cO
  have le : O ≤ M := hM.exists.elim fun i q => q ▸ le_sup_right
  have ct := (hD t m).2.1
  have := normal_of_Cr cO
  obtain ⟨r, r0, r1, -⟩ := exists_pow_trivial_on_level (p := p) (Ke_of_Cr cO ct)
  obtain ⟨s, s0, s1⟩ := vu _ (pow_mem m r) O cO
  have ke : IsOpenInvariant ((t ^ r) ^ s) M := IsOpenInvariant.pow ⟨Subgroup.isOpen_mono le cO.1, fun z => by rw [← mul_inv_cancel_left z ((t ^ r) z), M.mul_mem_cancel_right (le (r1 z))]⟩ s
  have cu := continuous_coe_pow (continuous_coe_pow ct r) s
  have fx := lm_dn cO le cu ke (y := x) (fun g q => by
      choose! z z1 z2 using fun i (w : N i ⊔ O = M) => ap cO (i := i) (x := g) (w ▸ q)
      obtain ⟨b, b1, b2⟩ := lz z (hM.mono z1)
      exact ⟨b, cm b b1 x x1, (O.isClosed_of_isOpen cO.1).mem_of_tendsto (b2.inv.mul_const g) (hM.mono z2)⟩) (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 x1 ⟨O, cO⟩) ⟨M, hM⟩)
    (fun l h => (isClosed_eq (h.1.comp cu) h.1).mem_of_tendsto x2 (hM.mono fun i q => (F.exists_lg_of_le le cu ke (Ke_of_Cr cO cu) s1).elim fun _ g => form_fixed_of_mem_logarithmCommonKernel (q := 1) (n := r * s) m ct (by simp [pow_mul]) ke g
      (F.Xk_mono (fun k h => (hD k h).2.1) ke.1 (Subgroup.isOpen_mono (n1 i) (cV i).1) (q ▸ le_sup_left) (y1 i)) l h)) o
  have st := Subgroup.zpowers_le.2 (show (t ^ r) ^ s ∈ classStabilizerSubgroup (p := p) O cO (x ^ a) from ⟨cu, fx⟩)
  refine ⟨.zpowers ((t ^ r) ^ s), Subgroup.zpowers_le.2 (pow_mem (pow_mem (Subgroup.mem_zpowers t) r) s), ?_, fun k h => ⟨(Ke_of_Cr cO (st h).1).2, fun l l' u v => by rw [zC_injective ((st h).2 _ (isForm_padicComplex_comp u)), zC_injective ((st h).2 _ (isForm_padicComplex_comp v))]⟩⟩
  have : Finite (Subgroup.zpowers t ⧸ (Subgroup.zpowers ((t ^ r) ^ s)).subgroupOf (.zpowers t)) := .of_surjective (fun i : Set.Ico (0 : ℤ) (r * s : ℕ) => (⟨_, i.1, rfl⟩ : Subgroup.zpowers t)) (QuotientGroup.mk_surjective.forall.2 (by
    rintro ⟨_, z, rfl⟩
    have n0 : (0 : ℤ) < (r * s : ℕ) := by positivity
    exact ⟨⟨z % _, Int.emod_nonneg z n0.ne', Int.emod_lt_of_pos z n0⟩, QuotientGroup.eq.2 ⟨z / (r * s : ℕ), eq_inv_mul_iff_mul_eq.2 (show t ^ _ * _ ^ _ = t ^ z by rw [← pow_mul, ← zpow_natCast t, ← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv])⟩⟩))
  exact Subgroup.index_ne_zero_of_finite
end ProPGrothendieck.SO.A
