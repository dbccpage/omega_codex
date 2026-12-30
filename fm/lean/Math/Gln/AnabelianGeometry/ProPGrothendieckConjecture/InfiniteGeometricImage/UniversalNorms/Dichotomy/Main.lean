import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.UniversalNorm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Dichotomy.Independence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.DualClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.TowerStep

noncomputable section
namespace ProPGrothendieck.SO.U
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SurfaceGroupFreeCover ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
theorem u2_of (_ : DualsAreNorms) (t0 : T0) (t1 : T1) : U2 := by
  rintro p hp Y _ D ud rfl W ⟨cW, k₁, m₁, k₂, m₂, n₀, N₁, N₂, g₁, g₂, ind⟩ O le cr
  obtain ⟨I, hI⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨a1, a2, a3⟩ := t0 p Y _ O ud.1 cr.1
  choose! n n0 q mq t using fun k (mk : k ∈ D) => let ⟨vu, hm, ks, xp⟩ := ud.2.1 k mk; t1 p Y _ O k ud.1 cr.1 hm.1 vu ks xp
  generalize hV : FrattiniTowerStep (LogarithmCommonKernel D) O = V at a1 t
  have V0 : V 0 = O := hV ▸ rfl
  have hH : ∀ y, y ∈ FrattiniTowerIntersection (LogarithmCommonKernel D) O ↔ ∀ i, y ∈ V i := fun y => hV ▸ Subgroup.mem_iInf
  have st : ∀ i, V (i + 1) = V i → ∀ j, V (j + i) = V i := fun i e j => j.rec (congrArg V (zero_add i)) fun j w => by rw [Nat.succ_add, ← hV, t0_s, hV, w, ← hV, ← t0_s, hV, e]
  unfold MovedDualToUniversalNorms
  generalize FrattiniTowerIntersection (LogarithmCommonKernel D) O = H at *
  have oV i := (a1 i).1
  have an := antitone_nat_of_succ_le fun i => (a1 i).2.2.1
  have lV i : V i ≤ O := (an i.zero_le).trans_eq V0
  have lH i : H ≤ V i := fun y m => (hH y).1 m i
  have nO := normal_of_Cr cr
  have cj i y : IsOpenInvariant (conj y) (V i) := ⟨oV i, fun z => by
    have := (a1 i).2.2.2 (conj y) (hasMultiplier_conj_one y).1 (ud.1.2 _ ⟨y, rfl⟩) (Subgroup.Normal.map_conj_eq O y)
    exact (this ▸ Subgroup.mem_map_iff_mem (f := (conj y).toMonoidHom) (conj y).injective :)⟩
  have nV i : (V i).Normal := ⟨fun z m y => ((cj i y).2 z).2 m⟩
  have nH : H.Normal := ⟨fun z m y => (hH _).2 fun i => (nV i).conj_mem z (lH i m) y⟩
  have T : IsCofinalOpenNormalTower (H.subgroupOf O) fun i => (V i).subgroupOf O := ⟨nH.subgroupOf O, IsClosed.preimage continuous_subtype_val (show IsClosed (H : Set Y.Q) from
    (Set.ext fun y => (hH y).trans Set.mem_iInter.symm : (H : Set Y.Q) = ⋂ i, V i) ▸ isClosed_iInter fun i => Subgroup.isClosed_of_isOpen _ (oV i)), by simp [V0],
    fun i => ⟨(nV i).subgroupOf O, (oV i).preimage continuous_subtype_val, Subgroup.comap_mono (a1 i).2.2.1, Subgroup.comap_mono (lH i)⟩, fun B a b =>
      (CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun i => (V i : Set Y.Q)) an.directed_ge (fun i => Subgroup.isClosed_of_isOpen _ (oV i)) fun y w => (cr.1.isOpenMap_subtype_val _ a).mem_nhds
        ⟨⟨y, lV 0 (Set.mem_iInter.1 w 0)⟩, b ((hH y).2 (Set.mem_iInter.1 w)), rfl⟩).imp fun i c y w => by obtain ⟨z, m, e⟩ := c w; exact Subtype.ext e ▸ m⟩
  obtain ⟨u, hu⟩ : ∃ u : MulAut Y.Q → MulAut Y.Q, ∀ k, u k = k ^ n k * conj (q k) := ⟨_, fun _ => rfl⟩
  replace t k mk := t k mk _ (hu k)
  have cH k mk y (m : y ∈ O) : u k y * y⁻¹ ∈ H := ((t k mk).1.2 y).2 m
  have ke k mk i : IsOpenInvariant (u k) (V i) := ⟨oV i, fun y => (em (y ∈ O)).elim (fun m => by rw [← inv_mul_cancel_right (u k y) y, (V i).mul_mem_cancel_left (lH i (cH k mk y m))])
    fun m => iff_of_false (fun w => m (((t k mk).1.2 y).1.1 (lV i w))) fun w => m (lV i w)⟩
  have hm k (mk : k ∈ D) : HasMultiplier₂ (u k) 1 := by simpa [← hu] using multiplier_Hm_mul (hasMultiplier_pow (ud.2.1 k mk).2.1 (n k)) (hasMultiplier_conj_one (q k))
  have fx k mk i r (m : r ∈ H) := form_fixed_of_mem_logarithmCommonKernel mk (ud.2.1 k mk).2.1.1 (hu k) (ke k mk i) ((t k mk).2 i).choose_spec (a2 _ (oV i) (lH i) m)
  have ad i {a b} (u : a ∈ V i) (v : b ∈ V i) {z} (w : z ∈ V i) : I (V i) (a * b) z = I (V i) a z + I (V i) b z := by
    rw [(hI _ (oV i)).2.1, (u_ho hI (oV i) w).2.2 _ u _ v, (hI _ (oV i)).2.1 a, (hI _ (oV i)).2.1 b, neg_add]
  have cf k (mk : k ∈ D) : isLevelTrivialFormCocycle (H.subgroupOf O) (fun i => (V i).subgroupOf O) fun i y z => I (V i) (u k y * y.1⁻¹) z := by
    have ho i (y : O) := u_ho hI (oV i) (lH i (cH k mk y y.2))
    refine ⟨fun i y => ⟨((ho i y).1.comp continuous_subtype_val).continuousOn, fun a u b v => (ho i y).2.2 _ u _ v⟩, fun i y z r m => ?_, fun i y v r m => ?_, fun i j o y z v => ?_⟩
    · have := (hI _ (oV i)).2.2.1 _ _ (hasMultiplier_conj_one y.1) (cj i y) (u k z * z.1⁻¹) (y.1⁻¹ * r * y)
      simp only [MulAut.conj_apply, Units.val_one, one_mul, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
      rw [← this, ← ad i (lH i (cH k mk y y.2)) (by simpa only [mul_assoc] using lH i (nH.conj_mem _ (cH k mk z z.2) y)) (z := r.1) (lH i m)]
      simp [mul_assoc]
    · have e1 := ad i (lH i (cH k mk y y.2)) (b := y.1) v (z := r.1) (lH i m)
      have e2 := (hI _ (oV i)).2.2.1 _ _ (hm k mk) (ke k mk i) y r
      have e3 := zC_injective (fx k mk i r m _ (isForm_padicComplex_comp (u_ho hI (oV i) (((ke k mk i).2 y.1).2 v))))
      rw [inv_mul_cancel_right] at e1
      simp only [Units.val_one, one_mul] at e2
      beta_reduce
      linear_combination e2 - e1 - e3
    · exact (((hI _ (oV i)).2.2.2.1 _ (an o) (oV j) _ (lH j (cH k mk y y.2))).2.2 _ fun w _ => inv_mul_mul_mem_of_normal (nV j) v w).trans (corestriction_comap O.subtype (fun a m => ⟨⟨a, lV i m⟩, rfl⟩) fun a _ c w => by
        simpa using congrFun (form_comp_conj (ho j y) (inv_mem w)) _).symm
  have lA {A : Type} [AddCommGroup A] [TopologicalSpace A] k (mk : k ∈ D) {L : Y.Q → A} (h : IsZeroExtendedHom O L) y (m : y ∈ O) : L (u k y * y⁻¹) = L ((k ^ n k) y) - L y := by
    have c := (ud.2.1 k mk).2.1.1
    rw [eq_sub_iff_add_eq, ← h.2.2 _ ((lH 0).trans (lV 0) (cH k mk y m)) _ m, inv_mul_cancel_right, hu]
    exact congrFun (form_comp_conj (isForm_comp_of_isOpenInvariant h (continuous_coe_pow c _) ((Ke_of_Cr cr c).pow _)) (mq k mk)) y
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cr.1).isCompact
  obtain ⟨g, x, L, sf, B⟩ := exists_surface_generators_dual_basis Y cr.1
  refine (isLevelTrivialFormCocycle_dependent T (fun N o _ => ?_) (isProPSurfaceGroup_surfaceSystem_top sf) (or_iff_not_imp_right.2 fun o => ?_)).elim (fun h k mk => ⟨n k, n0 k mk, fun y m l d => ?_⟩) fun h => ?_
  · obtain ⟨j, w⟩ := Y.pro ⟨N.map O.subtype, cr.1.isOpenMap_subtype_val _ o⟩
    exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype N).symm.trans w))).imp fun _ => And.right
  · obtain ⟨i, e⟩ := not_forall.1 o
    replace e : V (i + 1) = V i := (a1 i).2.2.1.antisymm fun y m => (not_not.1 e).ge (show (⟨y, lV i m⟩ : O) ∈ (V i).subgroupOf O from m)
    have := (V i).quotient_finite_of_isOpen (oV i)
    have := nV i
    exact eq_top_iff.2 fun y _ => a3 y y.2 _ (V i).index_ne_zero_of_finite ((hH _).2 fun j => an (Nat.le_add_right j i) ((st i e j).ge ((V i).pow_index_mem _)))
  · have c := (ud.2.1 k mk).2.1.1
    have mk' := ((Ke_of_Cr cr c).pow (n k)).2 y |>.2 m
    obtain ⟨a, e⟩ := (isPairingDual_iff hI cr.1 ((lH 0).trans (lV 0) (cH k mk y m)) l).1 (dual_congr_of_forall_form_eq (fun L h => by rw [lA k mk h y m, eq_sub_iff_add_eq, ← h.2.2 _ (mul_mem mk' (inv_mem m)) _ m, inv_mul_cancel_right]) d)
    exact universalNorm_of_isNormFromAllLevels T (h _ (cf k mk) ⟨y, m⟩) fun z => (e z).trans (by rw [V0])
  obtain ⟨a, b, ne, e⟩ := h _ _ (cf k₁ m₁) (cf k₂ m₂)
  simp only [V0] at e
  have of k (mk : k ∈ D) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) y (m : y ∉ O) : l ((k ^ n k) y) - l y = 0 := by rw [h.2.1 y m, h.2.1 _ (mt (((Ke_of_Cr cr (ud.2.1 k mk).2.1.1).pow _).2 y).1 m), sub_self]
  have sq k (mk : k ∈ D) : EqOnHomology O ((pb (k ^ n k) - 1) ^ 2) 0 := fun l h => funext fun y => by
    have c := (ud.2.1 k mk).2.1.1
    have h' : IsZeroExtendedHom O ((pb (k ^ n k) - 1) l) := Ho_of_mem_span (sub_mem (Submodule.subset_span (isForm_comp_of_isOpenInvariant h (continuous_coe_pow c _) ((Ke_of_Cr cr c).pow _))) (Submodule.subset_span h))
    rw [sq, Module.End.mul_apply]
    refine (em (y ∈ O)).elim (fun m => (lA k mk h' y m).symm.trans ?_) (of k mk h' y)
    have w := cH k mk y m
    have w' := (lH 0).trans (lV 0) w
    refine (lA k mk h _ w').symm.trans ?_
    show _ = 0
    rw [eq_comm, ← add_right_cancel_iff (a := l (u k y * y⁻¹)), ← h.2.2 _ ((lH 0).trans (lV 0) (cH k mk _ w')) _ w', inv_mul_cancel_right, zero_add]
    exact (fx k mk 0 _ w l (V0 ▸ h)).symm
  have := u2_w2 cW cr le (ud.2.1 _ m₁).2.1.1 (ud.2.1 _ m₂).2.1.1 g₁ g₂ ind (n0 _ m₁) (n0 _ m₂) (sq _ m₁) (sq _ m₂) (a := zC p a) (b := zC p b) fun l h => funext fun y => by
    show zC p a * (l _ - l y) + zC p b * (l _ - l y) = 0
    by_cases m : y ∈ O
    · rw [← lA _ m₁ h y m, ← lA _ m₂ h y m, B.2 l h, B.2 l h (u k₂ y * _), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨w, mw, ew⟩ := ((hI O cr.1).1 _).1 (B.1 i).1
      rw [← mul_assoc, ← mul_assoc, ← add_mul, ← map_mul, ← map_mul, ← map_add, ← ew, (hI O cr.1).2.1 w, (hI O cr.1).2.1 w, mul_neg, mul_neg, ← neg_add, e ⟨y, m⟩ ⟨w, mw⟩]
      simp
    · rw [of _ m₁ h y m, of _ m₂ h y m]
      simp
  exact (ne.elim (· (zC_injective (this.1.trans (map_zero _).symm))) (· (zC_injective (this.2.trans (map_zero _).symm)))).elim
end ProPGrothendieck.SO.U
