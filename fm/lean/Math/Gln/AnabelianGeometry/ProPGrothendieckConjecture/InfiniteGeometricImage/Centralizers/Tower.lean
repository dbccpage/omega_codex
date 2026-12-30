import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerIndex

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
theorem fixedFormsVanish_of_fixedRankIndexFormula (pa : IntersectionNumbers) (nm : FixedRankIndexFormula) (m0 : M0) (t1 : T1) (t2 : T2) (fq : CanonicalFreeQuotient) (w1 : W1) : FixedFormsVanish := by
  intro p hp Y s t q hs hq ht cm ps pt V o l ⟨hl, r, r0, fl⟩ m mH
  classical
  have T : IsStrictInvariantTower s t := fun V o => (t1 p Y s t q hs hq ht cm ps pt V o).imp_right (.imp_right fun h => h.2.1)
  obtain ⟨I, J⟩ : ∃ I, IsAlternatingPairingFamily (Y := Y) I := (pa p Y).imp fun I h U o => ⟨(h U o).1, (h U o).2.1, (h U o).2.2.1, (h U o).2.2.2.1⟩
  obtain ⟨c, hc⟩ := nm p Y s t q hs hq ht cm ps pt
  have c0 : c ≠ 0 := fun e => m0 p Y s t q hs hq ht cm ps pt (by simp [hc ⊤ isOpen_univ, e])
  have ix : ∀ i, p ^ (2 * i) ∣ ((nx p s t)^[i] V).relIndex V := fun i => i.rec (by simp) fun i ih => by
    have oi := isOpen_iterate_tower_step T o i
    rw [← Subgroup.relIndex_mul_relIndex _ _ V (tower_antitone T o i.le_succ) (tower_antitone T o i.zero_le), Nat.mul_succ, pow_add, mul_comm]
    beta_reduce
    rw [Function.iterate_succ_apply']
    refine mul_dvd_mul (sq_dvd_relIndex_tower_step T J hs hq ht cm oi (fun _ => exists_tower_index_polynomial T oi t2 hs hq ht cm ps pt) ?_) ih
    have := Subgroup.quotient_finite_of_isOpen _ oi
    have := Nat.pos_of_ne_zero (mul_ne_zero (Subgroup.index_ne_zero_of_finite (H := (nx p s t)^[i] V)) c0)
    rw [hc _ oi]; omega
  obtain ⟨a, P, ⟨d, ad⟩, C⟩ := exists_tower_index_polynomial T o t2 hs hq ht cm ps pt r0
  have HV := No_hh T o
  have kV := (C.2.2.2 V le_rfl o HV.1).1
  have Hi : ∀ i, hh p s t V ≤ (nx p s t)^[i] V := iInf_le _
  have Vi : ∀ i, (nx p s t)^[i] V ≤ V := fun i => tower_antitone T o i.zero_le
  have uH : ∀ (j : ℕ), ∀ y ∈ hh p s t V, ((t ^ a) ^ j) y ∈ hh p s t V := fun j y m => (apply_mem_hh_iff T (pow_mem (right_pow_mem_closure_sup a) j) (kV.pow j) y).2 m
  have cj : ∀ i, ∀ v ∈ V, ∀ z ∈ (nx p s t)^[i] V, v⁻¹ * z * v ∈ (nx p s t)^[i] V := fun i v m z n => by simpa using ((Ke_conj_tower T o (inv_mem m) i).2 z).2 n
  let Λ := fun O => ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j • I O (((t ^ a) ^ j) m)
  have L0 : ∀ O : Subgroup Y.Q, IsOpen (O : Set Y.Q) → ∀ z, Λ O z = -aeval (pz (t ^ a)) P (I O z) m := fun O oO z => by
    simp only [Λ, aeval_pullback_apply_eq_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [(J O oO).2.1 z]; simp
  have L1 : ∀ O : Subgroup Y.Q, IsOpen (O : Set Y.Q) → hh p s t V ≤ O → IsZeroExtendedHom O (Λ O) := fun O oO le => Ho_of_mem_span (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (((J O oO).1 _).2 ⟨_, le (uH j m mH), rfl⟩)))
  have L2 : ∀ O : Subgroup Y.Q, IsOpen (O : Set Y.Q) → ∀ O' ≤ O, IsOpen (O' : Set Y.Q) → hh p s t V ≤ O' → IsNormOfForm O O' (Λ O) (Λ O') := fun O oO O' le o' h' => ⟨L1 O oO (h'.trans le), L1 O' o' h', fun z w => by
    obtain ⟨_, e⟩ := cor_eq_sum_conj_out (V := O) o'
    simp only [e, Λ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [((J O oO).2.2.2 O' le o' _ (h' (uH j m mH))).2.2 z w, e, Finset.mul_sum]⟩
  have L3 : ∀ O ≤ V, IsOpen (O : Set Y.Q) → hh p s t V ≤ O → ∀ y ∈ hh p s t V, Λ O y = 0 := fun O le oO hO => by
    obtain ⟨b, b0, kb⟩ := exists_Ke_pow_of_le hs.1 oO
    obtain ⟨N, N0, n, R, nr, hR⟩ := exists_poly_annihilates_unipotent_complement (p := p) (continuous_coe_pow hs.1 b) (kb O le_rfl)
    have kσ := (kb O le_rfl).pow N
    have kσ' := (kb V le).pow N
    rw [← pow_mul] at hR kσ kσ'
    have σ0 := mul_ne_zero b0 N0
    obtain ⟨i, li⟩ := exists_iterate_tower_step_le T o oO hO
    obtain ⟨ku, hP⟩ := C.2.2.2 O le oO hO
    have kh : ∀ S f, NoRootOfUnityRoot S → IsFixedAnnihilatedForm O (t ^ a) (s ^ (b * N)) S f → ∀ y ∈ hh p s t V, f y = 0 := fun S f r h y m => padicInt_eq_zero_of_forall_pow_dvd₅ fun j => pPow_dvd_on_shifted_tower T C.1 σ0 r li kV kσ' h j (Hi _ m)
    obtain ⟨y, yO, ey⟩ := ((J O oO).1 _).1 (L1 O oO hO)
    refine ey ▸ kh _ _ (towerWeights_nr (mt (·.of_pow σ0) hq) n) (isFixedAnnihilatedForm_pairing_multiplier_pow J hs ht cm C le hO kσ hR yO (ey ▸ _root_.funext fun z => (em (z ∈ O)).elim (fun zO => ?_)
      fun zO => ((L1 O oO hO).2.1 _ (mt (ku.2 z).1 zO)).trans ((L1 O oO hO).2.1 _ zO).symm) fun f hf => ?_)
    · obtain ⟨m', em⟩ := (t ^ a).surjective m
      rw [Function.comp, L0 O oO, L0 O oO, ← em, show aeval (pz (t ^ a)) P (I O z) ((t ^ a) m') = _ from congrFun (hP _ (((J O oO).1 _).2 ⟨z, zO, rfl⟩)) m', aeval_pullback_apply_eq_sum, aeval_pullback_apply_eq_sum]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
      rw [show ((t ^ a) ^ j) ((t ^ a) m') = (t ^ a) (((t ^ a) ^ j) m') from DFunLike.congr_fun ((Commute.refl (t ^ a)).pow_left j).eq m', (J O oO).2.2.1 _ _ (hasMultiplier_pow ht a) ku]; simp
    · obtain ⟨w, -, rfl⟩ := ((J O oO).1 _).1 hf.1
      rw [(J O oO).2.1, ey, L0 O oO, neg_neg, aeval_pullback_apply_eq_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [kh _ _ nr hf _ (uH j m mH), mul_zero]
  clear_value Λ
  obtain ⟨K, hK⟩ := fq p Y _ V (isClosed_tower_intersection T o) o HV
  obtain ⟨b, b0, kb⟩ := exists_Ke_pow_of_le hs.1 o
  replace kb := kb V le_rfl
  have D : ∀ i (g g' : Y.Q → ℤ_[p]), IsZeroExtendedHom ((nx p s t)^[i] V) g → IsZeroExtendedHom ((nx p s t)^[i] V) g' → (∀ y ∈ K ((nx p s t)^[i] V), g y = 0) → (∀ y ∈ K ((nx p s t)^[i] V), g' y = 0) →
      ∀ y ∈ (nx p s t)^[i] V, ∀ z ∈ (nx p s t)^[i] V, g y * g' z = g z * g' y := fun i g g' h1 h2 k1 k2 y my z mz => by
    obtain ⟨HK, ⟨F, _, _, _, _, _, π, Q, KO, fr⟩, K3, K4, -⟩ := hK _ (Vi i) (isOpen_iterate_tower_step T o i) (Hi i)
    have e := Ke_tower_of_mem_closure T (left_pow_mem_closure_sup b) kb i
    refine forms_proportional_on_free_quotient w1 Q KO fr (continuous_coe_pow hs.1 b) e (fun y => ⟨fun w => ?_, K3 _ (continuous_coe_pow hs.1 b) e (apply_mem_hh_iff T (left_pow_mem_closure_sup b) kb) y⟩) (a := q ^ b) (mt (·.of_pow b0) hq) (fun O le KO' kO => ?_) h1 h2 k1 k2 my mz
    · simpa using K3 _ (continuous_inv_mulAut_of_t2 (continuous_coe_pow hs.1 b)) e.inv (apply_mem_hh_iff T (inv_mem (left_pow_mem_closure_sup b)) kb.inv) _ w
    obtain ⟨N, N0, n, R, nr, hR⟩ := exists_poly_annihilates_unipotent_complement (p := p) (continuous_coe_pow hs.1 b) kO
    have kσ := kO.pow N
    have kσ' := kb.pow N
    have hO := HK.trans KO'
    have OV := le.trans (Vi i)
    refine ⟨N, N0, n, fun g hg kg => ?_⟩
    have nm := ((hK O OV kO.1 hO).2.2.2.2 g hg).2 fun y m => kg y (K4 O le kO.1 hO m)
    rw [← pow_mul] at hR kσ kσ' ⊢
    rw [← pow_mul]
    obtain ⟨y, yO, rfl⟩ := ((J O kO.1).1 _).1 hg
    obtain ⟨ku, -⟩ := C.2.2.2 O OV kO.1 hO
    obtain ⟨k, lk⟩ := exists_iterate_tower_step_le T o kO.1 hO
    refine (isFixedAnnihilatedForm_pairing_multiplier_pow J hs ht cm C OV hO kσ hR yO (_root_.funext fun z => (em (z ∈ O)).elim (fun zO => ?_) fun zO => (hg.2.1 _ (mt (ku.2 z).1 zO)).trans (hg.2.1 _ zO).symm) fun f hf => padicInt_eq_zero_of_forall_pow_dvd₅ fun j => ?_).2.2
    · have := C.2.2.1 z (OV zO)
      rw [Function.comp, ← mul_inv_cancel_left z ((t ^ a) z), hg.2.2 _ zO _ (hO this), kg _ (HK this), add_zero]
    have l1 := (tower_antitone T o (Nat.le_add_left k j)).trans lk
    have o1 := isOpen_iterate_tower_step T o (j + k)
    obtain ⟨g', c1, -⟩ := nm _ l1 o1 (Hi _)
    obtain ⟨y', y1, rfl⟩ := ((J _ o1).1 _).1 c1.2.1
    have c2 := (J O kO.1).2.2.2 _ l1 o1 y' y1
    have := form_eq_zero_of_eq_zero_on_open (isForm_smul_sub_smul hg c2.1 1 1) o1 l1 fun z m => by
      have := fun v w => cj _ v (OV w) z m
      simp [c1.2.2 z this, c2.2.2 z this]
    obtain ⟨w, -, rfl⟩ := ((J O kO.1).1 _).1 hf.1
    rw [(J O kO.1).2.1, show I O y = I O y' by simpa [sub_eq_zero] using this, ← (J O kO.1).2.1]
    exact pPow_dvd_on_shifted_tower T C.1 (mul_ne_zero b0 N0) nr lk kV kσ' hf j y1
  obtain ⟨x, xV, rfl⟩ := ((J V o).1 l).1 hl
  have hμ := L1 V o HV.1
  have : Λ V x = 0 := by_contra fun ne => ne (padicInt_eq_zero_of_forall_pow_dvd₅ fun i => by
    have oi := isOpen_iterate_tower_step T o i
    have hO := L1 _ oi (Hi i)
    obtain ⟨O, le, oO, h', k0⟩ := ((hK _ (Vi i) oi (Hi i)).2.2.2.2 _ hO).1.resolve_right (not_not.2 fun O le oO h' => ⟨_, L2 _ oi O le oO h', L3 O (le.trans (Vi i)) oO h'⟩)
    obtain ⟨j, lj⟩ := exists_iterate_tower_step_le T o oO h'
    have l1 := (tower_antitone T o (Nat.le_add_right j i)).trans lj
    have o1 := isOpen_iterate_tower_step T o (j + i)
    have l2 := l1.trans le
    replace k0 := fun y m => k0 y ((hK O (le.trans (Vi i)) oO h').2.2.2.1 _ l1 o1 (Hi _) m)
    obtain ⟨g, hg, eg⟩ := exists_form_restrict_open hO l2 o1
    obtain ⟨-, ⟨_, _, _, _, _, _, _, -, KO, -⟩, K3, -⟩ := hK _ (Vi (j + i)) o1 (Hi _)
    obtain ⟨_, e⟩ := cor_eq_sum_conj_out (V := V) oi
    have co : ∀ z ∈ (nx p s t)^[i] V, Λ V z = ∑ v : V ⧸ ((nx p s t)^[i] V).subgroupOf V, Λ ((nx p s t)^[i] V) (v.out.1⁻¹ * z * v.out.1) := fun z m => ((L2 V o _ (Vi i) oi (Hi i)).2.2 z fun v w => cj i v w z m).trans (e _ _)
    have pr : ∀ y ∈ (nx p s t)^[j + i] V, ∀ z ∈ (nx p s t)^[j + i] V, Λ V y * g z = Λ V z * g y := fun y my z mz => by
      rw [co y (l2 my), co z (l2 mz), Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      have vV := inv_mem v.out.2
      obtain ⟨g', hg', eg'⟩ := exists_form_restrict_open (isForm_comp_of_isOpenInvariant hO (hasMultiplier_conj_one _).1 (Ke_conj_tower T o vV i)) l2 o1
      have := D _ g' g hg' hg (fun y m => (eg' y (KO m)).symm.trans (k0 _ (K3 _ (hasMultiplier_conj_one _).1 (Ke_conj_tower T o vV _) (apply_mem_hh_iff T (Subgroup.mem_sup_right ⟨_, rfl⟩) (Ke_conj_tower T o vV 0)) y m)))
        (fun y m => (eg y (KO m)).symm.trans (k0 y m)) y my z mz
      simpa [← eg' y my, ← eg' z mz] using this
    have y0 := pow_pPow_mem_tower (p := p) (s := s) (t := t) (j + i) xV
    have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
    have n0 : Λ V (x ^ p ^ (j + i)) ≠ 0 := by rw [Ho_apply_pow hμ xV]; exact mul_ne_zero (by simp [p0]) ne
    have := co _ (l2 y0)
    rw [Finset.sum_congr rfl fun v _ => (eg _ (cj _ _ v.out.2 _ y0)).trans (mul_left_cancel₀ n0 ((pr _ y0 _ (cj _ _ v.out.2 _ y0)).trans
      (congrArg (· * _) (by simpa using congrFun (form_comp_conj hμ (inv_mem v.out.2)) (x ^ p ^ (j + i)))))), ← eg _ y0, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Ho_apply_pow hμ xV, pow_add, mul_comm (p ^ j), pow_mul,
      Ho_apply_pow hO (pow_pPow_mem_tower i xV)] at this
    obtain ⟨k, ek⟩ := ix i
    rw [show Nat.card _ = _ from ek] at this
    refine ⟨k * Λ ((nx p s t)^[i] V) (x ^ p ^ i), mul_left_cancel₀ (pow_ne_zero (i + j) p0) ?_⟩
    push_cast [nsmul_eq_mul] at this
    linear_combination this)
  have fu : ∀ j : ℕ, I V x (((t ^ a) ^ j) m) = I V x m := fun j => congrFun (comp_pow_eq_of_comp_eq (show I V x ∘ ⇑(t ^ a) = I V x by rw [ad, pow_mul]; exact comp_pow_eq_of_comp_eq fl d) j) m
  rw [L0 V o, neg_eq_zero, aeval_pullback_apply_eq_sum] at this
  simp only [fu, ← Finset.sum_mul] at this
  exact (mul_eq_zero.1 this).resolve_left fun o => C.2.1 (by simpa [eval_eq_sum_range] using o)
end ProPGrothendieck.SO.C
