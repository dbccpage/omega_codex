import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part17

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_continuous_transfer_prod {G A I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommGroup A] [TopologicalSpace A] [ContinuousMul A] [Fintype I]
    (C : Subgroup G) (o : IsOpen (C : Set G)) (φ : C →* A) (cφ : Continuous φ) (t : I → G) (b : Function.Bijective fun i => (t i : G ⧸ C)) :
    ∃ e : G →* A, Continuous e ∧ ∀ d, ∃ (π : Equiv.Perm I) (c : I → C), (∀ i, d * t i = t (π i) * c i) ∧ e d = ∏ i, φ (c i) := by
  let E := Equiv.ofBijective _ b
  let π : G → Equiv.Perm I := fun d => (E.trans (MulAction.toPerm d)).trans E.symm
  have h1 : ∀ d i, (t (π d i) : G ⧸ C) = (d * t i : G) := fun d i => E.apply_symm_apply _
  have h2 : ∀ a d i, π (a * d) i = π a (π d i) := fun a d i => by simp [π, mul_smul]
  let c : G → I → C := fun d i => ⟨(t (π d i))⁻¹ * (d * t i), QuotientGroup.eq.1 (h1 d i)⟩
  have := QuotientGroup.discreteTopology o
  refine ⟨MonoidHom.mk' (fun d => ∏ i, φ (c d i)) fun a d => ?_, continuous_finsetProd _ fun i _ => cφ.comp (Continuous.subtype_mk ?_ _), fun d => ⟨π d, c d, fun i => by simp [c], rfl⟩⟩
  · rw [← Equiv.prod_comp (π d) fun i => φ (c a i), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← map_mul]
    exact congrArg φ (Subtype.ext (by simp [c, h2, mul_assoc]))
  · have k : Continuous fun d : G => t (E.symm ((d * t i : G) : G ⧸ C)) :=
      (continuous_of_discreteTopology (f := fun q : G ⧸ C => t (E.symm q))).comp (QuotientGroup.continuous_mk.comp (continuous_mul_const (t i)))
    exact k.inv.mul (continuous_id.mul continuous_const)
theorem exists_subgroups_bijective_pow_quotient {G : Type} [Group G] {U O N V : Subgroup G} {σ : G} {n : ℕ} (hσ : σ ∈ U) (nN : (N.subgroupOf U).Normal) (NO : N ≤ O) (OV : O ≤ V) (VU : V ≤ U) (sn : σ ^ n ∈ N)
    (dv : ∀ i, σ ^ i ∈ V → n ∣ i) (n0 : n ≠ 0) : ∃ (C P : Subgroup G) (h : σ ∈ P), O.normalCore ≤ C ∧ N ≤ C ∧ C ≤ O ∧ C ≤ P ∧ P ≤ U ∧
      Function.Bijective fun i : Fin n => ((⟨σ, h⟩ ^ i.1 : P) : P ⧸ C.subgroupOf P) := by
  let C : Subgroup G := ⟨⟨⟨{d | ∀ u ∈ U, u * d * u⁻¹ ∈ O}, fun {a b} h k u m => by simpa [mul_assoc] using mul_mem (h u m) (k u m)⟩, fun u _ => by simp⟩,
    fun {a} h u m => by simpa [mul_assoc] using inv_mem (h u m)⟩
  have cj : ∀ u ∈ U, ∀ d ∈ C, u * d * u⁻¹ ∈ C := fun u m d h w k => by simpa [mul_assoc] using h (w * u) (mul_mem k m)
  have CO : C ≤ O := fun d h => by simpa using h 1 (one_mem _)
  have NC : N ≤ C := fun d h u m => NO (nN.conj_mem ⟨d, VU (OV (NO h))⟩ h ⟨u, m⟩)
  let P : Subgroup G := ⟨⟨⟨{d | ∃ i : ℤ, ∃ c ∈ C, d = σ ^ i * c}, by
      rintro _ _ ⟨i, a, h, rfl⟩ ⟨j, b, k, rfl⟩
      exact ⟨i + j, _, mul_mem (cj _ (zpow_mem hσ (-j)) a h) k, by group⟩⟩, ⟨0, 1, one_mem _, by simp⟩⟩, by
      rintro _ ⟨i, a, h, rfl⟩
      exact ⟨-i, _, cj _ (zpow_mem hσ i) _ (inv_mem h), by group⟩⟩
  have lt : ∀ i j : Fin n, i ≤ j → (σ ^ i.1)⁻¹ * σ ^ j.1 ∈ C → i = j := fun i j l h => by
    have l' : i.1 ≤ j.1 := l
    have := j.2
    have k : n ∣ j.1 - i.1 := dv _ (OV (CO (by rwa [show σ ^ j.1 = σ ^ i.1 * σ ^ (j.1 - i.1) by rw [← pow_add, Nat.add_sub_cancel' l'], inv_mul_cancel_left] at h)))
    have := Nat.eq_zero_of_dvd_of_lt k (by omega)
    exact Fin.ext (by omega)
  refine ⟨C, P, ⟨1, 1, one_mem _, by simp⟩, fun d h u _ => h u, NC, CO, fun d h => ⟨0, d, h, by simp⟩, ?_, fun i j h => ?_, fun q => ?_⟩
  · rintro _ ⟨i, a, h, rfl⟩
    exact mul_mem (zpow_mem hσ i) (VU (OV (CO h)))
  · rcases le_total i j with l | l
    · exact lt i j l (by have := QuotientGroup.eq.1 h; exact this)
    · exact (lt j i l (by have := QuotientGroup.eq.1 h.symm; exact this)).symm
  · obtain ⟨⟨_, i, a, h, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q
    have z : (n : ℤ) ≠ 0 := by exact_mod_cast n0
    have u1 := Int.emod_nonneg i z
    have u2 := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega)
    refine ⟨⟨(i % n).toNat, by omega⟩, QuotientGroup.eq.2 ?_⟩
    change (σ ^ (i % n).toNat)⁻¹ * (σ ^ i * a) ∈ C
    have : σ ^ i = σ ^ (i % n).toNat * (σ ^ n) ^ (i / n) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_add, Int.toNat_of_nonneg u1, Int.emod_add_mul_ediv]
    rw [this, mul_assoc, inv_mul_cancel_left]
    exact mul_mem (zpow_mem (NC sn) _) h
theorem towerTracesLemma_of (lu : SmoothLayersFormModPower) : TowerTracesLemma := by
  intro p _ Y T v D ζ U s na vc hζ sm K N V n w r c σ hσ nK nN KN VU sn dv n0 hw ξ ⟨O, e, NO, OV, ⟨_, ce, ek⟩, ld⟩
  obtain ⟨-, l1, l2, -⟩ := lu p Y T v D ζ U s na vc hζ sm
  obtain ⟨⟨s₀, s1⟩, -⟩ := l2 O (OV.trans VU)
  have ku := fun m => ((lu p Y T v D ζ O s₀ na vc hζ s1).2.2.2 e m ce).1
  obtain ⟨C, P, hP, oC, NC, CO, CP, PU, b⟩ := exists_subgroups_bijective_pow_quotient hσ nN NO OV VU sn dv n0
  have := Subgroup.quotient_finite_of_isOpen _ O.isOpen
  have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have o1 : IsOpen (C : Set Y.Q) := Subgroup.isOpen_mono oC (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (O.toSubgroup.normalCore_isClosed O.isClosed))
  let P' : OpenSubgroup Y.Q := ⟨P, Subgroup.isOpen_mono CP o1⟩
  let ι : C.subgroupOf P →* O.toSubgroup := (P.subtype.comp (C.subgroupOf P).subtype).codRestrict _ fun d => CO d.2
  obtain ⟨e', ce', he⟩ := exists_continuous_transfer_prod (C.subgroupOf P) (o1.preimage continuous_subtype_val) (e.comp ι)
    (ce.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) _ b
  obtain ⟨⟨s', s2⟩, -⟩ := l2 P' PU
  have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero n0⟩
  have r0 : 0 ≤ r := ((w i0).nonneg _).trans (ld i0).1
  have c0 : 0 < c * r := by
    obtain ⟨m, h⟩ := (ld i0).2.2.exists
    obtain ⟨y, k⟩ := ku m
    exact ((w i0).nonneg _).trans_lt (h y k)
  refine ⟨P', e', sup_le (NC.trans CP) ((Subgroup.zpowers_le).2 hP), PU, ⟨KN.trans (NC.trans CP), ce', fun d h => ?_⟩, fun _ => ⟨?_, ce', ?_⟩⟩
  · obtain ⟨π, a, h1, h2⟩ := he d
    rw [h2]
    refine Finset.prod_eq_one fun i _ => ek _ ?_
    have k : (σ ^ i.1)⁻¹ * d.1 * σ ^ i.1 ∈ K := nK.conj_mem' ⟨d.1, PU d.2⟩ h ⟨σ ^ i.1, pow_mem hσ _⟩
    have h3 : d.1 * σ ^ i.1 = σ ^ (π i).1 * (a i).1.1 := congrArg Subtype.val (h1 i)
    have : i = π i := b.1 (QuotientGroup.eq.2 (by
      change (σ ^ i.1)⁻¹ * σ ^ (π i).1 ∈ C
      have := mul_mem (NC (KN k)) (inv_mem (show (a i).1.1 ∈ C from (a i).2))
      rwa [mul_assoc _ d.1, h3, mul_assoc, mul_inv_cancel_right] at this))
    rw [mul_assoc, h3, ← this, inv_mul_cancel_left] at k
    exact k
  · exact Finset.sum_induction _ (v · ≤ r) (fun a b h k => (na a b).trans (max_le h k)) (by simpa using r0) fun q _ => (hw q ξ).symm.trans_le (ld q).1
  have sl : ∀ a : Fin n → T.KK, (∀ q, v (a q) < c * r) → v (∑ q, a q) < c * r := fun a h =>
    Finset.sum_induction a (v · < c * r) (fun a b h k => (na a b).trans_lt (max_lt h k)) (by simpa using c0) fun q _ => h q
  have vp : v (p : T.KK) < 1 := by
    rw [← map_natCast (algebraMap (Qb p) T.KK), vc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have ev := ((tendsto_pow_atTop_nhds_zero_of_lt_one (v.nonneg _) vp).mul_const (v (D s'))).eventually_lt_const (show 0 * v (D s') < c * r by simpa using c0)
  filter_upwards [eventually_all.2 fun j => (ld j).2.2, ev] with m ld ev y' k'
  obtain ⟨y, k⟩ := ku m
  have y0 : ∀ q : Fin n, T.af (σ ^ q.1) y ≠ 0 := fun q => (map_ne_zero _).2 k.1
  have Y0 := Finset.prod_ne_zero_iff.2 fun q (_ : q ∈ Finset.univ) => y0 q
  obtain ⟨g, rfl⟩ : ∃ g, y' = g * ∏ q : Fin n, T.af (σ ^ q.1) y := ⟨_, (div_mul_cancel₀ _ Y0).symm⟩
  have w0 := left_ne_zero_of_mul k'.1
  have sa : ∀ d (c : Qb p) z, T.af d (c • z) = c • T.af d z := fun d c z => by rw [Algebra.smul_def, map_mul, T.lin.1, Algebra.smul_def]
  have fw : ∀ d ∈ P, T.af d g = g := fun d h => by
    have a := k'.2 ⟨d, h⟩
    obtain ⟨π, x, h1, h2⟩ := he ⟨d, h⟩
    have b : ∀ q : Fin n, T.af d (T.af (σ ^ q.1) y) = ζ m ^ (e.comp ι (x q)).toAdd.appr m • T.af (σ ^ (π q).1) y := fun q => by
      have h3 : d * σ ^ q.1 = σ ^ (π q).1 * (ι (x q)).1 := congrArg Subtype.val (h1 q)
      rw [← sa, MonoidHom.comp_apply, ← k.2, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, h3]
    rw [map_mul, map_prod, Finset.prod_congr rfl fun q _ => b q, Finset.prod_smul, ← pow_appr_prod_eq_prod_pow_appr (hζ m).1.pow_eq_one, mul_smul_comm, ← h2,
      Equiv.prod_comp π fun q => T.af (σ ^ q.1) y] at a
    exact mul_right_cancel₀ Y0 (smul_right_injective _ (pow_ne_zero _ ((hζ m).1.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))) a)
  have dw := (s2.2.2.2.2 g (IntermediateField.subset_adjoin _ _ fun d h => fw d h)).2
  rw [mul_div_assoc, logDeriv_mul_prod_eq_add_sum D _ y0 w0, mul_add, add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (na _ _).trans_lt (max_lt (lt_of_le_of_lt ?_ ev) (sl _ fun q => ?_))
  · rw [map_mul, map_pow, map_div₀]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (v.pos w0)).2 dw) (by positivity)
  · convert (hw q _).symm.trans_lt (ld q y k)
    rw [l1 _ (pow_mem hσ _)]
    simp only [map_sub, map_mul, map_div₀, map_pow (T.af _), map_natCast, mul_div_assoc]
end ProPGrothendieck.CurveTowers.T.K
