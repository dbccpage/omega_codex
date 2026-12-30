import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Places
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalParameterResInd
open ArtinGalois.Par
open LocalCorrespondence (lf WD)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem res_ex {x y : LocalCorrespondence.LF} {n : ℕ} (e : LocalCorrespondence.Ext x y) (V : WD x n) : ∃ U : WD y n, WD.IsRes e V U := by
  have ho := (WeilDeligneDictionary.Fin1.ovFact _ _ _ _ _ _ (up_over_chosenModel e)).1
  obtain ⟨U, hU⟩ := ((WeilDeligneDictionary.flat y (up e)).2 n).2 (WeilDeligneDictionary.WeilDeligneConjugateParameter.cjW ho ((chosenModel x).fl V)) fun w _ => V.ss _
  refine ⟨U, (res_iff e V U).2 ?_⟩
  show ((up e).fl U).par = _
  rw [hU]
  exact WeilDeligneDictionary.WeilDeligneConjugateParameter.par_conjWeilDeligne ho _

theorem exists_tensor_family₃ (φ ψ : Fam F) : ∃ η, IsTensorFamily₃ φ ψ η := by
  choose U hU using fun v => exists_isTensor₃ (φ.fin v) (ψ.fin v)
  refine ⟨⟨φ.n * ψ.n, U, fun w h => tensorReal (φ.re w h) (ψ.re w h), fun w h => tensorComplex (φ.co w h) (ψ.co w h),
    fun w h => (realDimension_tensor _ _).trans (by rw [realParameterDimension, realParameterDimension, φ.dimR, ψ.dimR]),
    fun w h => (card_tensor_complex _ _).trans (by rw [φ.dimC, ψ.dimC]), ?_⟩, hU, fun _ _ => rfl, fun _ _ => rfl⟩
  filter_upwards [φ.unr, ψ.unr] with v h h' using unramified_of_isTensor (hU v) h h'

theorem ex_dual (φ : Fam F) : ∃ η, Dual φ η := by
  choose U hU using fun v => dual_ex (φ.fin v)
  refine ⟨⟨φ.n, U, fun w h => dualReal (φ.re w h), fun w h => dualComplex (φ.co w h),
    fun w h => (dim_dual_real _).trans (φ.dimR w h), fun w h => (card_dual_complex _).trans (φ.dimC w h), ?_⟩,
    rfl, hU, fun _ _ => rfl, fun _ _ => rfl⟩
  filter_upwards [φ.unr] with v h using unr_dual (hU v) h

theorem ex_add (φ ψ : Fam F) : ∃ η, Add φ ψ η := by
  choose U hU using fun v => sum_ex (n := φ.n + ψ.n) (d := fun b => (cond b φ ψ).n)
    (fun b : Bool => (cond b φ ψ).fin v) (by simp)
  refine ⟨⟨φ.n + ψ.n, U, fun w h => φ.re w h + ψ.re w h, fun w h => φ.co w h + ψ.co w h,
    fun w h => (dim_real_add _ _).trans (by rw [realParameterDimension, realParameterDimension, φ.dimR, ψ.dimR]),
    fun w h => by rw [Multiset.card_add, φ.dimC, ψ.dimC], ?_⟩, hU, fun _ _ => rfl, fun _ _ => rfl⟩
  filter_upwards [φ.unr, ψ.unr] with v h h' using unr_sum (hU v) (fun b => by cases b <;> assumption)

theorem ex_dat (φ : Fam F) : ∃ a, HasDat φ a := by
  refine ⟨fun v m => if h : ∃ w : (lf v).W, LocalCorrespondence.LF.deg w = -(m : ℤ) then (φ.fin v).tr h.choose else 0, ?_⟩
  filter_upwards [φ.unr] with v hv
  intro w m hw _
  have h : ∃ w : (lf v).W, LocalCorrespondence.LF.deg w = -(m : ℤ) := ⟨w, hw⟩
  rw [dif_pos h]
  obtain ⟨-, h0⟩ := (unr_iff _).1 hv
  have := h0 (h.choose⁻¹ * w) (by
    have := h.choose_spec
    simp only [LocalCorrespondence.LF.deg, Subgroup.coe_mul, Subgroup.coe_inv, Prod.snd_mul, Prod.snd_inv, toAdd_mul, toAdd_inv] at *
    omega)
  show Matrix.trace _ = Matrix.trace _
  conv_lhs => rw [show w = h.choose * (h.choose⁻¹ * w) by group, map_mul, this, mul_one]

theorem ex_res (φ : Fam F) : ∃ φ' : Fam K, Res φ φ' := by
  choose e0 he0 using (WeilDeligneDictionary.gExt F K).1
  choose U hU using fun w => res_ex (e0 w) (φ.fin (w.under (𝓞 F)))
  refine ⟨⟨φ.n, U, fun w hw => φ.re (w.comap (algebraMap F K)) (hw.comap _),
    fun w hw => if hv : (w.comap (algebraMap F K)).IsReal then AutomorphicRepresentationsGL.restrictRealParameterToComplex (φ.re _ hv)
      else ArtinGalois.Aut.orient (w.comap (algebraMap F K)) w (φ.co _ (InfinitePlace.not_isReal_iff_isComplex.1 hv)),
    fun w hw => φ.dimR _ _, fun w hw => ?_, ?_⟩, rfl, fun w e he => res_indep (over_f (he0 w) he) (hU w),
    fun _ _ _ => rfl, fun w hw hv => dif_pos hv, fun w hw hv => dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hv)⟩
  · split_ifs with hv
    · rw [card_restrict_real_complex]; exact φ.dimR _ _
    · rw [card_orient]; exact φ.dimC _ _
  · filter_upwards [ae_under φ.unr] with w h using unr_res (hU w) h

theorem ex_ind (φ' : Fam K) : ∃ φ : Fam F, Ind φ' φ := by
  let fi (v : RamanujanSelberg.Pl F) : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := (fib_fin v).fintype
  choose e0 he0 using fun (v : RamanujanSelberg.Pl F) (w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}) => exists_local_ext_over w.2
  choose U hU using fun v => ind_ex (n := Module.finrank F K * φ'.n) (e0 v) (fun w => φ'.fin w.1)
    (by rw [← Finset.sum_mul, sum_deg v (e0 v) (he0 v)])
  refine ⟨⟨Module.finrank F K * φ'.n, U,
    fun v _ => ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
      if h : w.1.IsReal then φ'.re w.1 h else AutomorphicRepresentationsGL.weilInductionComplexReal (φ'.co w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h)),
    fun v _ => ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
      if h : w.1.IsComplex then ArtinGalois.Aut.orient v w.1 (φ'.co w.1 h) else 0,
    fun v hv => ?_, fun v hv => ?_, ?_⟩, fun v ι _ w e he => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · show realParameterDimension _ = _
    rw [dim_real_sum, Finset.sum_congr rfl (g := fun w => w.1.mult * φ'.n) fun w _ => ?_, ← Finset.sum_mul, sum_mult]
    · simp [InfinitePlace.mult, hv]
    · split_ifs with h
      · simp [InfinitePlace.mult, h, realParameterDimension, φ'.dimR]
      · rw [dR_weilInductionComplexReal, φ'.dimC]; simp [InfinitePlace.mult, h]
  · rw [Multiset.card_sum]
    have h2 : 2 * (Module.finrank F K * φ'.n) = 2 * ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, φ'.n := by
      have h3 := sum_mult (K := K) v
      have hv' : ¬ v.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 hv
      have h4 : ∀ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v}, w.1.mult = 2 := fun w => by
        have : ¬ w.1.IsReal := fun h => hv' (w.2 ▸ h.comap _)
        simp [InfinitePlace.mult, this]
      have hm : v.mult = 2 := by simp [InfinitePlace.mult, hv']
      rw [Finset.sum_congr rfl (fun w _ => h4 w), hm, Finset.sum_const, smul_eq_mul] at h3
      rw [Finset.sum_const, smul_eq_mul, ← mul_assoc, ← h3]; ring
    refine (Finset.sum_congr rfl fun w _ => ?_).trans (Nat.eq_of_mul_eq_mul_left two_pos h2).symm
    have hc : w.1.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 fun h =>
      InfinitePlace.not_isReal_iff_isComplex.2 hv (w.2 ▸ h.comap _)
    rw [dif_pos hc, card_orient, φ'.dimC]
  · filter_upwards [ae_over φ'.unr, ae_over (ram_ae (F := F) (K := K))] with v h h'
    refine unr_ind (hU v) (q_gt v) (fun w => ?_) (fun w => ?_) (fun w => h w.1 w.2)
    · rw [(deg_v w.2 (he0 v w)).1, h' w.1 w.2, one_mul]
      exact (deg_v w.2 (he0 v w)).2
    · rw [(deg_v w.2 (he0 v w)).1, h' w.1 w.2, one_mul]
      refine Nat.pos_of_ne_zero fun h0 => ?_
      have := (deg_v w.2 (he0 v w)).2
      rw [h0, pow_zero] at this
      exact absurd this (q_gt w.1).ne'
  · exact ind_indep (fun i => over_f (he0 v (w i)) (he i)) (ind_equiv w (hU v))

theorem tensor_family_unique_and_comm {φ ψ η η' : Fam F} (h : IsTensorFamily₃ φ ψ η) : (IsTensorFamily₃ φ ψ η' ↔ IsLocallyIsomorphicFamily η η') ∧ IsTensorFamily₃ ψ φ η := by
  refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, fun v => isTensor_symm₂ (h.1 v),
    fun w hw => (h.2.1 w hw).trans (tensor_real_comm _ _), fun w hw => (h.2.2 w hw).trans (tensor_complex_comm _ _)⟩
  · obtain ⟨v⟩ := pl (F := F)
    exact family_iso_iff.2 ⟨infinite_eq_of_real_of_complex (fun w hw => (h.2.1 w hw).trans (h'.2.1 w hw).symm)
      (fun w hw => (h.2.2 w hw).trans (h'.2.2 w hw).symm), (h.1 v).1.trans (h'.1 v).1.symm,
      fun v => ((isTensor_iff_par_eq _ _ _).1 (h.1 v)).trans ((isTensor_iff_par_eq _ _ _).1 (h'.1 v)).symm⟩
  · obtain ⟨⟨hr, hc⟩, hn, hv⟩ := family_iso_iff.1 h'
    exact ⟨fun v => (isTensor_iff_par_eq _ _ _).2 ((hv v).symm.trans ((isTensor_iff_par_eq _ _ _).1 (h.1 v))),
      fun w hw => hr ▸ h.2.1 w hw, fun w hw => hc ▸ h.2.2 w hw⟩

theorem tensor_of_family_iso {φ ψ η η' : Fam F} (h : IsLocallyIsomorphicFamily φ ψ) (ht : IsTensorFamily₃ φ η η') : IsTensorFamily₃ ψ η η' := by
  obtain ⟨⟨hr, hc⟩, hn, hv⟩ := family_iso_iff.1 h
  exact ⟨fun v => (isTensor_iff_par_eq _ _ _).2 (hv v ▸ (isTensor_iff_par_eq _ _ _).1 (ht.1 v)),
    fun w hw => hr ▸ ht.2.1 w hw, fun w hw => hc ▸ ht.2.2 w hw⟩

theorem dual_par {φ η : Fam F} : Dual φ η ↔ φ.n = η.n ∧ (∀ v, par (η.fin v) = SymmetricPowerDeduction.Loc.dualP (par (φ.fin v))) ∧
    (∀ w hw, η.re w hw = dualReal (φ.re w hw)) ∧ ∀ w hw, η.co w hw = dualComplex (φ.co w hw) :=
  ⟨fun ⟨h, a, b, c⟩ => ⟨h, fun v => ((dual_iff _ _).1 (a v)).trans (by rw [cast_par]), b, c⟩,
    fun ⟨h, a, b, c⟩ => ⟨h, fun v => (dual_iff _ _).2 ((a v).trans (by rw [cast_par])), b, c⟩⟩

theorem dual_flip {φ η : Fam F} (h : Dual φ η) : Dual η φ := by
  obtain ⟨n, fin, re, co, aR, aC, u⟩ := φ
  obtain ⟨n', fin', re', co', aR', aC', u'⟩ := η
  obtain ⟨h3, a, b, c⟩ := h
  change n = n' at h3
  subst h3
  exact ⟨rfl, fun v => dual_symm (a v), fun w hw => ((congrArg dualReal (b w hw)).trans (dual_dual_real _)).symm,
    fun w hw => ((congrArg dualComplex (c w hw)).trans (dual_dual_complex _)).symm⟩

theorem uni_dual {φ η η' : Fam F} (h : Dual φ η) : (Dual φ η' ↔ IsLocallyIsomorphicFamily η η') ∧ Dual η φ := by
  obtain ⟨hn, a, b, c⟩ := dual_par.1 h
  refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, dual_flip h⟩
  · obtain ⟨hn', a', b', c'⟩ := dual_par.1 h'
    exact family_iso_iff.2 ⟨infinite_eq_of_real_of_complex (fun w hw => (b w hw).trans (b' w hw).symm) (fun w hw => (c w hw).trans (c' w hw).symm),
      hn.symm.trans hn', fun v => (a v).trans (a' v).symm⟩
  · obtain ⟨⟨hr, hc⟩, h3, hv⟩ := family_iso_iff.1 h'
    exact dual_par.2 ⟨hn.trans h3, fun v => (hv v).symm.trans (a v), fun w hw => hr ▸ b w hw, fun w hw => hc ▸ c w hw⟩

theorem uni_ind {φ' : Fam K} {φ ψ : Fam F} (h : Ind φ' φ) : Ind φ' ψ ↔ IsLocallyIsomorphicFamily φ ψ := by
  let fi (v : RamanujanSelberg.Pl F) : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := (fib_fin v).fintype
  choose e0 he0 using fun (v : RamanujanSelberg.Pl F) (w : {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}) => exists_local_ext_over w.2
  have H := fun v => h.1 v {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} (Equiv.refl _) (e0 v) (he0 v)
  constructor
  · intro h'
    have H' := fun v => h'.1 v {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} (Equiv.refl _) (e0 v) (he0 v)
    obtain ⟨v⟩ := pl (F := F)
    exact family_iso_iff.2 ⟨infinite_eq_of_real_of_complex (fun w hw => (h.2.1 w hw).trans (h'.2.1 w hw).symm)
      (fun w hw => (h.2.2 w hw).trans (h'.2.2 w hw).symm), (H v).1.trans (H' v).1.symm,
      fun v => ((ind_iff _ _ _).1 (H v)).trans ((ind_iff _ _ _).1 (H' v)).symm⟩
  · intro h'
    obtain ⟨⟨hr, hc⟩, hn, hv⟩ := family_iso_iff.1 h'
    exact ⟨fun v ι _ w e he => (ind_iff _ _ _).2 ((hv v).symm.trans ((ind_iff _ _ _).1 (h.1 v ι w e he))),
      fun w hw => hr ▸ h.2.1 w hw, fun w hw => hc ▸ h.2.2 w hw⟩

theorem uni_res {φ : Fam F} {φ' ψ' : Fam K} (h : Res φ φ') : Res φ ψ' ↔ IsLocallyIsomorphicFamily φ' ψ' := by
  obtain ⟨n, fin, re, co, aR, aC, u⟩ := φ
  obtain ⟨n', fin', re', co', aR', aC', u'⟩ := φ'
  obtain ⟨m, fin'', re'', co'', aR'', aC'', u''⟩ := ψ'
  obtain ⟨h3, a, b, c, d⟩ := h
  change n = n' at h3
  subst h3
  constructor
  · rintro ⟨h4, a', b', c', d'⟩
    change n = m at h4
    subst h4
    refine ⟨infinite_eq_of_real_of_complex (fun w hw => ?_) (fun w hw => ?_), rfl, fun w => ?_⟩
    · exact (b w hw (hw.comap _)).trans (b' w hw (hw.comap _)).symm
    · by_cases hv : (w.comap (algebraMap F K)).IsReal
      · exact (c w hw hv).trans (c' w hw hv).symm
      · have hv' := InfinitePlace.not_isReal_iff_isComplex.1 hv
        exact (d w hw hv').trans (d' w hw hv').symm
    · obtain ⟨e, he⟩ := (WeilDeligneDictionary.gExt F K).1 w
      exact res_uniq e (a w e he) (a' w e he)
  · rintro ⟨⟨hr, hc⟩, h4, hv⟩
    change n = m at h4
    change re' = re'' at hr
    change co' = co'' at hc
    subst h4 hr hc
    exact ⟨rfl, fun w e he => res_cong e ((iso_iff _ _).2 rfl) (hv w) (a w e he), b, c, d⟩

end ArtinGaloisProofs.LocalParameterResInd
