import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.AmplenessDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.FunctionalEquation.GaloisInvariance
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}
  {k : Type} [Field k] {x : Pt X k}

theorem SliceFunctionalEquation.exists_anticyclotomic_arc_ramified {S V T : KuriharaNumbers.KuriharaLevel D.K} (h : S.S ⊆ V.S) (j : (ed S).𝔸 X.Λ →+* O) (le : V ≤ T) (st : IsStable D.Kc T.S) {q : D.Probe}
    (m : q.w ∈ T.S) {F : Cl D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p]} (hF : F (cl _ _ q.τ) = .ofAdd 1) :
    ∃ J, (tw le_rfl h j).IsArc (tw le_rfl (subset_refl T.S) J) (fun _ : Unit => q.toMarked) 1 0 := by
  obtain ⟨l, hl⟩ := exists_anti st F
  obtain ⟨c, hc⟩ := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (Nat.coprime_two_right.2 D.p_odd))).exists_left_inv
  have τ : cl D.K.toSubgroup T.S (D.cK q.τK) = (cl _ _ q.τK)⁻¹ := by
    rw [cl_coe, cl_coe, eq_inv_iff_mul_eq_one, ← map_mul]; exact D.map_N _ q.c_τ
  have φ : tt D T.S q.φ = 1 := by
    have := D.map_N (D.toT T.S) (x := D.cK q.φK * q.φK⁻¹) q.c_φ
    rw [map_mul, map_inv, D.toT_cK_eq_inv, ← sq, pow_eq_one_iff_left two_ne_zero, inv_eq_one] at this
    exact (tt_eq _).trans this
  obtain ⟨J, J1, J2, J3⟩ := deform le_rfl h j (h.trans le) le (subset_refl T.S) (fun _ : Unit => q.isDeep.isTau.1.2)
    (fun _ => ⟨(Aux.mulHom (.mulLeft c) (continuous_const.mul continuous_id)).comp l, show c * (l (tt D T.S q.τ)).toAdd = 1 by
      rw [hl _ q.isDeep.isTau.1.2, ← q.coe_τK, ← D.coe_conj_complexConjugation, τ, map_inv, q.coe_τK, hF]; simpa [one_add_one_eq_two] using hc, by simp⟩) 1
  refine ⟨J, isArc le J1 J2 (fun _ => m) (fun i => by rw [J3 i]; simp) fun _ => ?_⟩
  rw [twistCharacter_eq_iwasawa_of _ _ _ q.isDeep.isFrob.1, φ, MonoidHom.map_one, RingHom.map_one, RingHom.map_one]; simp

open SliceFunctionalEquation in
theorem Meas.Laws.kur_toMarked_univ_eq_zero (hM : M.Laws) (sg : M.Sign) (a : x.Anti) (n : x.Near) (q : D.Probe) (t b) :
    (M.sys t b .K).kurihara₂ x.tw (fun _ : Unit => q.toMarked) .univ = 0 := by
  have h := hM.through_K (z := fun _ : Unit => q.toMarked) (b := b) (fun _ => hM.passes_toMarked_of_ch_eq_one n (a.thru {q} q (by simp))) (fun _ _ _ => rfl)
    (fun _ _ => (D.mem_Kω.1 (D.K1_le_Kω q.φ_mem_K1)).2) t
  obtain ⟨S, le, j, e⟩ := anti_iff.1 a
  obtain ⟨V, k0, (l : V.lv ≤ x.T.lv), dV⟩ := SliceFunctionalEquation.exists_deep_sliceModulus S le x.T.R_subset
  rw [show x.tw = (tw le_rfl k0 j).raise l from (congrArg (KuriharaNumbers.BoundaryTwist.mk _) e).trans (tw_raise le_rfl k0 j l).symm] at h ⊢
  replace h := KuriharaNumbers.Sym.through_of_raise h ((hM.normRel t b _ fun _ => rfl).mono V.ramifiedPlaces_subset_sliceModulus) (hM.kuriharaRichHypotheses_base (L := .K) _ V.R_subset (fun _ => rfl) t)
  rw [h.kuriharaNumber_raise l fun _ => x.T.auxiliaryPrime_notMem_sliceModulus q]
  refine mul_eq_zero_of_right _ ?_
  let U := KuriharaNumbers.BoundaryExpansions.add V.lv fun _ : Unit => q.toMarked
  have m : q.w ∈ U.S := KuriharaNumbers.BoundaryExpansions.mem_add (Q := fun _ : Unit => q.toMarked) ()
  obtain ⟨A, fA, onto, -, un⟩ := SliceFunctionalEquation.exists_aux hM ⟨V, j.comp (pr X le_rfl k0)⟩ (V := U) KuriharaNumbers.BoundaryExpansions.le_add
  obtain ⟨T, hT⟩ : ∃ T : KuriharaNumbers.KuriharaLevel D.K, T.S = U.S ∪ A := ⟨⟨_, U.level.union (fA.1.mono D.setting_le_conjugationFixedField)⟩, rfl⟩
  have all : ∀ w ∈ T.S, D.c • w ∈ T.S ∧ (w ∉ pPlaces p → w.IsDeep D.K) ∧ (G.Inert D.toR D.K w → w ∈ q.w.prime D.K) := by
    rw [hT, ← KuriharaNumbers.BoundaryExpansions.add_S, Set.iUnion_const]
    rintro w ((m | m) | m)
    · exact ⟨.inl (.inl (V.cStable w m)), dV w m, fun i => ((V.good w m (D.c_notMem_prime_of_mem_pPlaces · i)).c_notMem_prime i).elim⟩
    · exact ⟨.inl (.inr (G.Fld.tr ((G.Fld.nm_of_mem_Kc₂ D.conjugation_mem_conjugationFixedField).prime m) (open G G.Can in probe_line_and_inert q .K).2)),
        fun _ => let ⟨g, m, e⟩ := m; e ▸ q.isDeep.deep.smul m, fun _ => m⟩
    · exact ⟨.inr (fA.1.stable _ D.conjugation_mem_conjugationFixedField w m), fun _ => (fA.2 w m).2, fun i => ((fA.2 w m).1.c_notMem_prime i).elim⟩
  have le : V.lv ≤ T := fun _ m => hT.ge (.inl (.inl m))
  have d : G.DeepLevel D.toR D.K T.S := ⟨T.level, V.R_subset.trans le, fun w m => (all w m).1, fun w m => (all w m).2.1⟩
  obtain ⟨F, hF⟩ := onto.free _ h.base.deep (fun _ => m) h.base.inj T.level.stable (fun _ m => hT.ge (.inr m)) fun _ => hT.ge (.inl m)
  obtain ⟨J, arc⟩ := exists_anticyclotomic_arc_ramified k0 j le (d.cStable.isStable T.level.stable) (hT.ge (.inl m))
    (F := (IsFiniteZpModule.coord (Sum.inl ())).comp F) (by simp [(hF ()).1])
  have z := (Expansion.Lead.coeff (h.val_arc arc)).symm
  rw [show (M.sys t b .K).val (tw le_rfl (subset_refl T.S) J) = 0 from
    (congrArg J (.trans (by unfold pr; congr 2; exact DFunLike.ext _ _ (cl_all fun _ => hom_cl _ _))
      (sg t b T q d (hT.ge (.inl m)) (fun w m => (all w m).2.2) (ed T) (Lead.isHom_of D.B le_rfl _ fun _ _ _ _ => rfl)))).trans J.map_zero,
    map_zero, Expansion.form_eq_single _ .univ (by simp) (by simp)] at z
  simpa [Expansion.mono] using ((un (T.S \ U.S) (fun _ m => (hT.le m.1).resolve_left m.2) t b).mul (KuriharaNumbers.BoundaryExpansions.cof_unit h .univ)).mul_right_eq_zero.1 z

theorem Meas.Laws.kur_inl_add_kur_inr_eq_zero (hM : M.Laws) (fl : M.Flips) (a : x.Anti) (n : x.Near) {z : σ → Marked p} (h : IsPairs x.T z)
    (ps : ∀ i, x.Passes (z i)) (om : ∀ i, D.ω (z i).φ = 1) {t b} (r : (M.sys t b .K).val x.tw ≠ 0) (i) :
    (M.sys t b .K).kurihara₂ x.tw (pairs D z) {.inl i} + (M.sys t b .K).kurihara₂ x.tw (pairs D z) {.inr i} = 0 := by
  have th := hM.through_K (b := b) (hM.passes_pairs a ps) h.distinct (fun _ => by simp [pairs, om]) t
  obtain ⟨S, le, j, e⟩ := SliceFunctionalEquation.anti_iff.1 a
  rw [show x.tw = SliceFunctionalEquation.tw le_rfl le j from congrArg (KuriharaNumbers.BoundaryTwist.mk _) e] at th r ⊢
  have cc (Z g) := System.cl_conj (S := Z) (D.N_le_K D.c_sq) g
  simp only [mul_assoc, mul_inv_rev] at cc
  have := SliceFunctionalEquation.poly_flip hM (L := .K) le j x.T.R_subset (fun _ => rfl) (fun _ m _ => D.conj_mem_K (D.basicData_Kc_le_F m)) (fl t b) th r.isUnit
    (SliceFunctionalEquation.fine_pairs h.good h.deep).1.stable (fun i => (th.base.deep i).deep) (Equiv.sumComm σ σ).toEmbedding
    (fun T i => by cases i <;> simp [pairs, mul_assoc, cc]) {.inl i}
  rw [KuriharaNumbers.Sys.poly, KuriharaNumbers.Sys.poly, mul_left_comm, r.isUnit.ringInverse.mul_right_inj, Finset.card_singleton, pow_one, neg_one_mul] at this
  exact add_eq_zero_iff_eq_neg'.2 this

end ArtinSoluble.L.SliceTheory
