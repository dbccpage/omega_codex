import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.EulerFactors.Roots
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.EulerFactors.Twist
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Specialisation
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}
  {x : Pt X O} {η η' : 𝔾 p → O} {W W' : ι → PlaceAboveAuxiliaryPrime D} {L : Fld D} {b : Bool}

theorem SliceModulus.ramifiedPlaces_subset_sliceModulus (T : SliceModulus D) : D.pR ⊆ T.S := Set.union_subset T.lv.level.2 T.R_subset

theorem SliceModulus.auxiliaryPrime_notMem_sliceModulus (T : SliceModulus D) (q : D.Probe) : q.w ∉ T.S := fun h => q.not_good (T.good _ h q.notMem_pPlaces)

theorem PlaceAboveAuxiliaryPrime.notMem (z : PlaceAboveAuxiliaryPrime D) (T : SliceModulus D) : z.w ∉ T.S := mt (T.lv.level.stable.smul_mem_iff z.2.2).1 (T.auxiliaryPrime_notMem_sliceModulus z.1)

theorem PlaceAboveAuxiliaryPrime.isDeep_mark (z : PlaceAboveAuxiliaryPrime D) {L : LimitField p} (le : L ≤ D.K) (u : z.w.Unram D.K L) : (z.mark L).IsDeep L :=
  have d := z.1.isDeep.conj (L := D.K.toSubgroup) (Place.Aux.conj_iff z.2.2)
  { moving := d.moving, deep := d.deep.mono le, isFrob := (congrArg (z.w.IsFrob L) conj_pow).mp (d.isFrob.pow le u)
    isTau := ⟨⟨d.isTau.1.1, u d.isTau.1⟩, fun s e => d.isTau.2 s ⟨e.1, le e.2⟩⟩ }

theorem PlaceAboveAuxiliaryPrime.mark_conj {z z' : PlaceAboveAuxiliaryPrime D} {L : LimitField p} {g} (hg : g ∈ D.K) (n : ∀ x ∈ L, g * x * g⁻¹ ∈ L) (e : z'.1 = z.1) (w : g • z.w = z'.w) :
    z'.mark L = ⟨g • z.w, g * (z.mark L).τ * g⁻¹, g * (z.mark L).φ * g⁻¹⟩ := by
  have key : ∀ x ∈ z.1.w.D ⊓ D.K.toSubgroup, z'.2.1 * x * z'.2.1⁻¹ = g * (z.2.1 * x * z.2.1⁻¹) * g⁻¹ := fun x m => by
    have := z.1.isDeep.deep.commute (g := z'.2.1⁻¹ * (g * z.2.1)) ⟨Place.mem_D.2 (by
      rw [mul_smul, mul_smul, inv_smul_eq_iff]; simpa only [PlaceAboveAuxiliaryPrime.w, e] using w), (z'.2⁻¹ * (⟨g, hg⟩ * z.2)).2⟩ m
    conv_lhs => rw [← this.mul_inv_cancel]
    group
  have d := z.1.isDeep
  refine Marked.ext w.symm ?_ ?_ <;> rw [PlaceAboveAuxiliaryPrime.mark, e, ← w, G.PlaceDescent.deg_smul (fun _ => D.conj_mem_K (D.K_le_F hg)) n]
  exacts [key _ ⟨Place.I_le_D _ d.isTau.1.1, d.isTau.1.2⟩, key _ (Subgroup.pow_mem _ (Subgroup.mem_inf.2 ⟨d.isFrob.mem_D, d.isFrob.1⟩) _)]

theorem PlaceAboveAuxiliaryPrime.mark_of_split {z : PlaceAboveAuxiliaryPrime D} {L : LimitField p} (h : z.w.Split D.K L) : z.mark L = (z.2 : 𝔾 p) • z.1.toMarked := by
  rw [PlaceAboveAuxiliaryPrime.mark, G.PlaceDescent.deg_eq_one.2 h, pow_one]

theorem Pt.Anti.exists_hom (h : x.Anti) : ∃ S ⊆ x.T.S, ∃ a : D.T S →* O, ∀ g : D.GK, x.tw.ch g = a (D.toT S g) := by
  obtain ⟨S, le, j, e⟩ := h
  refine ⟨S.S, le, (j.comp (algebraMap (Iwasawa X.Λ (D.T S.S)) _)).toMonoidHom.comp (Iwasawa.of _), fun g =>
    (RingHom.congr_fun e _).trans (congrArg j ((Edge.map_algebraMap ..).trans (congrArg _ ?_)))⟩
  rw [Iwasawa.mapCoeff_of, Iwasawa.push_of]
  exact congrArg _ (congrArg (D.classGroupToMinusQuotient S.S) ((System.map_cl le g.1).trans (cl_of_mem g.2)))

theorem Pt.Anti.character_conj_mul_eq_one_of_anticyclotomic (h : x.Anti) {g} (hg : g ∈ D.K) : x.tw.ch (D.c * g * D.c⁻¹) * x.tw.ch g = 1 := by
  obtain ⟨S, -, a, e⟩ := h.exists_hom
  rw [show x.tw.ch (D.c * g * D.c⁻¹) = _ from e (D.cK ⟨g, hg⟩), e ⟨g, hg⟩, ← map_mul, D.toT_cK_eq_inv, inv_mul_cancel, map_one]

theorem Pt.Anti.thru (h : x.Anti) (Q) : x.Thru Q := fun q _ => by
  obtain ⟨S, le, a, e⟩ := h.exists_hom
  exact (e q.φK).trans (by rw [q.toT_eq_one_of_mem_decomposition (fun m => x.T.auxiliaryPrime_notMem_sliceModulus q (le m)) q.isDeep.isFrob.mem_D, map_one])

theorem Gen.near (y : Gen X) : y.x.Near := fun a h => (y.V.isUnit_iff _).2 (mt (y.axis a).1 h)

theorem at_K {L : BundledLayer D.toR} (s : L.Splits Q) (h : x.Thru Q) (b) : At b .K x 1 (lnK Q) :=
  ⟨fun _ => rfl, fun _ _ => inf_le_right, KuriharaNumbers.KuriharaLevel.isFin_one, fun q => h _ q.2, by simpa only [lnK, PlaceAboveAuxiliaryPrime.w, OneMemClass.coe_one, one_smul] using s.linesK.distinct⟩

theorem at_L {L : BundledLayer D.toR} (s : L.Splits Q) (h : x.Thru Q) (u : UnramOutside D.K L.U x.T.S) : At false (.of L) x 1 (layerLine L Q) :=
  ⟨nofun, u, KuriharaNumbers.KuriharaLevel.isFin_one, fun q => h _ q.1.2, s.lines.distinct⟩

theorem At.map (h : At b L x η W) (j : O →+* O') : At b L (x.map j) (j ∘ η) W :=
  ⟨h.1, h.2, h.3.map j, fun i => (congrArg j (h.4 i)).trans j.map_one, h.5⟩

theorem At.raise (h : At b L x η W) {T} (le : x.T ≤ T) : At b L (x.raise le) η W :=
  ⟨h.1, fun w n => h.2 w fun m => n (le m), h.3.mono (T' := T.lv.res L.le_K) le, fun i => (SliceEulerFactors.ch_raise_eq x.tw le (W i).1.isDeep.isFrob.1).trans (h.4 i), h.5⟩

theorem At.comp (h : At b L x η W) {e : κ → ι} (inj : Injective e) : At b L x η fun i => W (e i) :=
  ⟨h.1, h.2, h.3, fun _ => h.4 _, fun _ _ m => inj (h.5 _ _ m)⟩

theorem At.isDeep (h : At b L x η W) (i) : ((W i).mark L.U).IsDeep L.U := (W i).isDeep_mark L.le_K (h.unram _ ((W i).notMem _))

theorem At.coef_to (h : At b L x η W) : (x.to L η).coef = x.tw.coef := (KuriharaNumbers.BoundaryTwist.coef_mul (x := x.tw.res L.le_K) h.fin).trans (SliceEulerFactors.coef_res ..)

theorem At.ch_to_eq_mul (h : At b L x η W) {g} (m : g ∈ L.U) : (x.to L η).ch g = x.tw.ch g * η g := by
  rw [SliceEulerFactors.twistCharacter_mul (x := x.tw.res L.le_K) h.fin m, SliceEulerFactors.twistCharacter_res _ _ m]

theorem At.ch_to_mark_eq (h : At b L x η W) (i) : (x.to L η).ch ((W i).mark L.U).φ = η ((W i).mark L.U).φ := by
  rw [h.ch_to_eq_mul (h.isDeep i).isFrob.1, show x.tw.ch ((W i).mark L.U).φ = _ from SliceEulerFactors.twistCharacter_conj _ (W i).2.2 _, SliceEulerFactors.twistCharacter_pow _ (W i).1.isDeep.isFrob.1, h.thru,
    one_pow, one_mul]

theorem At.to_map (h : At b L x η W) (j : O →+* O') : (x.map j).to L (j ∘ η) = (x.to L η).map j := (KuriharaNumbers.BoundaryTwist.mul_map (x := x.tw.res L.le_K) h.fin j).symm

theorem Meas.sys_H_deep {q : Marked p} (h : q.IsDeep L.U) (hb : b = true → D.ω q.φ = 1) (t) : (M.sys t b L).H q.w = M.H L q.w := by
  refine (D.eulerPoly_congr (ψ := ⟨q.φ, L.le_K h.isFrob.1⟩) h.deep.1.not_mem_pPlaces (D.isFrob_someFrob _ _ _) h.isFrob _ _).trans ?_
  rw [D.eulerPoly_deep (h.deep.2 ⟨h.isFrob.mem_D, h.isFrob.1⟩)]
  cases b <;> simp_all [R.Setting.branch]

theorem Meas.Laws.cyclo (hM : M.Laws) {w} (hw : w ∉ D.pR) (t b L) : SliceEulerFactors.Cyclo ((M.sys t b L).H w) := fun _ _ _ _ h _ => SliceEulerFactors.torsion hM h hw

theorem SliceEulerFactors.eventually_ne {G H : Type} [Group G] [CommGroup H] [IsMulTorsionFree H] (a : G →* H) {g z : G} (h : a g ≠ 1 ∨ a z ≠ 1) :
    ∀ᶠ n : ℕ in .cofinite, a (g * z ^ n) ≠ 1 := by
  simp only [map_mul, map_pow]
  by_cases e : a z = 1
  · simp [e, h.neg_resolve_right e]
  exact ((mul_right_injective _).comp (injective_pow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_of_isMulTorsionFree e))).tendsto_cofinite.eventually
    (Filter.eventually_cofinite_ne 1)

theorem SliceEulerFactors.frob_ne {H : Type} [CommGroup H] [IsMulTorsionFree H] {T : KuriharaNumbers.KuriharaLevel D.K} (a : Cl D.K.toSubgroup T.S →* H) (L L' : Fld D) {w v : Place p} {φ ψ}
    (hw : w ∉ T.S) (hφ : w.IsFrob L.U φ) (ne : a (cl _ _ φ) ≠ 1) (m : v ∈ w.prime D.K) (hψ : v.IsFrob L'.U ψ) : v ∉ T.S ∧ a (cl _ _ ψ) ≠ 1 := by
  have key : ∀ (L : Fld D) {w : Place p} {φ ψ}, w ∉ T.S → w.IsFrob D.K φ → w.IsFrob L.U ψ → (a (cl _ _ ψ) = 1 ↔ a (cl _ _ φ) = 1) := fun L w _ _ hw f g => by
    rw [← cl_eq_of (pow_mem f.1 _) (L.le_K g.1) (cl_eq_one_of_mem_I hw (f.of_le g L.le_K).1), cl_pow' f.1, map_pow, pow_eq_one_iff_left (resDeg_ne L w)]
  obtain ⟨g, hg, rfl⟩ := m
  have f := D.isFrob_someFrob D.K le_rfl w
  have hv := mt (T.level.stable.smul_mem_iff hg).1 hw
  exact ⟨hv, by rwa [Ne, key L' hv (f.smul hg) hψ, System.cl_conj hg, ← key L hw f hφ]⟩

theorem SliceEulerFactors.isDeep_pairs {z : σ → Marked p} (h : ∀ i, (z i).IsDeep D.K) : ∀ i, (pairs D z i).IsDeep D.K := by
  refine Sum.forall.2 ⟨h, fun i => Marked.IsDeep.conj (q := ⟨(z i).w, (z i).τ⁻¹, (z i).φ⟩) (g := D.c) (K := D.K.toSubgroup)
    ⟨⟨(h i).moving, ⟨inv_mem (h i).isTau.1, fun s m => .trans ⟨-(eps p (z i).τ).1, ?_⟩ ((h i).isTau.2 s m)⟩, (h i).isFrob⟩, (h i).deep⟩
    fun x => ⟨fun k => by simpa [mul_assoc] using D.conj_mem_K (inv_mem D.c_mem_F) k, D.conj_mem_K D.c_mem_F⟩⟩
  have a := (z i).w.tame_mul (z i).τ (z i).τ⁻¹
  have b := (z i).w.tame_mul 1 1
  simp only [mul_inv_cancel, mul_one, map_one, Units.val_one] at a b ⊢
  linear_combination -a - b

namespace Meas.Laws
variable (hM : M.Laws) [IsLocalRing O]
include hM

theorem rich_unit_eulerFactors (x : Pt X O) : System.IsRichPrimeClass D.K.toSubgroup fun q =>
    D.Good q.w ∧ ∀ t b, IsUnit ((M.sys t b .K).eul x.tw (q.w.prime D.K ∪ (D.c • q.w).prime D.K)) := by
  obtain ⟨H, _, _, a, ⟨g, g1, g2⟩, un⟩ := SliceEulerFactors.exists_moving x.tw
  let a₁ : D.GK →* H := a.comp (toCl _ _).toMonoidHom
  let a₂ := a₁.comp D.cK.toMonoidHom
  let P (g : D.GK) := D.toΓ g ≠ 1 ∧ a₁ g ≠ 1 ∧ a₂ g ≠ 1
  obtain ⟨z, z1, z2⟩ : ∃ z : D.GK, eps p z = 1 ∧ P z := by
    obtain ⟨g', e1, e2⟩ : ∃ g' : D.GK, eps p g' = 1 ∧ D.cK g' = g :=
      ⟨⟨_, D.conj_mem_K (inv_mem D.c_mem_F) g.2⟩, by simp [g1], Subtype.ext (show D.c * (_ * g.1 * _) * D.c⁻¹ = g by group)⟩
    obtain ⟨n, n1, n2⟩ := ((SliceEulerFactors.eventually_ne a₁ (z := g') (.inl g2)).and (SliceEulerFactors.eventually_ne a₂ (g := g) (z := g') (.inr ((congrArg a₁ e2).trans_ne g2)))).exists
    obtain ⟨y, y1, y2⟩ : ∃ y : D.GK, eps p y = 1 ∧ D.toΓ y ≠ 1 := 
      let ⟨t, ht⟩ := exists_ne (1 : D.Γ); (D.exists_toΓ_eq t).imp fun _ h => ⟨h.2.1, h.2.2.trans_ne ht⟩
    obtain ⟨m, hm⟩ := (show ∀ᶠ m : ℕ in .cofinite, P (g * g' ^ n * y ^ m) from
      (SliceEulerFactors.eventually_ne D.toΓ.toMonoidHom (.inr y2)).and ((SliceEulerFactors.eventually_ne a₁ (.inl n1)).and (SliceEulerFactors.eventually_ne a₂ (.inl n2)))).exists
    exact ⟨_, by simp [g1, e1, y1], hm⟩
  refine .isRichPrimeClass_of_frobenius_mem (𝒜 := Subtype.val '' setOf P) (fun g hg => subset_closure ?_) x.T.lv.level ?_
  · obtain ⟨n, hn⟩ := (show ∀ᶠ n : ℕ in .cofinite, P (⟨g, hg.1⟩ * z ^ n) from
      (SliceEulerFactors.eventually_ne D.toΓ.toMonoidHom (.inr z2.1)).and ((SliceEulerFactors.eventually_ne a₁ (.inr z2.2.1)).and (SliceEulerFactors.eventually_ne a₂ (.inr z2.2.2)))).exists
    have m : z.1 ∈ D.K.toSubgroup ⊓ epsKer p := ⟨z.2, z1⟩
    refine (Subgroup.mul_mem_cancel_right _ (Subgroup.pow_mem _ (x := z.1) (Subgroup.subset_closure ?_) n)).1 (Subgroup.subset_closure ?_)
    exacts [⟨⟨z, z2, rfl⟩, m⟩, ⟨⟨_, hn, rfl⟩, Subgroup.mul_mem _ hg (pow_mem m n)⟩]
  rintro _ ⟨g, ⟨p1, p2, p3⟩, rfl⟩ - q d - hq r
  have f := d.isFrob
  have e : ∀ S ⊆ x.T.S, toCl _ S g = toCl D.K.toSubgroup S ⟨q.φ, f.1⟩ := fun S le => by
    simpa only [cl_of_mem g.2, cl_of_mem f.1] using SliceEulerFactors.cl_eq_of g.2 f.1 (cl_eq_one_of_mem_ramKer (ramKer_mono le_rfl le r))
  have cS := fun w => ((x.T.cStable.isStable x.T.lv.level.stable).smul_mem_iff (w := w) D.conjugation_mem_conjugationFixedField).1
  refine ⟨⟨d.moving.not_mem_pPlaces, _, f.mem_D, f.1, (congrArg (D.classGroupToMinusQuotient _) (e _ x.T.lv.level.2)).symm.trans_ne p1⟩,
    fun t b => System.isUnit_eul _ _ fun w m φ hφ => ?_⟩
  suffices k : w ∉ x.T.S ∧ a (cl _ _ φ) ≠ 1 by rw [SliceEulerFactors.iw_euler_eq_eval]; exact un φ k.2 _ (hM.cyclo (fun m => k.1 (x.T.ramifiedPlaces_subset_sliceModulus m)) t b _)
  have fc := G.MkFrame.frob_conj D.toR D.c_mem_F f
  refine m.elim (SliceEulerFactors.frob_ne a .K .K hq f ?_ · hφ) (SliceEulerFactors.frob_ne a .K .K (mt (cS _) hq) fc ?_ · hφ)
  · rw [cl_of_mem f.1, ← e _ subset_rfl]; exact p2
  · rw [cl_of_mem fc.1]
    exact (congrArg (fun u => a (Cl.conj D.c (fun _ => D.conj_mem_K D.c_mem_F) cS u)) (e _ subset_rfl)).symm.trans_ne p3

theorem kuriharaRichHypotheses_base (x : KuriharaNumbers.BoundaryTwist D.B L.U X.Λ O) (h : D.R ⊆ x.T.S) (hb : b = true → L = .K) (t) : (M.sys t b L).base.KuriharaRichHypotheses x.T.S x.iwasawaTwist := by
  obtain ⟨H, _, _, a, ⟨g, g1, g2⟩, un⟩ := SliceEulerFactors.exists_moving x
  have le : D.pR ⊆ x.T.S := Set.union_subset x.T.level.2 h
  refine ⟨D.p_ne_two, D.K_complex.mono L.le_K, ((hM.normRel t b L hb).mono le).base,
    (System.IsRichPrimeClass.of_subgroup x.T.level a.ker ⟨g, g.2, g1, by rwa [cl_of_mem g.2]⟩).mono x.T.level fun q _ _ n m => ?_⟩
  rw [SliceEulerFactors.iw_euler_eq_eval]; exact un _ m _ (hM.cyclo (fun m => n (le m)) t b L)

theorem passes_toMarked_of_ch_eq_one (n : x.Near) {q : D.Probe} (h : x.tw.ch q.φ = 1) : x.Passes q.toMarked := by
  obtain ⟨P, e, ne⟩ := SliceEulerFactors.probe hM .K (q, 1)
  rw [hM.H_K, show PlaceAboveAuxiliaryPrime.w (q, 1) = q.w from one_smul _ _] at e
  refine ⟨q.isDeep, x.T.auxiliaryPrime_notMem_sliceModulus q, ?_, ?_, ?_⟩ <;> rw [h]
  · simp [e]
  · simpa [e] using n _ ne
  · simpa only [← Polynomial.eval₂_at_apply, map_neg, map_one] using n _ (SliceEulerFactors.eval_neg_one_H_not_mem hM q)

theorem passes_pairs (a : x.Anti) {z : σ → Marked p} (h : ∀ i, x.Passes (z i)) (i) : x.Passes (pairs D z i) := by
  have d := SliceEulerFactors.isDeep_pairs (fun i => (h i).deep) i
  rcases i with i | i
  · exact h i
  obtain ⟨deep, n, root, simple, neg⟩ := h i
  have hw : (z i).w ∉ D.pR := fun m => n (x.T.ramifiedPlaces_subset_sliceModulus m)
  have e := a.character_conj_mul_eq_one_of_anticyclotomic deep.isFrob.1
  obtain ⟨e1, e2⟩ := SliceEulerFactors.eval_reflect x.tw.coef e _ (hM.H_natDegree _ hw)
  rw [← (SliceEulerFactors.eval_reflect x.tw.coef ((neg_mul_neg ..).trans e) _ (hM.H_natDegree _ hw)).1] at neg
  replace simple := (SliceEulerFactors.isUnit_twistCharacter x.tw (z i).φ).mul simple
  rw [eq_sub_of_add_eq' e2] at simple
  simp only [hM.H_c _ hw, root, Polynomial.derivative_C_mul, Polynomial.eval₂_mul, mul_zero, zero_sub, IsUnit.neg_iff, IsUnit.mul_iff] at e1 simple neg
  rw [((SliceEulerFactors.isUnit_twistCharacter x.tw _).pow p).mul_right_eq_zero, simple.2.2.1.mul_right_eq_zero] at e1
  exact ⟨d, mt ((x.T.cStable.isStable x.T.lv.level.stable).smul_mem_iff D.conjugation_mem_conjugationFixedField).1 n, e1, simple.2.2.2, neg.2.2⟩

theorem through_K {z : ι → Marked p} (h : ∀ i, x.Passes (z i)) (d : Distinct D.K fun i => (z i).w)
    (hb : b = true → ∀ i, D.ω (z i).φ = 1) (t) : (M.sys t b .K).Through x.tw z := by
  refine ⟨(hM.normRel t b .K fun _ => rfl).mono x.T.ramifiedPlaces_subset_sliceModulus, hM.kuriharaRichHypotheses_base (L := .K) x.tw x.T.R_subset (fun _ => rfl) t, fun i => (h i).deep,
    fun i => (h i).notMem, fun i j g a e => d i j ⟨g, a, e⟩, fun i => ?_, fun i => ?_⟩
  · rw [SliceEulerFactors.iw_euler_eq_eval, sys_H_deep (L := .K) (h i).deep (hb · i), hM.H_K]; exact (h i).root
  · rw [SliceEulerFactors.iw_cofactor_eq_derivative_eval, sys_H_deep (L := .K) (h i).deep (hb · i), hM.H_K]; exact (SliceEulerFactors.isUnit_twistCharacter ..).neg.mul (h i).simple

variable (n : x.Near) (h : At b L x η W) (t : Bool)
include n h

theorem eulerPolynomial_eq_one_sub_X_mul_unit (i) : ∃ G, (M.sys t b L).H (W i).w = (1 - .X) * G ∧ IsUnit (G.eval₂ x.tw.coef (η ((W i).mark L.U).φ)) :=
  (SliceEulerFactors.probe hM L (W i)).imp fun _ k => ⟨(sys_H_deep (h.isDeep i) (fun _ =>
    (D.mem_Kω.1 (D.K1_le_Kω (D.conj_mem_K1 (D.K_le_F (W i).2.2) (pow_mem (W i).1.φ_mem_K1 _)))).2) t).trans k.1,
    SliceEulerFactors.isUnit_at_root n k.2 (SliceEulerFactors.fin_pow h.fin (h.isDeep i).isFrob.1).choose_spec⟩

theorem associated_one_sub_euler (i) : Associated (1 - η ((W i).mark L.U).φ)
    ((x.to L η).iwasawaTwist ((M.sys t b L).base.euler (x.to L η).T.S (W i).w ((W i).mark L.U).φ)) := by
  obtain ⟨P, e, u⟩ := hM.eulerPolynomial_eq_one_sub_X_mul_unit n h t i
  rw [SliceEulerFactors.iw_euler_eq_eval, h.coef_to, h.ch_to_mark_eq, e]; exact ⟨u.unit, by simp⟩

theorem through (e : ∀ i, η ((W i).mark L.U).φ = 1) : (M.sys t b L).Through (x.to L η) fun i => (W i).mark L.U := by
  refine ⟨(hM.normRel t b L h.branch).mono x.T.ramifiedPlaces_subset_sliceModulus, hM.kuriharaRichHypotheses_base _ x.T.R_subset h.branch t, h.isDeep, fun i => (W i).notMem x.T,
    fun i j g a e => h.distinct i j ⟨g, a, e⟩, fun i => (hM.associated_one_sub_euler n h t i).eq_zero_iff.1 (by rw [e, sub_self]), fun i => ?_⟩
  obtain ⟨P, eq : (M.sys t b L).H ((W i).mark L.U).w = _, u⟩ := hM.eulerPolynomial_eq_one_sub_X_mul_unit n h t i
  rw [SliceEulerFactors.iw_cofactor_eq_derivative_eval, h.coef_to, h.ch_to_mark_eq, eq]; simpa [e] using u

theorem through_on {J : Finset ι} (e : ∀ i ∈ J, η ((W i).mark L.U).φ = 1) : (M.sys t b L).Through (x.to L η) fun i : J => (W i).mark L.U :=
  hM.through n (h.comp (κ := J) Subtype.val_injective) t fun i => e i i.2

theorem A_eq (e : ∀ i, η ((W i).mark L.U).φ = 1) : M.A t b L x η W = (M.sys t b L).poly (x.to L η) fun i => (W i).mark L.U := by
  funext J
  rw [A, if_pos fun i _ => e i]
  exact congrArg _ (((hM.through n h t e).kuriharaNumber_comp (.subtype (· ∈ J)) .univ).trans (congrArg _ Finset.attach_map_val))

theorem A_comp {e : κ → ι} (inj : Injective e) : M.A t b L x η (W ∘ e) = G.part e (M.A t b L x η W) := by
  funext J
  rw [G.part, A, A]
  by_cases k : ∀ i ∈ J.image e, η ((W i).mark L.U).φ = 1
  · rw [if_pos k, if_pos (by simpa using k)]
    refine congrArg _ (((hM.through_on n h t k).kuriharaNumber_comp (κ := J) (.subtypeMap ⟨e, inj⟩ fun _ => Finset.mem_image_of_mem e) .univ).trans
      (congrArg _ (Finset.map_univ_of_surjective fun i => ?_)))
    obtain ⟨a, m, eq⟩ := Finset.mem_image.1 i.2
    exact ⟨⟨a, m⟩, Subtype.ext eq⟩
  · rw [if_neg k, if_neg (by simpa using k)]

theorem A_congr (e : ∀ g ∈ L.U, η' g = η g) (w : ∀ i, (W' i).1 = (W i).1 ∧ (W' i).w ∈ (W i).w.prime L.U) :
    M.A t b L x η' W' = M.A t b L x η W := by
  choose g hg eq using fun i => (w i).2
  have nm : ∀ i, ∀ a ∈ L.U, g i * a * (g i)⁻¹ ∈ L.U := fun i a => (Place.Aux.conj_iff (hg i) a).2
  have mk := fun i => PlaceAboveAuxiliaryPrime.mark_conj (L.le_K (hg i)) (nm i) (w i).1 (eq i)
  have val : ∀ i, η' ((W' i).mark L.U).φ = η ((W i).mark L.U).φ := fun i => by
    obtain ⟨ν, -, -, v⟩ := h.fin
    have m := (h.isDeep i).isFrob.1
    rw [mk, e _ (nm i _ m), ← v _ m, ← v _ (nm i _ m), System.cl_conj (hg i)]
  funext J
  rw [A, A, show x.to L η' = x.to L η from KuriharaNumbers.BoundaryTwist.mul_congr _ e]
  classical
  simp only [val]; split_ifs with k
  · exact congrArg _ (congrFun ((hM.through_on n h t k).kuriharaNumber_congr (Q' := fun i : J => (W' i).mark L.U) (fun i => (w i).2)
      fun T i => by simp only [mk, System.cl_conj (hg i), and_self]) _)
  · rfl

theorem A_raise {T} (le : x.T ≤ T) (u : IsUnit ((M.sys t b L).val ((x.raise le).to L η))) :
    M.A t b L (x.raise le) η W = M.A t b L x η W := by
  have e : (x.raise le).to L η = (x.to L η).raise (T := T.lv.res L.le_K) le :=
    (congrArg (KuriharaNumbers.BoundaryTwist.mul · η) (SliceEulerFactors.raise_res x.tw L.le_K (T := T.lv) le)).trans (KuriharaNumbers.BoundaryTwist.mul_raise (x := x.tw.res L.le_K) h.fin _).symm
  funext J
  rw [e] at u
  rw [A, A, e]; split_ifs with k
  exacts [SliceEulerFactors.poly_raise (hM.through_on n h t k) _ (fun i => (W i).notMem T) u _, rfl]

variable (u : IsUnit ((M.sys t b L).val (x.to L η)))
include u

theorem A_empty : M.A t b L x η W ∅ = 1 := by
  rw [A, if_pos (by simp), KuriharaNumbers.Sys.poly, Finset.univ_eq_empty, (hM.through_on n h t (J := ∅) (by simp)).kuriharaNumber_empty, Ring.inverse_mul_cancel _ u]

theorem A_map_on (j : O →+* O') {J : Finset ι} (e : ∀ i ∈ J, η ((W i).mark L.U).φ = 1) : M.A t b L (x.map j) (j ∘ η) W J = j (M.A t b L x η W J) := by
  rw [A, A, if_pos e, if_pos fun i m => by simp [e i m], h.to_map]; exact SliceEulerFactors.poly_map (hM.through_on n h t e) u j _

theorem A_map (j : O →+* O') (e : ∀ i, j (η ((W i).mark L.U).φ) = 1 → η ((W i).mark L.U).φ = 1) :
    M.A t b L (x.map j) (j ∘ η) W = j ∘ M.A t b L x η W := funext fun J => (em _).elim (hM.A_map_on n h t u j) fun k => by
  rw [comp_apply, A, A, if_neg k, map_zero]; exact if_neg fun a => k fun i m => e i (a i m)

end Meas.Laws

theorem exists_common_localRing_of_dominates {A K K' : Type} [CommRing A] [Field K] [Field K'] (f : A →+* K) (f' : A →+* K') (h : ∀ a, f a = 0 → f' a = 0) :
    ∃ (S : G.TwistRankBound.Sp K K') (_ : IsLocalRing S.A) (g : A →+* S.A), S.i.comp g = f ∧ S.f.comp g = f' := by
  have := RingHom.ker_isPrime f'
  let i : Localization.AtPrime (RingHom.ker f') →+* K := IsLocalization.lift (M := (RingHom.ker f').primeCompl) (g := f) fun a => Ne.isUnit (mt (h a) a.2)
  let j : Localization.AtPrime (RingHom.ker f') →+* K' := IsLocalization.lift (M := (RingHom.ker f').primeCompl) (g := f') fun a => Ne.isUnit a.2
  have key : ∀ a, (i a = 0 → j a = 0) ∧ (j a ≠ 0 → IsUnit a) := fun a => by
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker f').primeCompl a
    simp only [i, j, Ne, IsLocalization.lift_mk'_spec, mul_zero]
    exact ⟨h a, (IsLocalization.AtPrime.isUnit_mk'_iff _ _ a s).2⟩
  have := RingHom.ker_isPrime i
  exact ⟨⟨_ ⧸ RingHom.ker i, i.kerLift, Ideal.Quotient.lift _ j fun a => (key a).1, i.kerLift_injective,
    Ideal.Quotient.mk_surjective.forall.2 fun a n => ((key a).2 n).map _⟩, .of_surjective' (Ideal.Quotient.mk (RingHom.ker i)) Ideal.Quotient.mk_surjective,
    (Ideal.Quotient.mk _).comp (algebraMap _ _), show i.comp _ = f from IsLocalization.lift_comp _, show j.comp _ = f' from IsLocalization.lift_comp _⟩

end ArtinSoluble.L.SliceTheory
