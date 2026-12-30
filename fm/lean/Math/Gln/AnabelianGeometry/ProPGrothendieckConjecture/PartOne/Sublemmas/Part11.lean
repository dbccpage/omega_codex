import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part12

noncomputable section
open Classical
namespace ProPGrothendieck.PlaceModelReduction.L.K
open PadicSections.B PadicSections.G PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem d1_cst {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] (hL : IsFunField K L) {f : L} (h : ∀ P : HPlace K L, f ∈ P.1) : ∃ c, f = algebraMap K L c := by
  have := (PadicSections.V.CBaseT_base K L hL).2.2.2.2.1
  obtain ⟨W⟩ : Nonempty (HPlace K L) := inferInstance
  obtain ⟨c, hc⟩ := ZeroSetFiniteness.val_ex hL W (h W)
  refine ⟨c, sub_eq_zero.1 (by_contra fun n => ?_)⟩
  obtain ⟨P, hP⟩ := exists_pole_of_valuation_lt_one hL n hc
  exact hP (sub_mem (h P) (P.2.1 c))
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem d1_one (M : GaussModel b F) (i : Fin M.n) (W : HPlace κ (M.Fb i)) (Q : HPlace Ω F) {m : ℤ} (m0 : 0 < m) (h : M.t ∈ LSp (Finsupp.single Q m : HDiv Ω F)) {E' : HDiv κ (M.Fb i)}
    (hE' : IsDivOf κ (M.Fb i) (M.red i M.t) E') (hW : E' W = -m) (j : Fin M.n) : j = i := by
  have : IsAlgClosed Ω := b.ok.1.1
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨-, hu, hd, -⟩ := PadicSections.V.CBaseT_base Ω F M.ff.1
  obtain ⟨heq, -, h2⟩ := hM2 l Ω κ F b M
  obtain ⟨E, hE⟩ := hd _ (IntegralClosureSubalgebra.t_ne M)
  have ne : ∀ j, M.red j M.t ≠ 0 := fun j => red_ne_zero_of_valuation_eq_one M j (valuation_eq_one_of_gauss₂ (IntegralClosureSubalgebra.gs M j))
  choose D hD using fun j => (PadicSections.V.CBaseT_base κ (M.Fb j) (M.rd j).1).2.2.1 _ (ne j)
  have po : ∀ w : M.SpecialFibrePlace, D w.1 w.2 < 0 ↔ M.red w.1 M.t ∉ w.2.1 := fun w => by
    obtain ⟨p, hp⟩ := ZeroSetFiniteness.unif_ex (M.rd w.1).1 w.2
    rw [← ValuationSubring.valuation_le_one_iff, DivisorOfZerosDegree.le_iff (hD _) hp, not_le]
  have sm : ∀ w w' : M.SpecialFibrePlace, D w.1 w.2 < 0 → M.SameChartValues w w' → D w'.1 w'.2 < 0 := fun w w' n s => (po w').2 fun o => by
    obtain ⟨c, -, hc⟩ := heq.symm s M.t (by rw [show M.ch w' = M.t from if_pos o]; exact IntegralClosureSubalgebra.mem_u _)
    exact (po w).1 n (mem_place_of_val hc)
  have h0 : 0 ≤ E + Finsupp.single Q m := (mem_riemannRochSpace_iff_nonneg hu hE).1 (mem_riemannRochSpace_iff_inL₃.1 h)
  have cn : ∀ w, (∑ x ∈ Finset.univ.sigma fun j => (D j).support, -(if M.SameChartValues w x then D x.1 x.2 else 0)) ≤ if M.PlaceReducesTo₂ Q w then m else 0 := fun w => by
    have k := hCn l Ω κ F b M M.t E 1 D w ⟨IntegralClosureSubalgebra.t_ne M, hE⟩ fun j => by
      rw [Pi.one_apply, map_one, one_mul]
      exact ⟨ne j, hD j⟩
    have hR : (∑ i, (D i).sum fun W m => if M.SameChartValues w ⟨i, W⟩ then m else 0) = ∑ x ∈ Finset.univ.sigma fun i => (D i).support, if M.SameChartValues w x then D x.1 x.2 else 0 := by
      rw [Finset.sum_sigma]; rfl
    have nn : 0 ≤ ((E + Finsupp.single Q m).sum fun Q m => if M.PlaceReducesTo₂ Q w then m else 0) := Finset.sum_nonneg fun Q _ => by
      beta_reduce
      split_ifs
      · exact Finsupp.le_def.1 h0 Q
      · exact le_rfl
    rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp), Finsupp.sum_single_index (by simp), k, hR] at nn
    rw [Finset.sum_neg_distrib]
    linarith
  have nn : ∀ w : M.SpecialFibrePlace, D w.1 w.2 < 0 → ∀ x ∈ Finset.univ.sigma fun j => (D j).support, 0 ≤ -(if M.SameChartValues w x then D x.1 x.2 else 0) := fun w n x _ => by
    split_ifs with s
    · exact neg_nonneg.2 (sm w x n s).le
    · exact neg_zero.ge
  have me : ∀ w : M.SpecialFibrePlace, D w.1 w.2 < 0 → w ∈ Finset.univ.sigma fun j => (D j).support := fun w n => Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finsupp.mem_support_iff.2 n.ne⟩
  have ov : ∀ w : M.SpecialFibrePlace, D w.1 w.2 < 0 → M.PlaceReducesTo₂ Q w := fun w n => by_contra fun o => by
    have := (Finset.single_le_sum (nn w n) (me w n)).trans (cn w)
    rw [if_pos (heq.refl w), if_neg o] at this
    omega
  have e : D i W = -m := by
    obtain ⟨p, hp⟩ := ZeroSetFiniteness.unif_ex (M.rd i).1 W
    exact (zpow_valuation_injective_of_isUnif hp ((hD i W p hp).symm.trans (hE' W p hp))).trans hW
  have n0 : D (⟨i, W⟩ : M.SpecialFibrePlace).1 (⟨i, W⟩ : M.SpecialFibrePlace).2 < 0 := e.trans_lt (by omega)
  obtain ⟨P, hP⟩ : ∃ P : HPlace κ (M.Fb j), M.red j M.t ∉ P.1 := by
    by_contra o
    push Not at o
    obtain ⟨c, hc⟩ := d1_cst (M.rd j).1 o
    obtain ⟨c', hc'⟩ := b.ok.2.1 (-c)
    have v := (IntegralClosureSubalgebra.gs M j).2 _ (-c').2
    rw [NegMemClass.coe_neg, map_neg, sub_neg_eq_add] at v
    refine red_ne_zero_of_valuation_eq_one M j v ?_
    rw [ZeroSetFiniteness.red_add M ((ValuationSubring.valuation_le_one_iff _ _).1 (valuation_eq_one_of_gauss₂ (IntegralClosureSubalgebra.gs M j)).le) (IntegralClosureSubalgebra.alg_mem j c'), ZeroSetFiniteness.red_alg M j c', hc', hc, map_neg, add_neg_cancel]
  have n1 := (po ⟨j, P⟩).2 hP
  by_contra n
  have := (Finset.add_le_sum (nn _ n0) (me _ n0) (me _ n1) fun o => n (congrArg Sigma.fst o).symm).trans (cn _)
  rw [if_pos (heq.refl _), if_pos (((h2 _).2.1 Q _ (ov _ n0)).1 (ov _ n1)), if_pos (ov _ n0)] at this
  dsimp only at this n1
  omega
theorem d1_ker (M : GaussModel b F) (i : Fin M.n) (D : HDiv κ (M.Fb i)) (f : ∀ j, M.Fb j) (h : f ∈ GluedRiemannRochSpace M (Pi.single i D)) (e : f i = 0) : f = 0 := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have heq := (hM2 l Ω κ F b M).1
  refine (hM4 l Ω κ F b M {j | f j = 0} fun w w' s (o : f w.1 = 0) => ?_).elim (fun k => absurd (show i ∈ (∅ : Set (Fin M.n)) from k ▸ e) id)
    fun k => funext fun j => (show j ∈ {j | f j = 0} from k ▸ Set.mem_univ j)
  show f w'.1 = 0
  by_cases a : w' = w
  · rw [a]; exact o
  by_cases a' : w'.1 = i
  · rw [a']; exact e
  obtain ⟨c, hc⟩ := d1_cst (M.rd w'.1).1 (f := f w'.1) fun P => by
    obtain ⟨p, hp⟩ := ZeroSetFiniteness.unif_ex (M.rd w'.1).1 P
    have := mem_riemannRochSpace_iff_inL₃.1 (h.1 w'.1) P p hp
    rw [Pi.single_eq_of_ne a', Finsupp.zero_apply, neg_zero, zpow_zero] at this
    exact (P.1.valuation_le_one_iff _).1 this
  have := h.2.2 w w' (fun g => a (g.1 _ s)) (fun g => a (g.1 _ (heq.symm s)).symm) s
  rw [o, hc, valueAtPlace_eq_of_val (val_zero_zero _), valueAtPlace_eq_of_val (ValuationChartEvaluation.val_alg c)] at this
  rw [hc, ← this, map_zero]
theorem d1_fn (M : GaussModel b F) (i : Fin M.n) {g : ℤ} (hg : IsGenus Ω F g) (hg' : IsGenus κ (M.Fb i) g) : ∃ (W : HPlace κ (M.Fb i)) (Q : HPlace Ω F) (n : ℤ) (x : F), (l : ℤ) ∣ n ∧ 0 ≤ n ∧ x ∈ LSp (Finsupp.single Q (n + 1) : HDiv Ω F) ∧
    M.red i x ∈ LSp (Finsupp.single W (n + 1) : HDiv κ (M.Fb i)) ∧ M.red i x ∉ LSp (Finsupp.single W n : HDiv κ (M.Fb i)) := by
  have : IsAlgClosed Ω := b.ok.1.1
  have : IsAlgClosed κ := b.ok.1.2.1
  have hF := (M.rd i).1
  obtain ⟨g, rfl⟩ := Int.eq_ofNat_of_zero_le (genus_nonneg_of_isFunField₂ hF hg')
  obtain ⟨-, -, -, -, hi, h1, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) hF
  obtain ⟨W, hW⟩ : ∃ W, M.Gd ⟨i, W⟩ := by
    obtain ⟨W, hW⟩ := ((hM3 l Ω κ F b M).1.preimage (sigma_mk_injective (i := i)).injOn).infinite_compl.nonempty
    exact ⟨W, not_not.1 hW⟩
  obtain ⟨Q, hQ⟩ := ((hM2 l Ω κ F b M).2.2 ⟨i, W⟩).1
  have l2 := (Fact.out : l.Prime).two_le
  obtain ⟨n, hn, n2⟩ : ∃ n : ℤ, (l : ℤ) ∣ n ∧ 2 * (g : ℤ) ≤ n := ⟨l * g, dvd_mul_right _ _, by exact_mod_cast Nat.mul_le_mul_right g l2⟩
  obtain ⟨e, he, hind⟩ := cyclotomicLemma_OB l Ω κ F b M (fun _ => 1) (LSp (Finsupp.single Q (n + 1) : HDiv Ω F)) (fun _ => one_ne_zero) (hg.1 _).1
  simp only [one_smul] at he hind
  have co : ∀ s, (fun j => M.red j (e s)) ∈ GluedRiemannRochSpace M (Pi.single i (Finsupp.single W (n + 1))) := fun s => red_mem_gluedRiemannRochSpace M hM2 hCn _
    (fun P o => ⟨⟨i, W⟩, hW, by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset o)]; exact hQ⟩) _ (fun j P => by
      rw [Finsupp.sum_single_index (by simp)]
      split_ifs with o
      · have k := eq_of_over_of_good M hM2 hW hQ o
        obtain rfl : j = i := congrArg Sigma.fst k
        rw [sigma_mk_injective k]
        rw [Pi.single_eq_same, Finsupp.single_eq_same]
      · by_cases a : j = i
        · subst a
          rw [Pi.single_eq_same, Finsupp.single_apply, if_neg fun k : W = P => o (k ▸ hQ)]
        · rw [Pi.single_eq_of_ne a, Finsupp.zero_apply]) (e s) (he s).1 (he s).2
  have li : LinearIndependent κ fun s => M.red i (e s) := Fintype.linearIndependent_iff.2 fun c o => Fintype.linearIndependent_iff.1 hind c
    (d1_ker M i _ _ (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (co s)) (by rw [Finset.sum_apply]; exact o))
  obtain ⟨s, hs⟩ : ∃ s, M.red i (e s) ∉ LSp (Finsupp.single W n : HDiv κ (M.Fb i)) := by
    by_contra o
    push Not at o
    have := (hg'.1 (Finsupp.single W n)).1
    have k := (LinearIndependent.of_comp (LSp (Finsupp.single W n : HDiv κ (M.Fb i))).subtype (v := fun s => ⟨_, o s⟩) li).fintype_card_le_finrank
    have d1 : HDiv.deg (Finsupp.single W n : HDiv κ (M.Fb i)) = n := by rw [divisor_deg_single₃, h1]; simp
    have d2 : HDiv.deg (Finsupp.single Q (n + 1) : HDiv Ω F) = n + 1 := by rw [divisor_deg_single₃, (PadicSections.V.CBaseT_base Ω F M.ff.1).2.2.2.2.2.1]; simp
    have k1 := PadicSections.K.riemann_roch_large_degree κ (M.Fb i) hF g hg' (Finsupp.single W n) (by rw [d1]; omega)
    have k2 := (hg.1 (Finsupp.single Q (n + 1))).2
    rw [Fintype.card_fin, ← Nat.cast_le (α := ℤ), k1, d1] at k
    rw [d2] at k2
    linarith
  have a := (co s).1 i
  rw [Pi.single_eq_same] at a
  exact ⟨W, Q, n, e s, hn, by omega, (he s).1, a, hs⟩
theorem d1_holds : D1 := by
  intro l _ Ω κ F _ _ _ _ b M i ⟨g, hg, hg'⟩
  have : IsAlgClosed κ := b.ok.1.2.1
  have hF := (M.rd i).1
  obtain ⟨-, hu, hd, -, -, h1, -⟩ := PadicSections.V.CBaseT_base κ (M.Fb i) hF
  obtain ⟨W, Q, n, x, hn, n0, hx, a, hs⟩ := d1_fn M i hg hg'
  have l2 := (Fact.out : l.Prime).two_le
  have y0 : M.red i x ≠ 0 := fun o => hs (by rw [o]; exact zero_mem _)
  obtain ⟨E, hE⟩ := hd _ y0
  have eW : E W = -(n + 1) := by
    replace a := Finsupp.le_def.1 ((mem_riemannRochSpace_iff_nonneg hu hE).1 (mem_riemannRochSpace_iff_inL₃.1 a))
    by_contra o
    refine hs (mem_riemannRochSpace_iff_inL₃.2 ((mem_riemannRochSpace_iff_nonneg hu hE).2 (Finsupp.le_def.2 fun P => ?_)))
    have a' := a P
    simp only [Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply] at a' ⊢
    split_ifs at a' ⊢ with k
    · subst k; omega
    · exact a'
  obtain ⟨p, hp⟩ := hu W
  have tr : Transcendental κ (M.red i x) := fun o => by
    obtain ⟨z, hz⟩ := hF.2.2 _ o
    have := (DivisorOfZerosDegree.le_iff hE hp).1 (by rw [← hz]; exact (W.1.valuation_le_one_iff _).2 (W.2.1 z))
    omega
  have gs := GaussResidueIndex.gs_of_transcendental_red M i tr
  obtain ⟨N, hN, -⟩ := ((hM0 l Ω F).2 κ b).2.2 x M.ff.1 (GaussValuationTranscendence.transcendental_of_Gs₂ M.ff.1 gs)
  obtain ⟨j, hj⟩ := (N.ff.2.2.2 _).1 (by rw [hN]; exact gs)
  obtain ⟨φ, hφ⟩ := LtL_XS3_B.part_e hM7 N M j i hj.symm
  refine ⟨N, j, ⟨g, hg, LtL_XS3_A.isGenus φ h1 (LtL_XS3_B.deg1 N j) _ hg'⟩, d1_one N j (LtL_XS3_A.pl φ W) Q (m := n + 1) (by omega) (by rw [hN]; exact hx) (E' := LtL_XS3_A.dm φ E)
    (by rw [hN, hφ]; exact (LtL_XS3_A.isDivOf φ _ _).1 hE) ((LtL_XS3_A.divisorMap_apply_placeMap φ E W).trans eW), fun h o => ?_⟩
  obtain ⟨h, rfl⟩ := φ.surjective h
  rw [hN, hφ, ← map_pow, φ.injective.eq_iff] at o
  obtain ⟨G, hG⟩ := hd h fun z => y0 (by rw [← o, z, zero_pow (by omega)])
  have k := hE W p hp
  rw [← o, map_pow, hG W p hp, ← zpow_natCast, ← zpow_mul, eW] at k
  have k' : (l : ℤ) ∣ 1 := (dvd_add_right hn).1 (dvd_neg.1 (Dvd.intro_left _ (zpow_valuation_injective_of_isUnif hp k)))
  have := Int.le_of_dvd one_pos k'
  omega
end ProPGrothendieck.PlaceModelReduction.L.K
