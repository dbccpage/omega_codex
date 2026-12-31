import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.SimpleSystemsOnChart
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.WeightGap.CompositionFactors
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.RankOne.CharacterLogarithm
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands
open HE LocalSystemEquidistribution SimpleSystemsOnChart GeometricEquivalenceCharacter SystemDescentIntertwiner ArtinSchreierMonodromy DegreeCharacterDensity
namespace LocalSystemReduction
variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p)
include h hl
theorem nrm (hp : Pts) (hD : CurveAsChartDictionary) (h1 : WeightZeroRankOne) (R : Sys C l S) (hR : R.Simple) : ∃ (T : Sys C l S) (ga : PadicAlgCl l), T.c = R.c ∧ T.d = R.d ∧
    (T.Simple ∧ ‖ga‖ = 1 ∧ (Set.range fun g => GeneralLinearGroup.det (T.ρ g)).Finite) ∧ ∀ n z, R.tr n z = ga ^ n * T.tr n z := by
  obtain ⟨k, kb, A, _, _, _, _, _, _, i, S', a, φ, hb, -, -, d3, -, -, -, d5, -, d7⟩ := dic h hp hD hl R.hc Set.finite_empty
  obtain ⟨m, m1, m2⟩ := GeometricDeterminant.geo_det h1 hb d5 _ (d7 R dvd_rfl).1
  have m3 : ∀ w : ConstantExtensionFixingSubgroup C R.c, w.1 ∈ N C → (R.ρ w).val.det ^ m = 1 := fun w hw => by
    obtain ⟨g, rfl⟩ := i.surjective w
    exact m2 g ((d3 g).2 hw)
  obtain ⟨F, hF⟩ := exF h
  have hF : HasDegreeOnConstants C (F ^ R.c) R.c := by simpa using hF.pow R.c
  obtain ⟨f, hF⟩ : ∃ f : ConstantExtensionFixingSubgroup C R.c, HasDegreeOnConstants C f.1 R.c := ⟨⟨_, (mem_constantExtensionGroup_iff_dvd h R.hc hF).2 dvd_rfl⟩, hF⟩
  have cd := Nat.mul_pos R.hc hR.1
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (R.ρ f).val.det cd
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds _
  have : CompactSpace (ConstantExtensionFixingSubgroup C R.c) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (gc_open h R.hc)).isCompact
  have n1 : ‖u‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) cd.ne').1 (by
    rw [← norm_pow, hu]; exact NrmA.nm (detMonoidHom.comp ((Units.coeHom _).comp R.ρ)) (ct R).matrix_det _)
  have u0 : u ≠ 0 := norm_pos_iff.1 (by simp [n1])
  obtain ⟨T, t1, t2, t3, -, t4⟩ := DualAndTwist.twistAux₂ h hl R u n1
  refine ⟨T, u⁻¹, t1, t2, ⟨t3 hR, by simp [n1], ?_⟩, fun n z => by rw [Sys.tr, Sys.tr, t4, Multiset.sum_map_mul_left]; simp [u0]⟩
  have := Continuous.ext_on (dense h T.hc) (f := fun g => (T.ρ g⁻¹).val.det ^ m) (g := fun _ => 1) (((ct T).comp continuous_inv).matrix_det.pow _) continuous_const (by
    rintro g ⟨j, z, s, -, hz, hs, hg⟩
    let g' : ConstantExtensionFixingSubgroup C R.c := ⟨g, gc_le t1.symm.dvd g.2⟩
    have q : HasDegreeOnConstants C g'.1 (R.c * j) := (congrArg (fun c => HasDegreeOnConstants C g.1 (c * j)) t1).mp (hasDegreeOnConstants_of_frobenius h hg)
    dsimp only
    rw [det_eq_prod_roots_charpoly, ← ev_eq h T hz hs g hg, t4, ev_eq h R hz hs g' hg, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Multiset.map_id', ← det_eq_prod_roots_charpoly, Fintype.card_fin,
      ← m3 (f ^ j * g'⁻¹) (by rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]; exact HasDegreeOnConstants.geo (hF.pow j) q), map_mul R.ρ, map_pow R.ρ, Units.val_mul, det_mul, Units.val_pow_eq_pow_val, det_pow, ← hu]
    generalize (R.ρ g'⁻¹).val.det = y
    rw [t1]; ring)
  refine Set.Finite.of_finite_image ((fin_roots m1).subset ?_) Units.val_injective.injOn
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  simpa using congrFun this g⁻¹
omit hl in
theorem sup {F : GK K} (hF : HasDegreeOnConstants C F 1) {n c : ℕ} (hn : 1 ≤ n) (hc : c ∣ n) : ConstantExtensionFixingSubgroup C n ⊔ Subgroup.zpowers (F ^ c) = ConstantExtensionFixingSubgroup C c := by
  have c1 := Nat.pos_of_dvd_of_pos hc hn
  have hF : HasDegreeOnConstants C (F ^ c) c := by simpa using hF.pow c
  refine le_antisymm (sup_le (gc_le hc) (Subgroup.zpowers_le.2 ((mem_constantExtensionGroup_iff_dvd h c1 hF).2 dvd_rfl))) fun g hg => ?_
  obtain ⟨x, j, e⟩ := dec h c1 hn hF ⟨g, hg⟩
  exact (show g = _ from e) ▸ mul_mem (Subgroup.mem_sup_left x.2) (Subgroup.mem_sup_right ⟨j, by simp⟩)
omit hl in
theorem idx {F : GK K} (hF : HasDegreeOnConstants C F 1) {n : ℕ} (hn : 1 ≤ n) : (ConstantExtensionFixingSubgroup C n).index ∣ n := by
  rw [Subgroup.index, ← orderOf_eq_card_of_forall_mem_zpowers (g := (F : GK K ⧸ ConstantExtensionFixingSubgroup C n)), orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  · exact (mem_constantExtensionGroup_iff_dvd h hn (hF.pow n)).2 (by simp)
  · rintro ⟨g⟩
    obtain ⟨x, j, e⟩ := dec h le_rfl hn hF ⟨g, TestFunctionLocalConstancy.gc_one h g⟩
    obtain rfl : g = _ := e
    refine ⟨j, ?_⟩
    show _ = ((x * F ^ j : GK K) : GK K ⧸ ConstantExtensionFixingSubgroup C n)
    simp [(QuotientGroup.eq_one_iff x.1).2 x.2]
omit hl in
theorem blk (hC : Cli) {d : ℕ} (ρ : GK K →* GL (Fin d) (PadicAlgCl l)) (r1 : ∀ i j, Continuous fun g => (ρ g).val i j)
    (r2 : ∃ E : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] E ∧ ∀ g i j, (ρ g).val i j ∈ E) (r3 : ∀ s, s ≠ ⊤ → below s ∉ S → ∀ g, InertAt g s → ρ g = 1)
    (hd : 1 ≤ d) (hs : Submodule.span (PadicAlgCl l) (Set.range fun g => (ρ g).val) = ⊤) : ∃ T : Sys C l S, T.Simple ∧ T.c * T.d = d ∧
      ∀ n, ∀ z ∈ RationalChartPoints C S n, ∀ s g, ValuationLiesOverPoint C s z → Fr C.p g s (C.f * n) → (ρ g⁻¹).val.trace = ∑ b ∈ Finset.range T.c, T.tr n (th C b z) := by
  obtain ⟨F, hF⟩ := exF h
  have hF' : ∀ b, HasDegreeOnConstants C (F ^ b) b := fun b => by simpa using hF.pow b
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds _
  obtain ⟨n, hn, w, hw, H⟩ := cen_holds l (GK K) (N C) F 1 (fun _ => d) (fun _ => ρ) (by
    have : (N C : Set (GK K)) = ⋂ x ∈ kSet (K := K) C.p, {g | g x ≠ x}ᶜ := by ext g; simp [N, mem_fixingSubgroup_iff]
    rw [this]; exact isClosed_biInter fun x _ => (InertiaClosedness.isOpen_eval x (· ≠ x)).isClosed_compl) (eq_top_iff.2 fun g _ => by
    refine map_mem_closure continuous_subtype_val (dense h le_rfl ⟨g, TestFunctionLocalConstancy.gc_one h g⟩) ?_
    rintro x ⟨k, z, s, -, -, -, u⟩
    simpa using mul_mem (Subgroup.mem_sup_left (T := Subgroup.zpowers F) ((hasDegreeOnConstants_of_frobenius h u).geo (hF.pow k))) (Subgroup.mem_sup_right (x := F ^ k) ⟨k, by simp⟩))
    (fun _ => r1) (r2.imp fun E h => ⟨h.1, fun _ => h.2⟩) fun _ => hs
  obtain ⟨la, hla⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 (H 0)
  have hy : HasDegreeOnConstants C (F ^ n * w) n := fun x hx => by rw [AlgEquiv.mul_apply, (mem_N.1 hw).2 x hx, hF' n x hx]
  generalize F ^ n * w = y at hla hy
  have h1 : ∀ k, (ρ (y ^ k)).val = la ^ k • 1 := fun k => by
    rw [map_pow, Units.val_pow_eq_pow_val, ← hla, ← map_pow, scalar_apply, smul_one_eq_diagonal]
  obtain ⟨c, e, P, P', c1, c2, c3, c4, c5, c6, -⟩ := hC (PadicAlgCl l) (GK K) (ConstantExtensionFixingSubgroup C n) F d ((Units.coeHom _).comp ρ)
    (fun h0 => by have := idx h hF hn; rw [h0, zero_dvd_iff] at this; omega) (by simpa using (sup h hF hn (one_dvd n)).trans (eq_top_iff.2 fun g _ => TestFunctionLocalConstancy.gc_one h g)) hd hs
  have cn := c1.trans (idx h hF hn)
  have hc : 1 ≤ c := Nat.pos_of_dvd_of_pos cn hn
  rw [sup h hF hn cn] at c4 c5
  have τc : Continuous fun g => P' * (ρ g).val * P := (continuous_const.matrix_mul (continuous_matrix r1)).matrix_mul continuous_const
  let T : Sys C l S := ⟨c, e, hc, MonoidHom.toHomUnits ⟨⟨fun g => P' * (ρ g).val * P, by simp [c3]⟩, fun a b => by
      dsimp only; rw [Subgroup.coe_mul, map_mul, Units.val_mul]; exact GeometricDeterminant.mul _ _ (c4 b b.2).1⟩, fun i j => (τc.comp continuous_subtype_val).matrix_elem i j, by
    obtain ⟨E, hE, h⟩ := r2
    let S : Set (PadicAlgCl l) := Set.range (Function.uncurry P) ∪ Set.range (Function.uncurry P')
    have : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
    have : FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] S) := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    refine ⟨E ⊔ IntermediateField.adjoin ℚ_[l] S, inferInstance, fun g i j => ?_⟩
    have hS : ∀ x ∈ S, x ∈ E ⊔ IntermediateField.adjoin ℚ_[l] S := fun x hx => (le_sup_right : _ ≤ E ⊔ _) (IntermediateField.subset_adjoin _ _ hx)
    show (P' * (ρ g).val * P) i j ∈ _
    simp only [Matrix.mul_apply]
    exact sum_mem fun s _ => mul_mem (sum_mem fun t _ => mul_mem (hS _ (Or.inr ⟨(i, t), rfl⟩)) ((le_sup_left : E ≤ _) (h g t s))) (hS _ (Or.inl ⟨(s, j), rfl⟩)),
    fun s a b g hg => Units.ext (by
      show P' * (ρ g).val * P = 1
      simp [r3 s a b _ hg, c3])⟩
  refine ⟨T, (simple_iff h T).2 ⟨Nat.pos_of_mul_pos_left (c2 ▸ hd : 0 < c * e), eq_top_iff.2 (c6.ge.trans (Submodule.span_le.2 ?_))⟩, c2, fun m z hz s g a hg => ?_⟩
  · rintro _ ⟨g, hg, rfl⟩
    show P' * (ρ g).val * P ∈ Submodule.span (PadicAlgCl l) (Set.range fun w : N C => P' * (ρ w).val * P)
    have := ClosedSpanComparison.span_cl (fun x : ConstantExtensionFixingSubgroup C n => P' * (ρ x).val * P) (τc.comp continuous_subtype_val) (Submodule.span (PadicAlgCl l) (Set.range fun w : N C => P' * (ρ w).val * P))
    have := fun H => this.closure_subset_iff.2 H (dense h hn ⟨g, hg⟩)
    simp only [Set.mem_ofPred_eq] at this
    refine this ?_
    rintro x ⟨k, z, s, -, -, -, u⟩
    rw [Set.mem_ofPred_eq, ← inv_mul_cancel_right x.1 (y ^ k), map_mul, Units.val_mul, h1, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, mul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, (hasDegreeOnConstants_of_frobenius h u).geo (hy.pow k)⟩, rfl⟩)
  by_cases u : g ∈ ConstantExtensionFixingSubgroup C c
  · refine (c4 _ (inv_mem u)).2.trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [Sys.tr, ev_eq h T (frobeniusTwist_mem_rationalChartPoints_of_degree (hF' b) hz) (liesOver_act_of_hasDegreeOnConstants (hF' b) a) ⟨_, (nG c).conj_mem _ u _⟩ (fr_conj _ _ _ hg), ← trace_eq_sum_roots_charpoly, ← conj_inv]; rfl
  · refine (c5 _ (mt inv_mem_iff.1 u)).trans (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [Sys.tr, Sys.ev, dif_neg fun ⟨g', _, _, v⟩ => u ((mem_constantExtensionGroup_iff_dvd h hc (hasDegreeOnConstants_of_frobenius h hg)).2 ((mem_constantExtensionGroup_iff_dvd h hc (hasDegreeOnConstants_of_frobenius h v)).1 g'.2))]; rfl
end LocalSystemReduction
theorem xRed_of (hp : Pts) (hD : CurveAsChartDictionary) (h1 : WeightZeroRankOne) (hC : Cli) : SumOfTwistedInductions := by
  intro l _ ka K _ _ _ C S h hl R hc
  have : Fact C.p.Prime := ⟨h.1⟩
  obtain ⟨k, kb, A, _, _, _, _, _, _, i, -⟩ := dic h hp hD hl R.hc Set.finite_empty
  have m : ∀ g, g ∈ ConstantExtensionFixingSubgroup C R.c := hc ▸ TestFunctionLocalConstancy.gc_one h
  let ι : GK K →* FractionFieldGaloisGroup A := i.symm.toMulEquiv.toMonoidHom.comp ((MonoidHom.id _).codRestrict _ m)
  have i1 : Continuous ι := i.symm.continuous.comp (continuous_id.subtype_mk m)
  have i2 : Function.Surjective ι := fun g => ⟨i g, i.symm_apply_apply g⟩
  have i3 : ∀ g, (sy i R dvd_rfl).ρ (ι g) = R.ρ ⟨g, m g⟩ := fun g => congrArg R.ρ (i.apply_symm_apply _)
  obtain ⟨L, l1, l2⟩ := GenericPurity.cons (sy i R dvd_rfl)
  have l3 : ∀ g, (R.ρ ⟨g, m g⟩).val.trace = ∑ j : Fin L.length, (L[j].ρ (ι g)).val.trace := fun g => by
    have := congrArg Multiset.sumAddMonoidHom (l2 (ι g))
    rw [← Fin.sum_univ_fun_getElem, map_sum] at this
    simp only [trace_eq_sum_roots_charpoly, ← i3]; exact this
  choose T t1 t2 t3 using fun j : Fin L.length => LocalSystemReduction.blk h hC (L[j].ρ.comp ι) (fun a b => (L[j].cont a b).comp i1) (L[j].fin.imp fun _ e => ⟨e.1, fun _ => e.2 _⟩)
    (fun s a b g hg => GenericPurity.M_one.2 ((l1 _ (List.getElem_mem _)).2 _ (GenericPurity.M_one.1 ((i3 g).trans (R.unr s a b _ hg))))) (l1 _ (List.getElem_mem _)).1.1
    ((congrArg _ (i2.range_comp fun g => (L[j].ρ g).val)).trans (l1 _ (List.getElem_mem _)).1.2)
  choose T' ga u1 u2 u3 u4 using fun j => LocalSystemReduction.nrm h hl hp hD h1 (T j) (t1 j)
  refine ⟨_, T', ga, u3, ?_, fun n hn z hz => ?_⟩
  · have := l3 1
    rw [show (⟨1, m 1⟩ : ConstantExtensionFixingSubgroup C R.c) = 1 from rfl] at this
    simp only [map_one, Units.val_one, trace_one, Fintype.card_fin] at this
    simp only [u1, u2, t2]; exact_mod_cast this.symm
  · obtain ⟨s, g, a, b⟩ := ex_fr h hn hz
    rw [Sys.tr, ev_eq h R hz a ⟨g, m g⟩ b, ← trace_eq_sum_roots_charpoly]
    refine (l3 g⁻¹).trans (Finset.sum_congr rfl fun j _ => (t3 j n z hz s g a b).trans ?_)
    simp only [u1, u4, Finset.mul_sum]
end PadicSections.G.FunctionFieldLanglands
