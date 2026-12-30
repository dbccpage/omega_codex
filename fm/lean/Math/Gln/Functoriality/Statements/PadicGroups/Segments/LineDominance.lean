import Gln.Functoriality.Statements.Statements.AdmissibleFields.UnramifiedLines
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.LineDominanceDualSegments
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm ClassSubquotientOfProduct IsQuotientOfProduct₂ ClassEmbedsInProduct Dat dm_class_eq_card)
open LocalHarmonicAnalysis.GeometricLemma (nx IsSegmentClassOf dl)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open WeilDeligneTheory (Pt)
open BaseChangeAndInduction (ch nu cc tw ccM)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments RamifiedProductsRamified dgU)
variable {x : Pt} {a : Cl x} {c : Cl x} {k : ℕ}

theorem nu_unit (z : ℂ) {u : x.Kˣ} (hu : ‖(u : x.K)‖ = 1) : nu x z u = 1 := by
  have e : ‖(u : x.K)‖ = SymplecticTransfer.qv x.v ^ (-WeilDeligneTheory.E.F.od u) := SymplecticTransfer.norm_of_val x.v (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ u)
  have o : WeilDeligneTheory.E.F.od u = 0 := by
    by_contra h
    rw [hu] at e
    have q1 : (1 : ℝ) < SymplecticTransfer.qv x.v := SymplecticTransfer.one_lt_residueCard₇ x.v
    have := zpow_right_injective₀ (a := (SymplecticTransfer.qv x.v : ℝ)) (by linarith) q1.ne' (e.symm.trans (zpow_zero _).symm)
    omega
  ext
  simp [WeilDeligneTheory.E.coe_normQuasicharacter, o]

theorem unr_cc (h : IsUnramifiedCharacterClass a) {u : x.Kˣ} (hu : ‖(u : x.K)‖ = 1) : cc a u = 1 := by
  obtain ⟨z, rfl⟩ := h
  rw [BaseChangeAndInduction.centralChar_charClass (BaseChangeAndInduction.nu_cont z), nu_unit z hu]

theorem unr_tw (z : ℂ) : IsUnramifiedCharacterClass (tw (nu x z) a) ↔ IsUnramifiedCharacterClass a := by
  constructor
  · rintro ⟨w, e⟩
    refine ⟨w - z, ?_⟩
    have := congrArg (tw (nu x (-z))) e
    rw [BaseChangeAndInduction.tw_tw, ← BaseChangeAndInduction.nu_add, neg_add_cancel, BaseChangeAndInduction.nu_zero, BaseChangeAndInduction.tw_one, BaseChangeAndInduction.twist_charClass, ← BaseChangeAndInduction.nu_add] at this
    rw [this]; congr 2; ring
  · rintro ⟨w, rfl⟩
    exact ⟨z + w, by rw [BaseChangeAndInduction.twist_charClass, ← BaseChangeAndInduction.nu_add]⟩

theorem cc_tw_unit (h : dm a = 1) (z : ℂ) {u : x.Kˣ} (hu : ‖(u : x.K)‖ = 1) : cc (tw (nu x z) a) u = cc a u := by
  rw [BaseChangeAndInduction.cc_tw (BaseChangeAndInduction.nu_cont z) (by omega), h]
  simp [nu_unit z hu]

theorem cc_mem_str {p : Cl x × ℕ} (h : dm p.1 = 1) {b : Cl x} (hb : b ∈ AutomorphicTensorProduct.str p) {u : x.Kˣ} (hu : ‖(u : x.K)‖ = 1) :
    cc b u = cc p.1 u := by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hb
  exact cc_tw_unit h _ hu

theorem centralCharacter_segment_eq_pow {p : Cl x × ℕ} (c : Cu p.1) (h : dm p.1 = 1) {u : x.Kˣ} (hu : ‖(u : x.K)‖ = 1) :
    cc (AutomorphicTensorProduct.qs p) u = cc p.1 u ^ (p.2 + 1) := by
  rw [← BaseChangeAndInduction.multisetCentralChar_support (AutomorphicTensorProduct.dm_qs_pos c), AutomorphicTensorProduct.supp_qs_eq_str c, BaseChangeAndInduction.ccM]
  have : ((AutomorphicTensorProduct.str p).map cc).prod u = ((AutomorphicTensorProduct.str p).map fun b => cc b u).prod := by
    have e := map_multiset_prod (MonoidHom.eval (N := ℂˣ) u) ((AutomorphicTensorProduct.str p).map cc)
    rw [Multiset.map_map] at e
    exact e
  rw [this, Multiset.map_congr rfl fun b hb => cc_mem_str h hb hu, Multiset.map_const', Multiset.prod_replicate]
  simp [AutomorphicTensorProduct.str]

theorem segment_dual : IsSegmentClassOf a c k → IsSegmentClassOf (dl a) (mirrorClass c) k := by
  rintro ⟨n, m, Δ, σ, s, rfl, rfl⟩
  obtain ⟨hn, ρ, d, D⟩ := LocalHarmonicAnalysis.DescendingProductExponents.seg_dual s
  exact ⟨n, m, ρ, _, (LocalHarmonicAnalysis.DescendingProductExponents.segmentDescendingSubmodule_holds x n m k _ ρ 0 (LocalHarmonicAnalysis.DescendingProductExponents.supercuspidal_dual s.1)).2 ⟨hn, D⟩, (LocalHarmonicAnalysis.GeometricLemma.dl_cl_eq_cl_of_isDual s.2.1 D.1 d).symm,
    (LocalHarmonicAnalysis.GeometricLemma.twistClass_cl _ 0).symm.trans ((LocalHarmonicAnalysis.GeometricLemma.unramifiedTwistClass_zero _).trans (LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_cl _).symm)⟩

def dp (p : Cl x × ℕ) : Cl x × ℕ := (mirrorClass p.1, p.2)

theorem dual_qs_eq_qs_dp {p : Cl x × ℕ} (c : Cu p.1) : dl (AutomorphicTensorProduct.qs p) = AutomorphicTensorProduct.qs (dp p) :=
  (AutomorphicTensorProduct.segmentClass_eq_of_isSegment (segment_dual (AutomorphicTensorProduct.SG_qs_of_cu c))).symm

theorem cuspidal_dualSegment {p : Cl x × ℕ} (c : Cu p.1) : Cu (dp p).1 := c.dualClass_supercuspidal
theorem dim_dp_eq_one {p : Cl x × ℕ} (h : dm p.1 = 1) : dm (dp p).1 = 1 := (BaseChangeAndInduction.rank_classDual _).trans h
theorem nx_dp_eq_neg {p : Cl x × ℕ} (c : Cu p.1) : nx (dp p).1 = -nx p.1 := AutomorphicTensorProduct.nx_thc_eq_neg c
theorem cc_dp {p : Cl x × ℕ} (c : Cu p.1) (u : x.Kˣ) : cc (dp p).1 u = (cc p.1 u)⁻¹ := by
  show cc (mirrorClass p.1) u = _
  rw [BaseChangeAndInduction.centralCharacter_classDual c.pos]; rfl

theorem diagUnit_eq_scalar {ι : Type} [Fintype ι] [DecidableEq ι] (u : x.Kˣ) :
    dgU (x := x) (fun _ : ι => (1 : ℤ)) u = Matrix.GeneralLinearGroup.scalar ι u := by
  apply Units.ext
  simp [dgU, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]

end AdmissibleField.LineDominanceDualSegments
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.LineDominanceDualSegments
open LocalHarmonicAnalysis.LinkedSegments (Cl Cu dm)
open WeilDeligneTheory (Pt)
open BaseChangeAndInduction (nu cc tw)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass RamifiedProductsRamified)
variable {x : Pt}

def part (p : Cl x × ℕ) (j : ℕ) : Multiset (Cl x) := (Multiset.range j).map fun i : ℕ => tw (nu x (i - p.2 / 2)) p.1

theorem part_le {p : Cl x × ℕ} {j : ℕ} (h : j ≤ p.2 + 1) : part p j ≤ AutomorphicTensorProduct.str p := by
  rw [AutomorphicTensorProduct.str, Finset.range_val]
  exact Multiset.map_le_map (Multiset.range_le.2 h)

theorem part_card (p : Cl x × ℕ) (j : ℕ) : Multiset.card (part p j) = j := by simp [part]

theorem part_prod {p : Cl x × ℕ} (h : dm p.1 = 1) (j : ℕ) {u : x.Kˣ} (hu : ‖(u : x.K)‖ = 1) :
    ((part p j).map fun a => cc a u).prod = cc p.1 u ^ j := by
  rw [part, Multiset.map_map]
  have e : (Multiset.range j).map ((fun a => cc a u) ∘ fun i : ℕ => tw (nu x (i - p.2 / 2)) p.1) =
      (Multiset.range j).map fun _ => cc p.1 u := Multiset.map_congr rfl fun i _ => cc_tw_unit h _ hu
  rw [e, Multiset.map_const', Multiset.prod_replicate]
  simp

theorem filter_str (p : Cl x × ℕ) :
    (AutomorphicTensorProduct.str p).filter (¬ IsUnramifiedCharacterClass ·) = if IsUnramifiedCharacterClass p.1 then 0 else AutomorphicTensorProduct.str p := by
  split_ifs with h
  · refine Multiset.filter_eq_nil.2 fun a ha => ?_
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact not_not.2 ((unr_tw _).2 h)
  · refine Multiset.filter_eq_self.2 fun a ha => ?_
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    exact fun k => h ((unr_tw _).1 k)

theorem filter_sum {r : ℕ} (s : Finset (Fin r)) (f : Fin r → Multiset (Cl x)) :
    (∑ i ∈ s, f i).filter (¬ IsUnramifiedCharacterClass ·) = ∑ i ∈ s, (f i).filter (¬ IsUnramifiedCharacterClass ·) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

theorem ram_zero {r : ℕ} (b : Fin r → Cl x × ℕ) (j : Fin r → ℕ) (hj : ∀ i, j i ≤ (b i).2 + 1) (hd : ∀ i, dm (b i).1 = 1)
    {S : Multiset (Cl x)} (hS : S = ∑ i, AutomorphicTensorProduct.str (b i)) (I : RamifiedProductsRamified S)
    (hp : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → ∏ i, cc (b i).1 u ^ j i = 1) (i : Fin r) (hi : ¬ IsUnramifiedCharacterClass (b i).1) : j i = 0 := by
  let f : Fin r → Multiset (Cl x) := fun i => if IsUnramifiedCharacterClass (b i).1 then 0 else part (b i) (j i)
  have le : ∑ i, f i ≤ S.filter (¬ IsUnramifiedCharacterClass ·) := by
    have e : S.filter (¬ IsUnramifiedCharacterClass ·) = ∑ i, (AutomorphicTensorProduct.str (b i)).filter (¬ IsUnramifiedCharacterClass ·) := by
      rw [hS]
      exact filter_sum _ _
    rw [e]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [filter_str]
    simp only [f]
    split_ifs
    · exact le_rfl
    · exact part_le (hj i)
  have z : ∑ i, f i = 0 := by
    by_contra ne
    obtain ⟨u, hu, h⟩ := I _ le ne
    apply h
    have e : ((∑ i, f i).map fun a => cc a u) = ∑ i, (f i).map fun a => cc a u :=
      map_sum (Multiset.mapAddMonoidHom fun a => cc a u) _ _
    rw [e, Multiset.prod_sum, ← hp u hu]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [f]
    split_ifs with k
    · simp [unr_cc k hu]
    · exact part_prod (hd i) _ hu
  have := (Finset.sum_eq_zero_iff.1 z) i (Finset.mem_univ _)
  simp only [f, if_neg hi] at this
  simpa [part_card] using congrArg Multiset.card this

end AdmissibleField.LineDominanceDualSegments
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.LineDominanceDualSegments
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer hiding IndS dualP
open LocalHarmonicAnalysis.SquareIntegrableExponents (HasInvariantEigenfunctional Ex S)
open LocalHarmonicAnalysis.WhittakerTypeLFactors (IsRealExponent SatisfiesTemperedBound)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm ClassSubquotientOfProduct IsQuotientOfProduct₂ ClassEmbedsInProduct Dat dm_class_eq_card exists_dat)
open LocalHarmonicAnalysis.GeometricLemma (nx IsSegmentClassOf dl)
open WeilDeligneTheory (Pt)
open BaseChangeAndInduction (nu cc)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments RamifiedProductsRamified dgU XEu Nil GeometricLemmaWithUnits SegmentJacquetUnitAction)
variable {x : Pt} {n : ℕ}

def SegmentHinge (θ : ℝ) (p : Cl x × ℕ) : ℝ := if IsUnramifiedCharacterClass p.1 then ((p.2 + 1 : ℕ) : ℝ) * max (nx p.1 - θ) 0 else 0

theorem card_seg {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Rp (GLv ι x.v)} (g : σ.Good) {p : Cl x × ℕ} (c : Cu p.1) (d : dm p.1 = 1)
    (h : cl σ = dl (AutomorphicTensorProduct.qs p)) : Fintype.card ι = p.2 + 1 := by
  have := dm_class_eq_card g
  rw [h, dual_qs_eq_qs_dp c, CyclicBaseChange.LocalDominance.dm_qs_eq_mul (cuspidal_dualSegment c), dim_dp_eq_one d] at this
  simpa [dp] using this.symm

theorem lo' (Gu : GeometricLemmaWithUnits) (Su : SegmentJacquetUnitAction) {γ : Blocks n} {σ : ∀ i, Rp (GLv (γ.B i) x.v)} {ρ : Rp (GLv (Fin n) x.v)} (g : ∀ i, (σ i).Good)
    (s : AutomorphicComparison.IsSubquotientRep (ParabolicInducedSpace γ σ 0) ρ) {b : Fin γ.r → Cl x × ℕ} (cb : ∀ i, Cu (b i).1) (db : ∀ i, dm (b i).1 = 1)
    (hcl : ∀ i, cl (σ i) = dl (AutomorphicTensorProduct.qs (b i))) {T : Multiset (Cl x)} (I : RamifiedProductsRamified T) (hT : T = ∑ i, AutomorphicTensorProduct.str (b i)) {c : ℕ} (hc : c ≤ n)
    {y : ℝ} (h : XEu ρ (om n c) y) (θ : ℝ) : -y - c * θ ≤ ∑ i, SegmentHinge θ (b i) := by
  obtain ⟨s', w, p, hy, hU⟩ := Gu x n γ σ ρ (om n c) y g s h
  let m : Fin γ.r → ℤ := fun i => ∑ a : γ.B i, om n c (s' a.1)
  have o0 : ∀ a, 0 ≤ om n c a ∧ om n c a ≤ 1 := fun a => by simp only [om]; split_ifs <;> simp
  have m0 : ∀ i, 0 ≤ m i := fun i => Finset.sum_nonneg fun a _ => (o0 _).1
  have m1 : ∀ i, m i ≤ Fintype.card (γ.B i) := fun i => by
    have : m i ≤ ∑ a : γ.B i, (1 : ℤ) := Finset.sum_le_sum fun a _ => (o0 _).2
    simpa using this
  have ms : ∑ i, (m i : ℝ) = c := by
    have h1 := LocalHarmonicAnalysis.SquareIntegrableExponents.sum_blk (β := γ) (x := fun a => om n c (s' a)) (fun _ => (1 : ℝ))
    have h2 := (LocalHarmonicAnalysis.WhittakerTypeLFactors.fundamentalCoweight_form_and_sum (n := n) hc).2
    rw [← Equiv.sum_comp s'] at h2
    have h3 := congrArg (Int.cast (R := ℝ)) h2
    push_cast at h3 h1
    simp only [mul_one] at h1
    simpa [m, h3] using h1
  have wc : ∀ i, Fintype.card (γ.B i) = (b i).2 + 1 := fun i => card_seg (g i) (cb i) (db i) (hcl i)
  have sg : ∀ i, IsSegmentClassOf (cl (σ i)) (dp (b i)).1 (b i).2 := fun i => by
    rw [hcl i]; exact segment_dual (AutomorphicTensorProduct.SG_qs_of_cu (cb i))
  have hz : ∀ i, ¬ IsUnramifiedCharacterClass (b i).1 → m i = 0 := fun i hi => by
    have hp : ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → ∏ i, cc (b i).1 u ^ (m i).toNat = 1 := fun u hu => by
      have k := hU u hu (fun i => ((cc (dp (b i)).1 u ^ (m i) : ℂˣ) : ℂ)) fun i =>
        Su x (γ.B i) (σ i) (dp (b i)).1 (b i).2 (fun a => om n c (s' a.1)) u (g i) (sg i) (dim_dp_eq_one (db i)) hu
      have k' : ∏ i, (cc (dp (b i)).1 u ^ (m i) : ℂˣ) = 1 := Units.ext (by
        rw [Units.coe_prod]; simpa using k)
      have e : ∀ i, (cc (dp (b i)).1 u ^ (m i) : ℂˣ) = (cc (b i).1 u ^ (m i).toNat)⁻¹ := fun i => by
        rw [cc_dp (cb i), _root_.inv_zpow, ← zpow_natCast, Int.toNat_of_nonneg (m0 i)]
      simp only [e] at k'
      rw [Finset.prod_inv_distrib] at k'
      exact inv_eq_one.1 k'
    have : (m i).toNat = 0 := ram_zero b (fun i => (m i).toNat) (fun i => by have := m1 i; rw [wc i] at this; omega) db hT I hp i hi
    have e := Int.toNat_of_nonneg (m0 i)
    omega
  have B : ∀ i, -w i - m i * θ ≤ SegmentHinge θ (b i) := fun i => by
    have T' : SatisfiesTemperedBound (σ i) (nx (dp (b i)).1) := (sg i).tc.2.1
    have k := T' _ _ (p i)
    rw [nx_dp_eq_neg (cb i)] at k
    have e2 : (∑ a : γ.B i, om n c (s' a.1)) = m i := rfl
    rw [e2] at k
    have k' : -w i - m i * θ ≤ (m i : ℝ) * (nx (b i).1 - θ) := by nlinarith
    rw [SegmentHinge]
    split_ifs with hu
    · have c1 : (m i : ℝ) ≤ ((b i).2 + 1 : ℕ) := by exact_mod_cast wc i ▸ m1 i
      have c0 : (0 : ℝ) ≤ m i := Int.cast_nonneg (m0 i)
      calc -w i - m i * θ ≤ (m i : ℝ) * (nx (b i).1 - θ) := k'
        _ ≤ m i * max (nx (b i).1 - θ) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) c0
        _ ≤ _ := mul_le_mul_of_nonneg_right c1 (le_max_right _ _)
    · have := hz i hu
      simpa [this] using k'
  calc -y - c * θ = ∑ i, (-w i - m i * θ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, ms, hy]
    _ ≤ _ := Finset.sum_le_sum fun i _ => B i
end AdmissibleField.LineDominanceDualSegments
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleField.LineDominanceDualSegments
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open SymplecticTransfer hiding IndS dualP
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm ClassSubquotientOfProduct IsQuotientOfProduct₂ ClassEmbedsInProduct Dat dm_class_eq_card exists_dat)
open LocalHarmonicAnalysis.GeometricLemma (nx IsSegmentClassOf dl)
open WeilDeligneTheory (Pt)
open BaseChangeAndInduction (nu cc)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments RamifiedProductsRamified dgU XEu GeometricLemmaWithUnits SegmentJacquetUnitAction DualOfSubquotient UnramifiedSegmentsMoveToFront UpU LineDom)
variable {x : Pt} {n : ℕ}

def IsFrontSegment (θ : ℝ) (q : Cl x × ℕ) : Prop := IsUnramifiedCharacterClass q.1 ∧ θ < nx q.1
def FrontSegmentHinge (θ : ℝ) (p : Cl x × ℕ) : ℝ := ((p.2 + 1 : ℕ) : ℝ) * if IsFrontSegment θ p then nx p.1 - θ else 0

theorem Fh_eq_Gf (θ : ℝ) (p : Cl x × ℕ) : FrontSegmentHinge θ p = SegmentHinge θ p := by
  rw [FrontSegmentHinge, SegmentHinge, IsFrontSegment]
  by_cases h : IsUnramifiedCharacterClass p.1
  · by_cases k : θ < nx p.1
    · simp [h, k, max_eq_left (sub_pos.2 k).le]
    · simp [h, k, max_eq_right (sub_nonpos.2 (not_lt.1 k))]
  · simp [h]

theorem core (Sd : DualOfSubquotient) (Uu : UpU) (Gu : GeometricLemmaWithUnits) (Su : SegmentJacquetUnitAction) {L l' : List (Cl x × ℕ)} {J : Cl x} (c : ∀ q ∈ L, Cu q.1 ∧ dm q.1 = 1)
    (c' : ∀ p ∈ l', Cu p.1 ∧ dm p.1 = 1) (θ : ℝ) (pw : L.Pairwise fun p q => IsFrontSegment θ q → IsFrontSegment θ p) (hq : IsQuotientOfProduct₂ J (L.map AutomorphicTensorProduct.qs))
    (hs : ClassSubquotientOfProduct J (l'.map AutomorphicTensorProduct.qs)) (I : RamifiedProductsRamified (supp J)) : (L.map (FrontSegmentHinge θ)).sum ≤ (l'.map (SegmentHinge θ)).sum := by
  have hT : supp J = (Multiset.ofList l').bind AutomorphicTensorProduct.str := AutomorphicTensorProduct.sq_supp (fun p m => (c' p m).1) hs
  obtain ⟨n, ρ, β, π, g, e, d, q⟩ := LocalHarmonicAnalysis.GeometricLemma.EL_dl_map_of_QL hq
  have hs' := Sd x J _ hs
  have dims : (((l'.map AutomorphicTensorProduct.qs).map dl).map dm).sum = n := by rw [← hs'.dim.1, ← e, dm_class_eq_card g]; simp
  obtain ⟨γ, σ, d'⟩ := exists_dat hs'.dim.2 dims
  have s := ClassSubquotientOfProduct.any g d' (e ▸ hs')
  rw [List.map_map] at d d'
  obtain ⟨a, rfl, ha⟩ := LocalHarmonicAnalysis.LinkedSegments.Dat.fn d
  obtain ⟨b, rfl, hb⟩ := LocalHarmonicAnalysis.LinkedSegments.Dat.fn d'
  have ca : ∀ i, Cu (a i).1 := fun i => (c _ (List.mem_ofFn.2 ⟨i, rfl⟩)).1
  have da : ∀ i, dm (a i).1 = 1 := fun i => (c _ (List.mem_ofFn.2 ⟨i, rfl⟩)).2
  have cb : ∀ i, Cu (b i).1 := fun i => (c' _ (List.mem_ofFn.2 ⟨i, rfl⟩)).1
  have db : ∀ i, dm (b i).1 = 1 := fun i => (c' _ (List.mem_ofFn.2 ⟨i, rfl⟩)).2
  have he : ∀ i, LocalHarmonicAnalysis.SquareIntegrableExponents.HasCentralExponent (π i) (Fintype.card (β.B i) * (-nx (a i).1)) := fun i => by
    have := AutomorphicRepresentationsGL.Lc.ne_B β i
    have k := LocalHarmonicAnalysis.GeometricLemma.CE_card_mul_nx_cl (d.1 i)
    rw [ha i, Function.comp, LocalHarmonicAnalysis.GeometricLemma.nx_dl_eq_neg (AutomorphicTensorProduct.dm_qs_pos (ca i)), AutomorphicTensorProduct.nx_qs_eq_nx_fst (ca i)] at k
    exact k
  have so' : ∀ i j : Fin β.r, i < j → IsFrontSegment θ (a j) → IsFrontSegment θ (a i) := fun i j l => List.pairwise_ofFn.1 pw l
  have hm : ∀ i j, IsFrontSegment θ (a i) → ¬ IsFrontSegment θ (a j) → i < j := fun i j h k => by
    by_contra l
    rcases (not_lt.1 l).eq_or_lt with rfl | l
    · exact k h
    · exact k (so' _ _ l h)
  obtain ⟨c0, le, hi⟩ : ∃ c0 ≤ n, ∀ u : Fin n, IsFrontSegment θ (a (β.blk u)) ↔ u.val < c0 :=
    ⟨_, by simpa using Finset.card_le_univ (α := Fin n) _, fun u => (Fin.lt_card_filter_univ_iff_apply_of_imp
      (fun u => IsFrontSegment θ (a (β.blk u))) fun u w l m => by
        rcases (β.mono l).eq_or_lt with e | e
        · rwa [e]
        · exact so' _ _ e m).symm⟩
  have un : ∀ i, IsFrontSegment θ (a i) → ∀ u : x.Kˣ, ‖(u : x.K)‖ = 1 → (π i).π (dgU (fun _ => 1) u) = 1 := fun i h u hu => by
    have k : cc (cl (π i)) u = 1 := by
      rw [ha i, Function.comp, dual_qs_eq_qs_dp (ca i), centralCharacter_segment_eq_pow (cuspidal_dualSegment (ca i)) (dim_dp_eq_one (da i)) hu, cc_dp (ca i), unr_cc h.1 hu]
      simp
    rw [diagUnit_eq_scalar, BaseChangeAndInduction.cc_spec (d.1 i) u, k]
    simp
  have Y := Uu x n c0 β π ρ (fun i => -nx (a i).1) (fun i => IsFrontSegment θ (a i)) g d.1 q he hi hm un
  have hT' : supp J = ∑ i, AutomorphicTensorProduct.str (b i) := by
    rw [hT, Multiset.bind, Multiset.join, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  have Z := lo' Gu Su d'.1 s cb db hb (hT' ▸ I) hT' le Y θ
  have wa : ∀ i, (Fintype.card (β.B i) : ℝ) = ((a i).2 + 1 : ℕ) := fun i => by
    rw [card_seg (d.1 i) (ca i) (da i) (ha i)]
  have h3 : ((∑ u, om n c0 u : ℤ) : ℝ) = c0 := by rw [(LocalHarmonicAnalysis.WhittakerTypeLFactors.fundamentalCoweight_form_and_sum (n := n) le).2]; simp
  have L : (List.map (FrontSegmentHinge θ) (List.ofFn a)).sum = -(∑ u, (om n c0 u : ℝ) * -nx (a (β.blk u)).1) - c0 * θ := by
    have h1 := LocalHarmonicAnalysis.SquareIntegrableExponents.sum_blk (β := β) (x := 1) (fun i => if IsFrontSegment θ (a i) then nx (a i).1 - θ else 0)
    push_cast at h3
    rw [← h3, Finset.sum_mul]
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp, FrontSegmentHinge]
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Int.cast_natCast, Int.cast_one, one_mul] at h1
    rw [Finset.sum_congr rfl fun i _ => by rw [← wa i]]
    refine h1.trans ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases k : u.val < c0
    · simp [om, k, (hi u).2 k]
    · have k' : ¬ IsFrontSegment θ (a (β.blk u)) := fun h => k ((hi u).1 h)
      simp [om, k, k']
  have R : (List.map (SegmentHinge θ) (List.ofFn b)).sum = ∑ i, SegmentHinge θ (b i) := by
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp]
  rw [L, R]
  exact Z
end AdmissibleField.LineDominanceDualSegments
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open LocalHarmonicAnalysis.LinkedSegments (Cl supp Cu dm ClassSubquotientOfProduct IsQuotientOfProduct₂ ClassEmbedsInProduct)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open WeilDeligneTheory (Pt)
open BaseChangeAndInduction (nu)
open AdmissibleField.UnramifiedLineDominance (IsUnramifiedCharacterClass unramifiedSegments)
namespace AdmissibleField
namespace LineDominanceDualSegments
variable {x : Pt}

theorem hg_unr (θ : ℝ) (M : List (Cl x × ℕ)) (h : ∀ p ∈ M, dm p.1 = 1) :
    CyclicBaseChange.hg θ (unramifiedSegments (M : Multiset (Cl x × ℕ))) = (M.map (SegmentHinge θ)).sum := by
  induction M with
  | nil => simp [unramifiedSegments, CyclicBaseChange.hg]
  | cons p M ih =>
    have e := ih fun q m => h q (by simp [m])
    have d := h p (by simp)
    simp only [unramifiedSegments, CyclicBaseChange.hg] at e ⊢
    rw [← Multiset.cons_coe, List.map_cons, List.sum_cons, ← e]
    by_cases k : IsUnramifiedCharacterClass p.1
    · rw [Multiset.filter_cons_of_pos (p := fun q : Cl x × ℕ => IsUnramifiedCharacterClass q.1) _ k, Multiset.map_cons, Multiset.sum_cons, SegmentHinge, if_pos k, d]
      push_cast; simp
    · rw [Multiset.filter_cons_of_neg (p := fun q : Cl x × ℕ => IsUnramifiedCharacterClass q.1) _ k, SegmentHinge, if_neg k]; simp

theorem sum_split (θ : ℝ) (l : List (Cl x × ℕ)) :
    ((l.filter (fun q => IsUnramifiedCharacterClass q.1 ∧ θ < nx q.1) ++ l.filter fun q => ¬ (IsUnramifiedCharacterClass q.1 ∧ θ < nx q.1)).map (FrontSegmentHinge θ)).sum = (l.map (SegmentHinge θ)).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_append, List.sum_append] at ih ⊢
    by_cases k : IsUnramifiedCharacterClass p.1 ∧ θ < nx p.1
    · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact k),
        List.filter_cons_of_neg (by simp only [decide_eq_true_eq, not_not]; exact k)]
      simp only [List.map_cons, List.sum_cons]
      rw [Fh_eq_Gf]; linarith
    · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact k),
        List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact k)]
      simp only [List.map_cons, List.sum_cons]
      rw [Fh_eq_Gf]; linarith

theorem dm_eq_of_mem_str {p : Cl x × ℕ} {b : Cl x} (h : b ∈ AutomorphicTensorProduct.str p) : dm b = dm p.1 := by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
  exact BaseChangeAndInduction.rank_class_twist (BaseChangeAndInduction.nu_cont _) _

theorem exists_mem_segment_string (p : Cl x × ℕ) : ∃ b, b ∈ AutomorphicTensorProduct.str p :=
  ⟨_, Multiset.mem_map.2 ⟨0, show 0 ∈ Finset.range _ from Finset.mem_range.2 (Nat.succ_pos _), rfl⟩⟩

end LineDominanceDualSegments

open LineDominanceDualSegments in
theorem lineDom (Sd : AdmissibleField.UnramifiedLineDominance.DualOfSubquotient) (Fr : AdmissibleField.UnramifiedLineDominance.UnramifiedSegmentsMoveToFront) (Uu : AdmissibleField.UnramifiedLineDominance.UpU) (Gu : AdmissibleField.UnramifiedLineDominance.GeometricLemmaWithUnits) (Su : AdmissibleField.UnramifiedLineDominance.SegmentJacquetUnitAction) : AdmissibleField.UnramifiedLineDominance.LineDom :=
  fun x l L Ms J c so hM hq hs I θ => by
  let f : Cl x → List (Cl x × ℕ) := fun a => (Ms a).toList
  have F : List.Forall₂ ClassEmbedsInProduct L (L.map fun a => (f a).map AutomorphicTensorProduct.qs) := List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a h =>
    (AutomorphicTensorProduct.IsUnlinkedSegmentProduct.el (l := (Ms a).toList) (by rw [Multiset.coe_toList]; exact hM a h)).1)
  have e : (L.map fun a => (f a).map AutomorphicTensorProduct.qs).flatten = (L.flatMap f).map AutomorphicTensorProduct.qs := by
    simp only [List.flatMap_def, List.map_flatten, List.map_map]; rfl
  have S := hs.stage F
  rw [e] at S
  have m : ((L.flatMap f : List _) : Multiset (Cl x × ℕ)) = (L : Multiset (Cl x)).bind Ms := by
    clear e F S hs hM
    induction L with
    | nil => simp
    | cons a L ih => rw [List.flatMap_cons, ← Multiset.coe_add, ih, ← Multiset.cons_coe, Multiset.cons_bind]; simp [f]
  have cu' : ∀ p ∈ L.flatMap f, Cu p.1 := fun p hp => by
    obtain ⟨a, ha, hp⟩ := List.mem_flatMap.1 hp
    exact (hM a ha).cu p (by simpa [f] using hp)
  have t1 := AutomorphicTensorProduct.sq_supp (fun p m => (c p m).1) hq.sq
  have t2 := AutomorphicTensorProduct.sq_supp cu' S
  have c' : ∀ p ∈ L.flatMap f, Cu p.1 ∧ dm p.1 = 1 := fun p hp => by
    refine ⟨cu' p hp, ?_⟩
    obtain ⟨b, hb⟩ := exists_mem_segment_string p
    have h2 : b ∈ (Multiset.ofList (L.flatMap f)).bind AutomorphicTensorProduct.str := Multiset.mem_bind.2 ⟨p, hp, hb⟩
    rw [← t2, t1] at h2
    obtain ⟨q, hq', hb'⟩ := Multiset.mem_bind.1 h2
    rw [← dm_eq_of_mem_str hb, dm_eq_of_mem_str hb']
    exact (c q hq').2
  have dl' : ∀ q ∈ (l.filter (fun q => IsUnramifiedCharacterClass q.1 ∧ θ < nx q.1) ++ l.filter fun q => ¬ (IsUnramifiedCharacterClass q.1 ∧ θ < nx q.1)), Cu q.1 ∧ dm q.1 = 1 :=
    fun q hq' => by
    rcases List.mem_append.1 hq' with h | h <;> exact c q (List.mem_filter.1 h).1
  have pw : (l.filter (fun q => IsUnramifiedCharacterClass q.1 ∧ θ < nx q.1) ++ l.filter fun q => ¬ (IsUnramifiedCharacterClass q.1 ∧ θ < nx q.1)).Pairwise
      fun p q => IsFrontSegment θ q → IsFrontSegment θ p := by
    refine List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun a ha b _ _ => ?_,
      List.pairwise_of_forall_mem_list fun a _ b hb h => ?_, fun a ha b _ _ => ?_⟩
    · simpa [IsFrontSegment] using (List.mem_filter.1 ha).2
    · have k : ¬ (IsUnramifiedCharacterClass b.1 ∧ θ < nx b.1) := by simpa only [decide_eq_true_eq] using (List.mem_filter.1 hb).2
      exact absurd h k
    · simpa [IsFrontSegment] using (List.mem_filter.1 ha).2
  have Z := core Sd Uu Gu Su dl' c' θ pw (Fr x l J θ c so hq) S I
  rw [sum_split] at Z
  rw [← m, hg_unr θ _ fun p hp => (c' p hp).2, hg_unr θ _ fun p hp => (c p hp).2]
  exact Z
end AdmissibleField
end
end
