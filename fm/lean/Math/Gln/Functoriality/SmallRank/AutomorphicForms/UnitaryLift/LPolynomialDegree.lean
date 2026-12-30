import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.LPolynomialDegreeBound
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂)
open AutomorphicRepresentationsGL.Red (du th)
open Polynomial
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La Xs lR GG)
variable {x : Pt} {n m : ℕ} {ψ : AddChar x.K Circle} {a b : Cl x} {P Q : ℂ[X]}
theorem deg_le_of_roots (h : Q.Separable) (h0 : Q.eval 0 = 1) (d : ℕ) (d0 : 0 < d)
    (k : ∀ y y', Q.eval y = 0 → Q.eval y' = 0 → y ^ d = y' ^ d) : Q.natDegree ≤ d := by
  have Q0 : Q ≠ 0 := by rintro rfl; simp at h0
  rw [← (splits_iff_card_roots).1 (IsAlgClosed.splits Q)]
  rcases Q.roots.empty_or_exists_mem with e | ⟨y0, hy0⟩
  · rw [e]; simp
  have nd := nodup_roots h
  have hy0' : Q.eval y0 = 0 := (mem_roots Q0).1 hy0
  have R0 : (X ^ d - C (y0 ^ d) : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero d0 _
  have sub : Q.roots.toFinset ⊆ (X ^ d - C (y0 ^ d) : ℂ[X]).roots.toFinset := fun y hy => by
    have := (mem_roots Q0).1 (Multiset.mem_toFinset.1 hy)
    rw [Multiset.mem_toFinset, mem_roots R0]
    simp [k y y0 this hy0']
  calc Q.roots.card = Q.roots.toFinset.card := (Multiset.toFinset_card_of_nodup nd).symm
    _ ≤ (X ^ d - C (y0 ^ d) : ℂ[X]).roots.toFinset.card := Finset.card_le_card sub
    _ ≤ (X ^ d - C (y0 ^ d) : ℂ[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ d - C (y0 ^ d) : ℂ[X]).natDegree := card_roots' _
    _ = d := natDegree_X_pow_sub_C

theorem cusp_deg (G : GoodPsi x ψ) (h : Cu a) (h' : Cu b) (l : IsRankinSelbergLPolynomial ψ a b Q) : Q.natDegree ≤ dm a := by
  obtain ⟨sp, z⟩ := l.cusp G h h'
  have h0 : Q.eval 0 = 1 := by obtain ⟨_, _, _, _, _, _, _, _, L⟩ := l; exact L.1
  refine deg_le_of_roots sp h0 _ h.pos fun y y' e e' => ?_
  have y0 : y ≠ 0 := by rintro rfl; simp [h0] at e
  have y0' : y' ≠ 0 := by rintro rfl; simp [h0] at e'
  obtain ⟨s, rfl⟩ := X_surj (v := x.v) y0
  obtain ⟨s', rfl⟩ := X_surj (v := x.v) y0'
  have k := (z s).1 e
  have k' := (z s').1 e'
  have c := congrArg cc (k.trans k'.symm)
  rw [cc_tw (nu_cont s) h.pos, cc_tw (nu_cont s') h.pos] at c
  have c2 := mul_right_cancel c
  have := congrArg (fun χ : Chr x => (χ (SymplecticTransfer.unif x.v) : ℂ)) c2
  simpa [BaseChangeAndInduction.SupportCharacterSeparation.nu_unif, Xs] using this

theorem sum_card_B (β : SymplecticTransfer.Blocks n) : ∑ j, Fintype.card (β.B j) = n := by
  rw [← Fintype.card_sigma]
  exact (Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk)).trans (Fintype.card_fin n)
theorem natDegree_lPolynomial_le (G : GoodPsi x ψ) (l : IsRankinSelbergLPolynomial ψ a b P) : P.natDegree ≤ dm a * dm b := by
  obtain ⟨n, m, ρ, ρ', i, i', rfl, rfl, L⟩ := l
  obtain ⟨M, c, q⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (generic_class_of_irreducibleGeneric i).1
  obtain ⟨M', c', q'⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (generic_class_of_irreducibleGeneric i').1
  obtain ⟨β, π, d⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat (n := n) q.dim.2 (by simpa [dm_class_eq_card i.2.1] using q.dim.1.symm)
  obtain ⟨β', π', d'⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat (n := m) q'.dim.2 (by simpa [dm_class_eq_card i'.2.1] using q'.dim.1.symm)
  have s1 := sub_sq G (q.sq.any i.2.1 d)
  have s2 := sub_sq G (q'.sq.any i'.2.1 d')
  have gb := blocks_generic_of_classes_generic G d fun a m => (c a m).gp G
  have gb' := blocks_generic_of_classes_generic G d' fun a m => (c' a m).gp G
  have ig : ∀ j, RankinSelbergGammaFactors.IsIrreducibleGeneric ψ (reindexToFin (π j)) := fun j => ⟨card_B j, Lc.good_reidx _ (gb j).1, (gb j).2⟩
  have ig' : ∀ j, RankinSelbergGammaFactors.IsIrreducibleGeneric ψ (reindexToFin (π' j)) := fun j => ⟨card_B j, Lc.good_reidx _ (gb' j).1, (gb' j).2⟩
  obtain ⟨t, T⟩ := exists_tempered_exponents_of_cuspidal fun j => cuspidal_of_class_cuspidal G (ig j) (by unfold reindexToFin; rw [cl_rx']; exact c _ (d.mem j))
  obtain ⟨t', T'⟩ := exists_tempered_exponents_of_cuspidal fun j => cuspidal_of_class_cuspidal G (ig' j) (by unfold reindexToFin; rw [cl_rx']; exact c' _ (d'.mem j))
  choose Q Qd l ld using exists_isReindexedLPolynomial_and_dual G gb gb'
  obtain ⟨P1, _, _, L1⟩ := exists_LE i.1 i'.1 (gb.wt G) (gb'.wt G)
  have L1 := (lPolynomial_of_lEpsilonFactors G.1 G.2 Red.smooth_induced_rep Red.smooth_induced_rep L1).1
  have hd := (lGenerator_dvd_of_subset L L1 (FK_subset_of_Wh_subset s1.1 s2.2)).trans (ub j31 G i.1 i'.1 gb gb' T T' l ld L1)
  have Q1 : ∀ j j', (Q j j').eval 0 = 1 := fun j j' => (l j j').1
  have ne : ∀ j j', Q j j' ≠ 0 := fun j j' e => by simpa [e] using Q1 j j'
  have ne2 : ∀ j, ∏ j', Q j j' ≠ 0 := fun j => Finset.prod_ne_zero_iff.2 fun j' _ => ne j j'
  have ne3 : (∏ j, ∏ j', Q j j') ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ne2 j
  have dq : ∀ j j', (Q j j').natDegree ≤ Fintype.card (β.B j) * Fintype.card (β'.B j') := fun j j' => by
    have := cusp_deg G (c _ (d.mem j)) (c' _ (d'.mem j')) (isRankinSelbergLPolynomial_class G (ig j) (ig' j') (l j j'))
    rw [dm_class_eq_card (gb j).1] at this
    exact this.trans (Nat.le_mul_of_pos_right _ (card_B j'))
  refine (natDegree_le_of_dvd hd ne3).trans ?_
  rw [natDegree_prod _ _ fun j _ => ne2 j]
  simp only [natDegree_prod _ _ fun j' _ => ne _ j']
  refine le_trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => dq j j') ?_
  rw [← Finset.sum_mul_sum, sum_card_B, sum_card_B]
  exact le_of_eq (by simp [dm_class_eq_card i.2.1, dm_class_eq_card i'.2.1])
end UnitaryLift.LPolynomialDegreeBound
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryLift.LPolynomialDegreeBound
open AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction BaseChangeAndInduction.G
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_eq cl_out dm_class_eq_card iso_of_class_eq₂ good_cl Dat ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ generic_iff_isGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_cl mirrorClass_mirrorClass ind_cl class_eq_of_iso cl_rx' IsDualClass₂)
open AutomorphicRepresentationsGL.Red (du th)
open Polynomial
open LocalHarmonicAnalysis LocalHarmonicAnalysis.WhittakerTypeLFactors
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La Xs lR GG)
variable {x : Pt} {ψ : AddChar x.K Circle} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem repIso_refl₂ {H : Type} [Group H] (ρ : Rp H) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ := ⟨LinearEquiv.refl ℂ _, fun _ _ => rfl⟩
theorem squareIntegrableRep_mem_discrete (δ : SymplecticTransfer.SqInt x.v ι) : AutomorphicRepresentationsGL.InD (AutomorphicComparison.squareIntegrableRep δ) 0 :=
  ⟨δ, LinearEquiv.refl ℂ _, fun g y => by simp [AutomorphicComparison.Rp.tw]⟩
theorem tempered_squareIntegrableRep [Nonempty ι] (δ : SymplecticTransfer.SqInt x.v ι) : SatisfiesTemperedBound (AutomorphicComparison.squareIntegrableRep δ) 0 := by
  obtain ⟨d, e⟩ := LocalHarmonicAnalysis.GeometricLemma.isSegmentClass_of_essentiallySquareIntegrable LocalHarmonicAnalysis.quasiSquareIntegrableIffSegment₂ (squareIntegrableRep_mem_discrete δ)
  simpa [e] using (LocalHarmonicAnalysis.GeometricLemma.IsSegmentClass.tc d).2.1
theorem gen_sq (G : GoodPsi x ψ) (δ : SymplecticTransfer.SqInt x.v ι) : AutomorphicRepresentationsGL.Generic (reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) ψ := by
  have g : (reindexToFin (AutomorphicComparison.squareIntegrableRep δ)).Good := Lc.good_reidx _ (AutomorphicComparison.sq_good δ)
  have i : AutomorphicRepresentationsGL.InD (reindexToFin (AutomorphicComparison.squareIntegrableRep δ)) 0 := LocalHarmonicAnalysis.LinkedSegments.essentiallySquareIntegrable_of_iso (Fintype.equivFin ι).symm (repIso_refl₂ _) (squareIntegrableRep_mem_discrete δ)
  exact (generic_class_iff_generic g).1 ((generic_iff_isGenericClass g).1 (LocalHarmonicAnalysis.DescendingProductExponents.generic_of_essentiallySquareIntegrable G i))
theorem norm_qPow_neg (s : ℂ) : ‖Xs x.v s‖ = SymplecticTransfer.qv x.v ^ (-s.re) := by
  rw [Xs, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _)]; simp
theorem root_ind (G : GoodPsi x ψ) {n m : ℕ} {β : SymplecticTransfer.Blocks n} {β' : SymplecticTransfer.Blocks m} {π : ∀ i, Rp (GLv (β.B i) x.v)}
    {π' : ∀ i, Rp (GLv (β'.B i) x.v)} (hn : 0 < n) (hm : 0 < m) (h : HasIrreducibleGenericBlocks π ψ) (h' : HasIrreducibleGenericBlocks π' ψ) {t : Fin β.r → ℝ}
    {t' : Fin β'.r → ℝ} (a : Antitone t) (a' : Antitone t') (T : ∀ i, SatisfiesTemperedBound (π i) (t i)) (T' : ∀ j, SatisfiesTemperedBound (π' j) (t' j))
    {c : ℝ} (hc : ∀ i j, c ≤ t i + t' j) {P : ℂ[X]} (L : LL (parabolicProduct β π) (parabolicProduct β' π') ψ P) {y : ℂ} (z : P.eval y = 0) :
    SymplecticTransfer.qv x.v ^ c ≤ ‖y‖ := by
  choose Q Qd q qd using exists_isReindexedLPolynomial_and_dual G h h'
  have e := inducedLFactorMultiplicative_of_gamma j31 G _ n m β β' π π' t t' Q P rfl hn hm h h' a a' T T' q L
  have y0 : y ≠ 0 := by rintro rfl; simp [L.1] at z
  obtain ⟨s, rfl⟩ := X_surj (v := x.v) y0
  rw [e, eval_prod, Finset.prod_eq_zero_iff] at z
  obtain ⟨i, -, z⟩ := z
  rw [eval_prod, Finset.prod_eq_zero_iff] at z
  obtain ⟨j, -, z⟩ := z
  have r := root_satisfiesTemperedBound G (card_B i) (Lc.good_reidx _ (h i).1) (Lc.good_reidx _ (h' j).1) (h i).2 (h' j).2
    ((T i).rx _) ((T' j).rx _) (q i j) z
  rw [norm_qPow_neg]
  exact Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ _).le (by linarith [hc i j])
end UnitaryLift.LPolynomialDegreeBound
end
end
