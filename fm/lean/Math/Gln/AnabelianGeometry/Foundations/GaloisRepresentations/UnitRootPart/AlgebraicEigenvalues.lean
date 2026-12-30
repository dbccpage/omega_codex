import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.UnitRootPart.OpenSubgroups
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ConjugateBounds
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.AlgebraicEigenvalues
open HE HR VirtualRepresentationBasic OpenNormalKernel DegreeOneElement UnitRootSlopeBounds OpenSubgroups DegreeCharacterDensity SlopeDecompositionMain TraceDivisibilityCharacters.KOfA ProductFormulaTraceTheory.InductionInGroup
variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K}
def mt (T : Sys C l S) : ProductFormulaTraceTheory.MatrixValuedFunction (GK K) (PadicAlgCl l) T.d := fun g => if h : g ∈ ConstantExtensionFixingSubgroup C T.c then (T.ρ ⟨g, h⟩).val else 0
theorem systemMatrix_coe₂ (T : Sys C l S) (g : ConstantExtensionFixingSubgroup C T.c) : mt T g = (T.ρ g).val := dif_pos g.2
theorem matrixFunction_property_of_system (T : Sys C l S) : ProductFormulaTraceTheory.IsEllAdicRepUnramifiedOff (ConstantExtensionFixingSubgroup C T.c) S (mt T) := by
  refine ⟨⟨(systemMatrix_coe₂ T 1).trans (by simp), fun a ha b hb => (systemMatrix_coe₂ T (⟨a, ha⟩ * ⟨b, hb⟩)).trans (by rw [map_mul]; simp [mt, ha, hb])⟩, continuousOn_iff_continuous_restrict.2 ?_,
    T.fin.imp fun E a => ⟨a.1, fun g hg => by rw [systemMatrix_coe₂ T ⟨g, hg⟩]; exact a.2 _⟩, fun g hg ⟨s, a, b⟩ => by rw [systemMatrix_coe₂ T ⟨g, hg⟩, T.unr s a.1 a.2 _ b]; rfl⟩
  exact (continuous_matrix T.cont).congr fun g => (systemMatrix_coe₂ T g).symm
theorem Fo_conj_pow {p : ℕ} {g : GK K} {D : ℕ} (h : IsInverseFrobeniusOutside p S g D) (y : GK K) {m : ℕ} (hm : m ≠ 0) : IsInverseFrobeniusOutside p S (y⁻¹ * g ^ m * y) (D * m) := by
  obtain ⟨s, a, b⟩ := h
  exact ⟨act y⁻¹ s, ⟨FrobeniusConjugation₂.act_ne_top _ s a.1, by rw [FrobeniusConjugation₂.below_act]; exact a.2⟩, by convert fr_conj y⁻¹ _ _ (fr_pow b hm) using 1; group⟩
theorem Fo_of_subset {p : ℕ} {g : GK K} {D : ℕ} (h : IsInverseFrobeniusOutside p S g D) {S' : ValuationSubringSet K} (h' : S' ⊆ S) : IsInverseFrobeniusOutside p S' g D := h.imp fun _ a => ⟨⟨a.1.1, fun b => a.1.2 (h' b)⟩, a.2⟩
variable [Fact C.p.Prime]
theorem fi (ok : IsAdmissibleCurveCoordinates C ka S) {c : ℕ} (hc : 1 ≤ c) : (ConstantExtensionFixingSubgroup C c).FiniteIndex := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have := (ConstantExtensionFixingSubgroup C c).quotient_finite_of_isOpen (gc_open ok hc)
  exact Subgroup.finiteIndex_of_finite_quotient
theorem exists_induced_roots_eq_sum_nthRoots (ok : IsAdmissibleCurveCoordinates C ka S) (T : Sys C l S) : ∃ V : TraceDivisibilityCharacters.KOfA.MatrixRepresentation₂ (PadicAlgCl l) (GK K), (1 ≤ T.d → 1 ≤ V.1) ∧
    (∀ g n z s, z ∈ RationalChartPoints C S n → ValuationLiesOverPoint C s z → Fr C.p g⁻¹ s (C.f * n) → V.tr g = ∑ b ∈ Finset.range T.c, T.tr n (th C b z)) ∧
    ∀ g, ∃ (ι : Type) (_ : Fintype ι) (y : ι → GK K) (m : ι → ℕ), IsCosetOrbitRepresentatives (ConstantExtensionFixingSubgroup C T.c) g y m ∧ (∀ i, m i ≠ 0) ∧ ∀ (j : HR.Qb →+* PadicAlgCl l) (c : PadicAlgCl l), c ≠ 0 →
      ∀ B : ι → Multiset HR.Qb, (∀ i, (B i).map j = (mt T ((y i)⁻¹ * g ^ m i * y i)).charpoly.roots.map (c ^ m i * ·)) → (∑ i, rt (m i) (B i)).map j = (V.charpolyRoots₂ g).map (c * ·) := by
  have := fi ok T.hc
  obtain ⟨U, -, u1, u2⟩ := InducedMatrices.ind (matrixFunction_property_of_system T).1
  refine ⟨⟨_, U⟩, fun h => Nat.mul_pos (Nat.pos_of_ne_zero this.1) h, fun g n z s hz hs hg => ?_, fun g => ?_⟩
  · obtain ⟨F, f1, f2⟩ := tv ok T.hc
    rw [Finset.sum_range]
    refine (u2 g _ (fun b : Fin T.c => (F ^ (b : ℕ))⁻¹) (by simpa only [InducedMatrices.IsLeftTransversal, inv_inv] using f2)).trans (Finset.sum_congr rfl fun b _ => ?_)
    have e : th C b z = fun i => (F ^ (b : ℕ)) (z i) := funext fun i => (f1 b _ (hs.2 i).1).symm
    have hg' : Fr C.p ((F ^ (b : ℕ))⁻¹⁻¹ * g * (F ^ (b : ℕ))⁻¹)⁻¹ (act (F ^ (b : ℕ)) s) (C.f * n) := by convert fr_conj (F ^ (b : ℕ)) _ _ hg using 1; group
    rw [InducedMatrices.ex, Sys.tr]
    split_ifs with h
    · rw [e, ev_eq ok T (galois_apply_mem_XQ _ hz) (valuationOverPoint_act _ hs) ⟨_, h⟩⁻¹ hg', inv_inv (G := ConstantExtensionFixingSubgroup C T.c), systemMatrix_coe₂ T ⟨_, h⟩, Matrix.trace_eq_sum_roots_charpoly]
    · rw [Sys.ev, dif_neg fun ⟨g', s', _, a⟩ => h (inv_mem_iff.1 ((fr_mem ok T.hc hg').2 ((fr_mem ok T.hc a).1 g'.2)))]; simp
  · obtain ⟨ι, i, y, m, a, b, -⟩ := exists_inducedFactor_eq_prod_expand (ConstantExtensionFixingSubgroup C T.c) g
    refine ⟨ι, i, y, m, a, b, fun j c hc B hB => map_sum_nthRootsMultiset_eq_map_mul j b (MatrixRepresentation₂.zero_not _ g) (fun i => ?_) ?_ hc hB⟩
    · rw [systemMatrix_coe₂ T ⟨_, (a.2.2 i _).1 dvd_rfl⟩]; exact MatrixRepresentation₂.zero_not ⟨_, T.ρ⟩ _
    · simp only [← rev_eq, MatrixRepresentation₂.charpolyRoots₂]; exact u1 g ι y m a b
theorem core (ke : ExponentialSumFacts) (ks : CurveSystemFacts) (j : HR.Qb →+* PadicAlgCl l) (PP : ValuationSubring HR.Qb) (ok : IsAdmissibleCurveCoordinates C ka S) (hl : l ≠ C.p)
    (hs : ∃ s : ValuationSubring (Cl K), s ≠ ⊤ ∧ below s ∈ S) (st : ∀ H : Subgroup (GK K), IsOpen (H : Set (GK K)) → UnitRootStatementOnSubgroup j PP C.p K H)
    (W : TraceDivisibilityCharacters.KOfA.MatrixRepresentation₂ (PadicAlgCl l) (GK K)) (hW : ProductFormulaTraceTheory.IsEllAdicRepUnramifiedOff ⊤ S fun g => (W.2 g).val) {g₀ D₀} (h0 : IsInverseFrobeniusOutside C.p S g₀ D₀) (h0' : ∀ x ∈ W.charpolyRoots₂ g₀, ∃ a, j a = x) :
    (∀ g D, IsInverseFrobeniusOutside C.p S g D → ∃ A : Multiset HR.Qb, A.map j = W.charpolyRoots₂ g) ∧ HasVirtualUnitPartAndSlopeGap PP C.p j ⊤ fun g _ => W.charpolyRoots₂ g := by
  obtain ⟨N, T, ga, t1, -, t2⟩ := ks.2.2.2.2.1 l ka K C S ok hl (sys C hW) rfl
  choose γ hγ using fun i => IsAlgClosed.exists_pow_nat_eq (ga i) (chr ok).2.2
  have γ0 : ∀ i, γ i ≠ 0 := fun i e => by have := (t1 i).2.1; rw [← hγ, e, zero_pow (by have := (chr ok).2.2; omega)] at this; simp at this
  choose V v1 v2 v3 using fun i => exists_induced_roots_eq_sum_nthRoots ok (T i)
  choose ι fι y m r1 r2 r3 using v3
  have mem : ∀ i g o, (y i g o)⁻¹ * g ^ m i g o * y i g o ∈ ConstantExtensionFixingSubgroup C (T i).c := fun i g o => ((r1 i g).2.2 o _).1 dvd_rfl
  have cn := fun i => st _ (gc_open ok (T i).hc) S _ (mt (T i)) ok.2.2.2.2.1 hs (matrixFunction_property_of_system _) (t1 i).1.1
    (eq_top_iff.2 ((t1 i).1.2.ge.trans (Submodule.span_mono (by rintro _ ⟨g, hg, rfl⟩; exact ⟨g, ⟨g.2, hg.2⟩, systemMatrix_coe₂ _ g⟩))))
    (((t1 i).2.2.image Units.val).subset (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, ⟨⟨g, hg⟩, rfl⟩, congrArg _ (systemMatrix_coe₂ _ ⟨g, hg⟩).symm⟩))
  have h1 : ∀ g D, IsInverseFrobeniusOutside C.p S g D → W.tr g = ∑ i, γ i ^ D * (V i).tr g := fun g D ⟨s, a, b⟩ => by
    obtain ⟨n, z, rfl, hn, hz, hs⟩ := pt ok b a.1 a.2
    have := t2 n hn z hz
    rw [Sys.tr, sys_ev ok hW hz hs b, ← Matrix.trace_eq_sum_roots_charpoly] at this
    simp only [v2 _ g n z s hz hs b, pow_mul, hγ]; exact this
  have h2 : ∀ g D, IsInverseFrobeniusOutside C.p S g D → W.charpolyRoots₂ g = ∑ i, ((V i).charpolyRoots₂ g).map (γ i ^ D * ·) := fun g D a =>
    (ke.2.2.2.2.2.2.2.1 _ _ _ (W.zero_not g) (by simp [Multiset.mem_sum, γ0, MatrixRepresentation₂.zero_not])).2 1 fun k hk => by
      have := h1 _ _ (Fo_conj_pow a 1 (m := k) (by omega))
      simp only [inv_one, one_mul, mul_one, MatrixRepresentation₂.tr_pow] at this
      rw [this]
      refine Eq.trans ?_ (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ k))) _ _).symm
      simp [mul_pow, pow_mul, Multiset.sum_map_mul_left]
  have h3 : ∀ i, ∃ t : HR.Qbˣ, j t = γ i := fun i => by
    choose B hB using fun o => (cn i).1 _ (mem i g₀ o) _ (Fo_conj_pow h0 _ (r2 i g₀ o))
    have := r3 i g₀ j 1 one_ne_zero B (by simpa using hB)
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < ((V i).charpolyRoots₂ g₀).card by
      rw [MatrixRepresentation₂.charpolyRoots₂, IsAlgClosed.card_roots_eq_natDegree]; simpa using Nat.lt_of_succ_le (v1 i (t1 i).1.1))
    obtain ⟨a, ha⟩ := h0' (γ i ^ D₀ * x) (by rw [h2 _ _ h0]; exact Multiset.mem_sum.2 ⟨i, by simp, Multiset.mem_map_of_mem _ hx⟩)
    obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 (this ▸ Multiset.mem_map_of_mem _ hx)
    have x0 : x ≠ 0 := by rintro rfl; exact MatrixRepresentation₂.zero_not _ _ hx
    have e : γ i ^ D₀ = j.toRatAlgHom (a / b) := by simp [ha, hb, x0]
    obtain ⟨t, ht⟩ := mem_range_of_isAlgebraic_padicAlgCl j (γ i) (IsAlgebraic.of_pow h0.choose_spec.2.1 (e ▸ (isAlgebraic_rat_Qb.isAlgebraic _).algHom _))
    exact ⟨Units.mk0 t (by rintro rfl; exact γ0 i (by simpa using ht.symm)), ht⟩
  choose t ht using h3
  have h4 : ∀ g D, IsInverseFrobeniusOutside C.p S g D → ∃ B : ∀ i, ι i g → Multiset HR.Qb, (∀ i o, (B i o).map j = (mt (T i) ((y i g o)⁻¹ * g ^ m i g o * y i g o)).charpoly.roots.map (j (t i) ^ (D * m i g o) * ·)) ∧
      (∑ i, ∑ o, rt (m i g o) (B i o)).map j = W.charpolyRoots₂ g := fun g D a => by
    choose B hB using fun i o => (cn i).1 _ (mem i g o) _ (Fo_conj_pow a _ (r2 i g o))
    refine ⟨fun i o => (B i o).map ((t i).1 ^ (D * m i g o) * ·), fun i o => by simp [← hB], ?_⟩
    rw [h2 g D a]
    exact (map_sum (Multiset.mapAddMonoidHom j) _ _).trans (Finset.sum_congr rfl fun i _ => r3 i g j _ (pow_ne_zero _ (γ0 i)) _ fun o => by simp [← hB, ht, pow_mul])
  refine ⟨fun g D a => ⟨_, (h4 g D a).choose_spec.2⟩, ?_⟩
  choose S' Ne c1 c2 c3 c4 using fun i => (cn i).2 (t i)
  have sub : ∀ i, S' i ⊆ S ∪ ⋃ i, S' i := fun i => (Set.subset_iUnion S' i).trans Set.subset_union_right
  have ne : 1 ≤ ∏ i, Ne i := Nat.succ_le_of_lt (Finset.prod_pos fun i _ => c2 i)
  refine ⟨S ∪ ⋃ i, S' i, ∏ i, Ne i, ok.2.2.2.2.1.union (Set.finite_iUnion c1), ne, fun g _ D A a b x hx => ?_, fun c hc => ?_⟩
  · obtain ⟨B, b1, b2⟩ := h4 g D (Fo_of_subset a Set.subset_union_left)
    obtain rfl := Multiset.map_injective j.injective (b.trans b2.symm)
    simp only [Multiset.mem_sum, mem_nthRootsMultiset_iff_pow_mem (r2 _ _ _)] at hx
    obtain ⟨i, -, o, -, hx⟩ := hx
    exact ((c3 i _ (mem i g o) _ _ (Fo_conj_pow (Fo_of_subset a (sub i)) _ (r2 i g o)) (b1 i o) _ hx).root (r2 i g o)).dvd (Finset.dvd_prod_of_mem _ (by simp)) ne
  · have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
    choose M m1 m2 _ m3 m4 m5 using fun i => ((c4 i c hc).mono (J' := ProductFormulaTraceTheory.InertiaOff₂ (S ∪ ⋃ i, S' i))
      (fun g hg => ⟨Iz_subset_Gc ok _ (T i).hc hg, hg.imp fun s a => ⟨⟨a.1.1, fun b => a.1.2 (sub i b)⟩, a.2⟩⟩) fun _ _ _ => id).nrm (conj_mem_inertia_set _)
    have := fun i => fi ok (T i).hc
    refine (IsVirtualRepWithOpenKernel.prod isOpen_univ (Set.subset_univ _) Finset.univ fun i _ => ⟨M i, le_top, m3 i, m4 i, (m5 i).ind (m1 i)⟩).mono Set.inter_subset_right ?_
    rintro g - _ ⟨D, A, a, b, rfl⟩
    obtain ⟨B, b1, b2⟩ := h4 g D (Fo_of_subset a Set.subset_union_left)
    obtain rfl := Multiset.map_injective j.injective (b.trans b2.symm)
    refine ⟨_, fun i _ => ⟨_, fι i g, _, _, _, r1 i g, r2 i g, fun o => ⟨_, _, Fo_conj_pow (Fo_of_subset a (sub i)) _ (r2 i g o), b1 i o, rfl⟩, rfl⟩, ?_⟩
    simp only [unitPart_sum, multisetPolynomial_sum, pp_un_rt_eq_expand _ _ _ (r2 _ _ _)]
end PadicSections.G.FunctionFieldLanglands.AlgebraicEigenvalues
