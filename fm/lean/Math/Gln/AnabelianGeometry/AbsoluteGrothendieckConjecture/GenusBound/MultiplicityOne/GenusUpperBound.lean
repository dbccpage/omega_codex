import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.WeightOneCoordinates
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Preliminaries.Part01

namespace AbsoluteGrothendieck.W83.CuspMultiplicityOne
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem finrank_le_finrank_inf_ker_add_one {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (S : Submodule K V)
    (l : V →ₗ[K] K) : Module.finrank K S ≤ Module.finrank K (S ⊓ LinearMap.ker l : Submodule K V) + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (l.domRestrict S)
  have h2 := Submodule.finrank_le (LinearMap.range (l.domRestrict S))
  rw [Module.finrank_self] at h2
  rw [LinearMap.ker_domRestrict] at h1
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  omega

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem towerGenusLe_of_hyperplaneSpan_of_clifford (h : In p) (hOne : One_Cut p) (hT : T3_Cut p) (hC2 : CuspClassesSpanDimAndRelations p) (hPr : KernelOrthogonalToCuspSpan p) (hRH : TowerRiemannHurwitz p)
    (hLin : DiagonalFormKernelOrthogonal)
    (hff : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], HyperplanePointsSpan (Qb p) M ∧ CliffordGenusBound (Qb p) M) :
    TowerGenusLe p := by
  classical
  intro X A c0 T _ hat hn hNS hF
  have hW := h.w
  obtain ⟨M, z, g, B, U, h3, ⟨hf, hz, hg, hg0, hB, hU⟩, hone⟩ := hOne X A c0 T hat hn hNS hF
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  have := (hW.gal X A T.toPre0 M.V hV).1
  have := (hW.gal X A T.toPre0 M.V hV).2.1
  have hw := (algebraicFormsSpan_holds₉ p hW X A M z hz).1
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g l, characterDifferential_mem hW.gal hW.om T hV (hw l) (hg l)⟩
  have hg00 : g0 ≠ 0 := fun e => hg0 (funext fun l => congrArg Subtype.val (congrFun e l))
  obtain ⟨f, hfi, hfs⟩ : ∃ f : Fin (Module.finrank (Qb p) (Submodule.span (Qb p) (Set.range g0))) → T.M M.V,
      LinearIndependent (Qb p) f ∧ Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g0) := by
    have : FiniteDimensional (Qb p) (Submodule.span (Qb p) (Set.range g0)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range g0)
    let b := Module.finBasis (Qb p) (Submodule.span (Qb p) (Set.range g0))
    refine ⟨(Submodule.subtype _) ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
  obtain ⟨hs1, hs2⟩ := (hff (T.M M.V)).1 z.G.CC _ g0 z.G.θ (algebraicIndependent_theta_over_algClosure z.G) hg00
  have hm' : 0 < Module.finrank (Qb p) (Submodule.span (Qb p) (Set.range g0)) := by omega
  obtain ⟨hfin, hcard, -⟩ := orbitCountBound_holds₅ (Qb p) (T.M M.V) z.G.CC _ _ g0 z.G.θ f (algebraicIndependent_theta_over_algClosure z.G) hfi hm' hfs
  let e := hfin.toFinset.equivFin.symm
  have he : ∀ i, (e i).1 ∈ HyperplanePointSet (Qb p) g0 z.G.θ := fun i => hfin.mem_toFinset.mp (e i).2
  have hcls : ∀ i, ∃ (x : z.G.CC) (io : T.KK →+* z.G.CC) (q : z.G.De → X.F) (w : Fin M.R → PowerSeries z.G.CC)
      (la : z.G.CC), (∀ a : T.M M.V, io a = (e i).1 a) ∧ IsPointOnHyperplane T.toPre0 z g io ∧ IsClassOfPoint T.toPre0 z B U io x q ∧
      w ∈ z.K x ∧ w ≠ 0 ∧ la ≠ 0 ∧ yC z w = la • fun j => (e i).1 (g0 j) := fun i => by
    letI : Algebra (T.M M.V) z.G.CC := ((e i).1 : T.M M.V →+* z.G.CC).toAlgebra
    let j : T.KK →ₐ[T.M M.V] z.G.CC := IsAlgClosed.lift
    have hj : ∀ a : T.M M.V, (j : T.KK →+* z.G.CC) a = (e i).1 a := fun a => j.commutes a
    have hZ : IsPointOnHyperplane T.toPre0 z g j := ⟨fun s => (hj (algebraMap (Qb p) (T.M M.V) s)).trans ((e i).1.commutes s),
      Eq.trans (Finset.sum_congr rfl fun l _ => congrArg (z.G.θ l * ·) (hj (g0 l))) (he i)⟩
    obtain ⟨x, q, hx⟩ := hyperplanePointGivesClass_holds₄ p hW X A T M z g B U j hz hg hg0 hB hU hZ.1 hZ.2
    obtain ⟨a1, ⟨j0, k, a2⟩, -⟩ := weight_one_coordinates_of_hypotheses h X A T M z g B U j x q hz hg hg0 hx
    obtain ⟨la, hla⟩ := a1.2 k
    obtain ⟨w, b1, b2⟩ := hyperplaneClassEigensectionValues_of_valuesAtZero₂ hW h.ptY X A T M z g B U j x q hz hg hg0 hB hU hZ.2 hx k
    have b3 : ∀ l, yC z w l = - z.E x l k := fun l => by simp [yC, Pt.E, GaussField₂.frm, b2]
    refine ⟨x, j, q, w, -la, hj, hZ, hx, b1, fun b4 => a2 ?_, neg_ne_zero.mpr fun b4 => a2 ?_, funext fun l => ?_⟩
    · have b5 := b3 j0
      rw [b4] at b5
      simpa [yC, yB, W72.ev0, GaussField₂.frm] using b5.symm
    · rw [hla, b4, zero_mul]
    · rw [b3, hla, Pi.smul_apply, smul_eq_mul, neg_mul, ← hj]
  choose x io q w la c1 c2 c3 c4 c5 c6 c7 using hcls
  have hdis : ∀ i i', Eqv z.β (x i) (x i') → i = i' := fun i i' hE => e.injective (Subtype.ext (AlgHom.ext fun a => by
    rw [← c1, ← c1, (hone _ _ _ (c2 i) (c3 i)).2 _ _ _ (c2 i') (c3 i') hE a a.2]))
  obtain ⟨a, ha, hort⟩ := hPr X M z _ x w hf (perfectnessStatement_holds₃ p hW X A M hn hf) hdis
    fun i => ⟨(hone _ _ _ (c2 i) (c3 i)).1, c4 i, c5 i⟩
  have hsp : Submodule.span z.G.CC (Set.range fun i => yC z (w i)) =
      Submodule.span z.G.CC {v | ∃ φ ∈ HyperplanePointSet (Qb p) g0 z.G.θ, v = fun j => φ (g0 j)} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      simp only [c7]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, he i, rfl⟩)
    · rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨φ, hfin.mem_toFinset.mpr hφ⟩
      refine (Submodule.smul_mem_iff _ (c6 i)).mp (Submodule.subset_span ⟨i, ?_⟩)
      simp only [c7, hi]
  obtain ⟨N, c, t, hD, -⟩ := (hW.cuspCondition₂ X A M.V hV).2
  have hN := ((hT X).2 M.V hV h3).2.2 N c t hD
  obtain ⟨d1, d2⟩ := hC2 X A T M z g N c t hF hf hz hg hD
  let l : (Fin (M.d + 1) → z.G.CC) →ₗ[z.G.CC] z.G.CC := ∑ j, z.G.θ j • LinearMap.proj j
  have d3 := finrank_le_finrank_inf_ker_add_one (cuS z) l
  have d4 := hLin z.G.CC _ _ (fun i => yC z (w i)) a (cuS z ⊓ LinearMap.ker l) ha (fun v hv => by
    rw [hsp]
    refine hs2 v (fun b hb => d2 v hv.1 b ?_) (by simpa [l] using hv.2)
    have d5 := congrArg Subtype.val hb
    rw [IntermediateField.coe_sum] at d5
    exact d5) fun la μ h1 h2 => hort la μ h1.1 h2
  rw [hsp] at d4
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  have d6 := (hff (T.M M.V)).2 _ N f hfi hm' hN (by rw [← hcard]; omega)
  obtain ⟨XX, hXX⟩ := (hW.cl X M z).2.2.2.1
  have hS := (hW.cl X M z).2.2.2.2.1 XX hXX
  choose r r1 r2 using fun i => hXX.2.2 (x i) (c3 i).1
  have d7 : hfin.toFinset.card ≤ XX.card := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := XX) r (fun i _ => r1 i) fun i _ i' _ hr =>
      hdis i i' (eqv_beta_trans₂ z (eqv_beta_symm₂ z (r2 i)) (hr ▸ r2 i'))
  have d8 : XX.card ≤ ∑ x ∈ XX, z.m x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x hx => hXX.1 x hx
  have hR := rankFormula_holds₂ p hW X M
  have hi : 0 < M.V.index := by
    have : Finite (X.F ⧸ M.V) := Subgroup.quotient_finite_of_isOpen M.V hV
    exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [hRH X A T M.V N c t hF hV hD, ← hcard] at d6
  have d9 : (hfin.toFinset.card : ℤ) + 2 * M.V.index ≤ M.V.index * (2 * X.g + X.n) := by
    have : hfin.toFinset.card + 2 * M.V.index ≤ M.V.index * (2 * X.g + X.n) := by omega
    exact_mod_cast this
  have d10 : 2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) : ℤ) - 2 + X.n ≤ 2 * X.g + X.n - 2 :=
    le_of_mul_le_mul_left (a := (M.V.index : ℤ)) (by linarith) (by exact_mod_cast hi)
  omega

end
end AbsoluteGrothendieck.W83.CuspMultiplicityOne
