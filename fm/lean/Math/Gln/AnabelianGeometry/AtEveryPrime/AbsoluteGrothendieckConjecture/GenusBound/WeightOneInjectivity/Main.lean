import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.WeightOneInjectivity.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.WeightOneCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Preliminaries.Part01
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.WeightOneInjectivity.FormVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.WeightOneInjectivity.GenusLowerBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.InjectivityStatement


namespace AbsoluteGrothendieck.W83.WeightOneInjectivity₃
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology AbsoluteGrothendieck.W83.CuspMultiplicityOne

noncomputable section
variable {p : ℕ} [Fact p.Prime]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_point_class_eqv_atEveryPrime (h : InAtEveryPrime p) (hOne : One_Cut_atEveryPrime p) (hT : T3_Cut_atEveryPrime p) (hC2 : CuspClassesSpanDimAndRelationsAtEveryPrime p) (hPr : KernelOrthogonalToCuspSpanAtEveryPrime p) (hRH : TowerRiemannHurwitzAtEveryPrime p)
    (hLin : DiagonalFormKernelOrthogonal)
    (hff : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], HyperplanePointsSpan (Qb p) M ∧ CliffordGenusBound (Qb p) M)
    {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (c0 : Fin X.n) (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)]
    (hat : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p X.ρ (X.x c0)) (hn : 2 ≤ X.n) (hNS : NoStableNoncuspidalClass p X.ρ X.x) (hF : T.Full) :
    ∃ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK), M.IsFull ∧ z.Alg A ∧ OmZAtEveryPrime T.toPre0AtEveryPrime z g ∧ 0 < M.d ∧
      ∀ a : Fin (M.d + 1) → Qb p, ∑ j, algebraMap (Qb p) T.KK (a j) * g j = 0 → ∀ x, z.Cl x →
        ∃ x', ∃ w ∈ z.K x', Eqv z.β x x' ∧ z.m x' = 1 ∧ w ≠ 0 ∧
          ∑ j, z.G.io (algebraMap (Qb p) ℂ_[p] (a j)) * yCAtEveryPrime z w j = 0 := by
  classical
  have hW := h.w
  obtain ⟨M, z, g, B, U, h3, ⟨hf, hz, hg, hg0, hB, hU⟩, hone⟩ := hOne X A c0 T hat hn hNS hF
  refine ⟨M, z, g, hf, hz, hg, ?_⟩
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  letI := gaussFieldAlgebraOverPadicAlgCl z.G
  have := (hW.gal X A T.toPre0AtEveryPrime M.V hV).1
  have := (hW.gal X A T.toPre0AtEveryPrime M.V hV).2.1
  have hw := (algebraicFormsSpan_holds₉_atEveryPrime p hW X A M z hz).1
  let g0 : Fin (M.d + 1) → T.M M.V := fun l => ⟨g l, characterDifferential_mem_atEveryPrime hW.gal hW.om T hV (hw l) (hg l)⟩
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
      (la : z.G.CC), (∀ a : T.M M.V, io a = (e i).1 a) ∧ IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io ∧ IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q ∧
      w ∈ z.K x ∧ w ≠ 0 ∧ la ≠ 0 ∧ yCAtEveryPrime z w = la • fun j => (e i).1 (g0 j) := fun i => by
    letI : Algebra (T.M M.V) z.G.CC := ((e i).1 : T.M M.V →+* z.G.CC).toAlgebra
    let j : T.KK →ₐ[T.M M.V] z.G.CC := IsAlgClosed.lift
    have hj : ∀ a : T.M M.V, (j : T.KK →+* z.G.CC) a = (e i).1 a := fun a => j.commutes a
    have hZ : IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g j := ⟨fun s => (hj (algebraMap (Qb p) (T.M M.V) s)).trans ((e i).1.commutes s),
      Eq.trans (Finset.sum_congr rfl fun l _ => congrArg (z.G.θ l * ·) (hj (g0 l))) (he i)⟩
    obtain ⟨x, q, hx⟩ := hyperplanePointGivesClass_holds₄_atEveryPrime p hW X A T M z g B U j hz hg hg0 hB hU hZ.1 hZ.2
    obtain ⟨a1, ⟨j0, k, a2⟩, -⟩ := weight_one_coordinates_of_hypotheses_atEveryPrime h X A T M z g B U j x q hz hg hg0 hx
    obtain ⟨la, hla⟩ := a1.2 k
    obtain ⟨w, b1, b2⟩ := hyperplaneClassEigensectionValues_of_valuesAtZero₂_atEveryPrime hW h.ptY X A T M z g B U j x q hz hg hg0 hB hU hZ.2 hx k
    have b3 : ∀ l, yCAtEveryPrime z w l = - z.E x l k := fun l => by simp [yCAtEveryPrime, PtAtEveryPrime.E, GaussField₂.frm, b2]
    refine ⟨x, j, q, w, -la, hj, hZ, hx, b1, fun b4 => a2 ?_, neg_ne_zero.mpr fun b4 => a2 ?_, funext fun l => ?_⟩
    · have b5 := b3 j0
      rw [b4] at b5
      simpa [yCAtEveryPrime, yBAtEveryPrime, W72.ev0, GaussField₂.frm] using b5.symm
    · rw [hla, b4, zero_mul]
    · rw [b3, hla, Pi.smul_apply, smul_eq_mul, neg_mul, ← hj]
  choose x io q w la c1 c2 c3 c4 c5 c6 c7 using hcls
  have hdis : ∀ i i', Eqv z.β (x i) (x i') → i = i' := fun i i' hE => e.injective (Subtype.ext (AlgHom.ext fun a => by
    rw [← c1, ← c1, (hone _ _ _ (c2 i) (c3 i)).2 _ _ _ (c2 i') (c3 i') hE a a.2]))
  obtain ⟨a, ha, hort⟩ := hPr X M z _ x w hf (perfectnessStatement_holds₃_atEveryPrime p hW X A M hn hf) hdis
    fun i => ⟨(hone _ _ _ (c2 i) (c3 i)).1, c4 i, c5 i⟩
  have hsp : Submodule.span z.G.CC (Set.range fun i => yCAtEveryPrime z (w i)) =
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
  have d3 := finrank_le_finrank_inf_ker_add_one (cuSAtEveryPrime z) l
  have d4 := hLin z.G.CC _ _ (fun i => yCAtEveryPrime z (w i)) a (cuSAtEveryPrime z ⊓ LinearMap.ker l) ha (fun v hv => by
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
      hdis i i' (eqv_beta_trans₂_atEveryPrime z (eqv_beta_symm₂_atEveryPrime z (r2 i)) (hr ▸ r2 i'))
  have d8 : XX.card ≤ ∑ x ∈ XX, z.m x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x hx => hXX.1 x hx
  have hR := rankFormula_holds₂_atEveryPrime p hW X M
  have hi : 0 < M.V.index := by
    have : Finite (X.F ⧸ M.V) := Subgroup.quotient_finite_of_isOpen M.V hV
    exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [hRH X A T M.V N c t hF hV hD, ← hcard] at d6
  have e1 := le_genus_fixedField_top_atEveryPrime h T hn hF
  have e2 : (M.V.index : ℤ) * (2 * X.g - 2 + X.n) ≤ M.V.index * (2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) (T.M ⊤) : ℤ) - 2 + X.n) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have e3 : (M.R : ℤ) + 2 * M.V.index = M.V.index * (2 * X.g + X.n) + 1 := by exact_mod_cast hR
  have e4 : XX.card ≤ hfin.toFinset.card := by
    have : (M.R : ℤ) ≤ hfin.toFinset.card + 1 := by linarith
    omega
  have hri : Function.Injective r := fun i i' hr => hdis i i' (eqv_beta_trans₂_atEveryPrime z (eqv_beta_symm₂_atEveryPrime z (r2 i)) (hr ▸ r2 i'))
  have e5 : Finset.univ.image r = XX := Finset.eq_of_subset_of_card_le
    (fun y hy => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact r1 i)
    (by rwa [Finset.card_image_of_injective _ hri, Finset.card_univ, Fintype.card_fin])
  refine ⟨?_, fun b hb y hy => ?_⟩
  · have e6 := ((hW.ex.2.2.2 X).2.2 M).1
    have e7 : 0 < hfin.toFinset.card := by
      have : (M.R : ℤ) ≤ hfin.toFinset.card + 1 := by linarith
      omega
    by_contra e8
    have : Subsingleton (Fin (M.d + 1)) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have e9 := (c2 ⟨0, e7⟩).2
    rw [Fintype.sum_subsingleton _ 0, mul_eq_zero, map_eq_zero] at e9
    exact hg0 (funext fun j => (Subsingleton.elim 0 j) ▸ e9.resolve_left (gaussField_theta_ne_zero₄ _ _))
  · obtain ⟨y0, f1, f2⟩ := hXX.2.2 y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (e5 ▸ f1)
    refine ⟨x i, w i, c4 i, eqv_beta_trans₂_atEveryPrime z (eqv_beta_symm₂_atEveryPrime z f2) (r2 i), (hone _ _ _ (c2 i) (c3 i)).1, c5 i, ?_⟩
    have f3 := congrArg (fun t => la i * io i t) hb
    simp only [map_sum, map_mul, (c2 i).1 _, map_zero, mul_zero, Finset.mul_sum] at f3
    rw [← f3]
    exact Finset.sum_congr rfl fun j _ => by
      rw [c7, Pi.smul_apply, smul_eq_mul, ← c1, mul_left_comm]

theorem differentialInjective_of_span_of_clifford_atEveryPrime (h : InAtEveryPrime p) (hOne : One_Cut_atEveryPrime p) (hT : T3_Cut_atEveryPrime p) (hC2 : CuspClassesSpanDimAndRelationsAtEveryPrime p) (hPr : KernelOrthogonalToCuspSpanAtEveryPrime p) (hRH : TowerRiemannHurwitzAtEveryPrime p)
    (hLin : DiagonalFormKernelOrthogonal)
    (hff : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], HyperplanePointsSpan (Qb p) M ∧ CliffordGenusBound (Qb p) M) :
    DifferentialInjectiveAtEveryPrime p := by
  intro X A c0 T hat hn hNS hF w hw h0 v
  have hW := h.w
  have := (hW.gal X A T.toPre0AtEveryPrime ⊤ isOpen_univ).1
  obtain ⟨M, z, g, hf, hz, hg, hd, hall⟩ := exists_point_class_eqv_atEveryPrime h hOne hT hC2 hPr hRH hLin hff c0 T hat hn hNS hF
  obtain ⟨a1, a2⟩ := characterDifferential_restrict_atEveryPrime hW.gal hW.om T isOpen_univ hw h0 M.ex.1 le_top
  obtain ⟨a, ha⟩ := (algebraicFormsSpan_holds₉_atEveryPrime p hW X A M z hz).2 w a1 (Or.inl hf)
  have h1 := characterDifferential_unique_atEveryPrime hW.gal hW.om T M.ex.1 a1 a2 (characterDifferential_congr_atEveryPrime _
    (characterDifferential_sum_atEveryPrime hW.gal hW.om T M.ex.1 (algebraicFormsSpan_holds₉_atEveryPrime p hW X A M z hz).1 hg a Finset.univ).2 fun v hv => (ha v hv).symm)
  have h2 := form_eq_zero_of_vanishing_on_classes_atEveryPrime h z hd _ (hall a h1.symm)
  obtain ⟨k, k0, k1⟩ := exists_pow_mem_of_isOpen₄_atEveryPrime M.ex.1 v
  have h3 : ∀ j : ℕ, w (v ^ (j + 1)) = (j + 1 : ℕ) * w v := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, hw.2.1 _ trivial _ trivial, ih]; push_cast; ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0.ne'
  have h4 := (h3 j).symm.trans ((ha _ k1).trans (h2 _ k1))
  exact (mul_eq_zero.mp h4).resolve_left (Nat.cast_ne_zero.mpr j.succ_ne_zero)

end

end AbsoluteGrothendieck.W83.WeightOneInjectivity₃
