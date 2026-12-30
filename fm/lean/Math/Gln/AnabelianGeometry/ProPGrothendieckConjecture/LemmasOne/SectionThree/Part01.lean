import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodCoordinates.LogarithmVanishing

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Filter PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N.Pf
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {k : FinitePadicSubfield l} {r f : ℕ} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R}
  {τ : Au l → ConstantPreservingAut₃ Ω F} (S : Sv P r)
theorem isUnit_of_principal_unit {u : S.K} (h : U1 u) : IsUnit u := ((hN1 S.K S.C.toCe).1 u h).elim fun v a => isUnit_iff_exists_inv.2 ⟨v, a.2.1⟩
theorem lo_tw {σ : Au l} (h : IsIsometryFixingField k σ) (d : ℂ_[l]) {y : S.K} (m : S.CoverSeriesCondition y) : CoeffTwist S.C.toLr σ (S.C.c d * y) = S.C.c (σ d) * y :=
  eq_of_laurentCoeff_eq S.C.toLr (by
    rw [co_coeffTwist S.C.toLr σ h.1]
    funext j i
    rw [coeff_const_mul_expansion, coeff_const_mul_expansion, map_mul, h.2 _ (m.2 j i)])
theorem lo_nr {σ : Au l} (h : IsIsometryFixingField k σ) (u : S.K) : ‖CoeffTwist S.C.toLr σ u - 1‖ = ‖u - 1‖ := by
  rw [← norm_coeffTwist S.C.toLr σ h.1 (u - 1), coeffTwist_sub S.C.toLr σ h.1, coeffTwist_one S.C.toLr σ h.1]
theorem lo_lo {σ : Au l} (h : IsIsometryFixingField k σ) {u : S.K} (a : U1 u) : lo l (CoeffTwist S.C.toLr σ u) = CoeffTwist S.C.toLr σ (lo l u) :=
  log_map_eq_map_log hN3 S (bundledCover_splitting_padic_condition hL3 S) (CoefficientTwistRingHom S σ h) (fun x => (norm_coeffTwist S.C.toLr σ h.1 x).le) u a ((lo_nr S h u).trans_lt a)
theorem lo_pt (X : ModelInDiscsAtInfinity M τ S.C) (k' : FinitePadicSubfield l) (le : k.1 ≤ k'.1) {u : S.K} (a : U1 u) (h : ∀ σ, IsIsometryFixingField k' σ → CoeffTwist S.C.toLr σ u = u) : ∃ x, ∃ hx : x ∈ M.SameDiscClasses, X.io ⟨x, hx⟩ = S.C.toCe.cl u := by
  have hA : IsAlgClosed Ω := X.pl.1.1.ff.1
  have hN := (hN1 S.K S.C.toCe).2.2
  obtain ⟨z, z1, z2, -, e⟩ := ((hN 1 zero_le_one).1 _).1 (AddSubgroup.subset_closure ⟨u, ⟨a, le_of_lt a⟩, rfl⟩)
  have a' : U1 (1 + z) := by unfold U1; rwa [add_sub_cancel_left]
  have fx j i : S.C.co z j i ∈ k'.1 := mem_field_of_galois_fixed hSd_Ax k' _ fun σ s => by
    have g : IsIsometryFixingField k σ := ⟨s.1, fun c m => s.2 c (le m)⟩
    have q := cl_coeffTwist_eq_of_cl_eq hN1 S.V.md.1 σ g _ _ (isUnit_of_principal_unit S a) (isUnit_of_principal_unit S a') e
    rw [h σ s, e, coeffTwist_add S.C σ g, coeffTwist_one S.C.toLr σ g.1] at q
    have w := ((hN 0 le_rfl).2 _ _ z1 (h_coeffTwist_eq_self S.C σ g z z1) z2 (by rw [norm_coeffTwist S.C.toLr σ g.1]; exact z2)).1 (by rw [q, sub_self]; exact zero_mem _)
    have v := co_coeffTwist S.C.toLr σ g.1 z
    rw [← sub_eq_zero.1 (norm_le_zero_iff.1 w)] at v
    exact (congrFun (congrFun v j) i).symm
  have hF : IsAlgClosed b.j.fieldRange := IsAlgClosed.of_ringEquiv Ω _ (RingEquiv.ofBijective b.j.rangeRestrictField b.j.rangeRestrictField_bijective)
  obtain ⟨N, n, hW⟩ := hW1 r (IntegerSubring₃ k) S.D
  have := k'.2
  obtain ⟨y, hy, p⟩ := hW ℂ_[l] S.K S.C _ _ hF z1 z2 fun j i => (b.ok.2.2.2 _).2 ((IsAlgebraic.of_finite ℚ_[l] (⟨_, fx j i⟩ : k'.1)).algebraMap (A := ℂ_[l]))
  rw [← Fintype.prod_prod_type'] at p
  obtain ⟨-, x, hx, ex⟩ := isUnit_prod_pt_and_exists_io_eq_cl hN1 X Finset.univ Prod.fst (fun p => y p.1 p.2) fun p _ =>
    ⟨(pow_lt_one_iff_of_nonneg (norm_nonneg _) n.ne').1 ((hy p.1 p.2).2.trans_lt z2), RingHom.mem_fieldRange.1 (hy p.1 p.2).1⟩
  exact ⟨x, hx, by rw [ex, e, p]⟩
theorem lo_holds : PointsWithGivenLogarithm := by
  intro l _ Ω κ _ _ b a ε k Λ F _ _ M τ r S X sr
  obtain ⟨k₀, h₀⟩ := hM9 l Ω κ F b M k τ X.pl.1.1
  obtain ⟨le, -, hM⟩ := h₀ k₀ le_rfl
  replace hM := hM fun σ s => sr σ ⟨s.1, fun c m => s.2 c (le m)⟩
  refine ⟨k₀, fun σ s i c ac y m hy => ?_⟩
  have s' := galois_fixing_symm σ s
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt
  have n1 : ‖(l : ℂ_[l])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap', Padic.norm_p]; exact inv_lt_one_of_one_lt₀ l1
  obtain ⟨N, hN⟩ := ((((tendsto_pow_atTop_nhds_zero_of_norm_lt_one n1).mul_const c).norm).eventually (eventually_le_nhds (b := ((l : ℝ) ^ 2)⁻¹) (by simp; positivity))).exists
  have nw : ‖S.C.c (l ^ N * c) * y‖ ≤ ((l : ℝ) ^ 2)⁻¹ := (S.C.nr _ _ (by positivity)).2 fun j n => by
    rw [coeff_const_mul_expansion, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((S.C.nr _ _ zero_le_one).1 m.1 j n)).trans hN
  have ql := bundledCover_splitting_padic_condition hL3 S
  obtain ⟨u, ⟨u1, u2⟩, uq⟩ := (hN3 l S.K S.C.toCe ql).2.1 _ nw
  have U : U1 u := (u1.trans nw).trans_lt (inv_lt_one_of_one_lt₀ (one_lt_pow₀ l1 two_ne_zero))
  have := k.2
  have := IntermediateField.adjoin.finiteDimensional ac.isIntegral
  obtain ⟨x, hx, e⟩ := lo_pt S X ⟨k.1 ⊔ IntermediateField.adjoin ℚ_[l] {c}, inferInstance⟩ le_sup_left U fun σ s => by
    have g : IsIsometryFixingField k σ := ⟨s.1, fun c m => s.2 c (le_sup_left (a := k.1) m)⟩
    exact uq _ ⟨(lo_nr S g u).trans_le u1, by
      rw [lo_lo S g U, u2, lo_tw S g _ m, map_mul, map_pow, map_natCast, s.2 c (le_sup_right (a := k.1) (IntermediateField.mem_adjoin_simple_self _ c))]⟩
  obtain ⟨ys, y1, rfl⟩ := picClassIsSystemLevel_of_picDivisible picDivisibleCharZeroOrFinite_holds l Ω κ F b M X.pl.1.1.ff.1 X.pl.1.1.ff.2.1 x hx 0
  let T : Pic Ω F →+ Pic Ω F := (Pic.push (τ σ) - AddMonoidHom.id _).comp (Pic.push (τ σ.symm) - AddMonoidHom.id _)
  have hT v : T v ∈ M.SameDiscClasses := (hM σ σ.symm _ s').2 ⟨s, i.2⟩ (hM σ σ.symm v s').1
  obtain ⟨z, hz⟩ := exists_picardSequenceMapsTo_of_sameDiscClasses S X (fun i => T (ys i)) (mem_Sy_of_nsmul_succ_sub_eq_zero _ fun i => by rw [← map_nsmul, ← map_sub, nsmul_succ_sub_eq_zero_of_mem_Sy ys y1 i, map_zero]) fun i => hT (ys i)
  refine ⟨z, _, N, hz, ?_⟩
  obtain ⟨_, e0⟩ := hz 0
  have g' := galois_fixing_symm σ i.1
  have G {v : S.K} (h : U1 v) : S.C.toCe.cl v ∈ S.C.toCe.G 1 := AddSubgroup.subset_closure ⟨v, ⟨h, le_of_lt h⟩, rfl⟩
  have U' : U1 _ := (lo_nr S i.1 u).trans_lt U
  have U'' : U1 _ := (lo_nr S g' u).trans_lt U
  have hL := S.V.md.2.2.1
  have ad := classLog_add S.C.toCe hN1 hN3 ql _ hL
  have ng := classLog_neg S.C.toCe hN1 hN3 ql _ hL
  have hc d : S.C.h (S.C.c d * y) = S.C.c d * y := by rw [splitting_h_const_mul, hy]
  rw [lg0, e0.trans (class_eq_second_difference hN1 S X σ i.1 (ys 0) hx _ (isUnit_of_principal_unit S U) e (hT (ys 0))), ad _ _ (sub_mem (sub_mem (G U) (G U')) (G U'')) (G U), sub_eq_add_neg, ad _ _ (sub_mem (G U) (G U')) (neg_mem (G U'')),
    sub_eq_add_neg, ad _ _ (G U) (neg_mem (G U')), ng _ (G U'), ng _ (G U''), hL _ U, hL _ U', hL _ U'', lo_lo S i.1 U, lo_lo S g' U, u2, lo_tw S i.1 _ m, lo_tw S g' _ m, hc, hc, hc]
  simp only [map_mul, map_sub, map_pow, map_natCast, map_ofNat]
  ring
end ProPGrothendieck.ProPGrothendieckLemmas
