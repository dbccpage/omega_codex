import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part19

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL IsRiemannGenus)
theorem three_le_finrank_of_embedding_system {k : Type} [Field k] [IsAlgClosed k] {Y : CurvesPositiveChar.Fn k} {K : Dv k Y.F} (dg : deg K ≠ 1) {U : Submodule k Y.F} [FiniteDimensional k U] (h : CurvesPositiveChar.SubspaceEmbedsCurve K U) : 3 ≤ Module.finrank k U := by
  classical
  obtain ⟨P⟩ : Nonempty (Place k Y.F) := C.exists_place
  obtain ⟨⟨a, a1, a2⟩, c, c1, c2, c3⟩ := h P P
  have c0 : c ≠ 0 := fun e => c3 (.inl e)
  replace c2 := c2.resolve_left c0
  obtain ⟨Q, hQ⟩ : ∃ Q, c ∈ LL (K - Finsupp.single P 1 - Finsupp.single Q 1) := by
    by_contra! e
    have : C.dv k c = -(K - Finsupp.single P 1) := Finsupp.ext fun Q => ((c2 Q).eq_of_not_lt fun l => e Q (.inr fun W => by
      have := c2 W
      rw [Finsupp.sub_apply, Finsupp.single_apply]
      split_ifs with i
      · subst i; omega
      · omega)).symm
    have := congrArg deg this
    rw [C.deg_principal_divisor_eq_zero₃, C.deg_neg, C.deg_sub, C.deg_single] at this
    omega
  obtain ⟨-, b, b1, b2, b3⟩ := h P Q
  have l1 : U ⊓ C.RiemannRochSubmodule₅ (K - Finsupp.single P 1) < U := inf_lt_left.2 fun l => a2 ((C.mem_riemannRochSpace _ _).1 (l a1))
  have l2 : U ⊓ C.RiemannRochSubmodule₅ (K - Finsupp.single P 1) ⊓ C.RiemannRochSubmodule₅ (K - Finsupp.single P 1 - Finsupp.single Q 1) < U ⊓ C.RiemannRochSubmodule₅ (K - Finsupp.single P 1) :=
    inf_lt_left.2 fun l => b3 ((C.mem_riemannRochSpace _ _).1 (l ⟨b1, (C.mem_riemannRochSpace _ _).2 b2⟩))
  have l3 : ⊥ < U ⊓ C.RiemannRochSubmodule₅ (K - Finsupp.single P 1) ⊓ C.RiemannRochSubmodule₅ (K - Finsupp.single P 1 - Finsupp.single Q 1) :=
    bot_lt_iff_ne_bot.2 fun l => c0 (l.le ⟨⟨c1, (C.mem_riemannRochSpace _ _).2 (.inr c2)⟩, (C.mem_riemannRochSpace _ _).2 hQ⟩)
  have := Submodule.finrank_lt_finrank_of_lt l1
  have := Submodule.finrank_lt_finrank_of_lt l2
  have := Submodule.finrank_lt_finrank_of_lt l3
  omega
theorem r3_of (km : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (_ : LayerLevelsStatement) (rC : CurvesPositiveChar.ReductionBasicStatement) (_ : CurvesPositiveChar.ReductionExists) (_ : CurvesPositiveChar.HS) (rk : CurvesPositiveChar.RiemannRochWithForms) (_ : CurvesPositiveChar.ReductionPointsAndForms) (_ : CurvesPositiveChar.ReductionDivisorsAndGenus) (_ : CurvesPositiveChar.DeckGroupsReduce) (om : ClassesAndPairing) (_ : CurvesPositiveChar.RatiosAndCoordinates) : R3 := by
  intro p hp X ζ V z n k _ ρ rc Λ lh vl
  obtain ⟨_, _, -⟩ := (rC p).2 k ρ rc
  obtain ⟨Y, d, r, t, K, R, dx, ht, hK, gY, -⟩ := v3_red km tl z n rc (le_refl V.toSubgroup)
  have sm := ((tl p X ζ V z n).2 _ le_rfl).1.1
  have dg : deg K = _ := deg_form_eq_two_mul_genus_sub_two rk p k Y d _ dx _ t K gY ht hK
  obtain ⟨M, hM, -, vu⟩ := vl Y d r K R hK
  obtain ⟨a, b, sf⟩ := X.sq.2 V.toOpenSubgroup p hp.out
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  obtain ⟨_, _⟩ := v4_fin (om p _ _ a b X.odd sf).1 Λ lh
  have z1 : IsPrimitiveRoot ζ (p ^ 1) := by rwa [pow_one]
  let β := Module.finBasis ℤ_[p] Λ
  have ex : ∀ i, ∃ ξ, IsFormOfClassModP X ζ V.toSubgroup (β i) ξ := fun i => by
    obtain ⟨cE, aE⟩ := mem_homClassModule_iff.1 (lh (β i).2)
    obtain ⟨U, u, j⟩ := g2_op (e := MonoidHom.mk' (fun d => ofAdd ((β i).1 d)) fun a b => congrArg ofAdd (aE a b)) cE 1
    obtain ⟨y, y0, a⟩ := exists_ne_zero_resolvent_act_eq_smul X.T V.toOpenSubgroup ((g2c z1.1).comp (MonoidHom.mk' (fun d => ofAdd ((β i).1 d)) fun a b => congrArg ofAdd (aE a b))) (Subgroup.isOpen_mono (fun d b => (g2_c1 z1 _).2 ((j d).1 b)) u)
    exact ⟨_, y, y0, a, rfl⟩
  choose f hf using ex
  have ad : ∀ a b : ℤ_[p], ζ ^ (a + b).appr 1 = ζ ^ a.appr 1 * ζ ^ b.appr 1 := fun a b => (g2c z1.1).map_mul (ofAdd a) (ofAdd b)
  let U := Submodule.span k (Set.range (r ∘ f))
  let S : AddSubmonoid Λ :=
    { carrier := {E | ∃ ξ, IsFormOfClassModP X ζ V.toSubgroup E ξ ∧ r ξ ∈ U}
      zero_mem' := ⟨0, ⟨1, one_ne_zero, fun d => by rw [map_one, (g2_c1 z1 ((0 : Λ).1 d)).2 (dvd_zero _), one_smul], by simp⟩, (residueMap_eq_zero_iff R (zero_mem _) (by simp)).2 (by simp) ▸ zero_mem _⟩
      add_mem' := fun ⟨ξ, l, m⟩ ⟨ξ', l', m'⟩ => ⟨ξ + ξ', by
        obtain ⟨y, y0, a, rfl⟩ := l
        obtain ⟨w, w0, b, rfl⟩ := l'
        exact ⟨y * w, mul_ne_zero y0 w0, fun d => by rw [map_mul, a, b, smul_mul_smul_comm, ← ad]; rfl, by rw [mul_div_assoc _ _ (y * w), derivation_mul_div_mul_eq_add _ y0 w0, mul_add, ← mul_div_assoc, ← mul_div_assoc]⟩,
        residueMap_add R (logForm_mem_fixedField_of_primitiveRoot sm z l).1 (logForm_mem_fixedField_of_primitiveRoot sm z l').1 (logForm_mem_fixedField_of_primitiveRoot sm z l).2 (logForm_mem_fixedField_of_primitiveRoot sm z l').2 ▸ add_mem m m'⟩ }
  have al : ∀ E, E ∈ S := fun E => β.sum_repr E ▸ sum_mem fun i _ => by
    obtain ⟨ξ, ⟨y, y0, a, e⟩, m⟩ := nsmul_mem (show β i ∈ S from ⟨_, hf i, Submodule.subset_span ⟨i, rfl⟩⟩) ((β.repr E i).appr 1)
    refine ⟨ξ, ⟨y, y0, fun d => ?_, e⟩, m⟩
    rw [a, show (β.repr E i • β i).1 d = ((β.repr E i).appr 1 • β i).1 d + (β.repr E i - (β.repr E i).appr 1) * (β i).1 d by simp [sub_mul], ad,
      (g2_c1 z1 (_ * _)).2 ((Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 _)).mul_right _), mul_one]
  have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range _)
  refine (three_le_finrank_of_embedding_system (U := U) (by omega) (embedding_system_mono (Submodule.span_le.2 (hM ▸ ?_)) vu)).trans ((finrank_range_le_card _).trans (Fintype.card_fin _).le)
  rintro _ ⟨ξ, ⟨E, m, l⟩, rfl⟩
  obtain ⟨ξ', l', u⟩ := al ⟨E, m⟩
  obtain ⟨x1, x2⟩ := logForm_mem_fixedField_of_primitiveRoot sm z l
  obtain ⟨x3, x4⟩ := logForm_mem_fixedField_of_primitiveRoot sm z l'
  obtain ⟨y, y0, a, rfl⟩ := l
  obtain ⟨w, w0, b, rfl⟩ := l'
  have e := valuation_logDeriv_sub_lt_one_of_same_character sm w0 y0 b a
  have := residueMap_add R (sub_mem x1 x3) x3 e.le x4
  rw [sub_add_cancel, (residueMap_eq_zero_iff R (sub_mem x1 x3) e.le).2 e, zero_add] at this
  exact this ▸ u
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
