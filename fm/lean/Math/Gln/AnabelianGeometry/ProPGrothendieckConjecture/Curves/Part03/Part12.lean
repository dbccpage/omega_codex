import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.DerivationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.UnbranchedTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C
theorem exists_mem_normalizer_sq_notMem {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (O : OpenSubgroup Y.Q) (hO : O ≠ ⊤) :
    ∃ d ∈ Subgroup.normalizer (O.toSubgroup : Set Y.Q), d ∉ O.toSubgroup ∧ d * d ∉ O.toSubgroup := by
  have : Finite (Y.Q ⧸ O.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ O.isOpen
  have : O.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N := O.toSubgroup.normalCore
  have no : IsOpen (N : Set Y.Q) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ O.isClosed)
  obtain ⟨e, he⟩ := Y.pro ⟨N, no⟩
  have he : N.index = p ^ e := he
  have hP : IsPGroup p (Y.Q ⧸ N) := IsPGroup.of_card he
  have := hP.isNilpotent
  have cm : (O.toSubgroup.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = O.toSubgroup :=
    Subgroup.comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact Subgroup.normalCore_le _)
  obtain ⟨u, hu, hu'⟩ := SetLike.exists_of_lt (Group.normalizerCondition_of_isNilpotent (O.toSubgroup.map (QuotientGroup.mk' N))
    (lt_top_iff_ne_top.2 fun o => hO (OpenSubgroup.toSubgroup_injective (by rw [← cm, o]; rfl))))
  obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective N u
  have n : d ∉ O.toSubgroup := fun o => hu' ⟨d, o, rfl⟩
  refine ⟨d, cm ▸ Subgroup.le_normalizer_comap _ hu, n, fun o => n ?_⟩
  obtain ⟨m, hm⟩ := ((Fact.out : p.Prime).odd_of_ne_two Y.odd).pow (n := e)
  have a := Subgroup.normalCore_le _ (N.pow_index_mem d)
  rw [he, hm, pow_succ, pow_mul, sq] at a
  exact (mul_mem_cancel_left (pow_mem o m)).1 a
section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover k Q)
theorem af_mem_fx_of_mem_normalizer {V : Subgroup Q} {d : Q} (n : d ∈ Subgroup.normalizer (V : Set Q)) (z : T.KK) (hz : z ∈ fx k T.af V) : T.af d z ∈ fx k T.af V := by
  refine (tower_mem_fixedField_iff T _ _).2 fun e he => ?_
  have h1 := (tower_mem_fixedField_iff T _ z).1 hz _ ((Subgroup.mem_normalizer_iff''.1 n e).1 he)
  conv_rhs => rw [← h1]
  rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
  congr 2
  group
def normalizerActionOnFixedField {V : Subgroup Q} {d : Q} (n : d ∈ Subgroup.normalizer (V : Set Q)) : fx k T.af V ≃ₐ[k] fx k T.af V where
  toFun z := ⟨T.af d z, af_mem_fx_of_mem_normalizer T n z z.2⟩
  invFun z := ⟨T.af d⁻¹ z, af_mem_fx_of_mem_normalizer T (inv_mem n) z z.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  map_mul' y z := Subtype.ext (map_mul (T.af d) y.1 z.1)
  map_add' y z := Subtype.ext (map_add (T.af d) y.1 z.1)
  commutes' c := Subtype.ext (T.lin.1 d c)
end
theorem finrank_fixedField_over_adjoin_ne_two {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k Y.Q) (hT : T.IsFreeOnPlacesWithGenus Y.g)
    (O : OpenSubgroup Y.Q) (hO : O ≠ ⊤) (t : fx k T.af O.toSubgroup) : Module.finrank k⟮t⟯ (fx k T.af O.toSubgroup) ≠ 2 := by
  obtain ⟨d, n0, n1, n2⟩ := exists_mem_normalizer_sq_notMem Y O hO
  have ho : IsOpen (O.toSubgroup : Set Y.Q) := O.isOpen
  generalize O.toSubgroup = V at *
  have hg : 2 ≤ Y.g := Y.sf.1
  obtain ⟨i1, i2, i3, hn⟩ := mem_lev T hT hg V ho
  have : Finite (Y.Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ ho
  have hi : 0 < V.index * (Y.g - 1) := Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (by omega)
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen ho).isCompact
  obtain ⟨o1, -, o3⟩ := ProfiniteSurfaceGroupLocal.place_orbits_holds k _ V T.KK _ _ (lin_comp_subtype T.lin V) (fix_comp_subtype_fx T.lin V)
  have fr : ∀ e (n : e ∈ Subgroup.normalizer (V : Set Y.Q)), e ∉ V → ∀ W : Place k (fx k T.af V), ¬ ∀ z, z ∈ W.1 ↔ normalizerActionOnFixedField T n z ∈ W.1 := fun e n he W hW => by
    obtain ⟨P, hP⟩ := o1 W
    obtain ⟨y, hy⟩ : ∃ y, y ∉ P.1 := not_forall.1 fun h => P.2.2 (top_le_iff.1 fun y _ => h y)
    obtain ⟨v, rfl⟩ := (T.af e).surjective y
    rw [← hP] at hW
    obtain ⟨c, hc⟩ := (o3 P (placeComapOfNeTop (T.af e : T.KK →+* T.KK) (T.lin.1 e) P v hy)).1 (ValuationSubring.ext _ _ hW)
    have := hT.2 P (e * c) fun z => by rw [map_mul]; exact hc z
    exact he (by rw [eq_inv_of_mul_eq_one_left this]; exact inv_mem c.2)
  have g2 : 2 ≤ gen k (fx k T.af V) := by omega
  have hc := can_eq_top_of_no_fixed_place (normalizerActionOnFixedField T n0) g2 (fr d n0 n1) fun W hW => fr (d * d) (mul_mem n0 n0) n2 W fun z => by
    rw [hW z]
    exact Iff.of_eq (congrArg (· ∈ W.1) (Subtype.ext (by simp [normalizerActionOnFixedField])))
  exact fun o => (canonical_map_birational_or_hyperelliptic g2).2.1 hc ⟨t, o⟩
theorem group_auxiliary_statement_holds : ProperLayersNotHyperelliptic := by
  intro p _ Ω _ _ _ Y M h G O L hO hL t
  have : IsAlgClosed (algebraicClosure (PadicAlgCl p) Ω) := IsAlgClosure.isAlgClosed (PadicAlgCl p)
  have : CharZero (algebraicClosure (PadicAlgCl p) Ω) := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) _).injective
  have hq : IsStableUnramifiedProPQuotient M ∅ p h := ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M ∅ p⟩
  obtain ⟨⟨T, e, hR⟩, -⟩ := br1_holds p _ Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd G.1 Y.sf hq
  have h2 := (gk_holds p _ Ω Y.Q M ∅ Y.g Y.a Y.b h Y.odd G.1 Y.sf hq ⟨(IsAlgClosed.lift : _ →ₐ[PadicAlgCl p] PadicAlgCl p).toRingHom⟩ T e hR).2 G.2.2.2
  have a : ∀ z, e z ∈ L ↔ z ∈ fx _ T.af O.toSubgroup := fun z => by
    rw [hL, tower_mem_fixedField_iff, G.2.2.1.forall]
    exact forall_congr' fun u => imp_congr_right fun _ => by rw [← hR.2]; exact e.injective.eq_iff
  have b : ∀ x ∈ L, ∃ z, e z = x := fun x m => (hR.1 x).2 fun s o => (hL x).1 m s (by rw [show h s = 1 from o]; exact one_mem _)
  obtain ⟨t, m⟩ := t
  obtain ⟨z, rfl⟩ := b t m
  have c : (fx _ T.af O.toSubgroup).toSubfield.map e.toRingHom = L.toSubfield := Subfield.ext fun x =>
    ⟨fun ⟨w, o, r⟩ => r ▸ (a w).2 o, fun o => let ⟨w, r⟩ := b x o; ⟨w, (a w).1 (r.symm ▸ o), r⟩⟩
  have d : (algebraicClosure (PadicAlgCl p) Ω)⟮z⟯.toSubfield.map e.toRingHom = (PadicAlgCl p)⟮e z⟯.toSubfield := by
    rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure, Set.image_union, Set.image_singleton, ← Set.range_comp,
      ← (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := PadicAlgCl p) (K := algebraicClosure (PadicAlgCl p) Ω)).2.range_comp]
    congr 3
    funext x
    exact e.commutes _
  have := finrank_fixedField_over_adjoin_ne_two Y T h2 O hO ⟨z, (a z).1 m⟩
  rw [← relfinrank_adjoin_coe_eq_finrank] at this ⊢
  rwa [relfinrank, ← Subfield.relfinrank_map_map _ _ e.toRingHom, c, d] at this
end ProPGrothendieck.CurveTowers
