import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.PullbackDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.MovingPoints.Sections

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Finsupp AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical IntermediateField
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k}
theorem fieldRange_eq_top_of_unique_place_of_uniformizer {E : Type} [Field E] [Algebra k E] (ψ : E →ₐ[k] Y.F) {P : Place k Y.F} {z : E} (h : ord P (ψ z) = 1) (s : ∀ Q : Place k Y.F, (∀ a, ψ a ∈ Q.1 ↔ ψ a ∈ P.1) → Q = P) : ψ.fieldRange = ⊤ := by
  have t' : Transcendental k (ψ z) := fun a => by
    obtain ⟨c, e⟩ := const_of_algebraic a
    rw [e, ord_const] at h
    omega
  have tr : Transcendental k z := fun a => t' (a.algHom ψ)
  have fd : 0 < Module.finrank k⟮z⟯ E := by
    let := ψ.toRingHom.toAlgebra
    have : IsScalarTower k E Y.F := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
    have := (finrank_eq_deg_poleDivisor₂ t').1
    have a := Module.finrank_pos (R := k⟮ψ z⟯) (M := Y.F)
    rw [show k⟮ψ z⟯ = (k⟮z⟯).map ψ by rw [IntermediateField.adjoin_map, Set.image_singleton],
      ← Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap k⟮z⟯ ψ).toRingEquiv (RingEquiv.refl Y.F) (by ext x; rfl), ← Module.finrank_mul_finrank k⟮z⟯ E Y.F] at a
    exact Nat.pos_of_mul_pos_right a
  let φ := RatFunc.algEquivOfTranscendental _ tr
  let _ : Algebra (RatFunc k) E := ((algebraMap k⟮z⟯ E).comp φ.toRingEquiv.toRingHom).toAlgebra
  have : IsScalarTower k (RatFunc k) E := .of_algebraMap_eq fun c => (congrArg Subtype.val (φ.commutes c)).symm
  have : FiniteDimensional (RatFunc k) E := Module.finite_of_finrank_pos (fd.trans_eq (Algebra.finrank_eq_of_equiv_equiv φ.toRingEquiv (RingEquiv.refl E) (RingHom.ext fun _ => rfl)).symm)
  obtain ⟨V, v⟩ := exists_place_below₂ ψ P
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have a := (finsum_ramificationIndex_eq_finrank_fieldRange ψ V ht).2.2
  rw [show {τ : Place k Y.F | ∀ a, ψ a ∈ τ.1 ↔ a ∈ V.1} = {P} from Set.eq_singleton_iff_unique_mem.2 ⟨v, fun Q q => s Q fun a => (q a).trans (v a).symm⟩, finsum_mem_singleton,
    Int.eq_one_of_mul_eq_one_left (zero_le_one.trans (one_le_ord_map_uniformizer v ht)) ((ord_map_eq_ord_mul_ramificationIndex v ht z).symm.trans h)] at a
  exact IntermediateField.finrank_eq_one_iff_eq_top.1 (by exact_mod_cast a.symm)
omit [IsAlgClosed k] in
theorem mem_riemannRochSpace_sub_single {D : Dv k Y.F} {Q : Place k Y.F} {a : Y.F} (h : a ∈ LL D) (g : OrderAtPlaceBound Q (-D Q + 1) a) : a ∈ LL (D - single Q 1) := mem_riemannRochSpace_iff_forall_ord_ge.2 fun V => by
  rcases eq_or_ne Q V with rfl | n
  · exact sd_up g (by simp only [Finsupp.sub_apply, single_eq_same]; omega)
  · simpa [n.symm] using mem_riemannRochSpace_iff_forall_ord_ge.1 h V
variable {d : Derivation k Y.F Y.F} {K : Dv k Y.F} {M : AddSubgroup Y.F} (h : FormGroupEmbedsCurve d K M)
include h
theorem span_mem_riemannRochSpace_and_approx_smul {P : Place k Y.F} {n : ℤ} {m : Y.F} (l : ∀ a ∈ M, ∃ c : k, OrderAtPlaceBound P n (a - c • m)) : ∀ a ∈ Submodule.span k (M : Set Y.F), a ∈ LL K ∧ ∃ c : k, OrderAtPlaceBound P n (a - c • m) := fun a o => by
  refine ⟨(mem_riemannRochSpace K a).1 (Submodule.span_mono (fun b i => (h.1 i).1) o), ?_⟩
  induction o using Submodule.span_induction with
  | mem a o => exact l a o
  | zero => exact ⟨0, .inl (by simp)⟩
  | add a b _ _ i j => obtain ⟨c, i⟩ := i; obtain ⟨e, j⟩ := j; exact ⟨c + e, by rw [add_smul, add_sub_add_comm]; exact ord_add_ge P i j⟩
  | smul e a _ i => obtain ⟨c, i⟩ := i; exact ⟨e * c, by rw [mul_smul, ← smul_sub]; exact ge_smul e i⟩
theorem exists_mem_ord_eq_neg_at_two_places (P Q : Place k Y.F) : ∃ m ∈ M, m ≠ 0 ∧ ord P m = -K P ∧ ord Q m = -K Q := by
  have a : ∀ P, ∃ m ∈ M, ¬ OrderAtPlaceBound P (-K P + 1) m := fun P => by_contra fun o => by
    obtain ⟨f, i, n⟩ := (h.2 P P).1
    obtain ⟨j, c, l⟩ := span_mem_riemannRochSpace_and_approx_smul h (P := P) (n := -K P + 1) (m := 0) (fun a i => ⟨0, by_contra fun q => o ⟨a, i, by simpa using q⟩⟩) f i
    exact n (mem_riemannRochSpace_sub_single j (by simpa using l))
  have b : ∀ {P n} {x y : Y.F}, ¬ OrderAtPlaceBound P n x → OrderAtPlaceBound P n y → ¬ OrderAtPlaceBound P n (x + y) := fun {P n x y} i j l => i (by simpa [OrderAtPlaceBound] using ord_add_ge P l (ge_smul (-1 : k) j))
  obtain ⟨m, i, j, l⟩ : ∃ m ∈ M, ¬ OrderAtPlaceBound P (-K P + 1) m ∧ ¬ OrderAtPlaceBound Q (-K Q + 1) m := by
    obtain ⟨x, i, j⟩ := a P
    obtain ⟨y, i', j'⟩ := a Q
    by_contra o
    exact o ⟨x + y, add_mem i i', b j (by_contra fun q => o ⟨y, i', q, j'⟩), add_comm x y ▸ b j' (by_contra fun q => o ⟨x, i, j, q⟩)⟩
  have c := mem_riemannRochSpace_iff_forall_ord_ge.1 (h.1 i).1
  simp only [OrderAtPlaceBound, not_or] at j l
  have := (c P).resolve_left j.1
  have := (c Q).resolve_left j.1
  exact ⟨m, i, j.1, by omega, by omega⟩
theorem exists_ord_div_sub_const_eq_one {P : Place k Y.F} {m} (m0 : m ≠ 0) (e : ord P m = -K P) : ∃ m' ∈ M, ∃ c, ord P (m' / m - algebraMap k _ c) = 1 := by_contra fun o => by
  obtain ⟨f, i, j, n⟩ := (h.2 P P).2
  obtain ⟨-, c, l⟩ := span_mem_riemannRochSpace_and_approx_smul h (P := P) (n := -K P + 2) (m := m) (fun a i => (ord_value P m0 e (mem_riemannRochSpace_iff_forall_ord_ge.1 (h.1 i).1 P)).imp fun c q => or_iff_not_imp_left.2 fun z => by_contra fun w => o ⟨a, i, c, by
    have := q.resolve_left z
    rw [show a / m - algebraMap k _ c = (a - c • m) / m by rw [Algebra.smul_def]; field_simp, ord_div P z m0]
    omega⟩) f i
  have r := mem_riemannRochSpace_iff_forall_ord_ge.1 j P
  simp only [Finsupp.sub_apply, single_eq_same] at r
  rcases eq_or_ne c 0 with rfl | c0
  · exact n (mem_riemannRochSpace_sub_single j (sd_up (by simpa using l) (by simp only [Finsupp.sub_apply, single_eq_same]; omega)))
  have := ord_add_ge P r (ge_smul (-1 : k) (sd_up l (by omega)))
  rw [neg_one_smul, neg_sub, add_sub_cancel, ord_smul P c0] at this
  exact this.elim (smul_ne_zero c0 m0) (by omega)
omit h
theorem ratiosAndCoordinates_of_operatorOnForms (_ : HS) (ca : OperatorOnForms) (_ : CurvePullbackStatement) : RatiosAndCoordinates := by
  intro p _ k _ _ _ Y d x dx g t K hg ht hK M h
  obtain ⟨c, u, f⟩ := ca p k Y d x dx g t K hg ht hK
  refine ⟨(f _ (finiteDimensional_riemannRochSpace₂ K)).1.subset fun a i => ⟨(mem_riemannRochSpace K a).2 (h.1 i).1, (u a).2.2.2.1.2 (h.1 i).2⟩, ?_, fun P Q => ?_⟩
  · obtain ⟨P⟩ := exists_place (k := k) (F := Y.F)
    have r : ∀ m ∈ M, ∀ a ∈ Submodule.span k (M : Set Y.F), a / m ∈ IntermediateField.adjoin k (DistinguishedFunctionSet M) := fun m i a o => by
      induction o using Submodule.span_induction with
      | mem a o => exact IntermediateField.subset_adjoin _ _ ⟨a, o, m, i, rfl⟩
      | zero => simp
      | add a b _ _ i j => exact add_div a b m ▸ add_mem i j
      | smul e a _ i => exact smul_div_assoc e a m ▸ IntermediateField.smul_mem _ i
    obtain ⟨m, i, m0, e, -⟩ := exists_mem_ord_eq_neg_at_two_places h P P
    obtain ⟨m', i', c, o⟩ := exists_ord_div_sub_const_eq_one h m0 e
    rw [← IntermediateField.fieldRange_val (IntermediateField.adjoin k (DistinguishedFunctionSet M))]
    refine fieldRange_eq_top_of_unique_place_of_uniformizer _ (z := ⟨_, sub_mem (r m i m' (Submodule.subset_span i')) (algebraMap_mem _ c)⟩) o fun Q q => by_contra fun n => ?_
    obtain ⟨m, i, m0, e, e'⟩ := exists_mem_ord_eq_neg_at_two_places h P Q
    obtain ⟨f, i', j, w⟩ := (h.2 P Q).2
    have f0 : f ≠ 0 := fun o => w (.inl o)
    have a : (f / m)⁻¹ ∈ Q.1 ↔ (f / m)⁻¹ ∈ P.1 := q ⟨_, inv_mem (r m i f i')⟩
    have b := j.resolve_left f0 P
    refine w (mem_riemannRochSpace_sub_single j (.inr ?_))
    simp only [mem_iff_ord, ord_inv, ord_div _ f0 m0, Finsupp.sub_apply, single_eq_same, single_eq_of_ne n] at a b ⊢
    omega
  obtain ⟨m, i, m0, e, e'⟩ := exists_mem_ord_eq_neg_at_two_places h P Q
  obtain ⟨m', i', c, o⟩ := exists_ord_div_sub_const_eq_one h m0 e
  exact ⟨m, i, m', i', c, e, e', isUnif_of_ord P o⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
