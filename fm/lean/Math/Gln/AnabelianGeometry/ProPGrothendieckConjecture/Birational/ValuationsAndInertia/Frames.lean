import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup IntermediateField
open scoped Pointwise
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {V : ValuationSubring Ω}
theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₂₃ {x : Ω} : V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := V.mem_nonunits_iff.symm.trans V.mem_nonunits_iff_or
theorem mem_decompositionSubgroup_iff_ke {d : Ω ≃ₐ[F] Ω} : d ∈ V.decompositionSubgroup F ↔ PreservesValuationSubring₂ V d := by
  rw [← inv_mem_iff]
  exact SetLike.ext_iff.trans (forall_congr' fun x => by rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]; rfl)
theorem ke_of_ie {s : Ω ≃ₐ[F] Ω} (i : IsInertiaElement₃ V s) : PreservesValuationSubring₂ V s := fun a => ⟨fun m => by_contra fun n => by
    have l := valuation_lt_one_iff_eq_zero_or_inv_notMem₂₃.2 (.inr (show a⁻¹⁻¹ ∉ V by rwa [inv_inv]))
    have := V.valuation.map_add_lt (i _ ((V.valuation_le_one_iff _).1 l.le)) l
    rw [sub_add_cancel, valuation_lt_one_iff_eq_zero_or_inv_notMem₂₃, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at this
    exact this.elim (fun z => n (z ▸ zero_mem _)) (· m),
  fun m => by simpa using add_mem ((V.valuation_le_one_iff _).1 (i a m).le) m⟩
variable [Algebra.IsAlgebraic F Ω]
theorem apply_eq_of_mem_closure_of_le_stabilizer {A : Subgroup (Ω ≃ₐ[F] Ω)} {z : Ω} (h : A ≤ MulAction.stabilizer _ z) {g} (m : g ∈ A.topologicalClosure) : g z = z :=
  A.topologicalClosure_minimal h (isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral z)) m
theorem isClosed_decompositionSubgroup₂ : IsClosed (V.decompositionSubgroup F : Set (Ω ≃ₐ[F] Ω)) := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun d n => by
  obtain ⟨x, h⟩ := not_forall.1 (mt mem_decompositionSubgroup_iff_ke.2 n)
  refine Filter.mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := F) x).preimage (continuous_const_mul d⁻¹)).mem_nhds (by simp)) fun e a b => h ?_
  rw [← show e x = d x from d.symm_apply_eq.1 a]
  exact mem_decompositionSubgroup_iff_ke.1 b x)
theorem commutator_closure_fixes_isOfFinOrder {A : Subgroup (Ω ≃ₐ[F] Ω)} {g} (m : g ∈ ⁅A, A⁆.topologicalClosure) (z : Ω) (f : IsOfFinOrder z) : g z = z := apply_eq_of_mem_closure_of_le_stabilizer (commutator_le.2 fun a _ b _ => by
  have : NeZero (orderOf z) := ⟨f.orderOf_pos.ne'⟩
  have k : ∀ c : Ω ≃ₐ[F] Ω, ∃ i, z ^ i = c z := fun c => ((IsPrimitiveRoot.orderOf z).eq_pow_of_pow_eq_one (by rw [← map_pow, pow_orderOf_eq_one, map_one])).imp fun _ => And.right
  obtain ⟨i, e⟩ := k a⁻¹
  obtain ⟨j, e'⟩ := k b⁻¹
  have : a⁻¹ (b⁻¹ z) = b⁻¹ (a⁻¹ z) := by rw [← e', map_pow, ← e, map_pow, ← e', ← pow_mul, ← pow_mul, mul_comm]
  show a (b (a⁻¹ (b⁻¹ z))) = z
  rw [this]
  exact (congrArg a (b.apply_symm_apply _)).trans (a.apply_symm_apply z)) m
theorem existsValuationGroupData_of_openImage (kn : NormalSubgroupsOfOpenImage) (i0 : TameInertiaConjugation) (sd : DecompositionGroupOpenImage) (si : ProLInertiaElementsExist) : ExistsValuationGroupData := by
  intro X U V j t v l n pl tb
  have : IsAlgClosure X.F X.Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L _).injective
  have k := fun N => kn l n X _ N tb isClosed_decompositionSubgroup₂ (sd X U V j t v).2
  obtain ⟨y, y1, y2⟩ := si X U V j t v l pl.out
  have i1 := fun d i a => i0 l X.F X.Ω V d (y i) (fun c => v.1 _ (map_ratCast (algebraMap (adjoin X.L (U : Set X.Ω)) X.Ω) c ▸ isAlgebraic_algebraMap _)) (mem_decompositionSubgroup_iff_ke.1 a) (y1 i).1
  have yD := fun i => mem_decompositionSubgroup_iff_ke.2 (ke_of_ie (y1 i).1)
  obtain ⟨⟨S₀, a, -, -, g, b, h, c, d⟩, -⟩ := (k _).2 le_rfl isClosed_decompositionSubgroup₂ (by rw [subgroupOf_self]; infer_instance) (k ⊤).1
  have nd : ⁅V.decompositionSubgroup X.F, V.decompositionSubgroup X.F⁆.topologicalClosure ≤ V.decompositionSubgroup X.F :=
    topologicalClosure_minimal _ (commutator_le.2 fun a m b m' => mul_mem (mul_mem (mul_mem m m') (inv_mem m)) (inv_mem m')) isClosed_decompositionSubgroup₂
  obtain ⟨⟨S, a, s1, s2, g, b, h, c, d⟩, -⟩ := (k _).2 nd (isClosed_topologicalClosure _) ⟨fun u m e => topologicalClosure_minimal _ (t := comap (MulAut.conj e.1).toMonoidHom ⁅V.decompositionSubgroup X.F, V.decompositionSubgroup X.F⁆.topologicalClosure)
    (commutator_le.2 fun a m b m' => le_topologicalClosure _ (by
      rw [map_commutatorElement]
      exact commutator_mem_commutator (mul_mem (mul_mem e.2 m) (inv_mem e.2)) (mul_mem (mul_mem e.2 m') (inv_mem e.2))))
    ((isClosed_topologicalClosure _).preimage (f := fun g => e.1 * g * e.1⁻¹) (by fun_prop)) m⟩ fun o => d (o (le_topologicalClosure _ (commutator_mem_commutator (a b) (a c))))
  refine ⟨S, y, ⟨fun i => ⟨yD i, (y1 i).2.1, fun r => (i1 _ r (yD i)).2 fun z f => ?_, fun d m => (i1 d i m).1⟩, fun i m m0 o => (y1 i).2.2.1 ⟨m, m0, fun r b e => ?_⟩,
    ⟨a.trans nd, a, s1, fun g m => ⟨s2 g m, fun i => (i1 g i (nd (a m))).2 (commutator_closure_fixes_isOfFinOrder (a m))⟩⟩, g, b, h, c, fun o => d (by rw [o.eq]; simp)⟩,
    fun o => d (o (mul_mem (mul_mem (mul_mem b c) (inv_mem b)) (inv_mem c))), y2⟩
  · obtain ⟨r, r0, e⟩ := f.exists_pow_eq_one
    have al : ∀ w, w ^ r = 1 → X.IsAlgebraicOverAdjoin U w := fun w e => .of_pow r0 (e ▸ isAlgebraic_one)
    exact sub_eq_zero.1 ((valuation_lt_one_iff_eq_zero_or_inv_notMem₂₃.1 ((y1 i).1 z (v.1 z (al z e)))).resolve_right (· (v.1 _ (IsAlgebraic.inv ((al _ (by rw [← map_pow, e, map_one])).sub (al z e))))))
  rw [← AlgEquiv.coe_pow]
  refine apply_eq_of_mem_closure_of_le_stabilizer ((Subgroup.closure_le _).2 ?_) o
  rintro _ ⟨q, w, rfl⟩
  exact (y1 q).2.2.2 i (Ne.symm w) r b e
end ProPGrothendieck.Birational₂
