import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeGroupHomology.EigenvalueRank
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeGroupHomology
open Ch Function TensorProduct
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {ι O L C E Z H : Type} [CommRing O] [Field L] [Algebra O L] [AddCommGroup C] [Module O C] [AddCommGroup E] [Module L E]
  [AddCommGroup Z] [Module O Z] [AddCommGroup H] [Module O H]

theorem exists_factor {c : Z →ₗ[O] H} (su : Surjective c) (f : Z →ₗ[O] C) (h : ∀ z, c z = 0 → f z = 0) : ∃ g : H →ₗ[O] C, ∀ z, g (c z) = f z :=
  ⟨c.ker.liftQ f h ∘ₗ (c.quotKerEquivOfSurjective su).symm.toLinearMap, fun z => by simp; rfl⟩

variable (ι O L) in
def toFn : L ⊗[O] (ι → O) →ₗ[L] ι → L := ((Algebra.linearMap O L).compLeft ι).liftBaseChange L

@[simp] theorem toFn_tmul (a f) : toFn ι O L (a ⊗ₜ f) = a • (algebraMap O L ∘ f) := rfl

variable [IsDomain O] [IsDiscreteValuationRing O] [FaithfulSMul O L]

theorem toFn_inj : Injective (toFn ι O L) := by
  refine (injective_iff_map_eq_zero _).2 fun x e => ?_
  obtain ⟨M, _, m⟩ := exists_finite_submodule_left_of_setFinite {x} (Set.finite_singleton x)
  obtain ⟨x, rfl⟩ := m rfl
  let b := Module.Free.chooseBasis O M
  obtain ⟨f, rfl⟩ := eq_repr_basis_left b x
  rw [Finsupp.sum_fintype _ _ (by simp)] at e ⊢
  have z (i) : f i = 0 := funext fun a => Fintype.linearIndependent_iff.1 (b.linearIndependent.map' M.subtype M.ker_subtype) (f · a)
    (by simpa [Algebra.smul_def, mul_comm] using congrFun e a) i
  simp [z]

theorem finrank_gen [Module.Finite O H] (U : ι → Module.End O H) (t : ι → O) :
    Module.finrank L ↥(⨅ j, Module.End.maxGenEigenspace ((U j).baseChange L) (algebraMap O L (t j))) = Module.finrank O ↥(⨅ j, (U j).maxGenEigenspace (t j)) := by
  have bc (j) (n : ℕ) : ((U j).baseChange L - algebraMap O L (t j) • 1) ^ n = ((U j - t j • 1) ^ n).baseChange L := by
    rw [LinearMap.baseChange_pow, LinearMap.baseChange_sub, LinearMap.baseChange_smul, LinearMap.baseChange_one, algebraMap_smul]
  have hG (x) : x ∈ ⨅ j, (U j).maxGenEigenspace (t j) ↔ ∀ j, ∃ n : ℕ, ((U j - t j • 1) ^ n) x = 0 := by simp
  generalize ⨅ j, (U j).maxGenEigenspace (t j) = G at hG ⊢
  suffices e : ⨅ j, Module.End.maxGenEigenspace ((U j).baseChange L) (algebraMap O L (t j)) = G.baseChange L by
    rw [e]
    exact (LinearMap.finrank_range_of_inj (f := G.subtype.baseChange L) (Module.Flat.lTensor_preserves_injective_linearMap _ G.injective_subtype)).trans
      (isBaseChange O G L).finrank_eq
  refine le_antisymm (fun x m => ?_) ?_
  · simp only [Submodule.mem_iInf, Module.End.mem_maxGenEigenspace, bc] at m
    choose n hn using m
    let f : H →ₗ[O] ι × Module.Dual O H → O := .pi fun a => a.2 ∘ₗ ((U a.1 - t a.1 • 1) ^ n a.1)
    have ev (x a) : toFn _ O L (f.lTensor L x) a = (Algebra.linearMap O L ∘ₗ a.2).liftBaseChange L (((U a.1 - t a.1 • 1) ^ n a.1).baseChange L x) := by
      induction x with
      | zero => simp only [map_zero, Pi.zero_apply]
      | tmul => rfl
      | add x y p q => simp only [map_add, Pi.add_apply, p, q]
    obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact L f.exact_subtype_ker_map x).1 (toFn_inj (funext fun a => by rw [ev, hn]; simp))
    clear hn
    obtain ⟨s, s0, hs⟩ := HidaTheory.exists_exp O H
    induction y with
    | zero => simp
    | add x y p q => rw [map_add]; exact add_mem p q
    | tmul a y =>
      have m : s • y.1 ∈ G := (hG _).2 fun j => ⟨n j, (map_smul ..).trans <| hs _ <| (Submodule.Quotient.mk_eq_zero _).1 <|
        (Module.forall_dual_apply_eq_zero_iff O _).1 fun l => congrFun (show f y = 0 from y.2) (j, l ∘ₗ Submodule.mkQ _)⟩
      have := Submodule.tmul_mem_baseChange_of_mem ((algebraMap O L s)⁻¹ * a) m
      rwa [← smul_tmul, Algebra.smul_def, mul_inv_cancel_left₀ (by simpa using s0)] at this
  · rw [Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨x, m, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace, bc]
    exact fun j => ((hG x).1 m j).imp fun n e => by rw [mk_apply, LinearMap.baseChange_tmul, e, tmul_zero]

variable [DifferentialGrading C] [DifferentialGrading E] {T : ι → Module.End O C} {T' : ι → Module.End L E}

theorem Ops.rk_baseChange (o : Ops T) (o' : Ops T') (J : L ⊗[O] C ≃ₗ[L] E) (hom : IsHom 0 fun x => J (1 ⊗ₜ x)) (op : ∀ j x, J ((T j).baseChange L x) = T' j (J x))
    {k} (fin : HidaTheory.HasFiniteHomology O C k) (t : ι → O) : o'.rk (fun j => algebraMap O L (t j)) k = o.rk t k := by
  obtain ⟨H, _, _, _, c, su, ker⟩ := fin.exists_hom o.dg
  let i := (HidaTheory.cyc o.dg k).subtype
  replace ker (z) : c z = 0 ↔ ∃ y, i z = d y := (ker z).trans (exists_congr fun _ => eq_comm)
  let V (j) : Module.End O (HidaTheory.cyc o.dg k) := (T j).restrict fun x m =>
    ⟨show _ ∈ DifferentialGrading.X k by simpa using o.deg (.ι O j) m.1, show d _ = 0 by simpa using o.cyc (.ι O j) m.2⟩
  choose U hU using fun j => exists_factor su (c ∘ₗ V j) fun z e => (ker _).2 (((ker z).1 e).elim fun y e => ⟨T j y, by rw [(o.hom j).comm, ← e]; rfl⟩)
  have h : IsHomologyWithOperators T U k i c := ⟨fun z => z.2.1, fun z => z.2.2, fun x a b => ⟨⟨x, a, b⟩, 0, by simp [i]⟩, su, ker, fun j z => ⟨V j z, rfl, (hU j z).symm⟩⟩
  rw [h.rk_eq, ← finrank_gen (L := L)]
  replace hom (a : L) : IsHom 0 fun x => J (a ⊗ₜ x) := by
    have : IsHom 0 fun x => a • J (1 ⊗ₜ x) := ⟨fun _ _ m => o'.dg.smul_mem a (hom.deg m), fun x => by rw [o'.dg.d_smul, hom.comm]⟩
    simpa only [← map_smul, smul_tmul', smul_eq_mul, mul_one] using this
  have dJ (x) : d (J x) = J ((HidaTheory.dL o.dg).lTensor L x) := x.inductionOn (fun a => (hom a).comm) (by simp +contextual)
  refine IsHomologyWithOperators.rk_eq (U := fun j => (U j).baseChange L) (i := J.toLinearMap ∘ₗ i.baseChange L) (c := c.baseChange L) ⟨fun z => ?_, fun z => ?_, fun x m e => ?_, c.lTensor_surjective L su, fun z => ?_,
    fun j z => ⟨(V j).baseChange L z, ?_, ?_⟩⟩ o' _
  · exact z.inductionOn (fun a z => by simpa using (hom a).deg (h.deg z)) fun _ _ p q => by rw [map_add]; exact add_mem p q
  · exact z.inductionOn (fun a z => ((hom a).comm (i z)).trans (by simp [h.cyc])) fun _ _ p q => by rw [map_add, map_add, p, q, add_zero]
  · obtain ⟨x, rfl⟩ := J.surjective x
    rw [dJ, J.map_eq_zero_iff] at e
    obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact L (HidaTheory.dL o.dg).exact_subtype_ker_map x).1 e
    suffices o'.dg.part k (J ((HidaTheory.dL o.dg).ker.subtype.lTensor L y)) ∈ (J.toLinearMap ∘ₗ i.baseChange L).range from
      this.elim fun z e => ⟨z, 0, by rw [e, o'.dg.part_self m, map_zero, add_zero]⟩
    refine y.inductionOn (fun a y => ⟨a ⊗ₜ ⟨_, o.dg.part_mem k y, (o.dg.d_part k y).trans ?_⟩, ?_⟩) fun _ _ p q => by simp only [map_add]; exact add_mem p q
    · rw [show d y.1 = 0 from y.2, map_zero]
    · refine o.dg.induct (p := fun x => J (a ⊗ₜ o.dg.part k x) = o'.dg.part k (J (a ⊗ₜ x))) (fun n x m => ?_) (fun _ _ p q => by simp only [map_add, tmul_add, p, q]) y
      rw [o.dg.part_apply k m, o'.dg.part_apply k ((hom a).deg m), add_zero]
      split_ifs <;> simp
  · obtain ⟨m, hm⟩ := exists_factor su ((HidaTheory.dL o.dg).range.mkQ ∘ₗ i) fun z e => (mkQ_eq_zero o.dg).2 ((ker z).1 e)
    have inj : Injective m := (injective_iff_map_eq_zero _).2 (su.forall.2 fun z e => (ker z).2 ((mkQ_eq_zero o.dg).1 ((hm z).symm.trans e)))
    change c.lTensor L z = 0 ↔ ∃ y, J (i.lTensor L z) = d y
    rw [← map_eq_zero_iff _ (Module.Flat.lTensor_preserves_injective_linearMap (M := L) m inj), ← LinearMap.lTensor_comp_apply, show m ∘ₗ c = _ from LinearMap.ext hm,
      LinearMap.lTensor_comp_apply, Module.Flat.lTensor_exact L (HidaTheory.dL o.dg).exact_map_mkQ_range, J.surjective.exists]
    exact exists_congr fun y => by rw [dJ, J.injective.eq_iff, eq_comm]
  · exact z.inductionOn (fun a z => op j (a ⊗ₜ i z)) fun _ _ p q => by simp only [map_add, p, q]
  · exact z.inductionOn (by simp [hU]) fun _ _ p q => by simp only [map_add, p, q]

end ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeGroupHomology
