import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.PermutationModuleFree.Slice
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.FreeActionSlice
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh ArtinAllFields.Ch ArtinSoluble.Z.K

variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) {S : Set (Pl K)}

theorem exists_coefHom {V : Rep.{0} R (GA K N)} (h : IsAt S V) :
    ∃ C : Module.End R V →+* Module.End R (coef S (cong p K N) (indSub (idRel N R S) V)),
      ∀ (f : V ⟶ V) F a, (C f.hom.toLinearMap F).1 a = f.hom (F.1 a) := by
  obtain ⟨E₁, h₁⟩ := ExactFreeChains.exists_id h
  obtain ⟨E, hE⟩ := ExactFreeChains.exists_lattices p V (ExactFreeChains.off_id (R := R) (N := N) (S := S))
  refine ⟨E.conjRingEquiv.toRingHom.comp ((mapRangeHom R _ _).comp E₁.conjRingEquiv.toRingHom), fun f F a => ?_⟩
  obtain ⟨z, rfl⟩ := E.surjective F
  show (E (Finsupp.mapRange.linearMap (E₁.conjRingEquiv f.hom.toLinearMap) (E.symm (E z)))).1 a = _
  rw [E.symm_apply_apply, hE, hE, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
  show (E₁ (f.hom (E₁.symm _))).1 a = _
  obtain ⟨v, hv⟩ := E₁.surjective (z (QuotientGroup.mk a))
  rw [← hv, E₁.symm_apply_apply, h₁, h₁]
  exact (Rep.hom_comm_apply f _ _).symm

omit [Fact p.Prime] in
theorem alive_eq_empty_or_univ (A : Set (Pos K)) (h : A = ∅ ∨ A = Set.univ) (s : List (SubspaceFlagVertex K N)) :
    X.alive A s = ∅ ∨ X.alive A s = Set.univ := by
  rcases h with rfl | rfl
  · by_cases e : ∀ F, Shares s F → F = ⊥ ∨ F = ⊤
    · exact .inr (Set.eq_univ_of_forall fun a F m => (e F m).imp_right .inl)
    · exact .inl (Set.eq_empty_of_forall_notMem fun a m => e fun F k => (m F k).imp_right fun o => o.resolve_right (Set.notMem_empty _))
  · exact .inr (Set.eq_univ_of_forall fun a F _ => .inr (.inr (Set.mem_univ _)))

theorem chains_slice {P : Type} [Group P] [Fintype P] {V : Rep.{0} R (GA K N)} (h : IsAt S V) (A : Set (Pos K)) (hA : A = ∅ ∨ A = Set.univ)
    (a : P → (V ⟶ V)) (sl : HasSlice fun q => (a q).hom.toLinearMap) (m : ℤ) :
    HasSlice fun q => (((chains X S (idRel N R S) A).map (a q)).f m).hom := by
  obtain ⟨C, hC⟩ := exists_coefHom (p := p) h
  let Φ := sysOf X S (idRel N R S) V A
  have v : Φ.Valid := X.valid_sys
  obtain ⟨O, deg, hO⟩ := exists_orbitHom (Φ := Φ) (coef S (cong p K N) (indSub (idRel N R S) V)) v (fun _ => rfl) fun s _ => by
    rcases alive_eq_empty_or_univ X A hA s with e | e
    · exact .inl fun f _ => show f ∈ vanish R V (X.alive A s) from fun a ha => absurd (e ▸ ha) (Set.notMem_empty _)
    · exact .inr (eq_bot_iff.2 fun f hf => funext fun a => hf a (e.symm ▸ Set.mem_univ a))
  have st (ψ) : ∀ x ∈ v.isDifferentialGraded₂.term m, O ψ x ∈ v.isDifferentialGraded₂.term m := fun x hx => by
    show O ψ x ∈ ArtinAllFields.Ch.DifferentialGrading.X (-m)
    simpa using deg ψ hx
  let T : Module.End R (coef S (cong p K N) (indSub (idRel N R S) V)) →+* Module.End R (v.isDifferentialGraded₂.term m) :=
    { toFun := fun ψ => (O ψ).restrict (st ψ)
      map_one' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_one O) x.1)
      map_mul' := fun f g => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_mul O f g) x.1)
      map_zero' := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_zero O) x.1)
      map_add' := fun f g => LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_add O f g) x.1) }
  refine sl.map (T.comp C) fun q => LinearMap.ext fun x => Subtype.ext ?_
  show O (C (a q).hom.toLinearMap) x.1 = _
  rw [hO _ ((a q).hom ∘ ·) (isMap_sysOf X S (idRel N R S) (a q) (le_refl A)) fun F => funext (hC (a q) F)]
  exact (ExactFreeChains.val_chMap X (a q) m x).symm

variable [IsSt p R] [Algebra ℤ_[p] R] {T Q : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem exists_stage_basis (fin : T.Finite) (sm : ∀ i, IsLocallyConstant (δ i ∘ part T)) (B : Blk N M K) (le : B.V ⊆ T)
    {L : Rep.{0} R (GA K N)} (hL : IsMod Q L) (lev : T ∪ Q ⊆ S) (A : Set (Pos K)) (hA : A = ∅ ∨ A = Set.univ)
    {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) (H : Subgroup J) [H.Normal] (op : IsOpen (H : Set J)) (m : ℤ) :
    ∃ (ι : Type) (bas : Module.Basis (ι × (J ⧸ H)) R
        (((par X T δ B ⋙ tensorRight L ⋙ chains X S (idRel N R S) A).obj ((compactInductionFunctor R B.V J).obj (Rep.ofMulAction R J (J ⧸ H)))).X m)),
      ∀ j q, bas (j, q) = (((par X T δ B ⋙ tensorRight L ⋙ chains X S (idRel N R S) A).map
        ((compactInductionFunctor R B.V J).map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q))).f m).hom (bas (j, 1)) := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ.compact
  have : Finite (J ⧸ H) := H.quotient_finite_of_isOpen op
  let := Fintype.ofFinite (J ⧸ H)
  obtain ⟨_, _, nil⟩ := (inferInstance : IsSt p R)
  have smW : IsSmoothRep (Rep.ofMulAction R J (J ⧸ H)) := fun v => by
    filter_upwards [op.mem_nhds H.one_mem] with g hg
    have hfix (x : J ⧸ H) : g • x = x := by
      induction x using QuotientGroup.induction_on with | H z =>
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq_iff_div_mem]
      simpa using hg
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b => rw [map_add, a, b]
    | single x c => simp [Representation.ofMulAction_single, hfix]
  have : Module.Free R (Rep.ofMulAction R J (J ⧸ H)) := inferInstanceAs (Module.Free R (MonoidAlgebra R (J ⧸ H)))
  obtain ⟨C, hC⟩ := hJ.exists_sum
  obtain ⟨e₁, h₁⟩ := hC R _ smW
  have s₁ : HasSlice fun q => ((compactInductionFunctor R B.V J).map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q)).hom.toLinearMap :=
    HasSlice.conj (hasSlice_mulRight.map (mapRangeHom R _ C) fun q => rfl) e₁.symm fun q z => e₁.injective <| by
      refine Finsupp.ext fun c => ?_
      rw [e₁.apply_symm_apply, h₁]
      show _ = (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q).hom ((e₁.symm z).1 c.1)
      rw [← h₁, e₁.apply_symm_apply]
      rfl
  have m₁ := hJ.isMod (R := R) smW
  have m₂ := isMod_par X fin nil sm le m₁
  obtain ⟨C', -, hC'⟩ := exists_section X fin B le
  obtain ⟨e₂, h₂⟩ := hC' R δ nil sm _ m₁.smooth
  have s₂ : HasSlice fun q => ((par X T δ B).map ((compactInductionFunctor R B.V J).map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q))).hom.toLinearMap :=
    HasSlice.conj (s₁.map (localHom R _ C') fun q => rfl) e₂.symm fun q z => e₂.injective <| by
      refine LocallyConstant.ext fun c => ?_
      rw [e₂.apply_symm_apply, h₂]
      show _ = ((compactInductionFunctor R B.V J).map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q)).hom ((e₂.symm z).1 c.1)
      rw [← h₂, e₂.apply_symm_apply]
      rfl
  have s₃ : HasSlice fun q => ((tensorRight L).map ((par X T δ B).map ((compactInductionFunctor R B.V J).map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q)))).hom.toLinearMap :=
    s₂.map (tensorHom R _ L) fun q => rfl
  have m₃ := m₂.tensor hL lev
  have s₄ := chains_slice X (⟨m₃.smooth, m₃.at_⟩ : IsAt S _) A hA _ s₃ m
  obtain ⟨E, hE⟩ := ExactFreeChains.exists_id (⟨m₃.smooth, m₃.at_⟩ : IsAt S _)
  have : Module.Free R (indSub (idRel N R S) (((par X T δ B).obj ((compactInductionFunctor R B.V J).obj (Rep.ofMulAction R J (J ⧸ H)))) ⊗ L)) :=
    have := m₃.free; .of_equiv E
  have fr := ExactFreeChains.free_chains (p := p) X (A := A) (ExactFreeChains.off_id (R := R) (N := N) (S := S)) (fun b m => m.2 ▸ isUnit_one) this m
  have : IsLocalRing R := IsSt.isLocal p
  have : IsArtinianRing R := IsSt.artinian p
  have : Module.Free R (((par X T δ B ⋙ tensorRight L ⋙ chains X S (idRel N R S) A).obj
      ((compactInductionFunctor R B.V J).obj (Rep.ofMulAction R J (J ⧸ H)))).X m) 
      := fr
  refine HasSlice.exists_basis s₄ ?_
  have one : ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H (1 : J ⧸ H) = 𝟙 _ := by
    ext : 2
    exact LinearMap.ext fun x => show x * MonoidAlgebra.single 1 1 = x by rw [← MonoidAlgebra.one_def, mul_one]
  show (((par X T δ B ⋙ tensorRight L ⋙ chains X S (idRel N R S) A).map
    ((compactInductionFunctor R B.V J).map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H (1 : J ⧸ H)))).f m).hom = 1
  rw [show (compactInductionFunctor R B.V J).map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H (1 : J ⧸ H)) = 𝟙 _ from (congrArg _ one).trans ((compactInductionFunctor R B.V J).map_id _),
    CategoryTheory.Functor.map_id]
  rfl

theorem exists_functor_basis (fin : T.Finite) (sm : ∀ i, IsLocallyConstant (δ i ∘ part T)) (B : Blk N M K) (le : B.V ⊆ T)
    {L : Rep.{0} R (GA K N)} (hL : IsMod Q L) (lev : T ∪ Q ⊆ S) (A : Set (Pos K)) (hA : A = ∅ ∨ A = Set.univ)
    (Φ : Rep.{0} R (GA K M) ⥤ ArtinAllFields.OperatorCalculus.Cx R) (hΦ : Φ = par X T δ B ⋙ tensorRight L ⋙ chains X S (idRel N R S) A)
    {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) (H : Subgroup J) [H.Normal] (op : IsOpen (H : Set J)) (m : ℤ) :
    ∃ (ι : Type) (bas : Module.Basis (ι × (J ⧸ H)) R ((Φ.obj ((compactInductionFunctor R B.V J).obj (Rep.ofMulAction R J (J ⧸ H)))).X m)),
      ∀ j q, bas (j, q) = ((Φ.map ((compactInductionFunctor R B.V J).map (ArtinAllFieldsProofs.BlockStagewiseFiniteness.rmul R H q))).f m).hom (bas (j, 1)) := by
  subst hΦ
  exact exists_stage_basis X fin sm B le hL lev A hA hJ H op m

end ArtinAllFieldsProofs.FreeActionSlice
