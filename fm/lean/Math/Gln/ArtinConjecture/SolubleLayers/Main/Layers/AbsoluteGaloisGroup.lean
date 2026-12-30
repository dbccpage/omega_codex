import Gln.ArtinConjecture.SolubleLayers.Main.Layers.Defs
import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
open NumberField IntermediateField
namespace ArtinSoluble.Main.Wide.LayerGaloisTheory
open CharactersWithLocalConditions (Fld Qb G Gal GalOver SolStep)
open SolubleTowers.InductionAlongTowers (dS derivedSeries_subgroup_map dS_eq_map_derivedSeries antitone_derivedSeriesOf)

section
variable {Γ S : Type} [Group Γ] [Group S] {A B : Subgroup Γ}
theorem dS_mono_of_le (h : A ≤ B) : ∀ n, dS A n ≤ dS B n
  | 0 => h
  | n + 1 => Subgroup.commutator_mono (dS_mono_of_le h n) (dS_mono_of_le h n)
theorem derivedSeries_add (m) : ∀ n, dS A (m + n) = dS (dS A m) n
  | 0 => rfl
  | n + 1 => by rw [← add_assoc, dS, derivedSeries_add m n, dS]

theorem conj_mem (f : A →* S) (k : ∀ a, f a = 1 ↔ a.1 ∈ B) (le : B ≤ A) : ∀ g ∈ A, ∀ h ∈ B, g * h * g⁻¹ ∈ B := fun g hg h hh =>
  (k _).1 (f.normal_ker.conj_mem ⟨h, le hh⟩ ((k _).2 hh) ⟨g, hg⟩)

theorem sol_iff (f : A →* S) (s : Function.Surjective f) (k : ∀ a, f a = 1 ↔ a.1 ∈ B) : Group.IsSolvable S ↔ ∃ m, dS A m ≤ B := by
  rw [Group.isSolvable_def]
  refine exists_congr fun m => ?_
  rw [← map_derivedSeries_eq s, Subgroup.map_eq_bot_iff, dS_eq_map_derivedSeries, Subgroup.map_le_iff_le_comap, show f.ker = B.comap A.subtype from Subgroup.ext k]
end

variable {F N : Type} [Field F] [NumberField F] [Field N] [NumberField N]
noncomputable def im (i : F →+* Qb) : Fld := i.toRatAlgHom.fieldRange
noncomputable def toIm (i : F →+* Qb) : F ≃+* im i := (AlgEquiv.ofInjectiveField i.toRatAlgHom).toRingEquiv
instance (i : F →+* Qb) : NumberField (im i) := .of_ringEquiv _ _ (toIm i)
theorem mem_gal {k : Fld} {g : G} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := IntermediateField.mem_fixingSubgroup_iff _ _
theorem gal_anti {k l : Fld} (h : k ≤ l) : Gal l ≤ Gal k := IntermediateField.fixingSubgroup_antitone h
theorem mem_im {i : F →+* Qb} {g : G} : g ∈ Gal (im i) ↔ ∀ x, g (i x) = i x := mem_gal.trans Set.forall_mem_range
theorem im_le (j : N →+* Qb) (f : F →+* N) : im (j.comp f) ≤ im j := fun _ ⟨x, h⟩ => ⟨f x, h⟩
theorem im_eq {k : Fld} (e : F ≃+* k) : im ((algebraMap k Qb).comp e.toRingHom) = k :=
  le_antisymm (fun _ ⟨x, h⟩ => h ▸ (e x).2) fun y h => ⟨e.symm ⟨y, h⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩

variable (N) in
theorem exists_ext [Algebra F N] (i : F →+* Qb) : ∃ j : N →+* Qb, j.comp (algebraMap F N) = i :=
  let _ := i.toAlgebra
  ⟨(IsAlgClosed.lift : N →ₐ[F] Qb), AlgHom.comp_algebraMap _⟩

variable (F) in
theorem dict [Algebra F N] [IsGalois F N] (j : N →+* Qb) : GalOver (im (j.comp (algebraMap F N))) (im j) ∧
    (Group.IsSolvable (N ≃ₐ[F] N) ↔ ∃ m, dS (Gal (im (j.comp (algebraMap F N)))) m ≤ Gal (im j)) := by
  let _ := j.toAlgebra
  let _ := (j.comp (algebraMap F N)).toAlgebra
  have : IsScalarTower F N Qb := .of_algebraMap_eq' rfl
  have : IsScalarTower ℚ F Qb := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Normal F Qb := .tower_top_of_normal ℚ F Qb
  let u : Gal (im (j.comp (algebraMap F N))) →* (Qb ≃ₐ[F] Qb) := ⟨⟨fun g => .ofRingEquiv (f := g.1.toRingEquiv) (mem_im.1 g.2), rfl⟩, fun _ _ => rfl⟩
  let f := (AlgEquiv.restrictNormalHom N).comp u
  have k (g) : f g = 1 ↔ g.1 ∈ Gal (im j) := by
    rw [mem_im, AlgEquiv.ext_iff]
    exact forall_congr' fun x => j.injective.eq_iff.symm.trans (Eq.congr_left ((u g).restrictNormal_commutes N x))
  exact ⟨⟨im_le _ _, conj_mem f k (gal_anti (im_le _ _))⟩,
    sol_iff f ((AlgEquiv.restrictNormalHom_surjective Qb).comp fun s => ⟨⟨s.restrictScalars ℚ, mem_im.2 s.commutes⟩, rfl⟩) k⟩

def Grp (k : Fld) : Prop := ∃ (F₀ : Fld) (_ : NumberField F₀), IsTotallyReal F₀ ∧ F₀ ≤ k ∧
  ∃ M m, dS (Gal k) m ≤ M ∧ M ≤ Gal k ∧ ∀ g ∈ Gal F₀, M.map (MulAut.conj g).toMonoidHom ≤ M

theorem grp (h : IsLayer F) (i : F →+* Qb) : Grp (im i) := by
  obtain ⟨F₀, N, _, _, _, _, _, _, _, _, _, _, s⟩ := h
  obtain ⟨j, rfl⟩ := exists_ext N i
  have : IsGalois F N := .tower_top_of_isGalois F₀ F N
  obtain ⟨m, hm⟩ := (dict F j).2.1 s
  refine ⟨im (j.comp (algebraMap F₀ N)), inferInstance, .ofRingEquiv (toIm _), ?_, _, m, hm, gal_anti (im_le _ _),
    fun g hg => Subgroup.map_le_iff_le_comap.2 ((dict F₀ j).1.2 g hg)⟩
  rw [IsScalarTower.algebraMap_eq F₀ F N, ← RingHom.comp_assoc]; exact im_le _ _

theorem Grp.step {k l : Fld} {n} (h : Grp k) (le : k ≤ l) (s : dS (Gal k) n ≤ Gal l) : Grp l := by
  obtain ⟨F₀, nf, tr, l₀, M, m, a, b, c⟩ := h
  exact ⟨F₀, nf, tr, l₀.trans le, dS M n, m + n, (dS_mono_of_le (gal_anti le) _).trans ((derivedSeries_add m n).trans_le (dS_mono_of_le a n)), (dS_mono_of_le b n).trans s,
    fun g hg => (derivedSeries_subgroup_map _ _ _).trans_le (dS_mono_of_le (c g hg) n)⟩

theorem Grp.exists_field {k : Fld} [NumberField k] (h : Grp k) :
    ∃ (F₀ N : Fld) (_ : NumberField F₀), IsTotallyComplex N ∧ IsTotallyReal F₀ ∧ F₀ ≤ k ∧ SolStep k N ∧ GalOver F₀ N := by
  obtain ⟨F₀, nf, tr, l₀, M, m, a, b, c⟩ := h
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb 3
  have : FiniteDimensional ℚ ℚ⟮ζ⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have o : IsOpen (Gal (k ⊔ ℚ⟮ζ⟯) : Set G) := IntermediateField.fixingSubgroup_isOpen _
  have := Subgroup.quotient_finite_of_isOpen _ o
  have : (Gal (k ⊔ ℚ⟮ζ⟯)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let M' := dS M 1 ⊔ (Gal (k ⊔ ℚ⟮ζ⟯)).normalCore
  have o' : IsOpen (M' : Set G) := Subgroup.isOpen_mono le_sup_right
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ o)))
  have e : Gal (fixedField M') = M' := InfiniteGalois.fixingSubgroup_fixedField ⟨M', Subgroup.isClosed_of_isOpen _ o'⟩
  have fd : FiniteDimensional ℚ (fixedField M') := (InfiniteGalois.isOpen_iff_finite _).1 (show IsOpen (Gal _ : Set G) by rwa [e])
  have : NumberField (fixedField M') := { to_finiteDimensional := fd }
  have le : k ≤ fixedField M' := (le_iff_le _ _).2 (sup_le ((antitone_derivedSeriesOf M zero_le_one).trans b) ((Subgroup.normalCore_le _).trans (gal_anti le_sup_left)))
  have fix : M' ≤ MulAction.stabilizer G ζ := by
    refine sup_le (fun g hg => ?_) fun g hg => mem_gal.1 (gal_anti le_sup_right (Subgroup.normalCore_le _ hg)) ζ (mem_adjoin_simple_self ℚ ζ)
    have one : hζ.autToPow ℚ g = 1 := Abelianization.commutator_subset_ker _ (dS_mono_of_le le_top 1 hg)
    exact (hζ.autToPow_spec ℚ g).symm.trans (by rw [one]; exact pow_one ζ)
  have gal : GalOver F₀ (fixedField M') := ⟨l₀.trans le, fun g hg => by
    rw [e]
    refine (Subgroup.map_le_iff_le_comap (f := (MulAut.conj g).toMonoidHom) (K := M') (H := M')).1 ?_
    rw [Subgroup.map_sup, derivedSeries_subgroup_map]
    exact sup_le_sup (dS_mono_of_le (c g hg) 1) (Subgroup.map_le_iff_le_comap.2 fun h hh => (Subgroup.normalCore_normal _).conj_mem h hh g)⟩
  have nm : ((Gal (fixedField M')).subgroupOf (Gal k)).Normal := ⟨fun h hh g => gal.2 g (gal_anti l₀ g.2) h hh⟩
  refine ⟨F₀, fixedField M', nf, ?_, tr, l₀, ⟨le, fd, nm, ?_⟩, gal⟩
  · exact nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (k := 3) (ζ := (⟨ζ, fun g => fix g.2⟩ : fixedField M'))
      (by omega) (.of_map_of_injective (f := algebraMap (fixedField M') Qb) hζ Subtype.val_injective))
  · exact (sol_iff (B := Gal (fixedField M')) _ (QuotientGroup.mk'_surjective ((Gal (fixedField M')).subgroupOf (Gal k))) fun g => QuotientGroup.eq_one_iff g).2
      ⟨m + 1, e.symm ▸ (dS_mono_of_le a 1).trans le_sup_left⟩

theorem exists_alg {k F₀ N : Fld} [NumberField F₀] (e : F ≃+* k) (le : F₀ ≤ k) (s : SolStep k N) (g : GalOver F₀ N) :
    ∃ (_ : NumberField N) (_ : Algebra F₀ F) (_ : Algebra F N) (_ : Algebra F₀ N),
      algebraMap F₀ N = (algebraMap F N).comp (algebraMap F₀ F) ∧ IsGalois F₀ N ∧ IsGalois F N ∧ Group.IsSolvable (N ≃ₐ[F] N) := by
  obtain ⟨l, fd, _, s⟩ := s
  have nf : NumberField N := { to_finiteDimensional := fd }
  have : Normal F₀ Qb := .tower_top_of_normal ℚ F₀ Qb
  have : Normal F₀ (extendScalars g.1) := normal_iff_forall_map_le'.2 fun σ => by
    rintro _ ⟨x, hx, rfl⟩
    refine (InfiniteGalois.fixedField_fixingSubgroup N).le fun h => ?_
    have := mem_gal.1 (g.2 _ (inv_mem (mem_gal.2 fun y hy => σ.commutes ⟨y, hy⟩ : σ.restrictScalars ℚ ∈ Gal F₀)) h h.2) x hx
    exact σ.symm_apply_eq.1 this
  have g₀ : IsGalois F₀ (extendScalars g.1) := {}
  let a := (e.symm.toRingHom.comp (inclusion le).toRingHom).toAlgebra
  let b := ((inclusion l).toRingHom.comp e.toRingHom).toAlgebra
  let c := (inclusion g.1).toRingHom.toAlgebra
  have t : algebraMap F₀ N = (algebraMap F N).comp (algebraMap F₀ F) := RingHom.ext fun x => (congrArg (inclusion l) (e.apply_symm_apply (inclusion le x))).symm
  have := IsScalarTower.of_algebraMap_eq' t
  have g₁ : IsGalois F₀ N := g₀
  have g₂ : IsGalois F N := .tower_top_of_isGalois F₀ F N
  refine ⟨nf, a, b, c, t, g₁, g₂, (dict F (algebraMap N Qb)).2.2 ?_⟩
  rw [show im ((algebraMap N Qb).comp (algebraMap F N)) = k from im_eq e, show im (algebraMap N Qb) = N from im_eq (.refl N)]
  exact SolubleTowers.InductionAlongTowers.exists_dS_le_of_isSolvable_quotient _ _ s
end ArtinSoluble.Main.Wide.LayerGaloisTheory
