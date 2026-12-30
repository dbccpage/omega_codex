import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.LocalStatements
import Mathlib.FieldTheory.Galois.Infinite
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalFixedField
open DworkFamily.St (Qb AbsGaloisRat Fld)

theorem mem_range {Ω : Type} [Field Ω] (i : Qb →+* Ω) (z : Qb) (α : Ω →+* Ω) : ∃ z' : Qb, i z' = α (i z) := by
  have hp : (minpoly ℚ z) ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)
  have hs : ((minpoly ℚ z).map (algebraMap ℚ Qb)).Splits := IsAlgClosed.splits _
  have hr := hs.roots_map i
  have hm : ((minpoly ℚ z).map (algebraMap ℚ Qb)).map i ≠ 0 := by
    simp [Polynomial.map_ne_zero_iff i.injective, Polynomial.map_ne_zero_iff (algebraMap ℚ Qb).injective, hp]
  have hroot : α (i z) ∈ (((minpoly ℚ z).map (algebraMap ℚ Qb)).map i).roots := by
    rw [Polynomial.mem_roots hm, Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map]
    have he : (i.comp (algebraMap ℚ Qb)) = (α.comp i).comp (algebraMap ℚ Qb) := RingHom.ext_rat _ _
    rw [he, show α (i z) = (α.comp i) z from rfl, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  rw [hr] at hroot
  obtain ⟨z', _, h⟩ := Multiset.mem_map.1 hroot
  exact ⟨z', h⟩

theorem exists_res {Ω : Type} [Field Ω] (i : Qb →+* Ω) (α : Ω ≃+* Ω) : ∃ g : AbsGaloisRat, ∀ z, i (g z) = α (i z) := by
  choose f hf using fun z => mem_range i z (α : Ω →+* Ω)
  choose f' hf' using fun z => mem_range i z (α.symm : Ω →+* Ω)
  simp only [RingEquiv.coe_toRingHom] at hf hf'
  let e : Qb ≃+* Qb :=
    { toFun := f, invFun := f'
      left_inv := fun z => i.injective (by rw [hf', hf, RingEquiv.symm_apply_apply])
      right_inv := fun z => i.injective (by rw [hf, hf', RingEquiv.apply_symm_apply])
      map_mul' := fun a b => i.injective (by simp [hf, map_mul])
      map_add' := fun a b => i.injective (by simp [hf, map_add]) }
  exact ⟨AlgEquiv.ofRingEquiv (f := e) (fun q => by simp), hf⟩

variable {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F} {i : Qb →+* (LocalCorrespondence.lf v).Kb}

theorem gi_exists (α : (LocalCorrespondence.lf v).Kb ≃ₐ[(LocalCorrespondence.lf v).K] (LocalCorrespondence.lf v).Kb) :
    ∃ g ∈ ArtinGalois.Fam.LocalArtinImage.LocalGaloisImage i, ∀ z, i (g z) = α (i z) := by
  obtain ⟨g, hg⟩ := exists_res i α.toRingEquiv
  exact ⟨g, ⟨α, hg⟩, hg⟩

theorem gi_inv {g : AbsGaloisRat} (hg : g ∈ ArtinGalois.Fam.LocalArtinImage.LocalGaloisImage i) : g⁻¹ ∈ ArtinGalois.Fam.LocalArtinImage.LocalGaloisImage i := by
  obtain ⟨α, h⟩ := hg
  refine ⟨α.symm, fun z => ?_⟩
  apply α.injective
  rw [← h, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, AlgEquiv.apply_symm_apply]

theorem mem_fixed_image {N : Subgroup AbsGaloisRat} (hn : ∀ g ∈ ArtinGalois.Fam.LocalArtinImage.LocalGaloisImage i, ∀ m ∈ N, g * m * g⁻¹ ∈ N)
    {g : AbsGaloisRat} (hg : g ∈ ArtinGalois.Fam.LocalArtinImage.LocalGaloisImage i) {b : Qb} (hb : b ∈ IntermediateField.fixedField N) :
    g b ∈ IntermediateField.fixedField N := by
  rw [IntermediateField.mem_fixedField_iff] at hb ⊢
  intro m hm
  have h := hb _ (hn _ (gi_inv hg) m hm)
  rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h
  have h2 := congrArg g h
  rwa [← AlgEquiv.mul_apply g g⁻¹, mul_inv_cancel, AlgEquiv.one_apply] at h2

theorem comm_fixed {N : Subgroup AbsGaloisRat} (hn : ∀ g ∈ ArtinGalois.Fam.LocalArtinImage.LocalGaloisImage i, ∀ m ∈ N, g * m * g⁻¹ ∈ N)
    (hc : ∀ g ∈ ArtinGalois.Fam.LocalArtinImage.LocalGaloisImage i, ∀ g' ∈ ArtinGalois.Fam.LocalArtinImage.LocalGaloisImage i, g * g' * g⁻¹ * g'⁻¹ ∈ N)
    {g g' : AbsGaloisRat} (hg : g ∈ ArtinGalois.Fam.LocalArtinImage.LocalGaloisImage i) (hg' : g' ∈ ArtinGalois.Fam.LocalArtinImage.LocalGaloisImage i)
    {b : Qb} (hb : b ∈ IntermediateField.fixedField N) : g (g' b) = g' (g b) := by
  have h : (g * g' * g⁻¹ * g'⁻¹) (g' (g b)) = g' (g b) :=
    (IntermediateField.mem_fixedField_iff _ _).1 (mem_fixed_image hn hg' (mem_fixed_image hn hg hb)) _ (hc g hg g' hg')
  have e : g * g' = g * g' * g⁻¹ * g'⁻¹ * (g' * g) := by group
  exact (congrArg (fun s : AbsGaloisRat => s b) e).trans h

end ArtinGaloisProofs.LocalFixedField

theorem ArtinGalois.Fam.LocalArtinImage.localArtinKernel_holds : ArtinGalois.Fam.LocalArtinImage.LocalArtinKernel := by
  classical
  unfold ArtinGalois.Fam.LocalArtinImage.LocalArtinKernel
  intro F _ v ar har i _hi N hN hn hc
  let Q := IntermediateField.fixedField N
  let H : ClosedSubgroup DworkFamily.St.AbsGaloisRat := ⟨N, N.isClosed_of_isOpen hN⟩
  have hfix : Q.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField H
  have : FiniteDimensional ℚ Q := (InfiniteGalois.isOpen_iff_finite Q).1 (by rw [hfix]; exact hN)
  let bs := Module.finBasis ℚ Q
  let S : Set (LocalCorrespondence.lf v).Kb := Set.range fun j => i (bs j : DworkFamily.St.Qb)
  let L := IntermediateField.adjoin (LocalCorrespondence.lf v).K S
  have : FiniteDimensional (LocalCorrespondence.lf v).K L :=
    IntermediateField.finiteDimensional_adjoin (S := S) (hS := fun x _ => Algebra.IsIntegral.isIntegral x)
  have hQL : ∀ b ∈ Q, i b ∈ L := by
    intro b hb
    have e := congrArg (fun t : Q => i (t : DworkFamily.St.Qb)) (bs.sum_repr ⟨b, hb⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, map_sum] at e
    rw [← e]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, map_mul]
    refine mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
    rw [eq_ratCast, map_ratCast]
    exact SubfieldClass.ratCast_mem L _
  have : Normal (LocalCorrespondence.lf v).K L := by
    rw [IntermediateField.normal_iff_forall_map_le']
    intro α
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    obtain ⟨g, hg, hga⟩ := ArtinGaloisProofs.LocalFixedField.gi_exists (i := i) α
    change α (i (bs j : DworkFamily.St.Qb)) ∈ L
    rw [← hga]
    exact hQL _ (ArtinGaloisProofs.LocalFixedField.mem_fixed_image hn hg (bs j).2)
  have : IsGalois (LocalCorrespondence.lf v).K L := {}
  have : Std.Commutative (α := L ≃ₐ[(LocalCorrespondence.lf v).K] L) (· * ·) := ⟨fun σ τ => by
    obtain ⟨a, ha⟩ := AlgEquiv.restrictNormalHom_surjective (LocalCorrespondence.lf v).Kb σ
    obtain ⟨b, hb⟩ := AlgEquiv.restrictNormalHom_surjective (LocalCorrespondence.lf v).Kb τ
    rw [← ha, ← hb, ← map_mul, ← map_mul]
    have hab : Set.EqOn (a * b : _ ≃ₐ[(LocalCorrespondence.lf v).K] _).toAlgHom (b * a : _ ≃ₐ[(LocalCorrespondence.lf v).K] _).toAlgHom S := by
      rintro _ ⟨j, rfl⟩
      obtain ⟨g, hg, hga⟩ := ArtinGaloisProofs.LocalFixedField.gi_exists (i := i) a
      obtain ⟨g', hg', hgb⟩ := ArtinGaloisProofs.LocalFixedField.gi_exists (i := i) b
      change a (b (i _)) = b (a (i _))
      rw [← hgb, ← hga, ← hga, ← hgb, ArtinGaloisProofs.LocalFixedField.comm_fixed hn hc hg hg' (bs j).2]
    refine AlgEquiv.ext fun z => Subtype.ext ?_
    refine ((AlgEquiv.restrictNormal_commutes _ L z)).trans (Eq.trans ?_ (AlgEquiv.restrictNormal_commutes _ L z).symm)
    exact IntermediateField.adjoin_induction _ (p := fun x _ => (a * b) x = (b * a) x) (fun x hx => hab hx)
      (fun x => by rw [AlgEquiv.commutes, AlgEquiv.commutes]) (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy])
      (fun x _ hx => by rw [map_inv₀, map_inv₀, hx]) (fun x y _ _ hx hy => by rw [map_mul, map_mul, hx, hy]) z.2⟩
  have : IsMulCommutative (L ≃ₐ[(LocalCorrespondence.lf v).K] L) := ⟨inferInstance⟩
  have : IsAbelianGalois (LocalCorrespondence.lf v).K L := {}
  refine ⟨Module.finrank (LocalCorrespondence.lf v).K L, Module.finrank_pos, fun w g hwg ⟨y, hy⟩ => ?_⟩
  have hw : ∀ z ∈ L, w.1.1 z = z :=
    (((har (LocalCorrespondence.lf v)).2.2 L w)).2 ⟨algebraMap _ L (y : (LocalCorrespondence.lf v).K), by rw [hy, Algebra.norm_algebraMap, Units.val_pow_eq_pow_val]⟩
  rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
  intro b hb
  exact i.injective ((hwg b).trans (hw _ (hQL b hb)))
