import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.SO.C Multiplicative Subgroup
theorem transfer_toAdd_eq_finsum {G A : Type} [Group G] [AddCommGroup A] {O : Subgroup G} [O.FiniteIndex] (m : O →* Multiplicative A) {g : G} (h : ∀ x, x⁻¹ * g * x ∈ O) : (m.transfer g).toAdd = ∑ᶠ q : G ⧸ O, (m ⟨_, h q.out⟩).toAdd := by
  let _ := O.fintypeQuotientOfFiniteIndex
  rw [m.transfer_def ⟨_, isComplement_range_left Quotient.out_eq'⟩, leftTransversals.diff, finsum_eq_sum_of_fintype, toAdd_prod]
  refine Finset.sum_congr rfl fun q _ => congrArg (fun z => (m z).toAdd) (Subtype.ext ?_)
  have : g⁻¹ • q = q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact QuotientGroup.eq.2 (by simpa using h x)
  simp only [smul_apply_eq_smul_apply_inv_smul, this, IsComplement.leftQuotientEquiv_apply Quotient.out_eq', smul_eq_mul, mul_assoc]
theorem dualsAreNorms_of (pa : IntersectionNumbers) : DualsAreNorms := by
  intro p _ Y U U' _ le o' y m
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily pa Y
  have o := Subgroup.isOpen_mono le o'
  obtain ⟨a, a', co⟩ := (h U o).2.2.2.1 U' le o' y m
  obtain ⟨f, e⟩ := exists_monoidHom_eq_form a
  refine ⟨⟨f, (isPairingDual_iff h o (le m) f).2 ⟨1, by simp [e]⟩⟩, fun l d => ?_⟩
  obtain ⟨c, k⟩ := (isPairingDual_iff h o (le m) l).1 d
  let l' : U' →* Multiplicative ℤ_[p] := .mk' (fun z => ofAdd (c * I U' y z)) fun s t => (congrArg (c.1 * ·) (a'.2.2 _ s.2 _ t.2)).trans (mul_add _ _ _)
  refine ⟨(continuous_const.mul (a.1.comp continuous_subtype_val)).congr fun z => (k z).symm, l', (isPairingDual_iff h o' m l').2 ⟨c, fun _ => rfl⟩, MonoidHom.ext fun z => ?_⟩
  have n := (U'.subgroupOf U).normalCore.pow_index_mem z
  have w : ∀ x : U, x⁻¹ * z ^ (U'.subgroupOf U).normalCore.index * x ∈ U'.subgroupOf U := fun x => by simpa using n x⁻¹
  refine toAdd.injective (nsmul_right_injective (FiniteIndex.index_ne_zero (H := (U'.subgroupOf U).normalCore)) ?_)
  have := Fintype.ofFinite (U ⧸ U'.subgroupOf U)
  simp only [← toAdd_pow, ← map_pow]
  rw [transfer_toAdd_eq_finsum _ w, k, co _ fun x i => w ⟨x, i⟩, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  rfl
theorem dualsAreNorms_holds : DualsAreNorms := dualsAreNorms_of intersection_numbers_exist
end ProPGrothendieck.SO.U
