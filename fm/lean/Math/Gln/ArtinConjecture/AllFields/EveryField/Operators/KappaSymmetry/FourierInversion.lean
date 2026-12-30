import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.PowerSeriesUnits
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.AdicIntegral
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.KappaSymmetry
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)

theorem eq_zero_of_chars {O Z P : Type} [CommRing O] [IsDomain O] [CharZero O] [CommGroup Z] [Fintype Z] [AddCommGroup P] [Module O P] [Module.IsTorsionFree O P]
    [HasEnoughRootsOfUnity O (Monoid.exponent Z)] (ν : Z → P) (h : ∀ χ : Z →* Oˣ, ∑ q, (χ q : O) • ν q = 0) (r : Z) : ν r = 0 := by
  have := Fintype.ofFinite (Z →* Oˣ)
  have orth (q : Z) : ∑ χ : Z →* Oˣ, (χ q : O) = if q = 1 then (Fintype.card (Z →* Oˣ) : O) else 0 := by
    split_ifs with h
    · simp [h]
    obtain ⟨χ, n⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ O h
    exact sum_hom_units_eq_zero ((Units.coeHom O).comp (.eval q)) fun e => n (Units.ext (DFunLike.congr_fun e χ))
  have z : ∑ χ : Z →* Oˣ, ∑ q, (χ (r⁻¹ * q) : O) • ν q = 0 := Fintype.sum_eq_zero _ fun χ => by
    simp only [map_mul, Units.val_mul, mul_smul, ← Finset.smul_sum, h, smul_zero]
  rw [Finset.sum_comm] at z
  simp only [← Finset.sum_smul, orth, inv_mul_eq_one] at z
  simpa using z

section
variable {Z B : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [CompactSpace Z] [T2Space Z] [CommRing B] {I : Ideal B} [IsAdicComplete I B]
  {κ κ' : Set Z → B} (d : Kron.IsDist .univ κ) (d' : Kron.IsDist .univ κ') {ρ : Z →* B} (c : IsCont I ρ)
include d c

theorem adic_fibres {Q : Type} [Fintype Q] {π : Z → Q} (l : IsLocallyConstant π) (g : Q → B) :
    (adic I κ fun z => g (π z) * ρ z) = ∑ q, g q * adic I κ fun z => Set.indicator {q} 1 (π z) * ρ z := by
  have k (q : Q) : IsCont I fun z => Set.indicator {q} 1 (π z) * ρ z := c.mul_left fun _ => (l.comp (Set.indicator {q} 1)).comp _
  simp only [← adic_const_mul d (k _)]
  rw [← adic_sum d fun q _ => (k q).const_mul _]
  simp [Set.indicator_apply]

include d'

theorem ext_of_cosets (h : ∀ (H : OpenSubgroup Z) (q : Z ⧸ H.toSubgroup), (adic I κ fun z : Z => Set.indicator {q} 1 ↑z * ρ z) =
    adic I κ' fun z : Z => Set.indicator {q} 1 ↑z * ρ z) {U : Set Z} (o : IsClopen U) : κ U = κ' U := by
  have sm {g : Z → B} (l : IsLocallyConstant g) : (adic I κ fun z => g z * ρ z) = adic I κ' fun z => g z * ρ z := by
    obtain ⟨H, e⟩ := LocalMeasure.exists_period l
    have := Fintype.ofFinite (Z ⧸ H.toSubgroup)
    obtain ⟨g, rfl⟩ : ∃ g' : Z ⧸ H.toSubgroup → B, g = fun z : Z => g' z := ⟨fun q => g q.out, funext fun z => by
      obtain ⟨u, k⟩ := QuotientGroup.mk_out_eq_mul H.toSubgroup z
      simp only [k, mul_comm z, e _ u.2]⟩
    rw [adic_fibres d c (LocalMeasure.smooth_mk H), adic_fibres d' c (LocalMeasure.smooth_mk H)]
    simp only [h]
  have t : Kron.IsTest .univ U := ⟨o.1.isCompact, o.2, U.subset_univ⟩
  have i : IsCont I fun z => if z ∈ U then (1 : B) else 0 :=
    .of_isSchwartz (LocalMeasure.isSch_of_isLocallyConstant (by convert (LocallyConstant.charFn B o).isLocallyConstant; simp [LocallyConstant.coe_charFn, Set.indicator_apply]))
  refine LocalMeasure.eq_of_sub I fun e => ?_
  obtain ⟨g, l, k, -⟩ := (i.mul_left (g := fun z => ρ z⁻¹) fun e => (c.2 e).comp_continuous continuous_inv).approx e
  have cg : IsCont I fun z => g z * ρ z := c.mul_left (IsCont.of_isSchwartz l).2
  have near {κ : Set Z → B} (d : Kron.IsDist .univ κ) : κ U - (adic I κ fun z => g z * ρ z) ∈ I ^ e := by
    rw [← mul_one (κ U), ← adic_ite (I := I) d t, ← adic_sub d i cg]
    refine adic_mem_pow d (i.sub cg) fun z => ?_
    have := Ideal.mul_mem_right (ρ z) _ (k z)
    rwa [sub_mul, mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul] at this
  have := sub_mem (near d) (near d')
  rwa [sm l.1, sub_sub_sub_cancel_right] at this
end

open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers) in
theorem exists_ring (p : ℕ) [Fact p.Prime] (n : ℕ) [NeZero n] : ∃ (O : Type) (_ : CommRing O) (_ : IsLocalRing O) (_ : IsNoetherianRing O)
    (_ : IsAdicComplete (maximalIdeal O) O) (_ : PComplete p O) (_ : Algebra (Z2 p) O) (_ : Algebra (Witt p) O) (ι : O →+* ℂ_[p]), Agree p O ∧ IsPoint ι ∧
    Injective ι ∧ (∀ z : Witt p, ι (algebraMap _ O z) = z) ∧ HasEnoughRootsOfUnity O n := by
  obtain ⟨ζ, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) n
  obtain ⟨L, _, m⟩ : ∃ L : PField p, FiniteDimensional ℚ_[p] L ∧ ζ ∈ L :=
    ⟨_, IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ζ), IntermediateField.mem_adjoin_simple_self _ ζ⟩
  have le : Witt p ≤ CompletedUnramifiedIntegers p L := fun z h => ⟨Subring.topologicalClosure_mono (Subring.closure_mono (s := {x : ℂ_[p] | ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1}) fun z ⟨m, d, e⟩ =>
    .inr ⟨m.totient, Nat.totient_pos.2 (Nat.pos_of_ne_zero fun h => d (h ▸ dvd_zero p)),
      (pow_eq_pow_of_modEq (.pow_totient ((Fact.out : p.Prime).coprime_iff_not_dvd.2 d)) e).trans (pow_one z)⟩) h, WittRing.norm_le ⟨z, h⟩⟩
  have lt (a : CompletedUnramifiedIntegers p L) (m : ¬ IsUnit a) : ‖a.1‖ < 1 := lt_of_le_of_ne a.2.2 fun e =>
    m (.of_mul_eq_one ⟨a.1⁻¹, ArtinSoluble.C.Rec.inv_mem_Wf a.2.1, show ‖_‖ ≤ 1 by simp [e]⟩ (Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.1 (e ▸ one_ne_zero)))))
  replace r := r.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  let _ := (Subring.inclusion le).toAlgebra
  let _ := ((Subring.inclusion le).comp (algebraMap (Z2 p) (Witt p))).toAlgebra
  have co : IsAdicComplete (maximalIdeal (CompletedUnramifiedIntegers p L)) (CompletedUnramifiedIntegers p L) := by
    obtain ⟨π, h⟩ := IsDiscreteValuationRing.exists_irreducible (CompletedUnramifiedIntegers p L)
    rw [h.maximalIdeal_eq]; exact ArtinSoluble.C.Rec.LF.isAdicComplete (lt π h.1)
  refine ⟨CompletedUnramifiedIntegers p L, inferInstance, inferInstance, inferInstance, co, ⟨inferInstance⟩, ‹_›, ‹_›, (CompletedUnramifiedIntegers p L).subtype,
    ⟨fun x y e => Subtype.ext ((WittRing.coe_alg x).trans e)⟩, ?_, Subtype.val_injective, fun _ => rfl,
    ⟨⟨_, Subring.le_topologicalClosure _ (Subring.subset_closure (.inl ⟨(IsScalarTower.toAlgHom ℚ_[p] _ ℂ_[p]).comp L.val, ⟨ζ, m⟩, rfl⟩)),
      (r.isOfFinOrder (NeZero.ne n)).norm_eq_one.le⟩, IsPrimitiveRoot.coe_submonoidClass_iff.1 r⟩, inferInstance⟩
  exact isPoint_of_norm (fun a => a.2.2) lt

end ArtinAllFields.EF.Op.KappaSymmetry
