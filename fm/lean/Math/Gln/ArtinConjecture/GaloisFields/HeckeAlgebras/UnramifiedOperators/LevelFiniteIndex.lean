import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BlockIdempotents.MaximalCompactElement
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalIdempotentNonzero
variable {B : Base} {D : Datum B} (w : RamanujanSelberg.Pl D.K)

def IntegralGLAtPlace : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) where
  carrier := IntegralGeneralLinear₃ D w
  mul_mem' := fun ha hb => ArtinGaloisProofs.BernsteinMaximalCompactElement.go_mul ha hb
  one_mem' := ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints
  inv_mem' := fun ha => ArtinGaloisProofs.BernsteinMaximalCompactElement.go_inv ha

def LocalLevelSubgroup₆ : Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) where
  carrier := Ucg (D := D) w
  mul_mem' := fun ha hb => ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_mul_mem₂ ha hb
  one_mem' := ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup
  inv_mem' := fun ha => ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_inv_mem₂ ha

theorem quot_fin : Finite (IntegralGLAtPlace w ⧸ (LocalLevelSubgroup₆ w).subgroupOf (IntegralGLAtPlace w)) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.hnn
  let e : WithZero (Multiplicative ℤ) := Valued.v (baseToCompletion (D := D) w (x : D.F))
  have he : e ≠ 0 := by
    refine (Valuation.ne_zero_iff _).2 ?_
    unfold baseToCompletion
    exact (map_ne_zero_iff _ (RingHom.injective _)).2 ((map_ne_zero_iff _ (RingHom.injective _)).2
      (fun h => hx0 (RingOfIntegers.coe_injective (by simpa using h))))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, e = WithZero.exp m := ⟨WithZero.log e, (WithZero.exp_log he).symm⟩
  obtain ⟨t, ht⟩ := (ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact (K := D.K) w).elim_finite_subcover
    (fun a : w.adicCompletion D.K => {y | Valued.v (y - a) ≤ WithZero.exp m})
    (fun a => ((ArtinGaloisProofs.LevelSubgroupCompactOpen.clopen_le w m).isOpen).preimage (continuous_id.sub continuous_const))
    (fun y _ => Set.mem_iUnion.2 ⟨y, by simp⟩)
  let cl : w.adicCompletion D.K → Option t := fun y =>
    if h : ∃ a : t, Valued.v (y - a.1) ≤ WithZero.exp m then some h.choose else none
  have hcl : ∀ y y', Valued.v y ≤ 1 → Valued.v y' ≤ 1 → cl y = cl y' → Valued.v (y - y') ≤ WithZero.exp m := by
    intro y y' hy hy' hyy
    have H : ∀ z, Valued.v z ≤ 1 → ∃ a : t, Valued.v (z - a.1) ≤ WithZero.exp m := fun z hz => by
      obtain ⟨a, ha, ha'⟩ := Set.mem_iUnion₂.1 (ht hz)
      exact ⟨⟨a, ha⟩, ha'⟩
    simp only [cl, dif_pos (H y hy), dif_pos (H y' hy'), Option.some.injEq] at hyy
    have h1 := (H y hy).choose_spec
    have h2 := (H y' hy').choose_spec
    rw [hyy] at h1
    rw [← sub_sub_sub_cancel_right y y' ((H y' hy').choose.1)]
    exact (Valuation.map_sub _ _ _).trans (max_le h1 h2)
  refine Finite.of_injective (fun q => fun i j => cl ((q.out : GL (Fin D.N) (w.adicCompletion D.K)).val i j))
    fun q q' hq => ?_
  rw [← q.out_eq, ← q'.out_eq]
  refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
  push_cast
  have a := q.out.2
  have b := q'.out.2
  have hab := (IntegralGLAtPlace w).mul_mem ((IntegralGLAtPlace w).inv_mem a) b
  refine ⟨hab.1, hab.2, fun i j => ⟨x, hx, ?_⟩⟩
  set A : GL (Fin D.N) (w.adicCompletion D.K) := q.out.1 with hA
  set A' : GL (Fin D.N) (w.adicCompletion D.K) := q'.out.1 with hA'
  have ev : (A⁻¹ * A').val i j - (if i = j then 1 else 0) =
      ∑ l, A⁻¹.val i l * (A'.val l j - A.val l j) := by
    have h1 : (A⁻¹.val * A.val) i j = if i = j then 1 else 0 := by
      rw [Units.inv_mul, Matrix.one_apply]
    rw [Units.val_mul, Matrix.mul_apply, ← h1, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => (mul_sub _ _ _).symm
  rw [ev]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_left zero_le' (a.2 i l)).trans ?_
  rw [show Valued.v (baseToCompletion (D := D) w (x : D.F)) = WithZero.exp m from hm]
  exact hcl _ _ (b.1 l j) (a.1 l j) (congrFun (congrFun hq l) j).symm

theorem reps : ∃ Rs : Finset (GL (Fin D.N) (w.adicCompletion D.K)), (∀ x ∈ Rs, x ∈ IntegralGeneralLinear₃ D w) ∧
    ∀ y ∈ IntegralGeneralLinear₃ D w, ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ Ucg (D := D) w := by
  have := quot_fin w
  have := Fintype.ofFinite (IntegralGLAtPlace w ⧸ (LocalLevelSubgroup₆ w).subgroupOf (IntegralGLAtPlace w))
  refine ⟨Finset.univ.image fun q : IntegralGLAtPlace w ⧸ (LocalLevelSubgroup₆ w).subgroupOf (IntegralGLAtPlace w) => (q.out : GL (Fin D.N) (w.adicCompletion D.K)),
    fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    exact q.out.2
  · let y' : IntegralGLAtPlace w := ⟨y, hy⟩
    let q : IntegralGLAtPlace w ⧸ (LocalLevelSubgroup₆ w).subgroupOf (IntegralGLAtPlace w) := QuotientGroup.mk y'
    refine ⟨q.out.1, ⟨Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · have h : (q.out)⁻¹ * y' ∈ (LocalLevelSubgroup₆ w).subgroupOf (IntegralGLAtPlace w) := QuotientGroup.eq.1 q.out_eq
      exact h
    · rintro x ⟨hx, hxy⟩
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hx
      have hr : r = q := by
        rw [← r.out_eq]
        exact QuotientGroup.eq.2 (show (r.out)⁻¹ * y' ∈ (LocalLevelSubgroup₆ w).subgroupOf (IntegralGLAtPlace w) from hxy)
      rw [hr]

end ArtinGaloisProofs.SphericalIdempotentNonzero
