import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime]
theorem exists_character_zmod_trivial_on_proper_closed (hK : SurfaceGroupBasicProperties) {P : Type} [Group P] [TopologicalSpace P] [Pf P] (hP : IsProPGroup₃ p P) (H : Subgroup P) (hc : IsClosed (H : Set P)) (hH : H ≠ ⊤) :
    ∃ l : P →* Multiplicative (ZMod p), IsLocallyConstant l ∧ (∀ x ∈ H, l x = 1) ∧ l ≠ 1 := by
  by_contra h
  push Not at h
  have := ((hK.2.2.2.1 p P hP H).1 h).closure_eq
  rw [hc.closure_eq, Subgroup.coe_eq_univ] at this
  exact hH this
theorem exists_proPSurfaceGroup_transport {g : ℕ} {Q O : Type} [Group Q] [TopologicalSpace Q] [Group O] [TopologicalSpace O] (S : ProPSurfaceGroup p g 0 Q)
    (ι : O →* Q) (hι : Topology.IsEmbedding ι) (hs : Function.Surjective ι) :
    ∃ T : ProPSurfaceGroup p g 0 O, (∀ i, ι (T.a i) = S.a i) ∧ ∀ i, ι (T.b i) = S.b i := by
  let e : O ≃* Q := MulEquiv.ofBijective ι ⟨hι.injective, hs⟩
  have h1 : ∀ x, ι (e.symm x) = x := e.apply_symm_apply
  have h2 : ∀ x, e.symm (ι x) = x := e.symm_apply_apply
  have hc : Continuous e.symm := hι.continuous_iff.2 (by
    have : ι ∘ e.symm = id := funext h1
    rw [this]; exact continuous_id)
  refine ⟨⟨fun i => e.symm (S.a i), fun i => e.symm (S.b i), Fin.elim0, fun U => ?_, ?_, fun D _ _ hD u v w hr => ?_⟩, fun i => h1 _, fun i => h1 _⟩
  · obtain ⟨k, hk⟩ := S.pro (U.comap e.symm.toMonoidHom hc)
    exact ⟨k, by rw [← hk]; exact (Subgroup.index_comap_of_surjective _ e.symm.surjective).symm⟩
  · have := congrArg e.symm S.one
    simpa [rel, map_list_prod, List.map_ofFn, Function.comp_def] using this
  · obtain ⟨t, ⟨k1, k2, k3, k4⟩, k5⟩ := S.univ D hD u v w hr
    refine ⟨t.comp ι, ⟨k1.comp_continuous hι.continuous, fun i => by simp [h1, k2], fun i => by simp [h1, k3], fun i => i.elim0⟩, ?_⟩
    rintro s ⟨m1, m2, m3, -⟩
    rw [← k5 (s.comp e.symm.toMonoidHom) ⟨m1.comp_continuous hc, m2, m3, fun i => i.elim0⟩]
    ext x
    simp [h2]
theorem exists_proPSurfaceGroup_cupForm_eq_pow_mul (hK : SurfaceGroupBasicProperties) (hS : PrimitiveClassStandardisation) (hR : IndexPSubgroupGenerators) (O : Type) [Group O] [TopologicalSpace O] (e : ℕ) :
    ∀ (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (S : ProPSurfaceGroup p (g + 2) 0 Q) (ι : O →* Q), Topology.IsEmbedding ι →
    IsClosed (ι.range : Set Q) → ι.range.index = p ^ e →
    ∃ (h : ℕ) (T : ProPSurfaceGroup p (h + 2) 0 O), ∀ l m : Q →ₜ* Multiplicative ℤ_[p], T.om (fun x => l (ι x)) (fun x => m (ι x)) = (p : ℤ_[p]) ^ e * S.om l m := by
  have hp : p.Prime := Fact.out
  induction e with
  | zero =>
    intro g Q _ _ _ S ι h1 _ h3
    rw [pow_zero, Subgroup.index_eq_one, MonoidHom.range_eq_top] at h3
    obtain ⟨T, ha, hb⟩ := exists_proPSurfaceGroup_transport S ι h1 h3
    exact ⟨g, T, fun l m => by simp [ProPSurfaceGroup.om, ha, hb]⟩
  | succ e ih =>
    intro g Q _ _ _ S ι h1 h2 h3
    obtain ⟨c, c1, c2, c3⟩ := exists_character_zmod_trivial_on_proper_closed hK S.pro ι.range h2 (fun h => by
      rw [h, Subgroup.index_top] at h3
      exact (Nat.one_lt_pow e.succ_ne_zero hp.one_lt).ne h3)
    let U : OpenSubgroup Q := ⟨c.ker, c1 {1}⟩
    have hU : U.toSubgroup.index = p := by
      have : c.ker.index ∣ p := by
        rw [Subgroup.index_ker]
        simpa using Subgroup.card_subgroup_dvd_card c.range
      refine ((Nat.dvd_prime hp).1 this).resolve_left fun h => c3 ?_
      rwa [Subgroup.index_eq_one, MonoidHom.ker_eq_top_iff] at h
    obtain ⟨S', s1, s2, s3⟩ := (hS p g Q S).2 U hU
    have hT := hR p g Q S' U hU s1 s2
    obtain ⟨k, hk⟩ : ∃ k, p * (g + 1) + 1 = k + 2 := ⟨p * (g + 1) - 1, by
      have : 0 < p * (g + 1) := Nat.mul_pos hp.pos g.succ_pos
      omega⟩
    rw [hk] at hT
    obtain ⟨T, hT⟩ := hT
    haveI : Pf U := ((hK.2.2.2.1 p Q S.pro U.toSubgroup).2 U.isClosed).1
    have hm : ∀ x, ι x ∈ U := fun x => c2 _ ⟨x, rfl⟩
    have hr : (ι.codRestrict U hm).range = ι.range.subgroupOf U.toSubgroup := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
    obtain ⟨h, T', hT'⟩ := ih k U T (ι.codRestrict U hm) (h1.codRestrict _ hm) (by
      rw [hr]; exact h2.preimage continuous_subtype_val) (by
      have := Subgroup.relIndex_mul_index (H := ι.range) (K := U.toSubgroup) c2
      rw [hU, h3, pow_succ] at this
      rw [hr]
      exact Nat.eq_of_mul_eq_mul_right hp.pos this)
    refine ⟨h, T', fun l m => ?_⟩
    let j : U →ₜ* Q := ⟨U.toSubgroup.subtype, continuous_subtype_val⟩
    refine (hT' (l.comp j) (m.comp j)).trans ?_
    rw [pow_succ, mul_assoc, ← s3, ← hT]
    rfl
end

theorem openSubgroupCupFormIndex_of_basicProperties : SurfaceGroupBasicProperties → PrimitiveClassStandardisation → IndexPSubgroupGenerators → OpenSubgroupCupFormIndex := by
  intro hK hS hR p _ g Q _ _ _ S U
  obtain ⟨e, he⟩ := S.pro U
  obtain ⟨h, T, hT⟩ := exists_proPSurfaceGroup_cupForm_eq_pow_mul hK hS hR U e g Q S U.toSubgroup.subtype Topology.IsEmbedding.subtypeVal (by
    rw [Subgroup.range_subtype]; exact U.isClosed) (by rw [Subgroup.range_subtype]; exact he)
  exact ⟨h, T, fun l m => by rw [he, Nat.cast_pow]; exact hT l m⟩
end ProPGrothendieck.CuspidalExtension
