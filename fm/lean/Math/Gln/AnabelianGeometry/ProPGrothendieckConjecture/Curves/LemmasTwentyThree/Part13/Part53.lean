import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part31

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.A.P
open ProPGrothendieck.CurveTowers.T.K (EveryKillingClassIsNorm Kx)
variable {p : ℕ} [hp : Fact p.Prime]
theorem Kx_marks_part_of_basis {Y : Su p} {γ r N : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q) (σ : Fin (N + 2) ≃ Fin r ⊕ Fin γ ⊕ Fin γ) (a : ℕ) :
    Kx (U := (⊤ : Subgroup Y.Q)) (fun j => Subgroup.topEquiv.symm (Sum.elim (fun i => S.c i.succ (ofAdd 1)) (Sum.elim S.a S.b) (σ j))) (fun j => Sum.elim (fun _ => p ^ a) (fun _ => 0) (σ j)) = CuspidalMarkPowerSubgroup S a := by
  refine congrArg Subgroup.topologicalClosure ?_
  rw [Subgroup.map_normalClosure _ _ fun x => ⟨⟨x, trivial⟩, rfl⟩]
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) (Subgroup.normalClosure_le_normal (Set.range_subset_iff.2 fun i => Subgroup.subset_normalClosure ⟨_, ⟨σ.symm (.inl i), rfl⟩, ?_⟩))
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rcases o : σ j with i | i
    · exact Subgroup.subset_normalClosure ⟨i, by simp [o]⟩
    · simp [o]
  · simp
theorem Fk_Kn_top_of_FK (h : CurveTowers.T.K.KillingClassNormLemma) {Y : Su p} {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q) (g0 : γ ≠ 0) (a : ℕ) : EveryKillingClassIsNorm p (CuspidalMarkPowerSubgroup S a) ⊤ := by
  obtain ⟨N, hN⟩ : ∃ N, N + 2 = r + (γ + γ) := ⟨r + (γ + γ) - 2, by omega⟩
  let σ : Fin (N + 2) ≃ Fin r ⊕ Fin γ ⊕ Fin γ := Fintype.equivOfCardEq (by simp [hN])
  rw [← Kx_marks_part_of_basis S σ a]
  exact h p Y ⊤ N _ _ (Fe_comp_continuous_mulEquiv (Fe_cusps_succ_and_surface_generators S σ) Subgroup.topEquiv.symm (continuous_id.subtype_mk _) continuous_subtype_val)
theorem exists_coset_indexing_isConj_key {Y : Su p} {γ r} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q) (g0 : γ ≠ 0) (U : OpenSubgroup Y.Q) : ∃ (h k : ℕ) (T : CuspidalExtension.ProPSurfaceGroup p h (k + 1) U.toSubgroup), (∀ i q, cu S i q ∈ U) → ∃ (β : Fin (r + 1) → Y.Q → Fin (k + 1)) (u : Fin (k + 1) → ℤ_[p]ˣ),
    (∀ i s j o, β i s = β j o ↔ i = j ∧ s * o⁻¹ ∈ U) ∧ ∀ i s (d : U.toSubgroup), d = cu S i s → IsConj (T.c (β i s) (ofAdd (u (β i s) : ℤ_[p]))) d := by
  have : Pf Y.Q := {}
  obtain ⟨⟨k, i, q, e, cs⟩, H⟩ := wt_SH p γ _ Y.Q S U.toSubgroup (by omega) r.succ_pos U.isOpen
  obtain ⟨⟨h, T, -, c⟩, -⟩ := H k i q e cs
  choose u v c using c
  choose β b1 b2 using cs.2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (β 0 1).pos.ne'
  refine ⟨h, k, T, fun m => ?_⟩
  have e0 : ∀ b, e b = 0 := fun b => by_contra fun n => PadicInt.irreducible_p.not_isUnit ((isUnit_pow_iff n).1 (isUnit_of_dvd_one ((cs.1 b 1).1 (m _ _))))
  have k1 : ∀ j x b, β j x = b ↔ i b = j ∧ x * (q b)⁻¹ ∈ U := fun j x b => ⟨by
    rintro rfl
    obtain ⟨a, w, n, t, o⟩ := b1 j x
    generalize β j x = b at a o
    subst a o
    exact ⟨rfl, by rw [mul_assoc w, mul_assoc w]; exact mul_mem n ((cs.1 b t.toAdd).2 (by simp [e0]))⟩, fun o => (b2 j x b ⟨o.1, _, o.2, 1, by simp⟩).symm⟩
  refine ⟨β, u, fun j s j' o => ?_, fun j s d o => ?_⟩
  · obtain ⟨a, b⟩ := (k1 j' o _).1 rfl
    rw [k1, a, eq_comm, ← mul_mem_cancel_right (y := s * o⁻¹) b, mul_assoc, inv_mul_cancel_left]
  obtain ⟨a, b⟩ := (k1 j s _).1 rfl
  refine (isConj_iff.2 ⟨v (β j s), rfl⟩).trans (isConj_iff.2 ⟨⟨_, b⟩, Subtype.ext ?_⟩)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, c, e0, pow_zero, a, o, cu]
  simp only [Subgroup.coe_inv]
  group
omit hp in
theorem rc_of (fk : CurveTowers.T.K.KillingClassNormLemma) : ClassesWithTwoPoles₂ := by
  intro p _ Y γ r S U g0
  have : Pf Y.Q := {}
  refine ⟨Fk_Kn_top_of_FK fk S g0, fun m => ?_⟩
  obtain ⟨h, k, T, H⟩ := exists_coset_indexing_isConj_key S g0 U
  obtain ⟨β, u, b1, b2⟩ := H m
  have := ((finite_quotients_auxiliary_lemma_holds p Y.Q S.pro U.toSubgroup).2 U.isClosed).1
  have := (padicPowersInProPGroups_holds p).1
  refine ⟨fun l c => ?_, fun i q j o n _ => ?_⟩
  · obtain ⟨z, z1, z2⟩ := rc_up (fun b => (l (T.c b (ofAdd 1))).toAdd) (by rw [← toAdd_prod, ← map_rel_eq_prod_of_commGroup l T.a T.b, T.one, map_one, toAdd_one])
    obtain ⟨e, ⟨e1, e2, e3⟩, -⟩ := surfaceUniversalProperty_holds p _ _ _ T _ (padicPowersInProPGroups_holds p).2.1 (fun i => ofAdd (l (T.a i)).toAdd.val) (fun i => ofAdd (l (T.b i)).toAdd.val) (fun b => ofAdd (z b))
      ((map_rel_eq_prod_of_commGroup (.id _) _ _ _).trans ((ofAdd_sum _ _).symm.trans (congrArg ofAdd z1)))
    have ct : Continuous (PadicInt.toZMod (p := p)) := continuous_hom_of_isOpen_ker (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative (show IsOpen {x : ℤ_[p] | PadicInt.toZMod x = 0} by
      convert isOpen_lt (continuous_norm (E := ℤ_[p])) (continuous_const (y := 1)) using 1
      exact Set.ext fun x => (congrArg (x ∈ ·) PadicInt.ker_toZMod).to_iff.trans PadicInt.mem_nonunits)
    have E : ∀ d, PadicInt.toZMod (e d).toAdd = (l d).toAdd := fun d => congrArg toAdd (DFunLike.congr_fun (rc_ext T (f := (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp e.toMonoidHom) (f' := l)
      (ct.comp e.continuous) c (fun i => (congrArg (fun x => ofAdd (PadicInt.toZMod x.toAdd)) (e1 i)).trans (congrArg ofAdd ((map_natCast _ _).trans (ZMod.natCast_zmod_val _))))
      (fun i => (congrArg (fun x => ofAdd (PadicInt.toZMod x.toAdd)) (e2 i)).trans (congrArg ofAdd ((map_natCast _ _).trans (ZMod.natCast_zmod_val _))))
      fun i => (congrArg (fun x => ofAdd (PadicInt.toZMod x.toAdd)) (e3 _)).trans (congrArg ofAdd (z2 _).1)) d)
    refine ⟨e.toMonoidHom, e.continuous, fun d => ⟨E d, fun o i q n => ?_⟩⟩
    have a : e d = ofAdd (z (β i q) * u (β i q)) := (isConj_iff_eq.1 (e.toMonoidHom.map_isConj (b2 i q d n))).symm.trans (DFunLike.congr_fun (continuous_hom_padicInt_ext_one (e.toMonoidHom.comp (T.c _).toMonoidHom)
      (AddMonoidHom.mulLeft (z (β i q))).toMultiplicative (e.continuous.comp (T.c _).continuous) (continuous_const_mul (z (β i q))) ((e3 _).trans (congrArg ofAdd (mul_one _).symm))) _)
    have b := E d
    rw [a, o, toAdd_ofAdd, map_mul, toAdd_one, ((u _).isUnit.map _).mul_left_eq_zero, (z2 _).1] at b
    exact a.trans (by rw [(z2 _).2 b, zero_mul, ofAdd_zero])
  obtain ⟨e, h⟩ := exists_hom_cusp_eq_ite T (β i q) (β j o)
  refine ⟨(AddMonoidHom.mulLeft ((u (β i q))⁻¹ : ℤ_[p]ˣ).1).toMultiplicative.comp e.toMonoidHom, (continuous_const_mul ((u (β i q))⁻¹ : ℤ_[p]ˣ).1).comp e.continuous, fun k s d a => ?_⟩
  rw [← b1] at n
  rw [← b1, ← b1, MonoidHom.comp_apply, ← isConj_iff_eq.1 (e.toMonoidHom.map_isConj (b2 k s d a))]
  refine ⟨fun b => ?_, fun b c => ?_⟩
  · rw [b, show e.toMonoidHom _ = _ from h _ _ n]
    simp
  · rw [show e.toMonoidHom _ = _ from h _ _ c, if_neg b, map_one]
theorem classesWithTwoPoles_holds : ClassesWithTwoPoles₂ := rc_of CurveTowers.T.K.killingClassNormLemma_holds
end ProPGrothendieck.CurveTowers.W
