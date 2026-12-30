import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part20

namespace ProPGrothendieck.CurveTowers.V
open Multiplicative Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.T.B
theorem gr_holds : RamifiedLayersLemma := by
  rintro p hp Y a b t sf rt ⟨_, K, τ₀, Nn, a', cl⟩ H rfl n1 kt tH
  have : Pf Y.Q := {}
  let τ : Y.Q →* Multiplicative ℤ_[p] := τ₀.comp ((MonoidHom.id _).codRestrict _ fun _ => trivial)
  have cτ : Continuous τ := kt.2.1.comp (continuous_id.subtype_mk _)
  have lk : ∀ k x, x ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ τ₀ k ↔ (p : ℤ_[p]) ^ k ∣ (τ x).toAdd := fun k x => (mem_Lk_iff τ₀ k x).trans ⟨fun o => o.2, fun o => ⟨trivial, o⟩⟩
  have l0 : ∀ k x, τ x = 1 → x ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ τ₀ k := fun k x o => (lk k x).2 (o ▸ dvd_zero _)
  have tr : ∀ x, τ (t x) = 1 := fun x => kt.2.2 _ ⟨x, rfl⟩
  replace n1 : τ ≠ 1 := fun o => n1 (MonoidHom.ext fun x => DFunLike.congr_fun o x.1)
  have fi : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → V.FiniteIndex := fun V o => have := V.quotient_finite_of_isOpen o; Subgroup.finiteIndex_of_finite_quotient
  have := fi _ H.isOpen
  have oC := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.toSubgroup.normalCore_isClosed H.isClosed)
  let Z := fun (U : Set Y.Q) γ => ∃ k E a, A.P.OrdinarySubgroupMapCondition (H.toSubgroup ⊓ CurveTowers.T.B.CharacterLevelSubgroup₂ τ₀ k) E ∧ t a = 1 ∧ τ a = 1 ∧ a ∈ H.toSubgroup.normalCore ∧ ∀ y ∈ U, E (γ * (y * a) * γ⁻¹) ≠ E (y * a)
  obtain ⟨U, u1, u2⟩ := (eventually_smallSets' (p := fun U : Set Y.Q => ∀ γ ∈ τ ⁻¹' {1} ∩ (H : Set Y.Q)ᶜ, Z U γ)
    fun _ _ s o γ m => let ⟨k, E, a, h⟩ := o γ m; ⟨k, E, a, h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun y n => h.2.2.2.2 y (s n)⟩).1 (((isClosed_singleton.preimage cτ).inter H.isOpen.isClosed_compl).isCompact.induction_on
      (p := fun C => ∀ᶠ U in (𝓝 (1 : Y.Q)).smallSets, ∀ γ ∈ C, Z U γ) (by simp) (fun _ _ s o => o.mono fun _ o γ m => o γ (s m)) (fun _ _ s o => (s.and o).mono fun _ o γ m => m.elim (o.1 γ) (o.2 γ)) fun γ m => by
      obtain ⟨k, E, a, e, h1, h2, h3, h4⟩ := C.g9_holds p ⟨Y.Q, Y.g, a, b, Y.odd, Y.pro, sf⟩ t τ H γ rt cτ n1 (by rintro _ ⟨x, rfl⟩; exact tr x) m.1 m.2
      replace e : A.P.OrdinarySubgroupMapCondition (H.toSubgroup ⊓ CurveTowers.T.B.CharacterLevelSubgroup₂ τ₀ k) E := by
        rw [show CurveTowers.T.B.CharacterLevelSubgroup₂ τ₀ k = (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap τ from Subgroup.ext fun x => (lk k x).trans Ideal.mem_span_singleton.symm]; exact e
      have c := fun x o q => e.1.continuousAt ((H.isOpen.inter (isOpen_Lk kt.2.1 k)).mem_nhds (x := x) ⟨o, l0 k x q⟩)
      obtain ⟨V, v, W, w, o⟩ := mem_nhds_prod_iff.1 ((((c _ (h3 γ) (by simp [h2])).tendsto.comp (Continuous.tendsto' (f := fun z : Y.Q × Y.Q => z.1 * (z.2 * a) * z.1⁻¹) (by fun_prop) (γ, 1) _ (by simp))).sub
        ((c a (H.toSubgroup.normalCore_le h3) h2).tendsto.comp (Continuous.tendsto' (f := fun z : Y.Q × Y.Q => z.2 * a) (by fun_prop) (γ, 1) _ (by simp)))).eventually_ne (sub_ne_zero.2 h4))
      exact ⟨V, nhdsWithin_le_nhds v, (eventually_smallSets_subset.2 w).mono fun U s γ' m => ⟨k, E, a, e, h1, h2, h3, fun y n => sub_ne_zero.1 (o (Set.mk_mem_prod m (s n)))⟩⟩)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_interior.inter oC) ⟨mem_interior_iff_mem_nhds.2 u1, one_mem H.toSubgroup.normalCore⟩
  have := N.isNormal'
  let P := N.toSubgroup ⊓ N.toSubgroup.comap t
  have oP : IsOpen (P : Set Y.Q) := N.isOpen.inter (N.isOpen.preimage rt.1)
  have tP : ∀ x ∈ P, t x ∈ P := fun x o => ⟨o.2, show t (t x) ∈ N.toSubgroup from (rt.2.1 x).symm ▸ o.2⟩
  obtain ⟨u, m, mx⟩ := (P.isClosed_of_isOpen oP).isCompact.exists_isMaxOn ⟨1, one_mem P⟩ (f := fun x => ‖(τ x).toAdd‖) (continuous_toAdd.comp cτ).norm.continuousOn
  have u0 : (τ u).toAdd ≠ 0 := fun o => n1 (MonoidHom.ext fun x => have := fi P oP; (pow_eq_one_iff_left this.1).1 ((map_pow τ _ _).symm.trans (norm_le_zero_iff.1 ((mx (P.pow_index_mem x)).trans_eq (norm_eq_zero.2 o)))))
  let R := P ⊓ (Ideal.span {p * (τ u).toAdd}).toAddSubgroup.toSubgroup.comap τ
  have oR : IsOpen (R : Set Y.Q) := oP.inter (by
    convert (to_op (mul_ne_zero (NeZero.ne (p : ℤ_[p])) u0)).isClosed.isOpen_compl.preimage (continuous_toAdd.comp cτ) using 1
    exact Set.ext fun x => Ideal.mem_span_singleton.trans not_not.symm)
  refine ⟨⟨R ⊔ t.range, Subgroup.isOpen_mono le_sup_left oR⟩, le_sup_right, fun I it cI on k => ?_⟩
  replace on : ∀ x, ∃ d ∈ I, ∃ r ∈ R, ∃ y, x * d⁻¹ = r * t y ∧ (t x = 1 → t y ∈ P) := fun x => let ⟨d, i, o⟩ := on x trivial; let ⟨r, m, _, ⟨y, e⟩, o⟩ := (Subgroup.normal_mul R _).le o
    ⟨d, i, r, m, y, e ▸ o.symm, fun h => (mul_mem_cancel_left (tP r m.1)).1 (by rw [← rt.2.1 y, ← map_mul, e, show r * _ = _ from o, map_mul, map_inv, h, show t d = 1 from it i]; simp)⟩
  obtain ⟨d, d1, r, ⟨r1, r2⟩, y, e, h⟩ := on (u * (t u)⁻¹)
  have d2 : d ∈ P := by simpa only [← e, mul_inv_rev (u * _), inv_inv, inv_mul_cancel_right] using P.mul_mem (P.inv_mem (P.mul_mem r1 (h (by simp [rt.2.1])))) (P.mul_mem m (P.inv_mem (tP u m)))
  obtain ⟨X, rfl⟩ := ((padicPowersInProPGroups_holds p).2.2 _ Y.pro d).exists
  replace on : ∀ x, ∃ d ∈ I, τ d = τ x ∧ x * d⁻¹ ∈ H ∧ (t x = 1 → x * d⁻¹ ∈ P) := fun x => by
    obtain ⟨d, i, s, s1, z, f, h⟩ := on x
    obtain ⟨c, q⟩ := Ideal.mem_span_singleton.1 r2
    obtain ⟨c', q'⟩ := Ideal.mem_span_singleton.1 s1.2
    obtain ⟨w, k⟩ := (A.P.padicInt_isUnit_of_not_prime_dvd (x := 1 - (p : ℤ_[p]) * c) fun o => PadicInt.prime_p.not_dvd_one (by simpa using o.add (dvd_mul_right _ c))).exists_right_inv
    have x1 := padicHom_mem_of_isClosed_of_one_mem X P (P.isClosed_of_isOpen oP) d2 (w * p * c')
    have := DFunLike.congr_fun (continuous_hom_padicInt_ext_one (τ.comp X.toMonoidHom) (padicScalingHom (τ (X (ofAdd 1))).toAdd).toMonoidHom (cτ.comp X.continuous) (padicScalingHom _).continuous (congrArg ofAdd (mul_one (τ (X (ofAdd 1))).toAdd).symm)) (ofAdd (w * p * c'))
    refine ⟨X (ofAdd (w * p * c')) * d, mul_mem (padicHom_mem_of_isClosed_of_one_mem X I cI d1 _) i, toAdd.injective ?_, ?_⟩
    · have e := congrArg (fun x => (τ x).toAdd) e
      have f := congrArg (fun x => (τ x).toAdd) f
      simp only [map_mul τ, map_inv τ, tr, toAdd_mul, toAdd_inv, toAdd_one, show (τ r).toAdd = _ from q, show (τ s).toAdd = _ from q'] at e f ⊢
      rw [show (τ (X _)).toAdd = _ * (w * p * c') from congrArg toAdd this]
      linear_combination -f - w * p * c' * e + p * c' * (τ u).toAdd * k
    rw [mul_inv_rev, ← mul_assoc, f]
    exact ⟨mul_mem (mul_mem (H.toSubgroup.normalCore_le (hN s1.1.1).2) (tH ⟨z, rfl⟩)) (inv_mem (H.toSubgroup.normalCore_le (hN x1.1).2)), fun o => mul_mem (mul_mem s1.1 (h o)) (inv_mem x1)⟩
  refine ⟨fun n x _ => (on x).imp fun d o => ⟨o.1, ⟨o.2.2.1, l0 k _ (by simp [o.2.1])⟩, l0 n _ (by simp [o.2.1])⟩, ?_⟩
  rintro _ rfl _ ⟨-, γ, g, rfl⟩ n
  obtain ⟨j, E, a, e, h1, h2, h3, h4⟩ := u2 γ ⟨g, fun o => n ⟨o, l0 k _ g⟩⟩
  obtain ⟨d, i, q, -, o⟩ := on a
  replace o := hN (inv_mem (o h1)).1
  have s : H.toSubgroup ⊓ CurveTowers.T.B.CharacterLevelSubgroup₂ τ₀ k ⊓ CurveTowers.T.B.CharacterLevelSubgroup₂ τ₀ j ≤ _ := inf_le_inf_right _ inf_le_left
  exact ⟨j, E, d, ⟨i, ⟨d, trivial⟩, q.trans h2, rfl⟩, ⟨bot_le, ⟨e.1.mono s, fun x m y n => e.2 x (s m) y (s n)⟩, by simpa using e.2 1 (one_mem _) 1 (one_mem _)⟩,
    fun x => ⟨(show d ∈ H.toSubgroup.normalCore by simpa using mul_mem o.2 h3) x, l0 k _ (by simp [q, h2])⟩, by simpa using h4 _ (interior_subset o.1)⟩
end ProPGrothendieck.CurveTowers.V
