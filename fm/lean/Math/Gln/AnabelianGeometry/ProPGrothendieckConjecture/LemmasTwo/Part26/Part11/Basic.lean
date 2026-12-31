import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.MainResults
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.AdditiveMapsDescent

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open Module Function AbsoluteGrothendieck
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {π : E →* (Ω ≃ₐ[K] Ω)}
theorem k_act (x : IsGaloisExtensionByGroup j π) : ∃ κ : E →* MulAut P, (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ Continuous fun z : E × P => κ z.1 z.2 := by
  have : j.range.Normal := x.2.2.2.2 ▸ inferInstance
  obtain ⟨κ, k⟩ : ∃ κ : E →* MulAut P, ∀ e q, j (κ e q) = e * j q * e⁻¹ :=
    ⟨(MulAut.congr (MonoidHom.ofInjective x.2.1).symm).toMonoidHom.comp (MulAut.conjNormal (H := j.range)), fun e q => MonoidHom.apply_ofInjective_symm x.2.1 _⟩
  have c := x.1
  exact ⟨κ, k, (c.isClosedEmbedding x.2.1).isEmbedding.continuous_iff.2 (Continuous.congr (f := fun z : E × P => z.1 * j z.2 * z.1⁻¹) (by fun_prop) fun z => (k _ _).symm)⟩
theorem k_dat (x : IsGaloisExtensionByGroup j π) (O : OpenSubgroup P) : ∃ (N : Subgroup E) (Δ : Subgroup N) (_ : Δ.Normal) (H : Submodule ℂ_[p] (O → ℂ_[p])) (ϖ : N ⧸ Δ → Ω → Ω) (η : N ⧸ Δ →* End ℂ_[p] H),
    (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) ∧ (∀ e, e ∈ Δ ↔ ∃ x : O, j x = e.1) ∧ (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ ({{1}} : Set (Set P))} ∧ (∀ e : N, ϖ e = π e) ∧
    ∀ (e : N) (l : H) (x y : O), j y = e * j x * e.1⁻¹ → (η e l).1 y = l.1 x := by
  obtain ⟨κ, ks, kc⟩ := k_act x
  have inj := x.2.1
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have c0 : ∀ e, (∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) ↔ ∀ x ∈ O, κ e x ∈ O := fun e => ⟨fun h x m => by
    obtain ⟨y, k⟩ := h ⟨x, m⟩
    rw [← ks] at k
    exact inj k ▸ y.2, fun h x => ⟨⟨_, h x x.2⟩, ks e x⟩⟩
  let N : Subgroup E :=
    { carrier := {e | ∀ x ∈ O, κ e x ∈ O}
      mul_mem' := fun a b x m => by rw [map_mul]; exact a _ (b x m)
      one_mem' := fun x m => by simpa using m
      inv_mem' := fun a => by rw [Set.mem_ofPred, map_inv]; exact mulAut_inv_mem_of_finite_index O.toSubgroup O.toSubgroup.index_ne_zero_of_finite _ a }
  let Δ : Subgroup N := (O.toSubgroup.map j).subgroupOf N
  have hΔ : ∀ e, e ∈ Δ ↔ ∃ x : O, j x = e.1 := fun e => ⟨fun ⟨x, m, k⟩ => ⟨⟨x, m⟩, k⟩, fun ⟨x, k⟩ => ⟨x, x.2, k⟩⟩
  have nΔ : Δ.Normal := ⟨fun e m a => (hΔ _).2 (by
    obtain ⟨x, k⟩ := (hΔ _).1 m
    exact ⟨⟨_, a.2 x x.2⟩, by rw [ks, k]; rfl⟩)⟩
  let c : N → O → O := fun e x => ⟨κ e.1 x.1, e.2 x x.2⟩
  let H := additiveMapsSubmodule p {x : O | x.1 ∈ ⋃₀ ({{1}} : Set (Set P))}
  have hc : ∀ e, ∀ l ∈ H, LinearMap.funLeft ℂ_[p] ℂ_[p] (c e) l ∈ H := fun e l m =>
    ⟨m.1.comp (Continuous.subtype_mk (kc.comp (continuous_const.prodMk continuous_subtype_val)) _), fun x y => by
      show l (c e (x * y)) = l (c e x) + l (c e y)
      rw [← m.2.1]; exact congrArg l (Subtype.ext (map_mul _ _ _)), fun x k => m.2.2 _ ⟨_, rfl, (congrArg (κ e.1) (show x.1 = 1 by simpa using k)).trans (map_one _)⟩⟩
  have ci : ∀ (e : N) (y : O), j (c e⁻¹ y) = e.1⁻¹ * j y * e.1 := fun e y => by
    show j (κ (e.1)⁻¹ y.1) = _
    rw [ks, inv_inv]
  let η₀ : N →* End ℂ_[p] H :=
    { toFun := fun e => (LinearMap.funLeft _ _ (c e⁻¹)).restrict (hc e⁻¹)
      map_one' := LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (by simp [c])))
      map_mul' := fun a b => LinearMap.ext fun l => Subtype.ext (funext fun x => congrArg l.1 (Subtype.ext (by simp [c, map_mul]))) }
  refine ⟨N, Δ, nΔ, H, fun q => QuotientGroup.lift Δ (π.comp N.subtype) (fun e m => ?_) q, QuotientGroup.lift Δ η₀ fun e m => ?_, fun e => (c0 e).symm, hΔ, rfl, fun e => rfl, fun e l x y k => ?_⟩
  · obtain ⟨y, k⟩ := (hΔ e).1 m
    exact x.2.2.2.2.ge ⟨y, k⟩
  · obtain ⟨x, k⟩ := (hΔ e).1 m
    refine LinearMap.ext fun l => Subtype.ext (funext fun y => ?_)
    show l.1 (c e⁻¹ y) = l.1 y
    rw [show c e⁻¹ y = x⁻¹ * y * x⁻¹⁻¹ from Subtype.ext (inj ((ci e y).trans (by simp [← k])))]
    exact conj_invariant_of_hasTopPowerWeightCofinally l.2 _ _
  · show l.1 (c e⁻¹ y) = l.1 x
    exact congrArg l.1 (Subtype.ext (inj ((ci e y).trans (by simp [k, mul_assoc]))))
variable {g n : ℕ} {a b : Fin g → P} {x : Fin n → P} (h : ProfiniteSurfaceGroupLocal.PreAll a b x)
include h
omit [Pf P] in
theorem k_ext {G : Type} [Group G] [Finite G] {s t : P →* G} (hs : IsLocallyConstant s) (ht : IsLocallyConstant t) (ea : s ∘ a = t ∘ a) (eb : s ∘ b = t ∘ b) (ex : s ∘ x = t ∘ x) : s = t :=
  (h.2 _ (t ∘ a) (t ∘ b) (t ∘ x) ((CurveSurfaceGroup.as_rel_map t a b x).symm.trans (by rw [h.1, map_one]))).unique ⟨hs, congrFun ea, congrFun eb, congrFun ex⟩ ⟨ht, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem k_gen (V : Subgroup P) (o : IsClosed (V : Set P)) (ha : ∀ i, a i ∈ V) (hb : ∀ i, b i ∈ V) (hx : ∀ i, x i ∈ V) (y : P) : y ∈ V := by_contra fun m => by
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.isOpen_compl.preimage (continuous_const_mul y)) (by simpa using m)
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := QuotientGroup.discreteTopology N.isOpen
  let q := QuotientGroup.mk' N.toSubgroup
  obtain ⟨t, ⟨c, t1, t2, t3⟩, -⟩ := h.2 (V.map q) (fun i => ⟨_, _, ha i, rfl⟩) (fun i => ⟨_, _, hb i, rfl⟩) (fun i => ⟨_, _, hx i, rfl⟩)
    (Subtype.ext ((CurveSurfaceGroup.as_rel_map (V.map q).subtype _ _ _).trans ((CurveSurfaceGroup.as_rel_map q a b x).symm.trans (by rw [h.1, map_one]; rfl))))
  have e := k_ext h (s := (V.map q).subtype.comp t) (t := q) (c.comp Subtype.val) ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk)
    (funext fun i => congrArg Subtype.val (t1 i)) (funext fun i => congrArg Subtype.val (t2 i)) (funext fun i => congrArg Subtype.val (t3 i))
  obtain ⟨v, w, u⟩ := (t y).2
  exact n (QuotientGroup.eq.1 (u.trans (DFunLike.congr_fun e y)).symm) (by simpa using w)
theorem k_fin (l : ℕ) : {O : OpenSubgroup P | O.toSubgroup.index ≤ l}.Finite := by
  refine Set.Finite.of_finite_image (f := OpenSubgroup.toSubgroup) ?_ OpenSubgroup.toSubgroup_injective.injOn
  refine ((Set.finite_Iic l).biUnion fun k _ => (((Set.Finite.of_injOn (f := fun t : P →* Equiv.Perm (Fin k) => (t ∘ a, t ∘ b, t ∘ x)) (s := {t | IsLocallyConstant t}) (Set.mapsTo_univ _ _)
    (fun s hs t ht e => k_ext h hs ht (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)) Set.finite_univ).prod Set.finite_univ).image fun z : _ × Subgroup (Equiv.Perm (Fin k)) => z.2.comap z.1)).subset ?_
  rintro _ ⟨O, m, rfl⟩
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have := Subgroup.finiteIndex_of_finite_quotient (H := O.toSubgroup)
  let t := (Finite.equivFin (P ⧸ O.toSubgroup)).permCongrHom.toMonoidHom.comp (MulAction.toPermHom P (P ⧸ O.toSubgroup))
  have k : t.ker = O.toSubgroup.normalCore := by rw [Subgroup.normalCore_eq_ker, ← MonoidHom.comap_ker, (MonoidHom.ker_eq_bot_iff _).2 (MulEquiv.injective _)]; rfl
  have o : IsOpen (t.ker : Set P) := k ▸ Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ O.isClosed)
  refine Set.mem_biUnion (x := Nat.card (P ⧸ O.toSubgroup)) m ⟨(t, O.toSubgroup.map t), ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_, trivial⟩, Subgroup.comap_map_eq_self (k ▸ Subgroup.normalCore_le _)⟩
  exact Filter.Eventually.mono ((o.preimage (continuous_const_mul s⁻¹)).mem_nhds (by simp)) fun u w => (inv_mul_eq_one.1 (by simpa using w)).symm
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
