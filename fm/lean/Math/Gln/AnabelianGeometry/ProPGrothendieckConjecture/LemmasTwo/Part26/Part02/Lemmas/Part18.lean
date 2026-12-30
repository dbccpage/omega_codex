import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology Multiplicative Subgroup IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
private theorem lq_comap {P : Type} [Group P] [TopologicalSpace P] {O : Subgroup P} {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} (f : U →* O) (c : Continuous f) {N : Subgroup O} (h : IsOpenNormalOfPrimePowerIndex p N) : IsOpenNormalOfPrimePowerIndex p (N.comap f) := by
  obtain ⟨a, b, e, k⟩ := h
  refine ⟨a.preimage c, b.comap f, ((Nat.dvd_prime_pow hp.out).1 (k ▸ ?_ : _ ∣ p ^ e)).imp fun _ o => o.2⟩
  rw [index_comap]
  exact relIndex_dvd_index_of_normal _ _
theorem map_mem_kn_of_continuous {P : Type} [Group P] [TopologicalSpace P] {C : Subgroup P} (f : P →* P) (cf : Continuous f) (hf : ∀ d ∈ C, f d ∈ C) : ∀ d ∈ ProPQuotientKernel p C, f d ∈ ProPQuotientKernel p C := by
  rintro _ ⟨d, m, rfl⟩
  exact ⟨(f.comp C.subtype).codRestrict C (fun x => hf x x.2) d, mem_sInf.2 fun N n => mem_sInf.1 m _
    (lq_comap ((f.comp C.subtype).codRestrict C fun x => hf x x.2) ((cf.comp continuous_subtype_val).subtype_mk _) n), rfl⟩
theorem kn_normal₂ {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (C : Subgroup P) [C.Normal] : (ProPQuotientKernel p C).Normal :=
  ⟨fun d m g => map_mem_kn_of_continuous (MulAut.conj g).toMonoidHom (show Continuous fun x => g * x * g⁻¹ by fun_prop) (fun x o => Normal.conj_mem inferInstance x o g) d m⟩
section
variable {X : Fr p} {N : Subfield X.T.KK} {K : Subgroup X.P} {B : Set (Qb p)}
theorem ringAut_maps_fx_top (md : X.IsModelOverPadicField N) {σ : RingAut X.T.KK} (h : ∀ a ∈ N, σ a = a) : ∀ z ∈ fx (Qb p) X.T.af ⊤, σ z ∈ fx (Qb p) X.T.af ⊤ := by
  obtain ⟨S, hS⟩ := md.2.1
  have hg : ∀ c : Qb p, σ (algebraMap _ _ c) ∈ Set.range (algebraMap (Qb p) X.T.KK) := fun c => by
    letI := ((algebraMap (Qb p) X.T.KK).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
    haveI : IsScalarTower ℚ_[p] (Qb p) X.T.KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let σ' : X.T.KK ≃ₐ[ℚ_[p]] X.T.KK := AlgEquiv.ofRingEquiv (f := σ) fun c => h _ (hS ▸ Subfield.subset_closure (Or.inr ⟨c, rfl⟩))
    have i : IsIntegral ℚ_[p] (σ' (algebraMap (Qb p) X.T.KK c)) := ((Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c).algebraMap).map σ'
    exact i.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)
  rw [← md.2.2.1]
  intro z hz
  induction hz using adjoin_induction with
  | mem x hx => rw [h x hx]; exact subset_adjoin _ _ hx
  | algebraMap x => obtain ⟨y, e⟩ := hg x; rw [← e]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | inv x _ a => rw [map_inv₀]; exact inv_mem a
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
theorem one_mem_zc : (1 : RingAut X.T.KK) ∈ InertialCentralizingMaps X N K B := ⟨fun _ _ => rfl, fun _ _ => rfl, fun d => ⟨1, K.one_mem, by rw [mul_one, one_mul, mul_one]⟩⟩
theorem mul_mem_zc {σ σ' : RingAut X.T.KK} (h : σ ∈ InertialCentralizingMaps X N K B) (h' : σ' ∈ InertialCentralizingMaps X N K B) : σ * σ' ∈ InertialCentralizingMaps X N K B := by
  refine ⟨fun a m => ?_, fun a m => ?_, fun d => ?_⟩
  · rw [RingAut.mul_apply, h'.1 a m, h.1 a m]
  · rw [RingAut.mul_apply, h'.2.1 a m, h.2.1 a m]
  · obtain ⟨k, hk, e⟩ := h'.2.2 d
    obtain ⟨k', hk', e'⟩ := h.2.2 (d * k)
    exact ⟨k * k', K.mul_mem hk hk', by rw [mul_assoc, e, ← mul_assoc, e', mul_assoc, mul_assoc]⟩
theorem inv_mem_zc (md : X.IsModelOverPadicField N) {σ : RingAut X.T.KK} (h : σ ∈ InertialCentralizingMaps X N K B) : σ⁻¹ ∈ InertialCentralizingMaps X N K B := by
  refine ⟨fun a m => σ.symm_apply_eq.2 (h.1 a m).symm, fun a m => σ.symm_apply_eq.2 (h.2.1 a m).symm, fun d' => ?_⟩
  obtain ⟨d, -, e⟩ := exists_mem_closed_subgroup_eq_of_fixes X.T.lin.2 ⊤ (by rw [Subgroup.coe_top]; exact isClosed_univ) (σ⁻¹ * X.T.af d' * σ) fun z hz => by
    have := (tower_mem_fixedField_top_iff X.T _).1 (ringAut_maps_fx_top md h.1 z ((tower_mem_fixedField_top_iff X.T z).2 fun d => hz d trivial)) d'
    rw [RingAut.mul_apply, RingAut.mul_apply, this]
    exact σ.symm_apply_apply z
  obtain ⟨k, hk, r⟩ := h.2.2 d
  have e1 : X.T.af d' * σ = X.T.af (d * k) * σ := by rw [← r, e]; group
  have e2 : d' = d * k := X.T.inj (mul_right_cancel e1)
  exact ⟨k⁻¹, K.inv_mem hk, by rw [e2, mul_inv_cancel_right, e, e2]; group⟩
def zcSubgroup (md : X.IsModelOverPadicField N) (K : Subgroup X.P) (B : Set (Qb p)) : Subgroup (RingAut X.T.KK) where
  carrier := InertialCentralizingMaps X N K B
  mul_mem' := mul_mem_zc
  one_mem' := one_mem_zc
  inv_mem' := inv_mem_zc md
end
theorem lf_kp (st : ST) {X : Fr p} (U O : OpenSubgroup X.P) (le : ProPQuotientKernel p U.toSubgroup ≤ O) (ψ : O.toSubgroup →* ℂ_[p]) (lc : IsLocallyConstant ψ) {k : ℕ} (pw : ψ ^ p ^ k = 1)
    (x : O.toSubgroup) (hx : x.1 ∈ ProPQuotientKernel p U.toSubgroup) : ψ x = 1 := by
  obtain ⟨⟨Y, T, r, ι, r1, r2, r3, -⟩⟩ := (st p X U).1
  have cU (V : OpenSubgroup X.P) : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have := cU U
  have oO : IsOpen (O.toSubgroup.subgroupOf U.toSubgroup : Set U.toSubgroup) := O.isOpen.preimage continuous_subtype_val
  have : (O.toSubgroup.subgroupOf U.toSubgroup).FiniteIndex := have := quotient_finite_of_isOpen _ oO; finiteIndex_of_finite_quotient
  set A := (O.toSubgroup.subgroupOf U.toSubgroup).normalCore with hA
  have clA : IsClosed (A : Set U.toSubgroup) := normalCore_isClosed _ (isClosed_of_isOpen _ oO)
  have oA : IsOpen (A : Set U.toSubgroup) := isOpen_of_isClosed_of_finiteIndex _ clA
  have kA : r.ker ≤ A := normal_le_normalCore.2 fun y hy => le (r3 ▸ mem_map_of_mem _ hy)
  have ix : (A.map r).index = A.index := by rw [← index_comap_of_surjective _ r2, comap_map_eq_self kA]
  have : (A.map r).FiniteIndex := ⟨ix ▸ FiniteIndex.index_ne_zero⟩
  obtain ⟨e, he⟩ := Y.pro ⟨A.map r, isOpen_of_isClosed_of_finiteIndex _ (by rw [Subgroup.coe_map]; exact (clA.isCompact.image r1).isClosed)⟩
  have lqA : IsOpenNormalOfPrimePowerIndex p A := ⟨oA, inferInstance, e, ix ▸ he⟩
  let N₀ : OpenSubgroup X.P := ⟨A.map U.toSubgroup.subtype, by
    show IsOpen ((A.map U.toSubgroup.subtype : Subgroup X.P) : Set X.P)
    rw [Subgroup.coe_map]; exact U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ oA⟩
  have s0 : N₀.toSubgroup.subgroupOf U.toSubgroup = A := comap_map_eq_self_of_injective U.toSubgroup.subtype_injective A
  have k1 := (st p X U).2.1 N₀ (map_subtype_le A) (s0.symm ▸ lqA)
  have nO : N₀.toSubgroup ≤ O.toSubgroup := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_subgroupOf.1 (normalCore_le (O.toSubgroup.subgroupOf U.toSubgroup) ha)
  let N₁ : OpenSubgroup X.P := ⟨ψ.ker.map O.toSubgroup.subtype ⊓ N₀.toSubgroup, by
    show IsOpen ((ψ.ker.map O.toSubgroup.subtype ⊓ N₀.toSubgroup : Subgroup X.P) : Set X.P)
    rw [Subgroup.coe_inf, Subgroup.coe_map]
    exact (O.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (lc.isOpen_fiber 1)).inter N₀.isOpen⟩
  have m1 (y : X.P) : y ∈ N₁ ↔ ∃ h : y ∈ N₀.toSubgroup, ψ ⟨y, nO h⟩ = 1 :=
    ⟨fun ⟨⟨z, hz, e⟩, h⟩ => ⟨h, by rw [← show z = ⟨y, nO h⟩ from Subtype.ext e]; exact hz⟩, fun ⟨h, e⟩ => ⟨⟨_, e, rfl⟩, h⟩⟩
  have := cU N₀
  have o1 : IsOpen (N₁.toSubgroup.subgroupOf N₀.toSubgroup : Set N₀.toSubgroup) := N₁.isOpen.preimage continuous_subtype_val
  have n1 : (N₁.toSubgroup.subgroupOf N₀.toSubgroup).Normal := ⟨fun y hy g => by
    obtain ⟨_, e⟩ := (m1 y.1).1 (mem_subgroupOf.1 hy)
    refine mem_subgroupOf.2 ((m1 (g * y * g⁻¹).1).2 ⟨(g * y * g⁻¹).2, ?_⟩)
    change ψ (⟨g.1, nO g.2⟩ * ⟨y.1, nO y.2⟩ * ⟨g.1, nO g.2⟩⁻¹) = 1
    rw [map_mul, map_mul, e, mul_one, ← map_mul, mul_inv_cancel, map_one]⟩
  have := quotient_finite_of_isOpen _ o1
  have pg : IsPGroup p (N₀.toSubgroup ⧸ N₁.toSubgroup.subgroupOf N₀.toSubgroup) := fun q => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨k, (QuotientGroup.eq_one_iff (g ^ p ^ k)).2 (mem_subgroupOf.2 ((m1 (g ^ p ^ k).1).2 ⟨(g ^ p ^ k).2, ?_⟩))⟩
    change ψ (⟨g.1, nO g.2⟩ ^ p ^ k) = 1
    rw [map_pow, ← MonoidHom.pow_apply, pw, MonoidHom.one_apply]
  have k2 := (st p X N₀).2.1 N₁ (fun _ hy => hy.2) ⟨o1, n1, pg.exists_card_eq⟩
  have h1 : x.1 ∈ N₁ := map_subtype_le _ (k2.symm ▸ k1.symm ▸ hx)
  exact ((m1 _).1 h1).2
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
