import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.CuspNormalizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Cocycles.WordBeforeGenerator

noncomputable section
namespace ProPGrothendieck.IR.J2
open Multiplicative Module
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
section
variable {C W W' U G : Type} [Field C] [AddCommGroup W] [Module C W] [AddCommGroup W'] [Module C W'] [AddCommGroup U] [Module C U] [Group G]
theorem exists_two_kernel_vectors_independent_mod_range [Module.Finite C W] [Module.Finite C W'] {d : ℕ} (h : finrank C W + finrank C W' + 2 ≤ d) (f : (Fin d → C) →ₗ[C] W) (i : (Fin d → C) →ₗ[C] U) (j : Function.Injective i) (β : W' →ₗ[C] U) :
    ∃ v : Fin 2 → Fin d → C, (∀ k, f (v k) = 0) ∧ ∀ a : Fin 2 → C, i (∑ k, a k • v k) ∈ β.range → a = 0 := by
  obtain ⟨T, c⟩ := (β.range.comap i).exists_isCompl
  have a1 := Submodule.finrank_add_eq_of_isCompl c
  have a2 : finrank C (β.range.comap i) ≤ finrank C W' := (Submodule.equivMapOfInjective i j _).finrank_eq.trans_le ((Submodule.finrank_mono (Submodule.map_comap_le _ _)).trans β.finrank_range_le)
  have a3 := (f ∘ₗ T.subtype).finrank_range_add_finrank_ker
  have a4 := (f ∘ₗ T.subtype).range.finrank_le
  rw [Module.finrank_fin_fun] at a1
  obtain ⟨v, l⟩ := exists_linearIndependent_of_le_finrank (R := C) (M := (f ∘ₗ T.subtype).ker) (n := 2) (by omega)
  refine ⟨fun k => (v k).1.1, fun k => (v k).2, fun a m => funext (Fintype.linearIndependent_iff.1 l a (Subtype.ext (Subtype.ext ?_)))⟩
  have := (Submodule.disjoint_def.1 c.disjoint) _ m (sum_mem fun k _ => T.smul_mem _ (v k).1.2)
  simpa using this
theorem cocycle_eq_coboundary_of_vanishes_finiteIndex [CharZero C] {H K : Subgroup G} [H.FiniteIndex] (ρ : G → End C W) (c : G → W) (h : ∀ x ∈ K, ∀ y ∈ K, c (x * y) = c x + ρ x (c y)) (z : ∀ y ∈ H, c y = 0) : ∃ w, ∀ y ∈ K, c y = ρ y w - w := by
  have := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  let e : K ⧸ H.subgroupOf K → W := fun q => c q.out
  have a : ∀ x : K, e x = c x := fun x => by
    obtain ⟨y, o⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf K) x
    simp only [e, o, Subgroup.coe_mul]
    rw [h _ x.2 _ y.1.2, z y.1.1 y.2, map_zero, add_zero]
  have n : (Fintype.card (K ⧸ H.subgroupOf K) : C) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨-((Fintype.card (K ⧸ H.subgroupOf K) : C)⁻¹ • ∑ q, e q), fun y m => smul_right_injective W n ?_⟩
  have b : ∑ q, (c y + ρ y (e q)) = ∑ q, e q := Fintype.sum_equiv (MulAction.toPerm (⟨y, m⟩ : K)) _ _ fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [a]
    exact ((a (⟨y, m⟩ * x)).trans (h _ m _ x.2)).symm
  rw [Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul C] at b
  simp only [map_neg, map_smul, smul_sub, smul_neg, smul_inv_smul₀ n]
  rw [eq_sub_of_add_eq b]
  abel
end
variable {p : ℕ} [Fact p.Prime] {g n : ℕ}
theorem exists_openSubgroup_index_ge (X : HyperbolicMarkedExtension p g n) (N : ℕ) : ∃ V : OpenSubgroup X.F, ∀ O ≤ V, N ≤ O.toSubgroup.index := by
  have hy := X.hy
  have P : IsPGroup p (Multiplicative (ZMod (p ^ N))) := .of_card ((Nat.card_congr toAdd).trans (Nat.card_zmod _))
  obtain ⟨t, c, x, e⟩ : ∃ t : X.F →* Multiplicative (ZMod (p ^ N)), IsLocallyConstant t ∧ ∃ x, t x = ofAdd 1 := by
    rcases g with _ | g
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
      obtain ⟨t, ⟨a, -, -, b⟩, -⟩ := X.M.S.univ _ P 1 1 (Fin.cons (ofAdd 1) (Fin.cons (ofAdd 1)⁻¹ 1)) (by simp [CuspidalExtension.rel, List.ofFn_succ])
      exact ⟨t, a, _, b 0⟩
    · obtain ⟨t, ⟨a, b, -⟩, -⟩ := X.M.S.univ _ P (fun _ => ofAdd 1) 1 1 (by simp [CuspidalExtension.rel, Pi.one_def])
      exact ⟨t, a, _, b 0⟩
  refine ⟨⟨t.ker, c.isOpen_fiber 1⟩, fun O l => ?_⟩
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have a := Subgroup.index_dvd_of_le (H := O.toSubgroup) (K := t.ker) l
  have b := t.range.orderOf_dvd_natCard ⟨x, e⟩
  rw [← Subgroup.index_ker, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at b
  exact (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (b.trans a))
variable (k3 : K3) (cy : CocyclesFromValues₂) (o : p ≠ 2) {X : HyperbolicMarkedExtension p g n} {O : OpenSubgroup X.F} {W W' : Type} [AddCommGroup W] [Module ℂ_[p] W] [AddCommGroup W'] [Module ℂ_[p] W'] {ρ : X.F → End ℂ_[p] W} {ρ' : X.F → End ℂ_[p] W'} (r : IsAdmissibleRepresentation₂ O ρ) (r' : IsAdmissibleRepresentation₂ O ρ')
include k3 cy o r r'
theorem exists_two_cocycles_independent_mod_boundaries : ∃ V, ∀ O' ≤ O ⊓ V, ∀ (ψ : W →ₗ[ℂ_[p]] W') w, ψ w ≠ 0 → ∃ c : Fin 2 → _, (∀ i, IsAdmissibleCocycle O' ρ (c i)) ∧ ∀ a : Fin 2 → ℂ_[p], Bd O' ρ' (ψ ∘ ∑ i, a i • c i) → a = 0 := by
  have := module_finite_of_finite_end r.1.1
  have := module_finite_of_finite_end r'.1.1
  obtain ⟨V, h⟩ := exists_openSubgroup_index_ge X (finrank ℂ_[p] W + finrank ℂ_[p] W')
  refine ⟨V, fun O' l ψ w w0 => ?_⟩
  have l1 := l.trans inf_le_left
  obtain ⟨x, d, k⟩ := cy p g n X O' o
  obtain ⟨δ, k⟩ : ∃ δ : _ → End ℂ_[p] W, ∀ w : _ → W, ∑ i, δ i (w i) = 0 ↔ ∃ c, IsAdmissibleCocycle O' ρ c ∧ ∀ i, c (x i) = w i :=
    ⟨_, (k W ρ _ ⟨((k3 p g n X O o _ _ W ρ ρ).2 r.1).1 O' l1, r.2.1, fun a m b u => r.2.2 a (l1 m) b (l1 u)⟩ rfl).1⟩
  obtain ⟨v, v0, v1⟩ := exists_two_kernel_vectors_independent_mod_range (W := W) (W' := W') (Nat.add_le_add_right ((h O' (l.trans inf_le_right)).trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt X.hy))) 2)
    (∑ i, (LinearMap.proj i : _ →ₗ[ℂ_[p]] ℂ_[p]).smulRight (δ i w)) (LinearMap.pi fun i => (LinearMap.proj i : _ →ₗ[ℂ_[p]] ℂ_[p]).smulRight (ψ w))
    (fun a b e => funext fun i => smul_left_injective _ w0 (congrFun e i)) (LinearMap.pi fun i => ρ' (x i) - 1)
  choose c c1 c2 using fun j => (k fun i => v j i • w).1 (by simpa using v0 j)
  refine ⟨c, c1, fun a ⟨u, e⟩ => v1 a ⟨u, funext fun i => ?_⟩⟩
  refine (e _ (x i).2).symm.trans ?_
  simp [c2, add_smul, mul_smul]
theorem exists_isAdmissibleCocycle_lift_of_surjective (ψ : W →ₗ[ℂ_[p]] W') (h : ∀ y ∈ O, ψ ∘ₗ ρ y = ρ' y ∘ₗ ψ) (s : Function.Surjective ψ) (nt : HasNoTrivialFactor O ρ) (c') (a : IsAdmissibleCocycle O ρ' c') : ∃ c, IsAdmissibleCocycle O ρ c ∧ ∀ y ∈ O, ψ (c y) = c' y := by
  have := module_finite_of_finite_end r.1.1
  have := module_finite_of_finite_end r'.1.1
  replace h : ∀ y ∈ O, ∀ w, ψ (ρ y w) = ρ' y (ψ w) := fun y m => LinearMap.congr_fun (h y m)
  obtain ⟨x, d, k⟩ := cy p g n X O o
  obtain ⟨π, hπ⟩ := ψ.ker.subtype.exists_leftInverse_of_injective ψ.ker.ker_subtype
  replace hπ : ∀ w : ψ.ker, π w = w := LinearMap.congr_fun hπ
  let L : End ℂ_[p] W →ₗ[ℂ_[p]] End ℂ_[p] ψ.ker := LinearMap.llcomp _ _ _ _ π ∘ₗ LinearMap.lcomp _ _ ψ.ker.subtype
  have Lv : ∀ y ∈ O, ∀ w, (L (ρ y) w).1 = ρ y w := fun y m w => congrArg Subtype.val (hπ ⟨ρ y w, by rw [LinearMap.mem_ker, h y m, w.2, map_zero]⟩)
  have L1 : L 1 = 1 := LinearMap.ext hπ
  obtain ⟨-, k0, -⟩ := k ψ.ker (fun y => L (ρ y)) _ ⟨isAdmissibleFunction_linearMap_apply r.1 L, (congrArg L r.2.1).trans L1, fun y m z u => LinearMap.ext fun w => Subtype.ext (by
    rw [End.mul_apply, Lv _ (mul_mem m u), Lv y m, Lv z u, r.2.2 y m z u, End.mul_apply])⟩ rfl
  obtain ⟨k1, -⟩ := k W ρ _ r rfl
  obtain ⟨k2, -, k4⟩ := k W' ρ' _ r' rfl
  have e1 : ∀ i w, ψ (((d i).sum fun y r => r • ρ y) w) = ((d i).sum fun y r => r • ρ' y) (ψ w) := fun i w => by
    simp only [Finsupp.sum, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_zsmul, fun y : O => h y y.2]
  have e2 : ∀ i w, (((d i).sum fun y r => r • L (ρ y)) w).1 = ((d i).sum fun y r => r • ρ y) w := fun i w => by
    simp only [Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum, LinearMap.smul_apply, Submodule.coe_smul_of_tower, fun y : O => Lv y y.2]
  have sj : (∑ i, ((d i).sum fun y r => r • L (ρ y)) ∘ₗ LinearMap.proj i).range = ⊤ := by
    by_contra ne
    obtain ⟨l, l0, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
    have := k0 l fun i => LinearMap.ext fun w => le ⟨Pi.single i w, by
      rw [LinearMap.sum_apply, Finset.sum_eq_single i (fun j _ e => by simp [e]) (by simp)]; simp⟩
    have b : Submodule.span ℂ_[p] ((ρ · - 1) '' O) ≤ (LinearMap.llcomp _ _ _ _ l ∘ₗ L).ker := Submodule.span_le.2 (by
      rintro _ ⟨y, m, rfl⟩
      show l ∘ₗ L (ρ y - 1) = 0
      rw [map_sub, LinearMap.comp_sub, this y m, L1]
      exact sub_self _)
    have : l ∘ₗ L 1 = 0 := b (nt O le_rfl)
    rw [L1] at this
    exact l0 this
  choose u hu using fun i => s (c' (x i))
  obtain ⟨t, ht⟩ := sj.ge (Submodule.mem_top (x := ⟨∑ i, ((d i).sum fun y r => r • ρ y) (u i), by
    rw [LinearMap.mem_ker, map_sum]
    simp only [e1, hu]
    exact (k2 _).2 ⟨c', a, fun _ => rfl⟩⟩))
  replace ht := congrArg Subtype.val ht
  simp only [LinearMap.sum_apply, Submodule.coe_sum, LinearMap.comp_apply, e2, LinearMap.proj_apply] at ht
  obtain ⟨c, b, e⟩ := (k1 fun i => u i - t i).1 (by simp only [map_sub, Finset.sum_sub_distrib, ht, sub_self])
  refine ⟨c, b, fun y m => sub_eq_zero.1 (k4 (fun y => ψ (c y) - c' y) ⟨isAdmissibleFunction_linearMap_apply (((k3 p g n X O o _ _ W c c').2 b.1).2.2.2.2 a.1).1 (ψ ∘ₗ .fst _ _ _ - .snd _ _ _), fun y m z u => ?_⟩ (fun i => ?_) y m)⟩
  · beta_reduce
    rw [b.2 y m z u, a.2 y m z u, map_add, h y m, map_sub]
    abel
  · rw [e, map_sub, hu, (t i).2, sub_zero, sub_self]
omit o r r' in
theorem cocycleFaithfulRestrictionLifting_of : CocycleFaithfulRestrictionLifting := by
  intro p _ g n X O o ζ W _ _ _ W' _ _ ρ ρ' r r'
  refine ⟨fun ψ h => LinearMap.ext fun w => by_contra fun w0 => ?_, fun O' l c a ⟨w, b⟩ => ?_, ?_, exists_isAdmissibleCocycle_lift_of_surjective k3 cy o r r'⟩
  · obtain ⟨V, k⟩ := exists_two_cocycles_independent_mod_boundaries k3 cy o r r'
    obtain ⟨O', l, b⟩ := h V
    obtain ⟨c, c1, c2⟩ := k O' l ψ w w0
    simpa using congrFun (c2 ![1, 0] (by simpa using b _ (c1 0))) 0
  · have := O'.toSubgroup.quotient_finite_of_isOpen O'.isOpen
    have := O'.toSubgroup.finiteIndex_of_finite_quotient
    obtain ⟨u, e⟩ := cocycle_eq_coboundary_of_vanishes_finiteIndex (H := O'.toSubgroup) (K := O.toSubgroup) ρ (fun y => c y - (ρ y w - w)) (fun x m y u => by
      rw [a.2 x m y u, r.2.2 x m y u, End.mul_apply, map_sub, map_sub]; abel) fun y m => sub_eq_zero.2 (b y m)
    exact ⟨u + w, fun y m => by rw [eq_add_of_sub_eq (e y m), map_add]; abel⟩
  · obtain ⟨V, k⟩ := exists_two_cocycles_independent_mod_boundaries k3 cy o r r
    exact ⟨V, fun O' l _ => (exists_ne (0 : W)).elim fun w w0 => k O' l .id w w0⟩
end ProPGrothendieck.IR.J2
