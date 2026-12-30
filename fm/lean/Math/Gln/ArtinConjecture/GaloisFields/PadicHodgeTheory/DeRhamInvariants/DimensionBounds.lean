import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamInvariants.WeightAdditivity
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open ArtinSoluble.P PadicHodge PadicHodge.W Filter Topology
open scoped TensorProduct
namespace ArtinGaloisProofs.WeightLogAdditivity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev cp (δ : Γ p) : BdRScalarExtension p →+* BdR p := nz (fZ p) δ
abbrev act (g : Γ p) : BdRScalarExtension p →ₐ[Qp p] BdRScalarExtension p := algClosureTensorMap (σD g)

theorem component_act (g δ : Γ p) (x : BdRScalarExtension p) : cp δ (act g x) = σD g (cp (g⁻¹ * δ) x) := nz_tmap_eq_nz_inv_mul _ (fZ_σ g) δ x
theorem component_smul₂ (δ : Γ p) (a : Qp p) (x : BdRScalarExtension p) : cp δ (a • x) = fZ p (δ a) * cp δ x := by
  rw [Algebra.smul_def, map_mul, cp, nz_alg]
theorem ext_of_component_eq {x y : BdRScalarExtension p} (h : ∀ δ, cp δ x = cp δ y) : x = y := (nz_spec (fZ p)).1 x y h

theorem fZ_ne {a : Qp p} (h : a ≠ 0) : fZ p a ≠ 0 := fun e => h (PeriodModulesAndTowers.PeriodRingRegularity.fZ_inj (e.trans (map_zero _).symm))

def Wsc (H : Subgroup (Γ p)) (μ : Γ p → (Qp p)ˣ) : Submodule (Qp p) (BdRScalarExtension p) where
  carrier := {x | ∀ g ∈ H, (μ g : Qp p) • act g x = x}
  zero_mem' g _ := by simp
  add_mem' hx hy g hg := by rw [map_add, smul_add, hx g hg, hy g hg]
  smul_mem' a x hx g hg := by rw [map_smul, smul_comm, hx g hg]

theorem mem_Wsc {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ} {x : BdRScalarExtension p} :
    x ∈ Wsc H μ ↔ ∀ g ∈ H, (μ g : Qp p) • act g x = x := Iff.rfl

theorem component_eq_of_mem_Wsc {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ} {x : BdRScalarExtension p} (hx : x ∈ Wsc H μ) {g : Γ p} (hg : g ∈ H)
    (δ : Γ p) : cp δ x = fZ p (δ (μ g : Qp p)) * σD g (cp (g⁻¹ * δ) x) := by
  conv_lhs => rw [← hx g hg]
  rw [component_smul₂, component_act]

abbrev RightCosetQuotient (H : Subgroup (Γ p)) : Type := Quotient (QuotientGroup.rightRel H)

theorem finite_RQ_of_isOpen {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) : Finite (RightCosetQuotient H) :=
  have : Finite (Γ p ⧸ H) := H.quotient_finite_of_isOpen ho
  Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm

theorem card_RQ_eq_index (H : Subgroup (Γ p)) : Nat.card (RightCosetQuotient H) = H.index :=
  Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H)

theorem exists_eq_mul_out_RQ (H : Subgroup (Γ p)) (δ : Γ p) : ∃ g ∈ H, ∃ q : RightCosetQuotient H, δ = g * q.out := by
  refine ⟨δ * (⟦δ⟧ : RightCosetQuotient H).out⁻¹, ?_, ⟦δ⟧, by group⟩
  exact QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel H) δ)

theorem σD_inj (g : Γ p) : Function.Injective (σD g) := fun x y h => by
  have := congrArg (σD g⁻¹) h
  rwa [← sD_mul, ← sD_mul, inv_mul_cancel, PeriodModulesAndTowers.PeriodRingRegularity.sD_one, PeriodModulesAndTowers.PeriodRingRegularity.sD_one] at this

theorem component_mul_eq_zero_iff_of_mem_Wsc {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ} {x : BdRScalarExtension p} (hx : x ∈ Wsc H μ) {δ : Γ p}
    {g : Γ p} (hg : g ∈ H) : cp (g * δ) x = 0 ↔ cp δ x = 0 := by
  rw [component_eq_of_mem_Wsc hx hg, inv_mul_cancel_left, mul_eq_zero, or_iff_right (fZ_ne (by simp))]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  exact σD_inj g (h.trans (map_zero _).symm)

theorem Wsc_zero {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ} {x : BdRScalarExtension p} (hx : x ∈ Wsc H μ)
    (h : ∀ q : RightCosetQuotient H, cp q.out x = 0) : x = 0 := ext_of_component_eq fun δ => by
  obtain ⟨g, hg, q, rfl⟩ := exists_eq_mul_out_RQ H δ
  rw [map_zero, component_mul_eq_zero_iff_of_mem_Wsc hx hg]
  exact h q

theorem Wsc_ratio {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ} (ho : IsOpen (H : Set (Γ p))) {x y : BdRScalarExtension p}
    (hx : x ∈ Wsc H μ) (hy : y ∈ Wsc H μ) (r : Γ p) (h : cp r y ≠ 0) : ∃ a, cp r x = fZ p a * cp r y := by
  obtain ⟨U, uo, hU⟩ := (nz_spec (fZ p)).2.1 x
  obtain ⟨U', uo', hU'⟩ := (nz_spec (fZ p)).2.1 y
  have V0 : IsOpen ((H ⊓ (U ⊓ U').comap (MulAut.conj r⁻¹).toMonoidHom : Subgroup (Γ p)) : Set (Γ p)) :=
    ho.inter ((uo.inter uo').preimage ((continuous_const.mul continuous_id).mul continuous_const))
  have inv : ∀ g ∈ (H ⊓ (U ⊓ U').comap (MulAut.conj r⁻¹).toMonoidHom : Subgroup (Γ p)),
      σD g (cp r x) * cp r y = cp r x * σD g (cp r y) := fun g hg => by
    have hu : r⁻¹ * g * r⁻¹⁻¹ ∈ U ⊓ U' := hg.2
    have e : g⁻¹ * r = r * (r⁻¹ * g * r⁻¹⁻¹)⁻¹ := by group
    have ex : cp (g⁻¹ * r) x = cp r x := by rw [e]; exact hU _ (inv_mem hu.1) r
    have ey : cp (g⁻¹ * r) y = cp r y := by rw [e]; exact hU' _ (inv_mem hu.2) r
    have a := component_eq_of_mem_Wsc hx hg.1 r
    have b := component_eq_of_mem_Wsc hy hg.1 r
    rw [ex] at a
    rw [ey] at b
    conv_lhs => rw [b]
    conv_rhs => rw [a]
    ring
  obtain ⟨e, he, he'⟩ := PeriodModulesAndTowers.PeriodRingRegularity.D_frac h inv
  obtain ⟨a, rfl⟩ := PadicHodge.W.D_inv V0 e he
  exact ⟨a, he'⟩

theorem Wsc_coord {H : Subgroup (Γ p)} (μ : Γ p → (Qp p)ˣ) (ho : IsOpen (H : Set (Γ p))) :
    ∃ a : Wsc H μ →ₗ[Qp p] (RightCosetQuotient H → Qp p), Function.Injective a ∧ ∀ x q, a x q = 0 ↔ cp q.out x.1 = 0 := by
  classical
  have base : ∀ q : RightCosetQuotient H, ∃ c : BdR p, c ≠ 0 ∧ ∀ x : Wsc H μ, ∃ a, cp q.out x.1 = fZ p (q.out a) * c := fun q => by
    by_cases h : ∃ y : Wsc H μ, cp q.out y.1 ≠ 0
    · obtain ⟨y, hy⟩ := h
      refine ⟨_, hy, fun x => ?_⟩
      obtain ⟨a, ha⟩ := Wsc_ratio ho x.2 y.2 q.out hy
      exact ⟨q.out⁻¹ a, by rw [ha]; congr 2; exact (q.out.apply_symm_apply a).symm⟩
    · push Not at h
      exact ⟨1, one_ne_zero, fun x => ⟨0, by rw [h x, map_zero, map_zero, zero_mul]⟩⟩
  choose c hc a ha using base
  have un : ∀ q u v, fZ p (q.out u) * c q = fZ p (q.out v) * c q → u = v := fun q u v e =>
    q.out.injective (PeriodModulesAndTowers.PeriodRingRegularity.fZ_inj (mul_right_cancel₀ (hc q) e))
  refine ⟨{ toFun := fun x q => a q x
            map_add' := fun x y => funext fun q => un q _ _ ?_
            map_smul' := fun r x => funext fun q => un q _ _ ?_ }, ?_, fun x q => ?_⟩
  · rw [← ha, Pi.add_apply, map_add, map_add, add_mul, ← ha, ← ha, Submodule.coe_add, map_add]
  · rw [← ha, Submodule.coe_smul, component_smul₂, ha q x]
    simp [mul_assoc]
  · refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (Wsc_zero x.2 fun q => ?_)
    rw [ha q x, show a q x = 0 from congrFun hx q, map_zero, map_zero, zero_mul]
  · change a q x = 0 ↔ _
    refine ⟨fun h => by rw [ha q x, h, map_zero, map_zero, zero_mul], fun h => un q _ _ ?_⟩
    rw [← ha, h, map_zero, map_zero, zero_mul]

theorem Wsc_fin {H : Subgroup (Γ p)} (μ : Γ p → (Qp p)ˣ) (ho : IsOpen (H : Set (Γ p))) :
    FiniteDimensional (Qp p) (Wsc H μ) ∧ Module.finrank (Qp p) (Wsc H μ) ≤ H.index := by
  obtain ⟨a, ha, -⟩ := Wsc_coord μ ho
  have := finite_RQ_of_isOpen ho
  have := Fintype.ofFinite (RightCosetQuotient H)
  refine ⟨FiniteDimensional.of_injective a ha, ?_⟩
  rw [← card_RQ_eq_index, Nat.card_eq_fintype_card, ← Module.finrank_pi (Qp p) (ι := RightCosetQuotient H)]
  exact LinearMap.finrank_le_finrank_of_injective ha

theorem Wsc_unit {H : Subgroup (Γ p)} {μ : Γ p → (Qp p)ˣ} (ho : IsOpen (H : Set (Γ p)))
    (h : Module.finrank (Qp p) (Wsc H μ) = H.index) : ∃ x ∈ Wsc H μ, ∀ δ, cp δ x ≠ 0 := by
  obtain ⟨a, ha, hz⟩ := Wsc_coord μ ho
  have := finite_RQ_of_isOpen ho
  have := Fintype.ofFinite (RightCosetQuotient H)
  have := (Wsc_fin μ ho).1
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := a)
    (by rw [h, Module.finrank_pi, ← Nat.card_eq_fintype_card, card_RQ_eq_index])).1 ha (fun _ => 1)
  refine ⟨x.1, x.2, fun δ e => ?_⟩
  obtain ⟨g, hg, q, rfl⟩ := exists_eq_mul_out_RQ H δ
  have := (hz x q).2 ((component_mul_eq_zero_iff_of_mem_Wsc x.2 hg).1 e)
  rw [hx] at this
  exact one_ne_zero this

section
variable {n : ℕ}
def MatrixInvariantVectors (H : Subgroup (Γ p)) (M : Γ p → Matrix (Fin n) (Fin n) (Qp p)) : Submodule (Qp p) (Fin n → BdRScalarExtension p) where
  carrier := {x | ∀ g ∈ H, ∀ i, ∑ j, M g i j • act g (x j) = x i}
  zero_mem' g _ i := by simp
  add_mem' hx hy g hg i := by simp [smul_add, Finset.sum_add_distrib, hx g hg i, hy g hg i]
  smul_mem' a x hx g hg i := by simp [smul_comm _ a, ← Finset.smul_sum, hx g hg i]

def IsTri (H : Subgroup (Γ p)) (M : Γ p → Matrix (Fin n) (Fin n) (Qp p)) (η : Fin n → Γ p → (Qp p)ˣ) : Prop :=
  ∀ g ∈ H, (∀ i j, j < i → M g i j = 0) ∧ ∀ i, M g i i = η i g

def corner (M : Γ p → Matrix (Fin (n + 1)) (Fin (n + 1)) (Qp p)) : Γ p → Matrix (Fin n) (Fin n) (Qp p) :=
  fun g => (M g).submatrix Fin.castSucc Fin.castSucc

theorem tri_corner {H : Subgroup (Γ p)} {M : Γ p → Matrix (Fin (n + 1)) (Fin (n + 1)) (Qp p)}
    {η : Fin (n + 1) → Γ p → (Qp p)ˣ} (h : IsTri H M η) : IsTri H (corner M) (fun i => η i.castSucc) :=
  fun g hg => ⟨fun i j hij => (h g hg).1 _ _ (by simpa using hij), fun i => (h g hg).2 _⟩

theorem tri_last {H : Subgroup (Γ p)} {M : Γ p → Matrix (Fin (n + 1)) (Fin (n + 1)) (Qp p)}
    {η : Fin (n + 1) → Γ p → (Qp p)ˣ} (h : IsTri H M η) {g : Γ p} (hg : g ∈ H) (v : Fin (n + 1) → BdRScalarExtension p) :
    ∑ j, M g (Fin.last n) j • v j = (η (Fin.last n) g : Qp p) • v (Fin.last n) := by
  rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ => by rw [(h g hg).1 _ _ j.castSucc_lt_last, zero_smul],
    zero_add, (h g hg).2]

theorem finrank_WM_le_index_mul {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) :
    ∀ {n : ℕ} (M : Γ p → Matrix (Fin n) (Fin n) (Qp p)) (η : Fin n → Γ p → (Qp p)ˣ), IsTri H M η →
    FiniteDimensional (Qp p) (MatrixInvariantVectors H M) ∧ Module.finrank (Qp p) (MatrixInvariantVectors H M) ≤ H.index * n := by
  intro n
  induction n with
  | zero => exact fun M η _ => ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    intro M η h
    obtain ⟨_, h1⟩ := ih (corner M) _ (tri_corner h)
    obtain ⟨_, h2⟩ := Wsc_fin (η (Fin.last n)) ho
    let π : MatrixInvariantVectors H M →ₗ[Qp p] Wsc H (η (Fin.last n)) :=
      ((LinearMap.proj (Fin.last n)).comp (MatrixInvariantVectors H M).subtype).codRestrict _ fun x g hg =>
        (tri_last h hg _).symm.trans (x.2 g hg _)
    let κ : LinearMap.ker π →ₗ[Qp p] MatrixInvariantVectors H (corner M) :=
      ((LinearMap.funLeft (Qp p) (BdRScalarExtension p) Fin.castSucc).comp ((MatrixInvariantVectors H M).subtype.comp (LinearMap.ker π).subtype)).codRestrict _
        fun x g hg i => by
          have := x.1.2 g hg i.castSucc
          have z : (x.1.1) (Fin.last n) = 0 := congrArg Subtype.val x.2
          rw [Fin.sum_univ_castSucc, z, map_zero, smul_zero, add_zero] at this
          exact this
    have hκ : Function.Injective κ := (injective_iff_map_eq_zero _).2 fun x hx => by
      have z : (x.1.1) (Fin.last n) = 0 := congrArg Subtype.val x.2
      refine Subtype.ext (Subtype.ext (funext fun i => ?_))
      induction i using Fin.lastCases with
      | last => exact z
      | cast i => exact congrFun (congrArg Subtype.val hx) i
    have : FiniteDimensional (Qp p) (LinearMap.ker π) := FiniteDimensional.of_injective κ hκ
    have : FiniteDimensional (Qp p) (LinearMap.range π) := FiniteDimensional.finiteDimensional_submodule _
    have : Module.Finite (Qp p) (MatrixInvariantVectors H M ⧸ LinearMap.ker π) := Module.Finite.equiv π.quotKerEquivRange.symm
    have hfin : FiniteDimensional (Qp p) (MatrixInvariantVectors H M) := Module.Finite.of_submodule_quotient (LinearMap.ker π)
    refine ⟨hfin, ?_⟩
    rw [← LinearMap.finrank_range_add_finrank_ker π, Nat.mul_succ, add_comm]
    exact Nat.add_le_add ((LinearMap.finrank_le_finrank_of_injective hκ).trans h1) ((Submodule.finrank_le _).trans h2)

theorem WM_last_surjective_of_finrank_eq {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p)))
    {M : Γ p → Matrix (Fin (n + 1)) (Fin (n + 1)) (Qp p)} {η : Fin (n + 1) → Γ p → (Qp p)ˣ} (h : IsTri H M η)
    (hf : Module.finrank (Qp p) (MatrixInvariantVectors H M) = H.index * (n + 1)) :
    Module.finrank (Qp p) (MatrixInvariantVectors H (corner M)) = H.index * n ∧
      Module.finrank (Qp p) (Wsc H (η (Fin.last n))) = H.index ∧
        ∀ a ∈ Wsc H (η (Fin.last n)), ∃ x ∈ MatrixInvariantVectors H M, x (Fin.last n) = a := by
  obtain ⟨_, h1⟩ := finrank_WM_le_index_mul ho (corner M) _ (tri_corner h)
  obtain ⟨_, h2⟩ := Wsc_fin (η (Fin.last n)) ho
  obtain ⟨_, -⟩ := finrank_WM_le_index_mul ho M η h
  let π : MatrixInvariantVectors H M →ₗ[Qp p] Wsc H (η (Fin.last n)) :=
    ((LinearMap.proj (Fin.last n)).comp (MatrixInvariantVectors H M).subtype).codRestrict _ fun x g hg =>
      (tri_last h hg _).symm.trans (x.2 g hg _)
  let κ : LinearMap.ker π →ₗ[Qp p] MatrixInvariantVectors H (corner M) :=
    ((LinearMap.funLeft (Qp p) (BdRScalarExtension p) Fin.castSucc).comp ((MatrixInvariantVectors H M).subtype.comp (LinearMap.ker π).subtype)).codRestrict _
      fun x g hg i => by
        have := x.1.2 g hg i.castSucc
        have z : (x.1.1) (Fin.last n) = 0 := congrArg Subtype.val x.2
        rw [Fin.sum_univ_castSucc, z, map_zero, smul_zero, add_zero] at this
        exact this
  have hκ : Function.Injective κ := (injective_iff_map_eq_zero _).2 fun x hx => by
    have z : (x.1.1) (Fin.last n) = 0 := congrArg Subtype.val x.2
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    induction i using Fin.lastCases with
    | last => exact z
    | cast i => exact congrFun (congrArg Subtype.val hx) i
  have a := LinearMap.finrank_range_add_finrank_ker π
  have b := (LinearMap.finrank_le_finrank_of_injective hκ).trans h1
  have c := Submodule.finrank_le (LinearMap.range π)
  rw [hf, Nat.mul_succ] at a
  have d := LinearMap.finrank_le_finrank_of_injective hκ
  refine ⟨by omega, by omega, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := (Submodule.eq_top_of_finrank_eq (S := LinearMap.range π) (by omega)) ▸ Submodule.mem_top
    (x := (⟨x, hx⟩ : Wsc H (η (Fin.last n))))
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

end
end
end ArtinGaloisProofs.WeightLogAdditivity
