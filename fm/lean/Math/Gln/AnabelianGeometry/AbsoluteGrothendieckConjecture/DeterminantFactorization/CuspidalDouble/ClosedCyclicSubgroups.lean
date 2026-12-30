import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

theorem self_mem_cyc₄ (z : F) : z ∈ Cyc z :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers z)

theorem cyc_map_eq_image [CompactSpace F] [T2Space D] (j : F →* D) (hj : Continuous j) (z : F) :
    (Cyc (j z) : Set D) = j '' (Cyc z : Set F) := by
  apply le_antisymm
  · have hK : IsClosed (j '' (Cyc z : Set F)) :=
      ((Subgroup.isClosed_topologicalClosure _).isCompact.image hj).isClosed
    have hsub : (Subgroup.zpowers (j z) : Set D) ⊆ j '' (Cyc z : Set F) := by
      intro v hv
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
      exact ⟨z ^ m, Subgroup.zpow_mem _ (self_mem_cyc₄ z) m, map_zpow j z m⟩
    intro u hu
    have hu' : u ∈ closure (Subgroup.zpowers (j z) : Set D) := by
      rw [← Subgroup.topologicalClosure_coe]; exact hu
    exact closure_minimal hsub hK hu'
  · rintro _ ⟨a, ha, rfl⟩
    have h1 : a ∈ closure (Subgroup.zpowers z : Set F) := by
      rw [← Subgroup.topologicalClosure_coe]; exact ha
    have h2 : j a ∈ closure (Subgroup.zpowers (j z) : Set D) :=
      map_mem_closure hj h1 (fun v hv => by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
        exact Subgroup.mem_zpowers_iff.mpr ⟨m, (map_zpow j z m).symm⟩)
    rw [← Subgroup.topologicalClosure_coe] at h2
    exact h2

theorem isLift_map_of_continuous [CompactSpace F] [T2Space D] (j : F →* D) (hj : Continuous j)
    {U : Subgroup F} {W : Subgroup D} (hUW : ∀ f, j f ∈ W ↔ f ∈ U) {c y : F}
    (h : IsLift U c y) : IsLift W (j c) (j y) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨j t, ?_⟩
  have e : j t * j c * (j t)⁻¹ = j (t * c * t⁻¹) := by simp only [map_mul, map_inv]
  rw [e]
  apply SetLike.coe_injective
  rw [Subgroup.coe_inf, cyc_map_eq_image j hj, cyc_map_eq_image j hj, ht, Subgroup.coe_inf]
  ext v
  constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
    exact ⟨⟨a, ha1, rfl⟩, (hUW a).mpr ha2⟩
  · rintro ⟨⟨a, ha1, rfl⟩, ha2⟩
    exact ⟨a, ⟨ha1, (hUW a).mp ha2⟩, rfl⟩

theorem isLift_of_isLift_conj₂ {W : Subgroup D} {s c y : D} (h : IsLift W (s * c * s⁻¹) y) :
    IsLift W c y := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t * s, by rw [ht, show t * (s * c * s⁻¹) * t⁻¹ = (t * s) * c * (t * s)⁻¹ by group]⟩

theorem isLift_conj_self {W : Subgroup D} (hW : IsClosed (W : Set D)) {s c : D}
    (h : s * c * s⁻¹ ∈ W) : IsLift W c (s * c * s⁻¹) := by
  refine ⟨s, le_antisymm (le_inf le_rfl ?_) inf_le_left⟩
  have hsub : (Subgroup.zpowers (s * c * s⁻¹) : Set D) ⊆ W := by
    intro v hv
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
    exact W.zpow_mem h m
  intro u hu
  have hu' : u ∈ closure (Subgroup.zpowers (s * c * s⁻¹) : Set D) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hu
  exact closure_minimal hsub hW hu'
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem conj_cusp_zpow_mem {n n' : ℕ} {x : Fin n → F} {U : Subgroup F} {y : Fin n' → U}
    (hC : CuspsOf x U y) {K : Set F} (hK : IsClosed K)
    (hKy : ∀ e (v : F), v ∈ U → ∀ m : ℤ, v * (y e : F) ^ m * v⁻¹ ∈ K)
    (c : Fin n) (f : F) (m : ℤ) (hm : f⁻¹ * x c ^ m * f ∈ U) : f⁻¹ * x c ^ m * f ∈ K := by
  obtain ⟨e, v, hv, he⟩ := hC.2 c f⁻¹
  have h1 : f⁻¹ * x c ^ m * f ∈ Cyc (f⁻¹ * x c * f⁻¹⁻¹) ⊓ U := by
    refine ⟨Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩), hm⟩
    rw [conj_zpow, inv_inv]
  rw [he] at h1
  have hsub : (Subgroup.zpowers (v * (y e : F) * v⁻¹) : Set F) ⊆ K := by
    intro u hu
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    rw [conj_zpow]
    exact hKy e v hv k
  have h2 : f⁻¹ * x c ^ m * f ∈ closure (Subgroup.zpowers (v * (y e : F) * v⁻¹) : Set F) := by
    rw [← Subgroup.topologicalClosure_coe]; exact h1
  exact closure_minimal hsub hK h2

variable (p : ℕ) [Fact p.Prime]

theorem isHom_apply_zpow {U : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p U l) {y : F} (hy : y ∈ U)
    (m : ℤ) : l (y ^ m) = m * l y := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, isHom_map_pow₂ p hl hy]; push_cast; ring
  | negSucc n =>
    rw [zpow_negSucc, isHom_map_inv₃ p hl (U.pow_mem hy _), isHom_map_pow₂ p hl hy]
    push_cast; ring

theorem isHom_apply_conj {U : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p U l) {v y : F} (hv : v ∈ U)
    (hy : y ∈ U) : l (v * y * v⁻¹) = l y := by
  rw [hl.2 _ (U.mul_mem hv hy) _ (U.inv_mem hv), hl.2 _ hv _ hy, isHom_map_inv₃ p hl hv]
  ring

theorem kill_hom {n n' : ℕ} {x : Fin n → F} {U : Subgroup F} {y : Fin n' → U}
    (hC : CuspsOf x U y) (hU : IsClosed (U : Set F)) {l : F → ℤ_[p]} (hl : IsHom p U l)
    (hy : ∀ e, l (y e) = 0) (c : Fin n) (f : F) (m : ℤ) (hm : f⁻¹ * x c ^ m * f ∈ U) :
    l (f⁻¹ * x c ^ m * f) = 0 := by
  have hK : IsClosed ((U : Set F) ∩ l ⁻¹' {0}) :=
    hl.1.preimage_isClosed_of_isClosed hU isClosed_singleton
  refine (conj_cusp_zpow_mem hC hK (fun e v hv k => ?_) c f m hm).2
  have hyk : (y e : F) ^ k ∈ U := U.zpow_mem (y e).2 k
  refine ⟨U.mul_mem (U.mul_mem hv hyk) (U.inv_mem hv), ?_⟩
  show l (v * (y e : F) ^ k * v⁻¹) = 0
  rw [isHom_apply_conj p hl hv hyk, isHom_apply_zpow p hl (y e).2, hy e, mul_zero]

theorem kill_lc {n n' : ℕ} {x : Fin n → F} {U : Subgroup F} {y : Fin n' → U}
    (hC : CuspsOf x U y) (hU : IsClosed (U : Set F)) {P : Type} [Group P] (θ : U →* P)
    (hθ : IsLocallyConstant θ) (hy : ∀ e, θ (y e) = 1) (c : Fin n) (f : F) (m : ℤ)
    (hm : f⁻¹ * x c ^ m * f ∈ U) : θ ⟨_, hm⟩ = 1 := by
  have hK : IsClosed (Subtype.val '' {u : U | θ u = 1}) :=
    hU.isClosedMap_subtype_val _ (hθ.isClosed_fiber 1)
  have hKy : ∀ e (v : F), v ∈ U → ∀ k : ℤ, v * (y e : F) ^ k * v⁻¹ ∈ Subtype.val '' {u : U | θ u = 1} := by
    intro e v hv k
    refine ⟨⟨v, hv⟩ * (y e) ^ k * ⟨v, hv⟩⁻¹, ?_, rfl⟩
    show θ (⟨v, hv⟩ * (y e) ^ k * ⟨v, hv⟩⁻¹) = 1
    rw [map_mul, map_mul, map_zpow, hy e, one_zpow, mul_one, map_inv, mul_inv_cancel]
  obtain ⟨u, hu, he⟩ := conj_cusp_zpow_mem hC hK hKy c f m hm
  have : u = ⟨_, hm⟩ := Subtype.ext he
  rw [← this]; exact hu
end

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
