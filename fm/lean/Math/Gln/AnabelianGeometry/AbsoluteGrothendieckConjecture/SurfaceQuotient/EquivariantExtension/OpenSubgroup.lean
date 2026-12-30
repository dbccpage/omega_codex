import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements
import Mathlib.Topology.Algebra.ClopenNhdofOne

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section

theorem isLocallyConstant_of_mul_open_invariant {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G → A) (T : Set G)
    (hT : IsOpen T) (h1 : (1 : G) ∈ T) (h : ∀ y : G, ∀ t ∈ T, φ (y * t) = φ y) : IsLocallyConstant φ := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' T, hT.preimage (continuous_const.mul continuous_id), by simpa using h1,
    fun y hy => ?_⟩
  have := h x _ hy
  rwa [mul_inv_cancel_left] at this

theorem equivariant_hom_extends_to_open_subgroup {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [AddCommGroup A] [DistribMulAction G A] (N : Subgroup G) (hN : N.Normal)
    (ho : IsOpen {y : G | ∀ a : A, y • a = a}) (ht : ∀ n ∈ N, ∀ a : A, n • a = a) (β : G → A)
    (hl : IsLocallyConstant fun n : N => β n) (ha : ∀ n ∈ N, ∀ n' ∈ N, β (n * n') = β n + β n')
    (he : ∀ y : G, ∀ n ∈ N, β (y * n * y⁻¹) = y • β n) :
    ∃ (X : Subgroup G) (γ : G → A), IsOpen (X : Set G) ∧ N ≤ X ∧ (∀ y ∈ X, ∀ a : A, y • a = a) ∧
      IsLocallyConstant γ ∧ (∀ y ∈ X, ∀ z ∈ X, γ (y * z) = γ y + γ z) ∧
      (∀ y : G, ∀ z ∈ X, γ (y * z * y⁻¹) = y • γ z) ∧ ∀ n ∈ N, γ n = β n := by
  classical
  have b1 : β 1 = 0 := by
    have := ha 1 N.one_mem 1 N.one_mem
    rw [mul_one] at this
    exact left_eq_add.1 this
  obtain ⟨O1, hO1, e1⟩ := isOpen_induced_iff.1 (hl {0})
  have m1 : (1 : G) ∈ O1 := by
    have : (1 : N) ∈ Subtype.val ⁻¹' O1 := by rw [e1]; exact b1
    exact this
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hO1.inter ho)
    ⟨m1, fun a => one_smul _ a⟩
  have hOn : (O : Subgroup G).Normal := O.isNormal'
  have z0 : ∀ n ∈ N, n ∈ (O : Subgroup G) → β n = 0 := fun n hn h => by
    have : (⟨n, hn⟩ : N) ∈ Subtype.val ⁻¹' O1 := (hO h).1
    rw [e1] at this
    exact this
  let γ : G → A := fun y => if h : ∃ n ∈ N, n⁻¹ * y ∈ (O : Subgroup G) then β h.choose else 0
  have wd : ∀ n ∈ N, ∀ o ∈ (O : Subgroup G), γ (n * o) = β n := fun n hn o h => by
    have ex : ∃ n' ∈ N, n'⁻¹ * (n * o) ∈ (O : Subgroup G) := ⟨n, hn, by simpa using h⟩
    simp only [γ, dif_pos ex]
    obtain ⟨k1, k2⟩ := ex.choose_spec
    have k3 : ex.choose⁻¹ * n ∈ (O : Subgroup G) := by
      have := Subgroup.mul_mem _ k2 (Subgroup.inv_mem _ h)
      simpa [mul_assoc] using this
    have k4 := ha _ k1 _ (N.mul_mem (N.inv_mem k1) hn)
    rw [mul_inv_cancel_left, z0 _ (N.mul_mem (N.inv_mem k1) hn) k3, add_zero] at k4
    exact k4.symm
  have dec : ∀ y ∈ N ⊔ (O : Subgroup G), ∃ n ∈ N, ∃ o ∈ (O : Subgroup G), n * o = y := fun y hy =>
    Subgroup.mem_sup_of_normal_right.1 hy
  refine ⟨N ⊔ (O : Subgroup G), γ, Subgroup.isOpen_mono le_sup_right O.isOpen', le_sup_left, fun y hy a => ?_,
    isLocallyConstant_of_mul_open_invariant γ _ O.isOpen' (O : Subgroup G).one_mem fun y t h => ?_, fun y hy z hz => ?_, fun y z hz => ?_,
    fun n hn => by simpa using wd n hn 1 (Subgroup.one_mem _)⟩
  · obtain ⟨n, hn, o, h, rfl⟩ := dec y hy
    rw [mul_smul, (hO h).2, ht n hn]
  · by_cases ex : ∃ n ∈ N, n⁻¹ * y ∈ (O : Subgroup G)
    · obtain ⟨n, hn, k⟩ := ex
      have e : y = n * (n⁻¹ * y) := by group
      rw [e, mul_assoc, wd n hn _ (Subgroup.mul_mem _ k h), wd n hn _ k]
    · have ex' : ¬ ∃ n ∈ N, n⁻¹ * (y * t) ∈ (O : Subgroup G) := fun ⟨n, hn, k⟩ => ex ⟨n, hn, by
        have := Subgroup.mul_mem _ k (Subgroup.inv_mem _ h)
        simpa [mul_assoc] using this⟩
      simp only [γ, dif_neg ex, dif_neg ex']
  · obtain ⟨n, hn, o, h, rfl⟩ := dec y hy
    obtain ⟨n', hn', o', h', rfl⟩ := dec z hz
    have e : n * o * (n' * o') = n * (o * n' * o⁻¹) * (o * o') := by group
    have k := hN.conj_mem _ hn' o
    rw [e, wd _ (N.mul_mem hn k) _ (Subgroup.mul_mem _ h h'), wd _ hn _ h, wd _ hn' _ h', ha _ hn _ k,
      he _ _ hn', (hO h).2]
  · obtain ⟨n, hn, o, h, rfl⟩ := dec z hz
    have e : y * (n * o) * y⁻¹ = y * n * y⁻¹ * (y * o * y⁻¹) := by group
    rw [e, wd _ (hN.conj_mem _ hn y) _ (hOn.conj_mem _ h y), wd _ hn _ h, he _ _ hn]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
