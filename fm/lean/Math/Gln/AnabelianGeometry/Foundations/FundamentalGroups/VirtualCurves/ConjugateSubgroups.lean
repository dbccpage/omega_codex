import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.ClosedSubgroupSurjectivity

noncomputable section

namespace PadicSections
namespace G

namespace ProfiniteConjugacyApprox

theorem fin_conj {Q : Type} [Group Q] [Finite Q] (v z a : Q) (hz : z ∈ Subgroup.zpowers v)
    (ha : ∀ x ∈ Subgroup.zpowers v, a * x * a⁻¹ ∈ Subgroup.zpowers v) :
    a * z * a⁻¹ ∈ Subgroup.zpowers z ∧ a⁻¹ * z * a ∈ Subgroup.zpowers z := by
  let φ : Subgroup.zpowers v →* Subgroup.zpowers v :=
    { toFun := fun x => ⟨a * x * a⁻¹, ha x x.2⟩
      map_one' := by ext; simp
      map_mul' := by intro x y; ext; simp [mul_assoc] }
  obtain ⟨m, hm⟩ := MonoidHom.map_cyclic φ
  have hm' : a * z * a⁻¹ = z ^ m := by
    have := congrArg Subtype.val (hm ⟨z, hz⟩)
    simpa [φ] using this
  have hj : ∀ j : ℕ, a ^ j * z * (a ^ j)⁻¹ ∈ Subgroup.zpowers z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨m * k, ?_⟩
      have e1 : a ^ (j + 1) * z * (a ^ (j + 1))⁻¹ = a * (a ^ j * z * (a ^ j)⁻¹) * a⁻¹ := by
        rw [pow_succ']; group
      rw [e1, ← hk]
      have e2 : a * z ^ k * a⁻¹ = (a * z * a⁻¹) ^ k := by
        rw [← MulAut.conj_apply, ← MulAut.conj_apply, map_zpow]
      simp only [] at e2 ⊢
      rw [e2, hm', ← zpow_mul, mul_comm]
  refine ⟨⟨m, by rw [hm']⟩, ?_⟩
  have ho : 0 < orderOf a := orderOf_pos a
  obtain ⟨k, hk⟩ : ∃ k, orderOf a = k + 1 := ⟨orderOf a - 1, by omega⟩
  have hinv : a⁻¹ = a ^ k := by
    symm; apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, ← hk, pow_orderOf_eq_one]
  have := hj k
  rw [← hinv, inv_inv] at this
  exact this

theorem approx {H G : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group G]
    [TopologicalSpace G] (ψ : H →* G) (hψ : Continuous ψ) (g x : H)
    (hx : x ∈ (Subgroup.zpowers g).topologicalClosure) (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    ∃ k : ℤ, (ψ x)⁻¹ * (ψ g) ^ k ∈ U := by
  have hO : IsOpen {h : H | ψ (x⁻¹ * h) ∈ U} :=
    hU.preimage (hψ.comp (continuous_const.mul continuous_id))
  have hxO : x ∈ {h : H | ψ (x⁻¹ * h) ∈ U} := by simp [U.one_mem]
  have hx' : x ∈ closure (Subgroup.zpowers g : Set H) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hx
  rw [mem_closure_iff] at hx'
  obtain ⟨h, hhO, hh⟩ := hx' _ hO hxO
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
  refine ⟨k, ?_⟩
  simpa [map_mul, map_inv, map_zpow] using hhO


theorem conj_mem_topologicalClosure_zpowers {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (Y : Set G) (v z a : G) (hv : ∀ k : ℤ, v ^ k ∈ Y)
    (happ : ∀ y ∈ Y, ∀ U : OpenNormalSubgroup G, ∃ k : ℤ, y⁻¹ * v ^ k ∈ U.toSubgroup)
    (hz : z ∈ Y) (ha : ∀ y ∈ Y, a * y * a⁻¹ ∈ Y) :
    ∀ x ∈ (Subgroup.zpowers z).topologicalClosure,
      a * x * a⁻¹ ∈ (Subgroup.zpowers z).topologicalClosure ∧
      a⁻¹ * x * a ∈ (Subgroup.zpowers z).topologicalClosure := by
  set Z := (Subgroup.zpowers z).topologicalClosure with hZ
  have hZc : IsClosed (Z : Set G) := Subgroup.isClosed_topologicalClosure _
  have key : ∀ U : OpenNormalSubgroup G, ∃ k1 k2 : ℤ,
      (a * z * a⁻¹)⁻¹ * z ^ k1 ∈ U.toSubgroup ∧ (a⁻¹ * z * a)⁻¹ * z ^ k2 ∈ U.toSubgroup := by
    intro U
    have : U.toSubgroup.Normal := U.isNormal'
    have : Finite (G ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen'
    let mk := QuotientGroup.mk' U.toSubgroup
    have hmem : ∀ y ∈ Y, mk y ∈ Subgroup.zpowers (mk v) := by
      intro y hy
      obtain ⟨k, hk⟩ := happ y hy U
      refine ⟨k, ?_⟩
      show mk v ^ k = mk y
      rw [← map_zpow]
      exact (QuotientGroup.eq.mpr hk).symm
    have hA : ∀ x ∈ Subgroup.zpowers (mk v), mk a * x * (mk a)⁻¹ ∈ Subgroup.zpowers (mk v) := by
      rintro x ⟨j, rfl⟩
      have := hmem _ (ha _ (hv j))
      simpa [mk, map_mul, map_inv, map_zpow] using this
    obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := fin_conj (mk v) (mk z) (mk a) (hmem z hz) hA
    refine ⟨k1, k2, ?_, ?_⟩
    · apply QuotientGroup.eq.mp
      show mk (a * z * a⁻¹) = mk (z ^ k1)
      simpa [mk, map_mul, map_inv, map_zpow] using hk1.symm
    · apply QuotientGroup.eq.mp
      show mk (a⁻¹ * z * a) = mk (z ^ k2)
      simpa [mk, map_mul, map_inv, map_zpow] using hk2.symm
  have hzp : ∀ k : ℤ, z ^ k ∈ Z := fun k =>
    Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers z k)
  have h1 : a * z * a⁻¹ ∈ Z := by
    apply mem_closed_of_forall_openNormalSubgroup _ hZc
    intro U
    obtain ⟨k1, -, h, -⟩ := key U
    exact ⟨_, hzp k1, h⟩
  have h2 : a⁻¹ * z * a ∈ Z := by
    apply mem_closed_of_forall_openNormalSubgroup _ hZc
    intro U
    obtain ⟨-, k2, -, h⟩ := key U
    exact ⟨_, hzp k2, h⟩
  let T1 : Subgroup G := Z.comap (MulAut.conj a).toMonoidHom
  let T2 : Subgroup G := Z.comap (MulAut.conj a⁻¹).toMonoidHom
  have hT1 : IsClosed (T1 : Set G) :=
    hZc.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hT2 : IsClosed (T2 : Set G) :=
    hZc.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hle1 : Z ≤ T1 := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr (by simpa [T1] using h1)) hT1
  have hle2 : Z ≤ T2 := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr (by simpa [T2] using h2)) hT2
  intro x hx
  exact ⟨by simpa [T1] using hle1 hx, by simpa [T2] using hle2 hx⟩

theorem img {G : Type} [Group G] (Z : Subgroup G) (y f : G)
    (h1 : ∀ x ∈ Z, (f⁻¹ * y) * x * (f⁻¹ * y)⁻¹ ∈ Z)
    (h2 : ∀ x ∈ Z, (f⁻¹ * y)⁻¹ * x * (f⁻¹ * y) ∈ Z) :
    (fun z => y * z * y⁻¹) '' (Z : Set G) = (fun z => f * z * f⁻¹) '' (Z : Set G) := by
  ext w
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, h1 x hx, by group⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, h2 x hx, by group⟩

end ProfiniteConjugacyApprox

end G
end PadicSections

end
