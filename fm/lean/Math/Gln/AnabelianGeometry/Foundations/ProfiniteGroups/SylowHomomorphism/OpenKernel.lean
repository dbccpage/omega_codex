import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.SylowHomomorphism.Equivariance

namespace PadicSections.G.QuotientFunctionModule

open PadicSections.G

variable {G : Type} [Group G] (N : Subgroup G) [N.Normal] {r : ℕ} (be : G → ZMod r)
  (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)

include hbe in
theorem kerOpen [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hN : IsOpen (N : Set G))
    (hK : IsOpen {x : G | x ∈ N ∧ be x = 0}) :
    ∃ H : Subgroup G, IsOpenNormalSubgroup H ∧ ∀ x ∈ H, x ∈ N ∧ qF N be x = 0 := by
  haveI : Finite (G ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  set U : Set G := ⋂ δ : G ⧸ N, (fun x => (Quotient.out δ)⁻¹ * x * δ.out) ⁻¹'
    {x | x ∈ N ∧ be x = 0} with hUdef
  have hU : IsOpen U := isOpen_iInter_of_finite fun δ => hK.preimage (by fun_prop)
  have h1 : (1 : G) ∈ U := Set.mem_iInter.mpr fun δ => by
    simp [N.one_mem, map_one_eq_zero_of_additive_on N be hbe]
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  refine ⟨H.toSubgroup, ⟨H.toOpenSubgroup.isOpen', inferInstance⟩, fun x hx => ?_⟩
  have hxU := Set.mem_iInter.mp (hH (by exact hx))
  refine ⟨?_, funext fun δ => (hxU δ).2⟩
  have h2 := (hxU 1).1
  have h3 := (inferInstance : N.Normal).conj_mem _ h2 (Quotient.out (1 : G ⧸ N))
  simpa [mul_assoc] using h3

open Classical in
noncomputable def characterOfLinearForm (la : (G ⧸ N → ZMod r) →ₗ[ZMod r] ZMod r) : G → ZMod r :=
  fun x => if x ∈ N then la (qF N be x) else 0

theorem characterOfLinearForm_of_mem (la : (G ⧸ N → ZMod r) →ₗ[ZMod r] ZMod r) (x : G) (hx : x ∈ N) :
    characterOfLinearForm N be la x = la (qF N be x) := by
  simp [characterOfLinearForm, hx]

include hbe in
theorem isOpenKernelCharOn_characterOfLinearForm [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (hHo : IsOpen (H : Set G)) (hH : ∀ x ∈ H, x ∈ N ∧ qF N be x = 0)
    (la : (G ⧸ N → ZMod r) →ₗ[ZMod r] ZMod r) : IsOpenKernelCharOn r N (characterOfLinearForm N be la) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · rw [characterOfLinearForm_of_mem N be la _ (N.mul_mem hx hy), characterOfLinearForm_of_mem N be la _ hx,
      characterOfLinearForm_of_mem N be la _ hy, qF_mul_eq_add N be hbe _ _ hx hy, map_add]
  · rw [isOpen_iff_forall_mem_open]
    rintro x ⟨hx, hx0⟩
    refine ⟨(fun y => x⁻¹ * y) ⁻¹' (H : Set G), ?_, hHo.preimage (by fun_prop), ?_⟩
    · intro y hy
      obtain ⟨hyN, hy0⟩ := hH _ hy
      have e : y = x * (x⁻¹ * y) := by group
      have hyN' : y ∈ N := by rw [e]; exact N.mul_mem hx hyN
      refine ⟨hyN', ?_⟩
      rw [characterOfLinearForm_of_mem N be la _ hyN', e, qF_mul_eq_add N be hbe _ _ hx hyN, hy0, add_zero,
        ← characterOfLinearForm_of_mem N be la _ hx, hx0]
    · show x⁻¹ * x ∈ H
      rw [inv_mul_cancel]; exact H.one_mem

include hbe in
theorem qPowEq (hr : r.Prime) (H : Subgroup G) [H.Normal] (hHpos : 0 < H.index)
    (hH : ∀ x ∈ H, x ∈ N ∧ qF N be x = 0) (x x' : G) (hx : x ∈ N) (hx' : x' ∈ N) (k : ℕ)
    (hk1 : k ≡ 1 [MOD r ^ H.index.factorization r]) (hm : x'⁻¹ * x ^ k ∈ H) :
    qF N be x' = qF N be x := by
  have hxk : x ^ k = x' * (x'⁻¹ * x ^ k) := by group
  have e1 : qF N be (x ^ k) = qF N be x' := by
    rw [hxk, qF_mul_eq_add N be hbe _ _ hx' (hH _ hm).1, (hH _ hm).2, add_zero]
  rw [← e1, qF_pow_eq_nsmul N be hbe _ hx]
  by_cases hd : r ∣ H.index
  · have h1 : 1 ≤ H.index.factorization r :=
      (hr.pow_dvd_iff_le_factorization hHpos.ne').mp (by simpa using hd)
    have hkr : k ≡ 1 [MOD r] :=
      Nat.ModEq.of_dvd (by simpa using pow_dvd_pow r h1) hk1
    have hc : (k : ZMod r) = 1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hkr
    rw [← Nat.cast_smul_eq_nsmul (ZMod r), hc, one_smul]
  · haveI : Fact r.Prime := ⟨hr⟩
    have hz : H.index • qF N be x = 0 := by
      rw [← qF_pow_eq_nsmul N be hbe _ hx]; exact (hH _ (H.pow_index_mem x)).2
    have hu : (H.index : ZMod r) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hd
    have hv : qF N be x = 0 := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod r)] at hz
      exact (smul_eq_zero.mp hz).resolve_left hu
    rw [hv, smul_zero]

end PadicSections.G.QuotientFunctionModule
