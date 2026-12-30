import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FreeOrbitKey
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.CommutingElementsKey
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FrattiniSylow
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.FunctionModule

open scoped Topology

namespace PadicSections
namespace G

theorem two_additive_maps_conj_movers_agree {G' G B : Type} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
    [CompactSpace G'] [Group G] [Group B] (hU : HomEqOfValuesAmongHoms) (N : Subgroup G) [N.Normal]
    [Finite (G ⧸ N)] (hcomm : ∀ a b : G ⧸ N, a * b = b * a) (r : ℕ) (hr : r.Prime)
    (hcard : Nat.card (G ⧸ N) < r) (f₁ f₂ : G' →* B) (th : G' →* G) (cj : G' → G ⧸ N)
    (hfin : ∀ s, (th s : G ⧸ N) = cj s → f₁ s = f₂ s) (V : Subgroup G') [V.Normal]
    (hVo : IsOpen (V : Set G')) (hVeq : ∀ v ∈ V, f₁ v = f₂ v) (ka₁ ka₂ : G' → ZModValuedFunctions (G ⧸ N) r)
    (h1m : ∀ y ∈ V, ∀ z ∈ V, ka₁ (y * z) = ka₁ y + ka₁ z)
    (h2m : ∀ y ∈ V, ∀ z ∈ V, ka₂ (y * z) = ka₂ y + ka₂ z)
    (h1c : ∀ s, ∀ y ∈ V, ka₁ (s * y * s⁻¹) = (th s : G ⧸ N) • ka₁ y)
    (h2c : ∀ s, ∀ y ∈ V, ka₂ (s * y * s⁻¹) = cj s • ka₂ y)
    (U₁ U₂ : Set G') (hU₁ : U₁ ∈ 𝓝 (1 : G')) (hU₂ : U₂ ∈ 𝓝 (1 : G'))
    (h1U : ∀ y ∈ U₁, y ∈ V → ka₁ y = 0) (h2U : ∀ y ∈ U₂, y ∈ V → ka₂ y = 0)
    (hO : ∀ y ∈ V, ∃ c : G ⧸ N, ka₁ y = c • ka₂ y) (y₀ : G') (hy₀ : y₀ ∈ V)
    (hy₀r : ∀ M : Subgroup G', IsOpen (M : Set G') → M.Normal → ∃ k : ℕ, y₀ ^ (r ^ k) ∈ M)
    (hfree : ∀ c : G ⧸ N, c • ka₂ y₀ = ka₂ y₀ → c = 1) : f₁ = f₂ := by
  classical
  haveI : Fact r.Prime := ⟨hr⟩
  have z1 : ka₁ 1 = 0 := by
    have := h1m 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    exact (add_eq_left.1 this.symm)
  have z2 : ka₂ 1 = 0 := by
    have := h2m 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    exact (add_eq_left.1 this.symm)
  let W : Subgroup G' :=
    { carrier := {y | y ∈ V ∧ ka₁ y = 0 ∧ ka₂ y = 0}
      mul_mem' := fun {a c} ha hc => ⟨V.mul_mem ha.1 hc.1, by rw [h1m _ ha.1 _ hc.1, ha.2.1, hc.2.1,
        add_zero], by rw [h2m _ ha.1 _ hc.1, ha.2.2, hc.2.2, add_zero]⟩
      one_mem' := ⟨V.one_mem, z1, z2⟩
      inv_mem' := fun {a} ha => ⟨V.inv_mem ha.1, by
          have := h1m _ (V.inv_mem ha.1) _ ha.1
          rw [inv_mul_cancel, z1, ha.2.1, add_zero] at this
          exact this.symm, by
          have := h2m _ (V.inv_mem ha.1) _ ha.1
          rw [inv_mul_cancel, z2, ha.2.2, add_zero] at this
          exact this.symm⟩ }
  have hWV : W ≤ V := fun y hy => hy.1
  have hWn : W.Normal := ⟨fun y hy s => ⟨‹V.Normal›.conj_mem y hy.1 s,
    by rw [h1c s y hy.1, hy.2.1, smul_zero], by rw [h2c s y hy.1, hy.2.2, smul_zero]⟩⟩
  have hWo : IsOpen (W : Set G') := by
    apply Subgroup.isOpen_of_mem_nhds
    have hV1 : (V : Set G') ∈ 𝓝 (1 : G') := hVo.mem_nhds V.one_mem
    filter_upwards [hU₁, hU₂, hV1] with y hy1 hy2 hyV
    exact ⟨hyV, h1U y hy1 hyV, h2U y hy2 hyV⟩
  haveI : Finite (G' ⧸ W) := Subgroup.quotient_finite_of_isOpen W hWo
  obtain ⟨k, hk⟩ := hy₀r W hWo hWn
  obtain ⟨P, hWP, hPV, hy₀P, hsup⟩ := exists_sylow_normalizer_sup_eq_top r V W hWV y₀ hy₀ k hk
  let κ₁ : P →* Multiplicative (ZModValuedFunctions (G ⧸ N) r) := MonoidHom.mk' (fun y => Multiplicative.ofAdd (ka₁ y))
    (fun a c => by
      show Multiplicative.ofAdd (ka₁ ((a : G') * c)) = _
      rw [h1m _ (hPV a.2) _ (hPV c.2)]; rfl)
  let κ₂ : P →* Multiplicative (ZModValuedFunctions (G ⧸ N) r) := MonoidHom.mk' (fun y => Multiplicative.ofAdd (ka₂ y))
    (fun a c => by
      show Multiplicative.ofAdd (ka₂ ((a : G') * c)) = _
      rw [h2m _ (hPV a.2) _ (hPV c.2)]; rfl)
  haveI : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : Finite (P ⧸ W.subgroupOf P) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  have hcard' : Fintype.card (G ⧸ N) < r := by rw [← Nat.card_eq_fintype_card]; exact hcard
  obtain ⟨g₁, hg₁⟩ := key_exists_uniform_smul hU (P := P) (Ga := G ⧸ N) (A := ZModValuedFunctions (G ⧸ N) r) r hr hcard'
    (W.subgroupOf P) κ₁ κ₂
    (fun y hy => by
      show Multiplicative.ofAdd (ka₁ y) = 1
      rw [(Subgroup.mem_subgroupOf.1 hy).2.1]; rfl)
    (fun y hy => by
      show Multiplicative.ofAdd (ka₂ y) = 1
      rw [(Subgroup.mem_subgroupOf.1 hy).2.2]; rfl)
    (fun y => hO y (hPV y.2))
  have hN : ∀ t₀ ∈ Subgroup.normalizer (P : Set G'), f₁ t₀ = f₂ t₀ := by
    intro t₀ ht₀
    have hc : t₀ * y₀ * t₀⁻¹ ∈ P := (Subgroup.mem_normalizer_iff.1 ht₀ y₀).1 hy₀P
    apply hfin
    exact key_eq_of_free_orbit_of_commute g₁ (th t₀ : G ⧸ N) (cj t₀) (hcomm _ _) (ka₂ y₀) (ka₂ (t₀ * y₀ * t₀⁻¹))
      (ka₁ y₀) (ka₁ (t₀ * y₀ * t₀⁻¹)) (hg₁ ⟨y₀, hy₀P⟩) (hg₁ ⟨_, hc⟩) (h1c t₀ y₀ hy₀)
      (h2c t₀ y₀ hy₀) hfree
  exact key_hom_eq_of_sup_eq_top f₁ f₂ V _ hVeq hN hsup

end G
end PadicSections
