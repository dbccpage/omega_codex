import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.NormalizerHom.DegreeKernel

namespace PadicSections
namespace G
namespace OpenNormalIntersection

theorem openNormal_inf {X : Type} [Group X] [TopologicalSpace X] {A B : Subgroup X}
    (hA : IsOpenNormalSubgroup A) (hB : IsOpenNormalSubgroup B) : IsOpenNormalSubgroup (A ⊓ B) := by
  have := hA.2
  have := hB.2
  exact ⟨by rw [Subgroup.coe_inf]; exact hA.1.inter hB.1, inferInstance⟩

end OpenNormalIntersection

open OpenNormalTorsionDegree OpenNormalIntersection in
theorem normalizerFiniteLevelsOfHom_holds : NormalizerFiniteLevelsOfHom := by
  intro G' G _ _ _ _ D h01 hA
  obtain ⟨_, _, _⟩ := h01.isProfinite₂
  obtain ⟨_, _, _⟩ := h01.prof'
  obtain ⟨d₀, hd₀, ⟨g₀, hg₀⟩, -, -⟩ := h01.deg'_d0
  have stepA : ∀ N : Subgroup G, ∃ (N₂ : Subgroup G) (W : Subgroup G') (d₁ : ℕ) (b₀ : G'),
      IsOpenNormalSubgroup N → (IsOpenNormalSubgroup N₂ ∧ N₂ ≤ N ∧ (∀ x : G, x ^ d₀ ∈ N₂ → x ∈ N) ∧ IsOpenNormalSubgroup W ∧
        (∀ [N₂.Normal], ∀ g g' x x', g⁻¹ * g' ∈ W → (g, x) ∈ D.CC → (g', x') ∈ D.CC →
          SameCyclicClassMod N₂ x x') ∧
        0 < d₁ ∧ b₀ ∈ W ∧ D.deg' b₀ = ProfiniteInteger.ofNat d₁) := by
    intro N
    by_cases hN : IsOpenNormalSubgroup N
    · obtain ⟨N₂, hN₂, hle, ht⟩ := tors h01.noTors d₀ hd₀ N hN
      have := hN₂.2
      obtain ⟨W, hW, hWc⟩ := h01.C1 N₂ hN₂.1
      obtain ⟨b₀, ⟨d₁, hd₁, hb⟩, hbW⟩ :=
        h01.deg'_dense.exists_mem_open hW.1 ⟨1, W.one_mem⟩
      exact ⟨N₂, W, d₁, b₀, fun _ => ⟨hN₂, hle, ht, hW, by intro _; exact hWc, hd₁, hbW, hb⟩⟩
    · exact ⟨⊥, ⊥, 0, 1, fun h => absurd h hN⟩
  choose N2 W d1 b0 hP using stepA
  let Mp : Subgroup G → ℕ+ := fun N =>
    ⟨∏ r ∈ (Nat.card (G ⧸ N2 N)).primeFactors, r ^ (d₀ + Nat.card (G ⧸ N2 N) * d1 N),
      Finset.prod_pos fun r hr => pow_pos (Nat.prime_of_mem_primeFactors hr).pos _⟩
  refine ⟨W, fun N hN => (hP N hN).2.2.2.1, ?_⟩
  intro N₁ _ hN₁
  have hE₁ : IsOpenNormalSubgroup N₁ := ⟨hN₁, inferInstance⟩
  have := fin_above N₁ hN₁
  obtain ⟨N'', hN'', hN''c⟩ := h01.C1 N₁ hN₁
  let ι := {N : Subgroup G // IsOpenNormalSubgroup N ∧ N₁ ≤ N}
  let N₃ : Subgroup G := ⨅ i : ι, (N2 i.1 ⊓ (hom D.deg h01.deg_deg (Mp i.1)).ker)
  let V : Subgroup G' := (⨅ i : ι, (W i.1 ⊓ (hom D.deg' h01.deg'_deg (Mp i.1)).ker)) ⊓ N''
  have hN₃ : IsOpenNormalSubgroup N₃ := openNormal_iInf_of_finite _ fun i => openNormal_inf (hP i.1 i.2.1).1 (hom_ker _ _ _)
  have hV : IsOpenNormalSubgroup V :=
    openNormal_inf (openNormal_iInf_of_finite _ fun i => openNormal_inf (hP i.1 i.2.1).2.2.2.1 (hom_ker _ _ _)) hN''
  have := hN₃.2
  have := hV.2
  obtain ⟨Nm, om₃, hs, hd⟩ := hA N₃ hN₃.1 V hV
  have hVi : ∀ i : ι, V ≤ W i.1 ⊓ (hom D.deg' h01.deg'_deg (Mp i.1)).ker :=
    fun i v hv => Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hv).1 i
  have h3i : ∀ i : ι, N₃ ≤ N2 i.1 ⊓ (hom D.deg h01.deg_deg (Mp i.1)).ker :=
    fun i x hx => Subgroup.mem_iInf.1 hx i
  let i₀ : ι := ⟨N₁, hE₁, le_rfl⟩
  have h3₁ : N₃ ≤ N₁ := fun x hx => (hP N₁ hE₁).2.1 (Subgroup.mem_inf.1 (h3i i₀ hx)).1
  let q : G ⧸ N₃ →* G ⧸ N₁ := QuotientGroup.map N₃ N₁ (MonoidHom.id G) (fun x hx => h3₁ hx)
  have hkey : ∀ N, IsOpenNormalSubgroup N → N₁ ≤ N → ∀ t : Nm, (t : G') ∈ W N →
      ∃ y ∈ N, om₃ t = (QuotientGroup.mk y : G ⧸ N₃) := by
    intro N hN hle
    obtain ⟨hN₂, -, ht, -, hWc, hd₁, hbW, hb⟩ := hP N hN
    have := hN₂.2
    let i : ι := ⟨N, hN, hle⟩
    exact NormalizerHomDegreeKernel.key D h01 d₀ hd₀ g₀ hg₀ N (N2 N) hN₂.1 ht (W N) hWc (d1 N) hd₁ (b0 N) hbW hb
      (Mp N) rfl N₃ (fun x hx => (Subgroup.mem_inf.1 (h3i i hx)).1)
      (fun x hx => (Subgroup.mem_inf.1 (h3i i hx)).2) V
      (fun v hv => (Subgroup.mem_inf.1 (hVi i hv)).1)
      (fun v hv => (Subgroup.mem_inf.1 (hVi i hv)).2) Nm om₃ hs hd
  refine ⟨Nm, V, q.comp om₃, hV, hs, ?_, ?_, ?_, ?_⟩
  · intro t htV
    obtain ⟨y, hy, he⟩ := hkey N₁ hE₁ le_rfl t (Subgroup.mem_inf.1 (hVi i₀ htV)).1
    show q (om₃ t) = 1
    rw [he]
    exact (QuotientGroup.map_mk _ _ _ _ y).trans ((QuotientGroup.eq_one_iff _).2 hy)
  · intro t
    obtain ⟨x, hx, hz⟩ := hd t
    refine ⟨x, hx, ?_⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hz
    refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
    show q (om₃ t) ^ k = _
    rw [← map_zpow, hk]
    exact QuotientGroup.map_mk _ _ _ _ x
  · intro g g' x x' h
    exact hN''c g g' x x' (Subgroup.mem_inf.1 h).2
  · intro N hN hle
    refine ⟨fun v hv => (Subgroup.mem_inf.1 (hVi ⟨N, hN, hle⟩ hv)).1, ?_⟩
    intro t ht
    obtain ⟨y, hy, he⟩ := hkey N hN hle t ht
    refine ⟨y, hy, ?_⟩
    show q (om₃ t) = _
    rw [he]
    exact QuotientGroup.map_mk _ _ _ _ y

end G
end PadicSections
