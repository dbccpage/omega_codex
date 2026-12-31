import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem ql4_of_ql3_rl1_ql0_b0 (_l : BaseFacts) (hQL3 : DivisionFact3) (hRL1 : DivisionIsGraph) (hQL0 : DivisionClosedGroup) (hB0 : B0) : DivisionFact4 := by
  intro m B f K _ L x x' c s E
  have q3 := hQL3 m B f K L x x' c s E
  obtain ⟨r1, -, r3, -⟩ := hRL1 f.toEl K L x x' s.1 s.2.1 s.2.2
  obtain ⟨-, ⟨Γ, eΓ⟩, q0⟩ := hQL0 f.toEl K L x x' s
  have cΓ : IsClosed (f.DivisionRelation L x x') := isClosed_closure
  have b := (hB0 m B f.sys _ _ c E.2.1).1
  rw [eΓ] at q3 r1 r3 q0 cΓ ⊢
  let β : G (MM K) →* G (MM K) := (MulAut.conj c).toMonoidHom.comp (B _).toMonoidHom
  have cβ : Continuous (tr B c c) := by unfold tr; fun_prop
  rw [show tr B c c = β from rfl] at q3 b cβ ⊢
  have un : ∀ a b b' a1 b1 b1', (a, b) ∈ Γ → (β a, b') ∈ Γ → (a1, b1) ∈ Γ → (β a1, b1') ∈ Γ →
      (b = b1 ↔ b' = b1') := fun a b b' a1 b1 b1' h h' k k' => by
    have u : (a⁻¹ * a1, b⁻¹ * b1) ∈ Γ := Γ.mul_mem (Γ.inv_mem h) k
    have u' : (β (a⁻¹ * a1), b'⁻¹ * b1') ∈ Γ := by
      rw [map_mul, map_inv]; exact Γ.mul_mem (Γ.inv_mem h') k'
    have i := (q3 _ (q0 _ u).1).2
    rw [← inv_mul_eq_one, ← inv_mul_eq_one (a := b')]
    exact ⟨fun e => r1 _ _ _ u' (i.2 (e ▸ u)), fun e => r1 _ _ _ u (i.1 (e ▸ u'))⟩
  have on : ∀ y ∈ ProfiniteFundamentalGroup (f.Wm K x'), ∃ a, (a, y) ∈ Γ := fun y hy => by
    obtain ⟨q, hq, rfl⟩ := (Set.ext_iff.1 r3 y).2 hy
    exact ⟨q.1, hq⟩
  have ex : ∀ y, ∃ y', ∀ a, (a, y) ∈ Γ → (β a, y') ∈ Γ := fun y => by
    by_cases h : ∃ a, (a, y) ∈ Γ
    · obtain ⟨a, h⟩ := h
      obtain ⟨⟨_, y'⟩, h', rfl : _ = β a⟩ := (q3 a (q0 _ h).1).1.2 ⟨_, h, rfl⟩
      refine ⟨y', fun a1 k => ?_⟩
      obtain ⟨⟨_, y1⟩, k', rfl : _ = β a1⟩ := (q3 a1 (q0 _ k).1).1.2 ⟨_, k, rfl⟩
      exact (un _ _ _ _ _ _ k k' h h').1 rfl ▸ k'
    · exact ⟨1, fun a k => (h ⟨a, k⟩).elim⟩
  choose α hα using ex
  refine ⟨α, ⟨fun y hy => ?_, fun y hy z hz e => ?_, fun y hy => ?_⟩,
    continuousOn_iff_isClosed.2 fun C hC => ?_, fun y hy z hz => ?_, fun q hq => hα _ _ hq⟩
  · obtain ⟨a, h⟩ := on y hy
    exact (q0 _ (hα _ _ h)).2.1
  · obtain ⟨a, h⟩ := on y hy
    obtain ⟨a1, k⟩ := on z hz
    exact (un _ _ _ _ _ _ h (hα _ _ h) k (hα _ _ k)).2 e
  · obtain ⟨a, h⟩ := on y hy
    obtain ⟨a, ha, rfl⟩ := b.surjOn (q0 _ h).1
    obtain ⟨⟨_, z⟩, k, rfl⟩ := (q3 a ha).1.1 ⟨_, h, rfl⟩
    exact ⟨z, (q0 _ k).2.1, r1 _ _ _ (hα _ _ k) h⟩
  · refine ⟨_, (((cΓ.prod hC).inter (cΓ.preimage (f := fun w : (_ × _) × _ => (β w.1.1, w.2))
      (by fun_prop))).isCompact.image (continuous_snd.comp continuous_fst)).isClosed, ?_⟩
    ext y
    refine and_congr_left fun hy => ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, k⟩ := on y hy
      exact ⟨((a, y), α y), ⟨⟨k, h⟩, hα _ _ k⟩, rfl⟩
    · rintro ⟨⟨⟨a, y⟩, z⟩, ⟨⟨k, h⟩, k'⟩, rfl⟩
      show α y ∈ C
      rw [r1 _ _ _ (hα _ _ k) k']; exact h
  · obtain ⟨a, h⟩ := on y hy
    obtain ⟨a1, k⟩ := on z hz
    refine r1 _ _ _ (hα _ (a * a1) (Γ.mul_mem h k)) ?_
    rw [map_mul]; exact Γ.mul_mem (hα _ _ h) (hα _ _ k)

end PadicSections.GrothendieckTeichmullerTheory.R
