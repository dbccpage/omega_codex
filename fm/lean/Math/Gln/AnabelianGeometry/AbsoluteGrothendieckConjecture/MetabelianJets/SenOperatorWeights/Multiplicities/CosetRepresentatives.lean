import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.Nearness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.TwistedConjugation.Linearity

set_option autoImplicit false

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃

noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ}
variable {F : Type} [Group F] [TopologicalSpace F]

theorem sh_ab_div {V : Subgroup F} {ab : F → Fin h → ℤ_[p]} (hab : ∀ i, IsHom p V fun y => ab y i)
    {x y : F} (hx : x ∈ V) (hy : y ∈ V) : ab (x * y⁻¹) = ab x - ab y :=
  funext fun i => padicHom_map_mul_inv (hab i) hx hy

theorem sh_ab_inv {V : Subgroup F} {ab : F → Fin h → ℤ_[p]} (hab : ∀ i, IsHom p V fun y => ab y i)
    {y : F} (hy : y ∈ V) : ab y⁻¹ = -ab y := funext fun i => by
  have := padicHom_map_mul_inv (hab i) V.one_mem hy
  rw [one_mul, padicHom_map_one₃ (hab i), zero_sub] at this
  exact this

theorem sh_cos {V V' : Subgroup F} (hV : V' ≤ V) (hi : V'.relIndex V ≠ 0) {ab : F → Fin h → ℤ_[p]}
    (hab : ∀ i, IsHom p V fun y => ab y i) (hsur : ∀ a, ∃ v ∈ V, ab v = a) {β : (Fin h → ℤ_[p]) → CC}
    (hβ : ∀ a b, β (a + b) = β a + β b) {μ : ℝ} (hμ : 0 ≤ μ) (hs : ∀ v ∈ V, ‖β (ab v)‖ ≤ μ → v ∈ V') :
    ∃ Q : Finset (Fin h → ℤ_[p]), Q.card = V'.relIndex V ∧
      (∀ a, ∃ q ∈ Q, ∃ w ∈ V', β a = β q + β (ab w)) ∧
      ∀ q ∈ Q, ∀ q' ∈ Q, ∀ w ∈ V', ‖β q' - β q - β (ab w)‖ ≤ μ → q = q' := by
  classical
  let H : Subgroup V := V'.subgroupOf V
  have : Finite (V ⧸ H) := Nat.finite_of_card_ne_zero hi
  have : Fintype (V ⧸ H) := Fintype.ofFinite _
  have sep : ∀ x y : V ⧸ H, ∀ w ∈ V', ‖β (ab (y.out : V)) - β (ab (x.out : V)) - β (ab w)‖ ≤ μ → x = y := by
    intro x y w hw hn
    have hx := (x.out : V).2
    have hy := (y.out : V).2
    have hu : ((x.out : V) : F)⁻¹ * (y.out : V) * w⁻¹ ∈ V' := by
      refine hs _ (V.mul_mem (V.mul_mem (V.inv_mem hx) hy) (V.inv_mem (hV hw))) ?_
      rw [sh_ab_div hab (V.mul_mem (V.inv_mem hx) hy) (hV hw), ab_map_mul_of_isHom hab (V.inv_mem hx) hy,
        sh_ab_inv hab hx, sh_add_sub hβ, hβ, sh_add_neg hβ, neg_add_eq_sub]
      exact hn
    have hu' : ((x.out : V) : F)⁻¹ * (y.out : V) ∈ V' := by simpa using V'.mul_mem hu hw
    rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
    exact hu'
  have h1 : ab 1 = 0 := funext fun i => padicHom_map_one₃ (hab i)
  refine ⟨Finset.univ.image fun x : V ⧸ H => ab (x.out : V), ?_, fun a => ?_, ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_univ, ← Nat.card_eq_fintype_card]
    · rfl
    · intro x y e
      refine sep x y 1 V'.one_mem ?_
      simp only at e
      rw [e, h1, sh_add_zero hβ]; simpa using hμ
  · obtain ⟨v, hv, rfl⟩ := hsur a
    let x : V ⧸ H := QuotientGroup.mk ⟨v, hv⟩
    have hx := (x.out : V).2
    have hm0 : (x.out : V)⁻¹ * (⟨v, hv⟩ : V) ∈ H := QuotientGroup.eq.1 (QuotientGroup.out_eq' x)
    have hm : ((x.out : V) : F)⁻¹ * v ∈ V' := hm0
    refine ⟨ab (x.out : V), Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩, _, hm, ?_⟩
    rw [ab_map_mul_of_isHom hab (V.inv_mem hx) hv, sh_ab_inv hab hx, hβ, sh_add_neg hβ]; ring
  · intro q hq q' hq' w hw hn
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hq'
    rw [sep x y w hw hn]

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
