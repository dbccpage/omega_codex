import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FoxDerivative

noncomputable section

namespace PadicSections
namespace G

open MonoidAlgebra GroupAlgebraDifferences FoxDerivativeFromFreeness

theorem foxDerivativeDecomposition_holds : FoxDerivativeDecomposition := by
  classical
  intro l hl G _ _ _ d x hx m φ hloc hdeg
  obtain ⟨N, hNn, hNo, ⟨k, hk⟩, hinv⟩ := hloc
  have := hNn
  obtain ⟨K, hKn, hKo, hKi, L, hLm, hLK, hFox, hAug⟩ := exists_fox_derivative₂ hl hx N hNo k hk
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  let f : G ⧸ N → ZMod l := fun q => φ (Quotient.out q)
  have hf : ∀ g, f (π g) = φ g := by
    intro g
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
    show φ (Quotient.out (QuotientGroup.mk g : G ⧸ N)) = φ g
    rw [hn]; exact hinv g n n.2
  have hf1 : f 1 = φ 1 := by rw [← hf 1, map_one]
  let u : Fin d → MonoidAlgebra (ZMod l) (G ⧸ N) := fun i =>
    of (ZMod l) (G ⧸ N) (π (x i)) - 1
  have hu : ∀ i, aug (u i) = 0 := fun i => aug_of_sub_one _
  have hFox' : ∀ g, ∑ i, L g i * u i = of (ZMod l) (G ⧸ N) (π g) - 1 := fun g => hFox g
  have hL1 : ∀ k, L 1 k = 0 := by
    intro k
    have h := hLm 1 1 k
    simp only [mul_one, map_one, one_mul] at h
    simpa using h
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hyp : ∀ (g : G) (hs : List G), hs.length = m + 1 →
      lin f (of (ZMod l) (G ⧸ N) (π g) * pr π hs) = 0 := by
    intro g hs hl
    have h1 := dif_eq f π hs 1 g
    have h2 : (fun y => lin f (of (ZMod l) (G ⧸ N) (π y) * 1)) = φ := by
      funext y; rw [mul_one, lin_of, hf]
    rw [h2, mul_one] at h1
    rw [← h1]; exact hdeg hs hl g
  refine ⟨fun i k g => lin f (L g k * u i), ?_, ?_, ⟨K, hKn, hKo, hKi, ?_⟩, ?_⟩
  · intro g
    show φ g - φ 1 = ∑ i, lin f (L g i * u i)
    rw [← map_sum, hFox' g, map_sub, lin_of, hf, lin_one, hf1]
  · intro i k
    show lin f (L 1 k * u i) = 0
    rw [hL1, zero_mul, map_zero]
  · intro i k g n hn
    show lin f (L (g * n) k * u i) = lin f (L g k * u i)
    rw [hLK g n hn]
  · intro χ hχ i
    let c : Fin d → ZMod l := fun k => Multiplicative.toAdd (χ (x k))
    let E : G → MonoidAlgebra (ZMod l) (G ⧸ N) := fun g => ∑ k, single 1 (c k) * L g k
    have hE : ∀ g h, E (g * h) = E g + of (ZMod l) (G ⧸ N) (π g) * E h := by
      intro g h
      simp only [E, hLm, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, ← mul_assoc, GroupAlgebraDifferences.single_one_comm (c k) (of (ZMod l) (G ⧸ N) (π g))]
    have haE : ∀ g, aug (E g) = Multiplicative.toAdd (χ g) := by
      intro g
      simp only [E, map_sum, aug_single_one_mul]
      exact hAug χ hχ g
    have hfun : (fun y : χ.ker => ∑ k, Multiplicative.toAdd (χ (x k)) * lin f (L (y : G) k * u i)) =
        fun y : χ.ker => lin f (E (y : G) * u i) := by
      funext y
      simp only [E, c, Finset.sum_mul, map_sum, mul_assoc, lin_single_one_mul]
    show HasDifferenceDegreeLt
      (fun y : χ.ker => ∑ k, Multiplicative.toAdd (χ (x k)) * lin f (L (y : G) k * u i)) m
    rw [hfun]
    intro hs hl y
    cases hs with
    | nil =>
      show lin f (E (y : G) * u i) = 0
      have := kill f π hπs (m + 1) hyp [u i] (by simp [hu])
        (by simp only [List.length_nil] at hl; simp [← hl]) (E (y : G))
      simpa using this
    | cons h t =>
      obtain ⟨V, ⟨ls, hls, hlen, hV⟩, hD⟩ := dif_cross f (π.comp χ.ker.subtype)
        (fun z : χ.ker => E (z : G)) (u i) (fun g z => hE g z)
        (fun z => by rw [haE, MonoidHom.mem_ker.1 z.2, toAdd_one]) (hu i) (h :: t) (by simp)
      refine (hD y).trans ?_
      rw [hV]
      exact kill f π hπs (m + 1) hyp ls hls (by rw [hlen, hl]) _

end G
end PadicSections
