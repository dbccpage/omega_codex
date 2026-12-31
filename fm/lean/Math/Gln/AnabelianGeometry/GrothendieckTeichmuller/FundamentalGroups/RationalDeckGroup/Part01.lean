import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.GroupTheory.ArtinCoxeter.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Part03

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem B0_of_Lib (L : BaseFacts) : B0 := by
  intro m B s J _ a c hc
  have e : (ProfiniteFundamentalGroup a : Set (G (M J))) = P a a := Set.ext fun _ => mem_Pi
  have b : Set.BijOn (tr B c c) (ProfiniteFundamentalGroup a) (ProfiniteFundamentalGroup a) := by
    refine Set.BijOn.comp (g := MulAut.conj c) (t := ProfiniteFundamentalGroup a) ⟨fun y hy => ?_,
      (MulAut.conj c).injective.injOn, fun y hy => ⟨c⁻¹ * y * c, ?_, by simp [mul_assoc]⟩⟩
      (e ▸ s.bij J a a)
    exacts [mul_mem (mul_mem hc hy) (inv_mem hc), mul_mem (mul_mem (inv_mem hc) hy) hc]
  refine ⟨b, fun J' j y hy => ?_, fun A y hy => ?_⟩
  · have := Finite.of_injective j j.injective
    obtain ⟨d, -, h⟩ := s.forgetAux J J' j a
    rw [tr, map_mul, map_mul, map_inv, h y hy, conj_eq_one_iff, conj_eq_one_iff]
    exact ⟨fun k => (s.bij J' _ _).injOn (P.map _ (mem_Pi.1 hy)) (P.one _)
      (k.trans (map_one _).symm), fun k => by rw [k, map_one]⟩
  · obtain ⟨d, hd, h⟩ := s.tw J A a y hy
    obtain ⟨k, hk, h2⟩ := b.surjOn (inv_mem (mul_mem hc hd))
    have u := (L.p1.uni (G (M J)) m (ProfiniteBraidAction.SAOf_holds L.p3 m B s).1).2
    refine ⟨⟨_, isClusterTwist_conj_path hy (mem_Pi.1 (mul_mem hc hd)), by rw [K.lp_conj, tr, h]; group⟩,
      ⟨_, isClusterTwist_conj_path hy (mem_Pi.1 hk), ?_⟩, u y, ?_⟩
    · unfold tr at h2 ⊢
      rw [map_mul, map_mul, map_inv, h]
      calc _ = (c * B J k * c⁻¹) * c * d * lp y m * d⁻¹ * c⁻¹ * (c * B J k * c⁻¹)⁻¹ := by group
        _ = _ := by rw [h2]; group
    · rw [← u (y * y)]
      congr 2
      have c1 := K.commute_profinitePow_right (Commute.refl y) m
      simp only [lp, K.mul_profinitePow_of_commute (Commute.refl y)]
      exact (c1.mul_right c1).mul_mul_mul_comm _ _

end PadicSections.GrothendieckTeichmullerTheory.R
