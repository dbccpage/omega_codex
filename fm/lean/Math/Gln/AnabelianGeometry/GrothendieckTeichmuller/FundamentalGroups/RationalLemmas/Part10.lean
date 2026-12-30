import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part11
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part09
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Part07
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part13
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.ClausePart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Matrix
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem profiniteRingProperties_holds : ProfiniteRingProperties := by
  refine ⟨denseRange_intCast_profinite, fun N hN => ⟨fun a h => funext fun p => ?_, isClopen_profinite_multiples hN.ne',
    fun n => ⟨int_dvd_of_profinite_dvd_of_ne_zero hN.ne' n, fun ⟨c, hc⟩ => ⟨c, by rw [hc]; push_cast; rfl⟩⟩, fun a => ?_, ?_⟩⟩
  · have : (N : ℤ_[p]) * a p = 0 := congrFun h p
    exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hN.ne')
  · exact denseRange_intCast_profinite.exists_mem_open
      ((isClopen_profinite_multiples hN.ne').isOpen.preimage (f := fun b : ProfiniteIntegerRing₂ => a - b) (by fun_prop)) ⟨a, by simp⟩
  · rintro ⟨k, rfl⟩ a ⟨c, hc⟩
    refine ⟨a - k * c, ?_⟩
    push_cast at hc ⊢
    linear_combination (-(k : ProfiniteIntegerRing₂)) * hc

theorem monodromyKerImage_k2 (L : BaseFacts) : K2 := secondRationalLemma_of_discreteSetFilling L (K0_of_Lib L) (k1_of_lib_k0 L (K0_of_Lib L)) (DF_of_Lib L)

theorem mem_fibreImage_iff_pointPushing (L : BaseFacts) (e : El) (K : Type) [Finite K] (x : X K) (u : K) (y : G (MM K)) :
    y ∈ e.w '' (profinitePathMap (fb x u) '' ProfiniteFundamentalGroup (fb0 x u)) ↔ IsPointPushingLoop (e.Wm K x) (.inr u) y ∧ e.om x u y = 1 :=
  mem_fibreImage_iff_monodromy_eq_one L (monodromyKerImage_k2 L) profiniteRingProperties_holds e K x u y

theorem monodromy_image_pointPushing (L : BaseFacts) (e : El) (K : Type) [Finite K] (x : X K) (u : K) :
    e.om x u '' {y | IsPointPushingLoop (e.Wm K x) (.inr u) y} = RaO :=
  monodromy_image_pointPushingLoops (monodromyKerImage_k2 L) profiniteRingProperties_holds e K x u

end PadicSections.GrothendieckTeichmullerTheory.R
