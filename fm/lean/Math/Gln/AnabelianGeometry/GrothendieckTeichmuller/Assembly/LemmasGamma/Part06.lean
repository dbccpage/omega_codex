import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part06
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
private theorem lp_conj₂ (L : BaseFacts) {Q : Type} [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] (c g : Q) (m : ProfiniteInt₃) :
    lp (c * g * c⁻¹) m = c * lp g m * c⁻¹ := by
  rw [lp, lp, (L.p1.zp Q Q g).2.2.2.1]; group
private theorem zh_conj_eq_self (L : BaseFacts) (c g : ProfiniteInt₃) : c * g * c⁻¹ = g := by
  rw [L.p1.zh.1 c g, mul_inv_cancel_right]
private theorem character_map_eq_profinitePow (L : BaseFacts) {m B} (s : Sys m B) {I : Type} [Finite I] (a : M I)
    (w : G (M I) →ₜ* ProfiniteInt₃) : ∀ p ∈ ProfiniteFundamentalGroup a, w (B I p) = lp (w p) m := by
  have lam : Lam ([] : List (Set I)) := fun A hA => by simp at hA
  obtain ⟨o, -⟩ := ((L.p3.ord I).1 [] lam).1
  obtain ⟨g, hg⟩ := (L.p3.fr I o a).1
  have e := (L.p3.tw I o [] a g ⟨hg, lam, fun A hA => by simp at hA⟩).1
  let f : ProfiniteInt₃ →ₜ* ProfiniteInt₃ := Hat.lift (zpowersHom ProfiniteInt₃ (lp (zi 1) m))
  have hf : ∀ x, f x = lp x m := fun x => by
    rw [(L.p1.zp ProfiniteInt₃ ProfiniteInt₃ x).2.2.2.2.2.2.2.2.1 m, L.p1.zh.2.1]; rfl
  intro p hp
  have hp' : p ∈ dec [] a g := ⟨hp, Subgroup.mem_centralizer_iff.2 (by
    rintro _ ⟨A, hA, -⟩; simp at hA)⟩
  rw [e] at hp'
  have := (L.p1.cl (G (M I)) ProfiniteInt₃).2.2.1 (w.comp (B I)) (f.comp w) _ 1 (by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨c, -, h⟩ := s.tw I A a _ (((L.p3.fr I o a).2.2 g hg).1 A hA.1).2
    change w (B I (g A)) = 1 * f (w (g A)) * 1⁻¹
    rw [h, map_mul, map_mul, map_inv, zh_conj_eq_self L, zh_conj_eq_self L, hf,
      ((L.p1.zp _ ProfiniteInt₃ (g A)).2.2.1 w m).2]) p hp'
  rw [zh_conj_eq_self L] at this
  exact this.trans (hf _)
private theorem un_of_sys (L : BaseFacts) {m B} (s : Sys m B) : P1.IsTwoMulAddOneUnit m := by
  let o : Fin 3 ↪ ℝ := ⟨fun i => (i : ℕ), fun i j h => Fin.ext (Nat.cast_injective (R := ℝ) h)⟩
  let a : M (Fin 3) := mk (rc o)
  obtain ⟨t, -, ht⟩ := (L.b.on (Fin 3)).1 {0, 1} a
  have hT : IsClusterTwist {0, 1} a t := (ht t).2 ⟨1, one_mem _, by simp⟩
  obtain ⟨⟨w, hw⟩, h⟩ := L.p3.wd.2 (Fin 3) 0 1 0 2 (by decide) (by decide)
  have v := (h w hw).2 _ a t hT
  obtain ⟨p, hp, e⟩ := (s.bij _ a a).surjOn (mem_Pi.1 (MeridianAsymptotics.isT_mem hT))
  refine ⟨w p, ?_⟩
  rw [← character_map_eq_profinitePow L s a w p (mem_Pi.2 hp), e, v]
  congr 1
  simp [cnt]
theorem er_of_lib (L : BaseFacts) : RootAuxiliaryProperty := by
  intro m B s
  have un := un_of_sys L s
  refine ⟨un, fun K _ ι σ E pre I _ a => ?_⟩
  obtain ⟨c, hc, e⟩ := pre.cl I a
  have pe : ∀ x : M I, (ProfiniteFundamentalGroup x : Set (G (M I))) = P x x := fun x => Set.ext fun _ => mem_Pi
  refine ⟨?_, fun J j p hp => pre.forgetAux I J j a a p (mem_Pi.1 hp), fun A p q hp h => ?_,
    fun i j k l w _ _ _ p hp q h => ?_⟩
  · rw [pe, pe]; exact pre.bij I a a
  · obtain ⟨d, hd, h'⟩ := s.tw I A _ p hp
    rw [e p (MeridianAsymptotics.isT_mem hp), h', ← lp_conj₂ L, ← lp_conj₂ L] at h
    rw [← (L.p1.uni _ m un).1.1 h]
    exact MeridianAsymptotics.isT_mv (MeridianAsymptotics.isT_mv hp (mem_Pi.1 hd)) hc
  · refine (L.p1.uni ProfiniteInt₃ m un).1.1 ?_
    change lp (w q) m = lp (w p) m
    rw [← ((L.p1.zp _ ProfiniteInt₃ q).2.2.1 w m).2, ← h, e p hp, map_mul, map_mul, map_inv, zh_conj_eq_self L,
      character_map_eq_profinitePow L s _ w p hp]
end PadicSections.GrothendieckTeichmullerTheory.Y
end
