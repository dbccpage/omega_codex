import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.AbelianPart02
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part11

namespace PadicSections.GrothendieckTeichmullerTheory

private theorem TwistTorusEmbedding.zp1 (H : PureBraidPremises) {I : Type} (m : ProfiniteInt₃) : zp (1 : G (M I)) m = 1 := by
  have e := (H.h1.zp (G (M I)) (G (M I)) 1).2.2.2.2.2.1 1 m (Commute.refl 1)
  rw [mul_one] at e
  exact (mul_left_cancel (a := zp (1 : G (M I)) m) (by rw [mul_one]; exact e.symm))

theorem TwistTorusEmbedding.exponent_eq_one_of_winding (H : PureBraidPremises) {I : Type} [Finite I] {o : I ↪ ℝ} {L : List (Set I)} {a : M I}
    {g : Set I → G (M I)} (ht : Tor o L a g) (m : Set I → ProfiniteInt₃)
    (hm : ∀ (i j l : I) (w : G (M I) →ₜ* ProfiniteInt₃), i ≠ j → i ≠ l → IsRatioWinding i j i l w →
      w (L.map fun A => zp (g A) (m A)).prod = 1) :
    ∀ A ∈ L, A.Nontrivial → A ≠ Set.univ → m A = 1 := by
  classical
  intro A hA hn hu
  obtain ⟨hf, hl, hi⟩ := ht
  obtain ⟨i, hiA, j, hjA, l, hlA, hij, hB⟩ := WindingInjectivity.pts hl hi hA hn hu
  have hil : i ≠ l := fun e => hlA (e ▸ hiA)
  obtain ⟨⟨w, hw⟩, hv⟩ := H.wd.2 I i j i l hij hil
  have key : ∀ B ∈ L, w (zp (g B) (m B)) = m B ^ (cnt [B] 1 i j - cnt [B] 1 i l) := by
    intro B hBL
    have hT := (((H.fr I o a).2.2 g hf).1 B (hi B hBL)).2
    rw [((H.h1.zp (G (M I)) ProfiniteInt₃ (g B)).2.2.1 w (m B)).1, (hv w hw).2 B a _ hT, H.h1.zh.2.1,
      (H.h1.zp ProfiniteInt₃ ProfiniteInt₃ (m B)).1]
  obtain ⟨k, hk, hp⟩ := WindingInjectivity.pw (fun B => w (zp (g B) (m B))) A L fun B hBL hne => by
    have : cnt [B] 1 i j = cnt [B] 1 i l := by
      simp only [cnt, List.map_cons, List.map_nil]
      rw [if_congr (hB B hBL hne) rfl rfl]
    rw [key B hBL, this, sub_self, zpow_zero]
  have hA1 : w (zp (g A) (m A)) = m A := by
    rw [key A hA]
    simp [cnt, hiA, hjA, hlA]
  refine H.h1.zh.2.2.2.2.1 (m A) k (hp hA) ?_
  have h1 := hm i j l w hij hil hw
  rw [map_list_prod, List.map_map] at h1
  rw [← hA1, ← hk]
  exact h1

open ModuliFrameLemmas in
theorem TwistTorusEmbedding.te (H : PureBraidPremises) : TorusEmbedsInAbelianisation := by
  intro I _ o L a g ht
  classical
  refine ⟨ProfinitePowerProducts.mem H ht, ?_, WindingInjectivity.inj H ht⟩
  rw [eq_bot_iff]
  intro p hp
  obtain ⟨hpt, hpd⟩ := Subgroup.mem_inf.mp hp
  obtain ⟨m, rfl⟩ := (ProfinitePowerProducts.mem H ht p).mp hpt
  have htd : Tor o L.dedup a g := ⟨ht.1, fun A hA B hB =>
    ht.2.1 A (List.mem_dedup.1 hA) B (List.mem_dedup.1 hB), fun A hA => ht.2.2 A (List.mem_dedup.1 hA)⟩
  have hm1 := TwistTorusEmbedding.exponent_eq_one_of_winding H htd m fun i j l w _ _ _ => AbelianizationVanishing.kill H (ProfiniteFundamentalGroup a) w _ hpd
  rw [Subgroup.mem_bot]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hx
  by_cases h : A.Nontrivial ∧ A ≠ Set.univ
  · rw [hm1 A hA h.1 h.2]
    unfold zp; exact map_one _
  · have h' : A.Subsingleton ∨ A = Set.univ := by
      by_cases hn : A.Nontrivial
      · exact Or.inr (not_not.mp fun hu => h ⟨hn, hu⟩)
      · exact Or.inl (Set.not_nontrivial_iff.mp hn)
    rw [((H.fr I o a).2.2 g ht.1).2.1 A h']
    exact TwistTorusEmbedding.zp1 H (m A)

end PadicSections.GrothendieckTeichmullerTheory
