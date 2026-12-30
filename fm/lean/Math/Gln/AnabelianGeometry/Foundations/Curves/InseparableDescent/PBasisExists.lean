import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.PBasisOfGenerators
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.SeparableGeneration
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.SubfieldImage

noncomputable section

open Classical

namespace PadicSections.G.PBasisKernelExistence

open PadicSections.G.Mv PadicSections.G.PBasisOfGenerators PadicSections.G.GeneratorsOfSeparable PadicSections.G.FrobeniusPowerEquiv

theorem pBasisWithDerivationKernel_holds : PBasisWithDerivationKernel := by
  intro p k Ω _ _ _ hp hUm L hSL hAr
  have : Fact p.Prime := ⟨hp⟩
  have hck : CharP k p := hUm.1
  have hcL : CharP L p := (RingHom.charP_iff_charP (algebraMap L k) p).2 hck
  obtain ⟨s, hs⟩ := hAr
  have hLL : Lpw p 1 L ≤ L := by
    unfold Lpw
    rw [Subfield.closure_le]
    rintro y ⟨c, hc, rfl⟩
    exact L.pow_mem hc _
  set Ep : Subfield L := (Lpw p 1 L).comap L.subtype with hEpdef
  have hEp : ∀ c : L, c ^ p ∈ Ep := by
    intro c
    show ((c ^ p : L) : k) ∈ Lpw p 1 L
    rw [lpw_eq_map_iterateFrobenius]
    exact Subfield.mem_map.2 ⟨c, c.2, by simp [frobenius_def]⟩
  have hgen := gen_of_sep p hp Ep hEp s
  obtain ⟨r, x, D, -, hDd, hDx, hDE, hDF, hDk⟩ := exists_pBasis_derivations_of_generators p hp Ep hEp s hgen
  set φ : L →+* Ω := (algebraMap k Ω).comp L.subtype with hφ
  have hφinj : Function.Injective φ := φ.injective
  have hiO : ∀ ω, ω ∈ iO L ↔ ∃ c : L, φ c = ω := by
    intro ω
    constructor
    · intro h
      obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 h
      exact ⟨⟨c, hc⟩, rfl⟩
    · rintro ⟨c, rfl⟩
      exact Subfield.mem_map.2 ⟨c, c.2, rfl⟩
  let pre : Ω → L := fun ω => if h : ∃ c : L, φ c = ω then Classical.choose h else 0
  have hpre : ∀ c : L, pre (φ c) = c := fun c => by
    have h : ∃ c' : L, φ c' = φ c := ⟨c, rfl⟩
    simp only [pre, dif_pos h]
    exact hφinj (Classical.choose_spec h)
  let Dd : Fin r → Ω → Ω := fun i ω => φ (D i (pre ω))
  have hDdφ : ∀ i c, Dd i (φ c) = φ (D i c) := fun i c => by simp only [Dd, hpre]
  have hxk : ∀ j, algebraMap k Ω (x j : k) = φ (x j) := fun j => rfl
  refine ⟨r, fun j => (x j : k), Dd, fun j => (x j).2, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a ha b hb
    obtain ⟨a', rfl⟩ := (hiO a).1 ha
    obtain ⟨b', rfl⟩ := (hiO b).1 hb
    refine ⟨(hiO _).2 ⟨_, (hDdφ i a').symm⟩, ?_, ?_⟩
    · rw [← map_add]
      simp only [hDdφ]
      rw [(hDd i a' trivial b' trivial).2.1, map_add]
    · rw [← map_mul]
      simp only [hDdφ]
      rw [(hDd i a' trivial b' trivial).2.2, map_add, map_mul, map_mul]
  · intro i j
    rw [hxk, hDdφ, hDx]
    split_ifs <;> simp
  · intro i c hc
    obtain ⟨c₀, hc₀, rfl⟩ := Subfield.mem_map.1 hc
    rw [show algebraMap k Ω c₀ = φ ⟨c₀, hLL hc₀⟩ from rfl, hDdφ, hDE i _ hc₀, map_zero]
  · intro F hF hFx hFE c hc
    obtain ⟨c', rfl⟩ := (hiO c).1 hc
    have hmem : ∀ a : L, φ a ∈ iO L := fun a => (hiO _).2 ⟨a, rfl⟩
    let G : L → L := fun a => pre (F (φ a))
    have hG : ∀ a : L, φ (G a) = F (φ a) := fun a => by
      obtain ⟨b, hb⟩ := (hiO _).1 (hF _ (hmem a) _ (hmem a)).1
      simp only [G, ← hb, hpre]
    have hGd : DerOn ⊤ G := by
      intro a _ b _
      refine ⟨trivial, hφinj ?_, hφinj ?_⟩
      · rw [hG, map_add, map_add, hG, hG, (hF _ (hmem a) _ (hmem b)).2.1]
      · rw [hG, map_mul, map_add, map_mul, map_mul, hG, hG, (hF _ (hmem a) _ (hmem b)).2.2]
    have h0 := hDF G hGd (fun j => hφinj (by rw [hG, map_zero, ← hxk, hFx j]))
      (fun e he => hφinj (by rw [hG, map_zero]; exact hFE _ (Subfield.mem_map.2 ⟨(e : k), he, rfl⟩))) c'
    rw [← hG, h0, map_zero]
  · intro c hc h0
    obtain ⟨c', rfl⟩ := (hiO c).1 hc
    have hc' : c' ∈ Ep := hDk c' fun i => hφinj (by rw [← hDdφ, h0 i, map_zero])
    exact Subfield.mem_map.2 ⟨c', hc', rfl⟩

end PadicSections.G.PBasisKernelExistence
